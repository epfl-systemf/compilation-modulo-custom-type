(* A proof-of-concept mutating backend: hash-consing (interning) of the
   nullary constructors of a single inductive.

   Each [ti] is represented as a *pointer to a one-element array holding [i]*
   -- deliberately boxed, where the default backend would use an immediate --
   and two global tables ensure every occurrence of [ti] yields the same
   pointer.  For nullary constructors this is pure overhead; the point is to
   exercise a backend that writes to the heap.

   The tables live in the Malfunction global environment [Sigma'], which the
   pipeline theorem quantifies over, so the instantiation adds hypotheses
   saying they are there. *)

From Stdlib Require Import List Lia ZArith Bool.
Export ListNotations.

From MetaRocq.Utils Require Import bytestring All_Forall MRList ReflectEq.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq Require Import EWcbvEvalNamed.
From Malfunction Require Import utils_array SemanticsSpec Malfunction Compile CompileCorrect HeapFacts.

Open Scope bs.
Open Scope list_scope.

(* As in [CompileCorrect.v]: the [Pointer]/[Heap] section variables of
   [SemanticsSpec.eval] are explicit after discharge. *)
Arguments SemanticsSpec.eval {_ _}.

(** ** The two tables *)

(* [flags.(m) = 0] means "not yet interned", [1] means "interned, and
   [vals.(m)] is the representative". *)
Definition hc_flags : Ident.t := "$hc_flags".
Definition hc_vals  : Ident.t := "$hc_vals".

(* The local binder the constructor code uses for a freshly allocated cell.
   Outside the image of [mangle], like [discr_ident]. *)
Definition hc_new : Ident.t := "$hc_new".

Definition hc_num (n : nat) : Malfunction.t := Mnum (numconst_Int (int_of_nat n)).

Definition hc_at (n : nat) : case := Intrange (int_of_nat n, int_of_nat n).

(** ** The constructor implementation

    [Mswitch] on the flag: allocate-and-record on the cold path, read the
    table on the hot one. *)

Definition hc_constr (m : nat) : Malfunction.t :=
  Mswitch
    (Mvecget (Array, Mglobal hc_flags, hc_num m),
     [ ([hc_at 0],
        Mlet ([Named (hc_new, Mvecnew (Array, hc_num 1, hc_num m))],
              Mlet ([Unnamed (Mvecset (Array, Mglobal hc_vals,  hc_num m, Mvar hc_new));
                     Unnamed (Mvecset (Array, Mglobal hc_flags, hc_num m, hc_num 1))],
                    Mvar hc_new)))
     ; ([hc_at 1],
        Mvecget (Array, Mglobal hc_vals, hc_num m)) ]).

(** ** The eliminator

    Every constructor is nullary, so a branch binds nothing and the tag is
    read straight out of the interned cell.  As in [Compile.v]'s [tCase], the
    discriminee reaching here is always a variable. *)

Definition hc_elim (discr : Malfunction.t)
    (brs : list (list Ident.t * Malfunction.t)) : Malfunction.t :=
  Mswitch (Mvecget (Array, discr, hc_num 0),
           mapi (fun i '(_, b) => ([hc_at i], b)) brs).

(** ** Shapes

    The framework's [uci_wf] / [uei_wf] side conditions: neither is a nullary
    application. *)

Lemma hc_constr_wf m t' : hc_constr m <> Malfunction.Mapply (t', []).
Proof. unfold hc_constr. discriminate. Qed.

Lemma hc_elim_wf discr brs t' : hc_elim discr brs <> Malfunction.Mapply (t', []).
Proof. unfold hc_elim. discriminate. Qed.

(** ** Evaluating the tables

    [int_of_nat] round-trips for the small indices we use. *)

(* The indices we use are tiny, so they survive the trip through [int].
   Proved before sealing [wB]: after the [Opaque] below, [lia] no longer tries
   to compute 2^63, which otherwise makes every arithmetic goal in this file
   take minutes.  Same trap as [CompileCorrect.v]. *)
Lemma hc_small n : (n <= 8)%nat -> (Z.of_nat n < Malfunction.Int63.wB)%Z.
Proof. intros Hn. change Malfunction.Int63.wB with (2 ^ 63)%Z. lia. Qed.

(* Discharge the bound for the two constants *once*.  [apply hc_small] costs
   ~45s each time it is run -- see the [-time] note in CLAUDE.md -- so it must
   not appear inside a tactic that is elaborated repeatedly. *)
Lemma hc_wb_0 : (Z.of_nat 0 < Malfunction.Int63.wB)%Z.
Proof. apply hc_small. lia. Qed.

Lemma hc_wb_1 : (Z.of_nat 1 < Malfunction.Int63.wB)%Z.
Proof. apply hc_small. lia. Qed.

Opaque Malfunction.Int63.wB.
Opaque PArray.max_length.

Lemma to_Z_int_of_nat n :
  (Z.of_nat n < Malfunction.Int63.wB)%Z ->
  Int63.to_Z (int_of_nat n) = Z.of_nat n.
Proof.
  intros Hlt. unfold int_of_nat. rewrite Int63.of_Z_spec.
  apply Z.mod_small. lia.
Qed.

(* Reading slot [n] of a table held in a global.  Stated existentially
   because [eval_vecget]'s conclusion carries the index bounds test in its
   value, which only reduces once the index is known. *)
Lemma hc_table_get `{Heap} (globals : list (Ident.t * SemanticsSpec.value))
    (locals : Malfunction.Ident.Map.t) (h : heap) (nm : Ident.t)
    (ptr : pointer) (arr : list SemanticsSpec.value) (n : nat) :
  In (nm, Vec (Array, ptr)) globals ->
  deref h ptr arr ->
  (Z.of_nat n < Malfunction.Int63.wB)%Z ->
  (n < List.length arr)%nat ->
  eval globals locals h (Mvecget (Array, Mglobal nm, hc_num n)) h
    (nth n arr (fail "")).
Proof.
  intros Hin Hd Hwb Hlt.
  assert (Hb : (Z.leb 0 (Z.of_nat n) && Z.ltb (Z.of_nat n) (Z.of_nat (List.length arr)))%bool
               = true)
    by (apply andb_true_intro; split; [ apply Z.leb_le | apply Z.ltb_lt ]; lia).
  eassert (Hev : eval globals locals h (Mvecget (Array, Mglobal nm, hc_num n)) h _).
  { eapply eval_vecget.
    - eapply eval_global; exact Hin.
    - eapply eval_num_int.
    - exact Hd. }
  revert Hev. unfold hc_num. rewrite to_Z_int_of_nat by exact Hwb.
  cbn [vector_type_eqb]. rewrite Hb, Nat2Z.id. exact (fun x => x).
Qed.

(** ** The hot path: the value is already interned, so nothing is allocated
    and the heap is unchanged. *)

Lemma hc_constr_hit `{Heap} (globals : list (Ident.t * SemanticsSpec.value))
    (locals : Malfunction.Ident.Map.t) (h : heap)
    (fptr vptr : pointer) (flags vals : list SemanticsSpec.value) (m : nat) :
  In (hc_flags, Vec (Array, fptr)) globals ->
  In (hc_vals,  Vec (Array, vptr)) globals ->
  deref h fptr flags ->
  deref h vptr vals ->
  (Z.of_nat m < Malfunction.Int63.wB)%Z ->
  (m < List.length flags)%nat ->
  (m < List.length vals)%nat ->
  nth m flags (fail "") = value_Int (Int, 1%Z) ->
  SemanticsSpec.eval globals locals h (hc_constr m) h (nth m vals (fail "")).
Proof.
  intros Hf Hv Hdf Hdv Hwb Hlf Hlv Hflag.
  unfold hc_constr.
  eapply eval_switch.
  - eapply hc_table_get; eassumption.
  - rewrite Hflag. vm_compute. reflexivity.
  - eapply hc_table_get; eassumption.
Qed.

(* Reading back a just-bound local. *)
Lemma hc_eval_var `{Heap} (globals : list (Ident.t * SemanticsSpec.value))
    (locals : Malfunction.Ident.Map.t) (id : Ident.t) (v : SemanticsSpec.value) (h : heap) :
  SemanticsSpec.eval globals (Malfunction.Ident.Map.add id v locals) h (Mvar id) h v.
Proof.
  eassert (Hev : SemanticsSpec.eval globals
                   (Malfunction.Ident.Map.add id v locals) h (Mvar id) h _).
  { econstructor. }
  revert Hev.
  unfold Malfunction.Ident.Map.find, Malfunction.Ident.Map.add, Malfunction.Ident.eqb.
  rewrite eqb_refl. exact (fun x => x).
Qed.

(* Writing slot [n] of a table held in a global. *)
Lemma hc_table_set `{Heap} (globals : list (Ident.t * SemanticsSpec.value))
    (locals : Malfunction.Ident.Map.t) (h h' : heap) (nm : Ident.t)
    (ptr : pointer) (arr : list SemanticsSpec.value) (n : nat)
    (e : Malfunction.t) (v : SemanticsSpec.value) :
  In (nm, Vec (Array, ptr)) globals ->
  deref h ptr arr ->
  (Z.of_nat n < Malfunction.Int63.wB)%Z ->
  (n < List.length arr)%nat ->
  update h ptr (List.set arr n v) h' ->
  SemanticsSpec.eval globals locals h e h v ->
  SemanticsSpec.eval globals locals h (Mvecset (Array, Mglobal nm, hc_num n, e)) h'
    (value_Int (Int, 0%Z)).
Proof.
  intros Hin Hd Hwb Hlt Hup He.
  assert (Hb : (Z.leb 0 (Z.of_nat n) && Z.ltb (Z.of_nat n) (Z.of_nat (List.length arr)))%bool
               = true)
    by (apply andb_true_intro; split; [ apply Z.leb_le | apply Z.ltb_lt ]; lia).
  eassert (Hev : SemanticsSpec.eval globals locals h
                   (Mvecset (Array, Mglobal nm, hc_num n, e)) _ _).
  { eapply eval_vecset.
    - eapply eval_global; exact Hin.
    - unfold hc_num. eapply eval_num_int.
    - exact He.
    - exact Hd.
    - rewrite to_Z_int_of_nat by exact Hwb. rewrite Nat2Z.id. exact Hup. }
  revert Hev. rewrite to_Z_int_of_nat by exact Hwb.
  cbn [vector_type_eqb]. rewrite Hb. exact (fun x => x).
Qed.

(** ** The cold path: nothing interned yet, so we allocate a cell, record it
    in both tables, and return it.  This is the step that mutates. *)

Lemma hc_constr_miss `{Heap} (globals : list (Ident.t * SemanticsSpec.value))
    (locals : Malfunction.Ident.Map.t) (h hA hB hC hD : heap)
    (fptr vptr ptr : pointer)
    (flags vals flags' : list SemanticsSpec.value) (m : nat) :
  In (hc_flags, Vec (Array, fptr)) globals ->
  In (hc_vals,  Vec (Array, vptr)) globals ->
  deref h fptr flags ->
  (Z.of_nat m < Malfunction.Int63.wB)%Z ->
  (m < List.length flags)%nat ->
  nth m flags (fail "") = value_Int (Int, 0%Z) ->
  (1 <= int_to_nat PArray.max_length)%nat ->
  fresh h ptr hA ->
  update hA ptr [value_Int (Int, Z.of_nat m)] hB ->
  deref hB vptr vals ->
  (m < List.length vals)%nat ->
  update hB vptr (List.set vals m (Vec (Array, ptr))) hC ->
  deref hC fptr flags' ->
  (m < List.length flags')%nat ->
  update hC fptr (List.set flags' m (value_Int (Int, 1%Z))) hD ->
  SemanticsSpec.eval globals locals h (hc_constr m) hD (Vec (Array, ptr)).
Proof.
  intros Hf Hv Hdf Hwb Hlf Hflag Hml Hfr HupA Hdv Hlv HupV Hdf' Hlf' HupF.
  unfold hc_constr.
  eapply eval_switch.
  - eapply hc_table_get; eassumption.
  - rewrite Hflag; vm_compute; reflexivity.
  - eapply eval_let_named.
    + (* allocate the one-cell array holding the tag *)
      eassert (Hnew : SemanticsSpec.eval globals locals h
                        (Mvecnew (Array, hc_num 1, hc_num m)) _ _).
      { eapply eval_vecnew_array with
          (len' := Int63.to_Z (int_of_nat 1))
          (def' := value_Int (Int, Int63.to_Z (int_of_nat m))).
        - unfold hc_num. eapply eval_num_int.
        - pose proof (to_Z_int_of_nat 1 hc_wb_1) as Hz1. rewrite Hz1.
          apply Nat2Z.is_nonneg.
        - pose proof (to_Z_int_of_nat 1 hc_wb_1) as Hz1.
          rewrite Hz1. cbn. exact Hml.
        - unfold hc_num. eapply eval_num_int.
        - exact Hfr.
        - pose proof (to_Z_int_of_nat 1 hc_wb_1) as Hz1.
          pose proof (to_Z_int_of_nat m Hwb) as Hzm.
          rewrite Hz1, Hzm. cbn. exact HupA. }
      exact Hnew.
    + eapply eval_let_body.
      eapply eval_let_unnamed.
      * (* record it in the value table *)
        eapply hc_table_set with (arr := vals); try eassumption.
        eapply hc_eval_var.
      * eapply eval_let_unnamed.
        -- (* flip the flag *)
           eapply hc_table_set with (arr := flags'); try eassumption.
           unfold hc_num.
           pose proof (to_Z_int_of_nat 1 hc_wb_1) as Hz1.
           change (Z.of_nat 1) with 1%Z in Hz1.
           rewrite <- Hz1. eapply eval_num_int.
        -- eapply eval_let_body. eapply hc_eval_var.
Qed.

(** ** The eliminator picks the right branch

    The tag stored in the interned cell selects branch [m] because case [j]
    is [Intrange (j, j)] and the indices are small enough to survive [int]. *)

Lemma hc_find_match `{Pointer} (brs : list (list Ident.t * Malfunction.t)) m nms br k :
  nth_error brs m = Some (nms, br) ->
  (Z.of_nat (k + m) < Malfunction.Int63.wB)%Z ->
  find_match (value_Int (Int, Z.of_nat (k + m)))
             (mapi_rec (fun i '(_, b) => ([hc_at i], b)) brs k) = Some br.
Proof.
  revert m k. induction brs as [ | [nms0 b0] brs IH ]; intros m k Hnth Hwb.
  - destruct m; cbn in Hnth; discriminate.
  - destruct m as [ | m ]; cbn [mapi_rec find_match List.existsb].
    + (* this branch *)
      cbn in Hnth. injection Hnth as <- <-.
      unfold hc_at, cond.
      rewrite Nat.add_0_r.
      rewrite to_Z_int_of_nat by lia.
      rewrite Z.leb_refl. reflexivity.
    + (* a later branch: this case cannot match *)
      cbn in Hnth.
      assert (Hne : (Z.of_nat k <> Z.of_nat (k + S m))%Z) by lia.
      unfold hc_at, cond.
      rewrite to_Z_int_of_nat by lia.
      replace (Z.leb (Z.of_nat k) (Z.of_nat (k + S m))
               && Z.leb (Z.of_nat (k + S m)) (Z.of_nat k))%bool with false.
      2: { symmetry. apply Bool.andb_false_iff. right.
           apply Z.leb_gt. lia. }
      cbn [orb].
      replace (k + S m)%nat with (S k + m)%nat by lia.
      eapply IH; [ exact Hnth | lia ].
Qed.

(** ** The instantiation

    One backend suffices: the *interned cells* are owned (so [wlek] keeps them
    fixed, which is what [elim_hit] needs at future heaps), while the *tables*
    are deliberately left outside the world, so writing to them disturbs
    nobody. *)

(* What this layer demands of the Malfunction global environment. *)
Definition hc_globals_ok `{Heap} (fptr vptr : pointer)
    (globals : list (Ident.t * SemanticsSpec.value)) : Prop :=
  In (hc_flags, Vec (Array, fptr)) globals /\ In (hc_vals, Vec (Array, vptr)) globals.

Definition hc_backend : Type := unit.
Definition hc_vbackend : EWcbvEvalNamed.value -> hc_backend := fun _ => tt.

(** ** A backend *transformer*

    mypatcher's idiom ([cuci] in `LowerClightChar.v`): a custom backend owns
    some types and *delegates* everything else to the layer below.  [mine] is
    the inductive this layer manages. *)

Definition hc_uci (mine : Kernames.inductive)
    (inner : Kernames.inductive -> list nat -> nat -> constr_impl)
    : Kernames.inductive -> list nat -> nat -> constr_impl :=
  fun i num_args m es => if i == mine then hc_constr m else inner i num_args m es.

Definition hc_uei (mine : Kernames.inductive)
    (inner : Kernames.inductive -> list nat -> elim_impl)
    : Kernames.inductive -> list nat -> elim_impl :=
  fun i num_args => if i == mine then hc_elim else inner i num_args.

(* No projections on an enumeration: pure delegation. *)
Definition hc_upi (mine : Kernames.inductive)
    (inner : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl)
    : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl := inner.

Section hashcons_inst.
  Context `{Heap}.

  (* The two tables, fixed once.  [wf_world] has no access to the Malfunction
     global environment, so their addresses are parameters here and the
     instantiation ties them to [Sigma'] separately. *)
  Variable fptr vptr : pointer.
  Variable nctors : nat.

  (* An interned representative of constructor [m]. *)
  Definition hc_rep (W : world hc_backend) (h : heap) (m : nat)
      (x : SemanticsSpec.value) : Prop :=
    exists ptr, x = Vec (Array, ptr)
             /\ W ptr = Some tt
             /\ deref h ptr [value_Int (Int, Z.of_nat m)].

  Definition hc_inv (W : world hc_backend) (h : heap)
      (v : EWcbvEvalNamed.value) (x : SemanticsSpec.value) : Prop :=
    match v with
    | vConstruct _ m [] => hc_rep W h m x
    | _ => True
    end.

  (* Slot [m] is interned, and holds [x]. *)
  Definition hc_interned (W : world hc_backend) (h : heap) (m : nat)
      (x : SemanticsSpec.value) : Prop :=
    exists flags vals,
      deref h fptr flags /\ deref h vptr vals
      /\ nth m flags (fail "") = value_Int (Int, 1%Z)
      /\ nth m vals (fail "") = x
      /\ (m < List.length flags)%nat /\ (m < List.length vals)%nat.

  (* The global invariant: both tables are present and consistent, they are
     not owned by anyone, and every flagged slot holds a real representative. *)
  Context (HF : HeapFacts).

  Definition hc_wf_world (W : world hc_backend) (h : heap) : Prop :=
    exists flags vals,
      deref h fptr flags /\ deref h vptr vals
      /\ List.length flags = nctors /\ List.length vals = nctors
      /\ fptr <> vptr
      /\ W fptr = None /\ W vptr = None
      /\ hf_alloc h fptr /\ hf_alloc h vptr
      (* owned cells are allocated: this is what makes a [fresh] pointer
         provably distinct from the tables and from earlier representatives *)
      /\ (forall q, W q = Some tt -> hf_alloc h q)
      /\ forall m, (m < nctors)%nat ->
           nth m flags (fail "") = value_Int (Int, 0%Z)
           \/ (nth m flags (fail "") = value_Int (Int, 1%Z)
                /\ hc_rep W h m (nth m vals (fail ""))).
End hashcons_inst.

Section hashcons_layer.
  Context `{Heap}.
  Context (HFl : HeapFacts).

  (* the inductive this layer owns, and the layer below *)
  Variable mine : Kernames.inductive.
  Variable inner_uci : Kernames.inductive -> list nat -> nat -> constr_impl.
  Variable inner_uei : Kernames.inductive -> list nat -> elim_impl.
  Variable inner_upi : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl.

  Local Notation UCI := (hc_uci mine inner_uci).
  Local Notation UEI := (hc_uei mine inner_uei).
  Local Notation UPI := (hc_upi mine inner_upi).

  (* [inv] stays abstract, as in mypatcher: the layer only says what it must be
     at the values *it* owns, and leaves the rest to whoever else. *)
  Variable inv : world hc_backend -> heap -> EWcbvEvalNamed.value ->
                 SemanticsSpec.value -> Prop.
  Hypothesis inv_mine : forall W h m x,
      inv W h (vConstruct mine m []) x <-> hc_rep W h m x.

(** ** [elim_hit] for an interned value

    Eliminating reads the tag out of the cell and switches on it.  The cell is
    owned by the backend, so [wlek] keeps it intact at every future heap --
    which is exactly what [val_rel]'s guard quantifies over. *)

  Lemma hc_elim_hit (num_args : list nat) (m : nat)
      (ptr : pointer) (h : heap) (P : list SemanticsSpec.value -> Prop) :
    P [] ->
    (Z.of_nat m < Malfunction.Int63.wB)%Z ->
    deref h ptr [value_Int (Int, Z.of_nat m)] ->
    elim_hit UEI mine num_args m 0 h (Vec (Array, ptr)) P.
Proof.
  intros HP Hwb Hd globals locals discr brs nms br Hdiscr Hnth Hnms Hdup Hna Hwbn Hml.
  exists []. split; [ exact HP | split; [ reflexivity | ] ].
  intros h' v Hbr.
  destruct nms as [ | nm nms ]; [ | cbn in Hnms; discriminate ].
  cbn in Hbr.
  unfold hc_uei. rewrite eqb_refl. unfold hc_elim.
  eapply eval_switch.
  - eassert (Hget : SemanticsSpec.eval globals locals h
                      (Mvecget (Array, discr, hc_num 0)) h _).
    { eapply eval_vecget.
      - eapply Hdiscr.
      - unfold hc_num. eapply eval_num_int.
      - exact Hd. }
    revert Hget. rewrite (to_Z_int_of_nat 0 hc_wb_0). cbn. exact (fun x => x).
  - unfold mapi. eapply (hc_find_match brs m [] br 0); [ exact Hnth | exact Hwb ].
  - exact Hbr.
Qed.

(** ** The payoff: an interned pointer *is* a legitimate representation

    Both of [vr_construct]'s guards are discharged from [wlek]: the world
    extends, so the cell stays owned, and owned cells keep their contents, so
    the tag is still readable at every future heap. *)

  Lemma hc_val_rel_constr (Sigma : EAst.global_declarations)
      (W : world hc_backend) (h : heap)
      (num_args : list nat) (m : nat) (ptr : pointer) :
    lookup_constructor_args Sigma mine = Some num_args ->
    (Z.of_nat m < Malfunction.Int63.wB)%Z ->
    W ptr = Some tt ->
    deref h ptr [value_Int (Int, Z.of_nat m)] ->
    val_rel Sigma UCI UEI UPI hc_backend hc_vbackend inv W h
      (vConstruct mine m []) (Vec (Array, ptr)).
  Proof.
    intros Hlk Hwb Hown Hd.
    econstructor.
    - exact Hlk.
    - intros W' h' [Hx Hpres]. apply inv_mine. unfold hc_rep.
      exists ptr. split; [ reflexivity | ].
      split; [ now apply Hx | now apply Hpres ].
    - intros W' h' [Hx Hpres].
      eapply hc_elim_hit; [ constructor | exact Hwb | now apply Hpres ].
  Qed.

End hashcons_layer.

(** ** Framing across the three writes the cold path performs *)

Section hashcons_frame.
  Context `{Heap}.
  Context (HF : HeapFacts).

  (* [fresh] then three [update]s leave every other cell alone. *)
  Lemma hc_frame (h hA hB hC hD : heapGen SemanticsSpec.value)
      (ptr p1 p2 q : pointer) tag v1 v2 (ws : list SemanticsSpec.value) :
    fresh h ptr hA ->
    update hA ptr tag hB ->
    update hB p1 v1 hC ->
    update hC p2 v2 hD ->
    q <> ptr -> q <> p1 -> q <> p2 ->
    deref h q ws -> deref hD q ws.
  Proof.
    intros Hf HA HB HC Hq0 Hq1 Hq2 Hd.
    eapply hf_update_other; [ exact HC | exact Hq2 | ].
    eapply hf_update_other; [ exact HB | exact Hq1 | ].
    eapply hf_update_other; [ exact HA | exact Hq0 | ].
    eapply hf_fresh_deref; [ exact Hf | exact Hd ].
  Qed.

  (* ... and only ever add to what is allocated. *)
  Lemma hc_frame_alloc (h hA hB hC hD : heapGen SemanticsSpec.value)
      (ptr p1 p2 q : pointer) tag v1 v2 :
    fresh h ptr hA ->
    update hA ptr tag hB ->
    update hB p1 v1 hC ->
    update hC p2 v2 hD ->
    hf_alloc h q -> hf_alloc hD q.
  Proof.
    intros Hf HA HB HC Ha.
    eapply hf_update_alloc'; [ exact HC | ].
    eapply hf_update_alloc'; [ exact HB | ].
    eapply hf_update_alloc'; [ exact HA | ].
    eapply hf_fresh_alloc; [ exact Hf | exact Ha ].
  Qed.

  (* The freshly written cell survives the two table writes. *)
  Lemma hc_frame_new (h hA hB hC hD : heapGen SemanticsSpec.value)
      (ptr p1 p2 : pointer) tag v1 v2 :
    fresh h ptr hA ->
    update hA ptr tag hB ->
    update hB p1 v1 hC ->
    update hC p2 v2 hD ->
    ptr <> p1 -> ptr <> p2 ->
    deref hD ptr tag.
  Proof.
    intros Hf HA HB HC Hp1 Hp2.
    eapply hf_update_other; [ exact HC | exact Hp2 | ].
    eapply hf_update_other; [ exact HB | exact Hp1 | ].
    eapply hf_update_same; exact HA.
  Qed.
End hashcons_frame.

Definition hc_backend_dec : forall k1 k2 : hc_backend, {k1 = k2} + {k1 <> k2}.
Proof. intros [] []. now left. Defined.

(** ** [uci_correct] for the hash-consed constructors

    The whole point: the cold path *mutates the heap* and still delivers
    [wpres].  It can, because the tables are outside the world, so [wlek] never
    saw them; and the cell it allocates is fresh, so it was owned by nobody. *)

Section hashcons_correct.
  Context `{Heap}.
  Context (HF : HeapFacts).
  Variable fptr vptr : pointer.
  Variable nctors : nat.
  Variable Sigma : EAst.global_declarations.

  (* the layer's parameters, as in [hashcons_layer] *)
  Variable mine : Kernames.inductive.
  Variable inner_uci : Kernames.inductive -> list nat -> nat -> constr_impl.
  Variable inner_uei : Kernames.inductive -> list nat -> elim_impl.
  Variable inner_upi : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl.
  Variable inv : world hc_backend -> heap -> EWcbvEvalNamed.value ->
                 SemanticsSpec.value -> Prop.
  Hypothesis inv_mine : forall W h m x,
      inv W h (vConstruct mine m []) x <-> hc_rep W h m x.

  Local Notation UCI := (hc_uci mine inner_uci).
  Local Notation UEI := (hc_uei mine inner_uei).
  Local Notation UPI := (hc_upi mine inner_upi).
  Local Notation VR := (val_rel Sigma UCI UEI UPI hc_backend hc_vbackend inv).
  Local Notation WP := (wpres Sigma UCI UEI UPI hc_backend hc_vbackend inv).
  Local Notation WF := (hc_wf_world fptr vptr nctors HF).

  Lemma hc_uci_correct_mine
      (globals : list (Ident.t * SemanticsSpec.value))
      (locals : Malfunction.Ident.Map.t)
      (num_args : list nat) (m : nat)
      (W : world hc_backend) (h : heapGen SemanticsSpec.value) :
    In (hc_flags, Vec (Array, fptr)) globals ->
    In (hc_vals,  Vec (Array, vptr)) globals ->
    lookup_constructor_args Sigma mine = Some num_args ->
    (m < nctors)%nat ->
    (Z.of_nat m < Malfunction.Int63.wB)%Z ->
    (1 <= int_to_nat PArray.max_length)%nat ->
    hf_room h ->
    WF W h ->
    exists W' h' x,
      SemanticsSpec.eval globals locals h (UCI mine num_args m []) h' x /\
      WP W h W' h' /\ WF W' h' /\ VR W' h' (vConstruct mine m []) x /\
      hc_interned fptr vptr W' h' m x.
  Proof.
    intros Hflags_in Hvals_in Hlk Hm Hwb Hml Hroom Hwf. pose proof Hwf as Hwf'.
    destruct Hwf as (flags & vals & Hdf & Hdv & Hlf & Hlv & Hne
                     & Hwfg & Hwvg & Hafg & Havg & Hown & Hslots).
    assert (Hmf : (m < List.length flags)%nat) by (rewrite Hlf; exact Hm).
    assert (Hmv : (m < List.length vals)%nat) by (rewrite Hlv; exact Hm).
    destruct (Hslots m Hm) as [Hzero | [Hone Hrep]].
    - (* ---------- cold path: allocate, record, flip ---------- *)
      destruct (hf_fresh_exists h Hroom) as (ptr & hA & Hfresh).
      pose proof (hf_fresh_new _ _ _ Hfresh) as Hnew.
      assert (Hpf : ptr <> fptr) by (intros ->; exact (Hnew Hafg)).
      assert (Hpv : ptr <> vptr) by (intros ->; exact (Hnew Havg)).
      destruct (hf_update_exists hA ptr [value_Int (Int, Z.of_nat m)]) as (hB & HuA).
      assert (HdvB : deref hB vptr vals).
      { eapply hf_update_other; [ exact HuA | congruence | ].
        eapply hf_fresh_deref; [ exact Hfresh | exact Hdv ]. }
      destruct (hf_update_exists hB vptr (List.set vals m (Vec (Array, ptr))))
        as (hC & HuB).
      assert (HdfC : deref hC fptr flags).
      { eapply hf_update_other; [ exact HuB | congruence | ].
        eapply hf_update_other; [ exact HuA | congruence | ].
        eapply hf_fresh_deref; [ exact Hfresh | exact Hdf ]. }
      destruct (hf_update_exists hC fptr (List.set flags m (value_Int (Int, 1%Z))))
        as (hD & HuC).
      (* the extended world *)
      pose (W' := fun q => if hf_ptr_dec q ptr then Some tt else W q).
      assert (Hwptr : W ptr = None).
      { destruct (W ptr) as [ [] | ] eqn:E; [ | reflexivity ].
        exfalso. exact (Hnew (Hown _ E)). }
      assert (Hext : wext W W').
      { intros q k Hq. unfold W'. destruct (hf_ptr_dec q ptr) as [-> | _];
          [ congruence | exact Hq ]. }
      (* owned cells are untouched by all three writes *)
      assert (Hkeep : forall q, W q = Some tt -> q <> ptr /\ q <> vptr /\ q <> fptr).
      { intros q Hq. repeat split; intros ->; congruence. }
      assert (Hwlek : wlek tt W h W' hD).
      { split; [ exact Hext | ]. intros q vs Hq Hd.
        destruct (Hkeep q Hq) as (Hq0 & Hq1 & Hq2).
        eapply hc_frame; try eassumption. }
      exists W', hD, (Vec (Array, ptr)).
      split; [ | split; [ | split; [ | split ] ] ].
      + unfold hc_uci. rewrite eqb_refl. eapply hc_constr_miss; eassumption.
      + eapply wpres_step; [ exact hc_backend_dec | exact Hext | | | ].
        * intros [] Hk. now destruct (Hk eq_refl).
        * intros i0 m0 args0 x0 _ Hinv0. eapply clause_trans; eassumption.
        * intros i0 na0 m0 args0 x0 _ Hhit0. eapply clause_trans; eassumption.
      + exists (List.set flags m (value_Int (Int, 1%Z))),
               (List.set vals m (Vec (Array, ptr))).
        assert (HdD_v : deref hD vptr (List.set vals m (Vec (Array, ptr)))).
        { eapply hf_update_other; [ exact HuC | congruence | ].
          eapply hf_update_same; exact HuB. }
        assert (HdD_ptr : deref hD ptr [value_Int (Int, Z.of_nat m)])
          by (eapply hc_frame_new; eassumption).
        repeat split.
        * eapply hf_update_same; exact HuC.
        * exact HdD_v.
        * now rewrite List.length_set.
        * now rewrite List.length_set.
        * exact Hne.
        * unfold W'. destruct (hf_ptr_dec fptr ptr) as [-> | _];
            [ congruence | exact Hwfg ].
        * unfold W'. destruct (hf_ptr_dec vptr ptr) as [-> | _];
            [ congruence | exact Hwvg ].
        * eapply hc_frame_alloc; eassumption.
        * eapply hc_frame_alloc; eassumption.
        * intros q Hq. unfold W' in Hq.
          destruct (hf_ptr_dec q ptr) as [-> | Hqp].
          -- eapply hf_update_alloc'; [ exact HuC | ].
             eapply hf_update_alloc'; [ exact HuB | ].
             eapply hf_update_alloc; exact HuA.
          -- eapply hc_frame_alloc; try eassumption. exact (Hown _ Hq).
        * intros j Hj. destruct (Nat.eq_dec j m) as [-> | Hjm].
          -- right. split.
             ++ now rewrite List.nth_set_same.
             ++ rewrite List.nth_set_same by exact Hmv.
                exists ptr. split; [ reflexivity | ]. split; [ | exact HdD_ptr ].
                unfold W'. destruct (hf_ptr_dec ptr ptr) as [_ | Hc];
                  [ reflexivity | now destruct Hc ].
          -- rewrite !List.nth_set_other by (intros ->; now apply Hjm).
             destruct (Hslots j Hj) as [Hz | [Ho Hr]]; [ now left | right ].
             split; [ exact Ho | ].
             destruct Hr as (q & -> & Hq & Hdq).
             destruct (Hkeep q Hq) as (Hq0 & Hq1 & Hq2).
             exists q. split; [ reflexivity | ]. split.
             ++ exact (Hext _ _ Hq).
             ++ eapply hc_frame; eassumption.
      + eapply hc_val_rel_constr; try eassumption.
        * unfold W'. destruct (hf_ptr_dec ptr ptr) as [_ | Hc];
            [ reflexivity | now destruct Hc ].
        * eapply hc_frame_new; eassumption.
      + exists (List.set flags m (value_Int (Int, 1%Z))),
               (List.set vals m (Vec (Array, ptr))).
        repeat split.
        * eapply hf_update_same; exact HuC.
        * eapply hf_update_other; [ exact HuC | congruence | ].
          eapply hf_update_same; exact HuB.
        * now rewrite List.nth_set_same.
        * now rewrite List.nth_set_same.
        * now rewrite List.length_set.
        * now rewrite List.length_set.
    - (* ---------- hot path: read the table, heap untouched ---------- *)
      destruct Hrep as (ptr & Hx & Hoptr & Hdptr).
      exists W, h, (nth m vals (fail "")).
      split; [ | split; [ apply wpres_refl | split; [ exact Hwf' | split ] ] ].
      + unfold hc_uci. rewrite eqb_refl. eapply hc_constr_hit; eassumption.
      + rewrite Hx. eapply hc_val_rel_constr; eassumption.
      + exists flags, vals. repeat split; assumption.
  Qed.
  (** ** Interning really shares

      Two calls at the same tag return the *identical* value, and the second
      one does not touch the heap.  This is the property hash-consing exists
      for, and it falls out of [hc_interned] + [hc_constr_hit]. *)

  Corollary hc_shares
      (globals : list (Ident.t * SemanticsSpec.value))
      (locals : Malfunction.Ident.Map.t)
      (num_args : list nat) (m : nat)
      (W : world hc_backend) (h : heapGen SemanticsSpec.value) :
    In (hc_flags, Vec (Array, fptr)) globals ->
    In (hc_vals,  Vec (Array, vptr)) globals ->
    lookup_constructor_args Sigma mine = Some num_args ->
    (m < nctors)%nat ->
    (Z.of_nat m < Malfunction.Int63.wB)%Z ->
    (1 <= int_to_nat PArray.max_length)%nat ->
    hf_room h ->
    WF W h ->
    exists h' x,
      SemanticsSpec.eval globals locals h  (hc_constr m) h' x /\
      SemanticsSpec.eval globals locals h' (hc_constr m) h' x.
  Proof.
    intros Hfi Hvi Hlk Hm Hwb Hml Hroom Hwf.
    destruct (hc_uci_correct_mine globals locals num_args m W h
                Hfi Hvi Hlk Hm Hwb Hml Hroom Hwf)
      as (W' & h' & x & Hev & _ & _ & _ & Hint).
    destruct Hint as (flags & vals & Hdf & Hdv & Hf1 & Hvx & Hmf & Hmv).
    exists h', x. split.
    - unfold hc_uci in Hev. rewrite eqb_refl in Hev. exact Hev.
    - rewrite <- Hvx. eapply hc_constr_hit; eassumption.
  Qed.

  (** ** Composition: own [mine], delegate the rest

      mypatcher's [cuci_correct] (`LowerClightChar.v`): case on whether the
      inductive is ours; if not, hand the *already proved* inner obligation
      back unchanged.  The default backend's proof is never re-run. *)

  (* [mine] is an enumeration: every constructor is nullary, and there are at
     most [nctors] of them. *)
  Hypothesis mine_nullary : forall num_args k n,
    lookup_constructor_args Sigma mine = Some num_args ->
    nth_error num_args k = Some n -> n = 0%nat /\ (k < nctors)%nat.

  (* The PoC assumes allocation never fails. *)
  Hypothesis hf_room_all : forall h : heapGen SemanticsSpec.value, hf_room h.

  Hypothesis nctors_wb : (Z.of_nat nctors < Malfunction.Int63.wB)%Z.

  Hypothesis inner_uci_correct :
    forall globals locals i num_args m args es W h Wn hn xs cn,
      i <> mine ->
      hc_globals_ok fptr vptr globals ->
      lookup_constructor_args Sigma i = Some num_args ->
      nth_error num_args m = Some cn ->
      (List.length args <= cn)%nat ->
      nth_error num_args m = Some (List.length args) ->
      (List.length num_args < BinInt.Z.to_nat Malfunction.Int63.wB)%nat ->
      (List.length args < int_to_nat PArray.max_length)%nat ->
      Forall2_acc (SemanticsSpec.eval globals locals) h es hn xs ->
      WP W h Wn hn ->
      WF Wn hn ->
      Forall2 (VR Wn hn) args xs ->
      Forall (wf_value Sigma) args ->
      exists W' h' x,
        SemanticsSpec.eval globals locals h (inner_uci i num_args m es) h' x /\
        WP Wn hn W' h' /\ WF W' h' /\ VR W' h' (vConstruct i m args) x.

  Lemma hc_uci_correct :
    forall globals locals i num_args m args es W h Wn hn xs cn,
      hc_globals_ok fptr vptr globals ->
      lookup_constructor_args Sigma i = Some num_args ->
      nth_error num_args m = Some cn ->
      (List.length args <= cn)%nat ->
      nth_error num_args m = Some (List.length args) ->
      (List.length num_args < BinInt.Z.to_nat Malfunction.Int63.wB)%nat ->
      (List.length args < int_to_nat PArray.max_length)%nat ->
      Forall2_acc (SemanticsSpec.eval globals locals) h es hn xs ->
      WP W h Wn hn ->
      WF Wn hn ->
      Forall2 (VR Wn hn) args xs ->
      Forall (wf_value Sigma) args ->
      exists W' h' x,
        SemanticsSpec.eval globals locals h (UCI i num_args m es) h' x /\
        WP Wn hn W' h' /\ WF W' h' /\ VR W' h' (vConstruct i m args) x.
  Proof.
    intros globals locals i num_args m args es W h Wn hn xs cn
           Hgo Hlk Hcn Hcnle Hfull Hwb Hml Hes Hp Hww Hrel Hwfargs.
    destruct (eqb_spec i mine) as [-> | Hne].
    - (* ours *)
      destruct (mine_nullary _ _ _ Hlk Hcn) as [-> Hmn].
      assert (args = [])
        by (destruct args; [ reflexivity | exfalso; cbn in Hcnle; inversion Hcnle ]).
      subst args.
      assert (xs = []) by (inversion Hrel; reflexivity). subst xs.
      assert (es = []) by (inversion Hes; reflexivity). subst es.
      assert (hn = h) by (inversion Hes; reflexivity). subst hn.
      destruct Hgo as [Hfi Hvi].
      destruct (hc_uci_correct_mine globals locals num_args m Wn h
                  Hfi Hvi Hlk Hmn
                  ltac:(eapply Z.lt_trans;
                        [ exact (proj1 (Nat2Z.inj_lt _ _) Hmn) | exact nctors_wb ])
                  Hml (hf_room_all h) Hww)
        as (W' & h' & x & Hev & Hp' & Hwf' & Hrel' & _).
      exists W', h', x. split; [ | split; [ exact Hp' | split; [ exact Hwf' | exact Hrel' ] ] ].
      unfold hc_uci in Hev |- *. exact Hev.
    - (* someone else's *)
      unfold hc_uci.
      destruct (eqb_spec i mine) as [Hc | _]; [ now destruct (Hne Hc) | ].
      exact (inner_uci_correct globals locals i num_args m args es W h Wn hn xs cn
               Hne Hgo Hlk Hcn Hcnle Hfull Hwb Hml Hes Hp Hww Hrel Hwfargs).
  Qed.

End hashcons_correct.
