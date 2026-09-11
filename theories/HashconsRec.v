(** * Hash-consing a recursive type: [t = Done | Pair of (t * t)]

    This is where sharing actually pays: a balanced tree of depth [n] has [2^n]
    nodes but only [n+1] distinct subtrees, so interning collapses it.

    The representation has to change from the enumeration case.  Malfunction has
    **no equality or hash on values** -- [Mnumop2]'s [Eq] is numeric, and
    [Mswitch] discriminates [Block] tags and int ranges, while a [Vec] matches
    nothing.  So "have I seen [Pair (a, b)] before?" is unanswerable if [a] and
    [b] are pointers.  Interned values are therefore **integer ids**:

    - a [t] is [value_Int (Int, id)], with ids [1 .. K];
    - [Done] is the fixed id [1];
    - node tables map an id to its tag and its children;
    - a memo table maps a key to an id, [0] meaning absent.

    The memo is a *perfect index* -- key [a * K + b] -- rather than a hash.
    O(1) with no loops, at the cost of a [K^2] table.  Hashing would need
    [Mlet (Recursive …)] and recursive-closure reasoning; the perfect index
    keeps the correctness argument the same shape as the enumeration case. *)

From Stdlib Require Import List Lia ZArith Bool.
Export ListNotations.

From MetaRocq.Utils Require Import bytestring All_Forall MRList ReflectEq.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq Require Import EWcbvEvalNamed.
From Malfunction Require Import utils_array SemanticsSpec Malfunction Compile
     CompileCorrect HeapFacts Hashcons Mcase.

Open Scope bs.
Open Scope list_scope.

Arguments SemanticsSpec.eval {_ _}.

(* [lia] must not try to compute these; see CLAUDE.md. *)
Opaque Malfunction.Int63.wB.
Opaque PArray.max_length.

(** ** Layout

    A node is an **owned, write-once heap cell** holding a single block:

    << Vec (Array, p)   with   deref h p [ Block (tag, id :: children) ] >>

    Children are stored as *values* -- pointers to their own cells -- so the
    node graph lives entirely in owned memory and [wlek] keeps it intact at
    every future heap.  That is exactly what [elim_hit] needs, since it reads a
    node's children long after the node was built.  The [id] field exists only
    to key the memo: a pointer can be neither hashed nor compared, but the id
    it carries can.

    Packing the payload into a block means one allocation and no field writes;
    the cold path's only stores are to the three tables.  Those are mutable and
    deliberately **unowned**, so writing them disturbs nobody:

    - [$hr_has]  : key -> 0/1, is this pair interned?
    - [$hr_memo] : key -> the node value
    - [$hr_next] : one cell, the next free id

    [$hr_done] holds the pre-installed [Done] node. *)

(* the integer a node carries as its id *)
Definition hr_int `{Pointer} (n : nat) : SemanticsSpec.value :=
  value_Int (Int, Z.of_nat n).

Definition hr_has   : Ident.t := "$hr_has".
Definition hr_memo  : Ident.t := "$hr_memo".
Definition hr_next  : Ident.t := "$hr_next".
Definition hr_done  : Ident.t := "$hr_done".

Definition hr_x0   : Ident.t := "$hr_x0".
Definition hr_x1   : Ident.t := "$hr_x1".
Definition hr_key  : Ident.t := "$hr_key".
Definition hr_nid  : Ident.t := "$hr_nid".
Definition hr_cell : Ident.t := "$hr_cell".

(** ** Emitted code *)

Definition hr_add (a b : Malfunction.t) : Malfunction.t :=
  Mnumop2 (embed_binary_arith_op Add, embed_inttype Int, a, b).
Definition hr_mul (a b : Malfunction.t) : Malfunction.t :=
  Mnumop2 (embed_binary_arith_op Mul, embed_inttype Int, a, b).

(* the block inside a node, and its fields *)
Definition hr_payload (x : Malfunction.t) : Malfunction.t :=
  Mvecget (Array, x, hc_num 0).
Definition hr_fld (i : nat) (x : Malfunction.t) : Malfunction.t :=
  Mfield (int_of_nat i, hr_payload x).

Definition hr_constr_done : Malfunction.t := Mglobal hr_done.

Definition hr_key_of (K : nat) (x0 x1 : Malfunction.t) : Malfunction.t :=
  hr_add (hr_mul (hr_fld 0 x0) (hc_num K)) (hr_fld 0 x1).

(* [i0 < K] and [i1 < K], as a 0/1 int: [embed_binary_comparison] yields exactly
   the shape [hc_at 0] / [hc_at 1] already switch on. *)
Definition hr_lt (a b : Malfunction.t) : Malfunction.t :=
  Mnumop2 (embed_binary_comparison Lt, embed_inttype Int, a, b).

(* The two arguments are bound by *application*, not by [Mlet].  [eval_app_sing]
   evaluates an argument under the caller's locals (SemanticsSpec.v:242), whereas
   [Mlet]'s second binding would see the first one -- and [uci_correct] hands us
   the argument evaluations under the caller's locals only.  Binding by lambda
   makes the two agree, with no weakening lemma needed. *)
(* Allocate a node without interning it.  Its id is the **sentinel** [K], which
   the range guard below always rejects, so such a node never reaches the memo
   and never has to be told apart from another by its id.

   That is what keeps every id bounded by [K]: the counter [$hr_next] is only
   ever bumped on the memoised path, which stops at [K].  A node whose identity
   does not matter needs no counter at all -- and a fixed-width counter could
   not have supported unbounded interning anyway. *)
Definition hr_alloc_plain (K tag : nat) : Malfunction.t :=
  Mvecnew (Array, hc_num 1,
           Mblock (int_of_nat tag, [hc_num K; Mvar hr_x0; Mvar hr_x1])).

(* The memo protocol proper, over the two already-bound arguments. *)
(* The cold path, once we know the key is in range and the slot is empty:
   take the next id -- if the counter has not reached [K] -- and intern. *)
Definition hr_intern (K : nat) : Malfunction.t :=
  Mlet ([Named (hr_cell,
                Mvecnew (Array, hc_num 1,
                         Mblock (int_of_nat 1,
                                 [Mvar hr_nid; Mvar hr_x0; Mvar hr_x1])))],
    Mlet ([Unnamed (Mvecset (Array, Mglobal hr_memo, Mvar hr_key, Mvar hr_cell));
           Unnamed (Mvecset (Array, Mglobal hr_has,  Mvar hr_key, hc_num 1));
           Unnamed (Mvecset (Array, Mglobal hr_next, hc_num 0,
                             hr_add (Mvar hr_nid) (hc_num 1)))],
          Mvar hr_cell)).

Definition hr_pair_memo (K : nat) : Malfunction.t :=
  Mlet ([Named (hr_key, hr_key_of K (Mvar hr_x0) (Mvar hr_x1))],
    Mswitch
      (Mvecget (Array, Mglobal hr_has, Mvar hr_key),
       [ ([hc_at 0],
          Mlet ([Named (hr_nid, Mvecget (Array, Mglobal hr_next, hc_num 0))],
            (* is there an id left to hand out? *)
            Mswitch (hr_lt (Mvar hr_nid) (hc_num K),
              [ ([hc_at 0], hr_alloc_plain K 1)
              ; ([hc_at 1], hr_intern K) ])))
       ; ([hc_at 1], Mvecget (Array, Mglobal hr_memo, Mvar hr_key)) ])).

(* Consult the memo only when both ids are in range; otherwise the perfect
   index would alias two different pairs onto one slot. *)
Definition hr_pair_body (K : nat) : Malfunction.t :=
  Mswitch (hr_lt (hr_fld 0 (Mvar hr_x0)) (hc_num K),
    [ ([hc_at 0], hr_alloc_plain K 1)
    ; ([hc_at 1],
       Mswitch (hr_lt (hr_fld 0 (Mvar hr_x1)) (hc_num K),
         [ ([hc_at 0], hr_alloc_plain K 1)
         ; ([hc_at 1], hr_pair_memo K) ])) ]).

Definition hr_constr_pair (K : nat) (e0 e1 : Malfunction.t) : Malfunction.t :=
  Mapply (Mlambda ([hr_x0; hr_x1], hr_pair_body K), [e0; e1]).

Definition hr_constr (K : nat) (m : nat) (es : list Malfunction.t) : Malfunction.t :=
  match m, es with
  | 0, _ => hr_constr_done
  | _, [e0; e1] => hr_constr_pair K e0 e1
  | _, _ => Mstring "hr: bad constructor application"
  end.

(* Eliminating switches on the payload block's tag and binds the branch's
   fields from the node's own block.  All owned, all readable at any heap. *)
Definition hr_br (discr : Malfunction.t) (nms : list Ident.t)
    (b : Malfunction.t) : Malfunction.t :=
  match nms with
  | [] => b
  | _  => Mapply_ (Mlambda_ (nms, b), [ hr_fld 1 discr ; hr_fld 2 discr ])
  end.

Definition hr_elim (discr : Malfunction.t)
    (brs : list (list Ident.t * Malfunction.t)) : Malfunction.t :=
  Mswitch (hr_payload discr,
           mapi (fun i '(nms, b) => ([Tag (int_of_nat i)], hr_br discr nms b)) brs).

Lemma hr_constr_wf K m es t' : hr_constr K m es <> Malfunction.Mapply (t', []).
Proof.
  unfold hr_constr, hr_constr_done, hr_constr_pair.
  destruct m; [ discriminate | ].
  destruct es as [ | ? [ | ? [ | ? ? ] ] ]; discriminate.
Qed.

Lemma hr_elim_wf discr brs t' : hr_elim discr brs <> Malfunction.Mapply (t', []).
Proof. unfold hr_elim. discriminate. Qed.

(** ** Table access at a *computed* index

    The enumeration backend only ever indexed by a literal; here the index is a
    node id sitting in a local, so [hc_table_get]/[hc_table_set] generalise to
    an arbitrary index expression. *)

Lemma hr_num_eval `{Heap} (globals : list (Ident.t * SemanticsSpec.value))
    (locals : Malfunction.Ident.Map.t) (h : heap) (n : nat) :
  (Z.of_nat n < Malfunction.Int63.wB)%Z ->
  SemanticsSpec.eval globals locals h (hc_num n) h (value_Int (Int, Z.of_nat n)).
Proof.
  intros Hwb.
  eassert (Hev : SemanticsSpec.eval globals locals h (hc_num n) h _)
    by (unfold hc_num; eapply eval_num_int).
  revert Hev. rewrite (to_Z_int_of_nat n Hwb). exact (fun x => x).
Qed.

Lemma hr_get `{Heap} (globals : list (Ident.t * SemanticsSpec.value))
    (locals : Malfunction.Ident.Map.t) (h : heap)
    (ve : Malfunction.t) (ptr : pointer) (arr : list SemanticsSpec.value)
    (ie : Malfunction.t) (n : nat) :
  SemanticsSpec.eval globals locals h ve h (Vec (Array, ptr)) ->
  deref h ptr arr ->
  SemanticsSpec.eval globals locals h ie h (value_Int (Int, Z.of_nat n)) ->
  (n < List.length arr)%nat ->
  SemanticsSpec.eval globals locals h (Mvecget (Array, ve, ie)) h
    (nth n arr (fail "")).
Proof.
  intros Hin Hd Hie Hlt.
  assert (Hb : (Z.leb 0 (Z.of_nat n) && Z.ltb (Z.of_nat n) (Z.of_nat (List.length arr)))%bool
               = true)
    by (apply andb_true_intro; split; [ apply Z.leb_le | apply Z.ltb_lt ]; lia).
  eassert (Hev : SemanticsSpec.eval globals locals h
                   (Mvecget (Array, ve, ie)) h _).
  { eapply eval_vecget; [ exact Hin | exact Hie | exact Hd ]. }
  revert Hev. cbn [vector_type_eqb]. rewrite Hb, Nat2Z.id. exact (fun x => x).
Qed.

Lemma hr_set `{Heap} (globals : list (Ident.t * SemanticsSpec.value))
    (locals : Malfunction.Ident.Map.t) (h h' : heap)
    (vec : Malfunction.t) (ptr : pointer) (arr : list SemanticsSpec.value)
    (ie ve : Malfunction.t) (n : nat) (v : SemanticsSpec.value) :
  SemanticsSpec.eval globals locals h vec h (Vec (Array, ptr)) ->
  deref h ptr arr ->
  SemanticsSpec.eval globals locals h ie h (value_Int (Int, Z.of_nat n)) ->
  (n < List.length arr)%nat ->
  SemanticsSpec.eval globals locals h ve h v ->
  update h ptr (List.set arr n v) h' ->
  SemanticsSpec.eval globals locals h (Mvecset (Array, vec, ie, ve)) h'
    (value_Int (Int, 0%Z)).
Proof.
  intros Hin Hd Hie Hlt Hve Hup.
  assert (Hb : (Z.leb 0 (Z.of_nat n) && Z.ltb (Z.of_nat n) (Z.of_nat (List.length arr)))%bool
               = true)
    by (apply andb_true_intro; split; [ apply Z.leb_le | apply Z.ltb_lt ]; lia).
  eassert (Hev : SemanticsSpec.eval globals locals h
                   (Mvecset (Array, vec, ie, ve)) _ _).
  { eapply eval_vecset.
    - exact Hin.
    - exact Hie.
    - exact Hve.
    - exact Hd.
    - rewrite Nat2Z.id. exact Hup. }
  revert Hev. cbn [vector_type_eqb]. rewrite Hb. exact (fun x => x).
Qed.

(** ** Key arithmetic

    [Mnumop2] truncates to a signed 63-bit window.  Ids and keys stay well
    below [2^62], so truncation is the identity. *)

Lemma hr_truncate_small `{Pointer} (n : Z) :
  (0 <= n < 2 ^ 62)%Z -> truncate Int n = value_Int (Int, n).
Proof.
  intros [H0 H1]. unfold truncate. cbn [bitwidth].
  assert (Hland : Z.land n (Z.sub (Z.shiftl (Z.of_nat 1) 63) (Z.of_nat 1)) = n).
  { replace (Z.sub (Z.shiftl (Z.of_nat 1) 63) (Z.of_nat 1)) with (Z.ones 63)
      by (rewrite Z.ones_equiv, Z.shiftl_1_l; cbn; lia).
    rewrite Z.land_ones by lia. apply Z.mod_small. split; [ exact H0 | ].
    eapply Z.lt_trans; [ exact H1 | ]. cbn; lia. }
  rewrite Hland.
  replace (Z.ltb n (Z.shiftr (Z.shiftl (Z.of_nat 1) 63) 1)) with true; [ reflexivity | ].
  symmetry. apply Z.ltb_lt. rewrite Z.shiftr_div_pow2 by lia.
  rewrite Z.shiftl_1_l. cbn. lia.
Qed.

Lemma hr_add_eval `{Heap} (globals : list (Ident.t * SemanticsSpec.value))
    (locals : Malfunction.Ident.Map.t) (h : heap) (e1 e2 : Malfunction.t) (x y : nat) :
  SemanticsSpec.eval globals locals h e1 h (value_Int (Int, Z.of_nat x)) ->
  SemanticsSpec.eval globals locals h e2 h (value_Int (Int, Z.of_nat y)) ->
  (Z.of_nat (x + y) < 2 ^ 62)%Z ->
  SemanticsSpec.eval globals locals h (hr_add e1 e2) h (value_Int (Int, Z.of_nat (x + y))).
Proof.
  intros H1 H2 Hb.
  eassert (Hev : SemanticsSpec.eval globals locals h (hr_add e1 e2) h _)
    by (unfold hr_add; eapply eval_numop2; eassumption).
  revert Hev. cbn [as_ty inttype_eqb].
  rewrite <- Nat2Z.inj_add. rewrite hr_truncate_small by (split; [ apply Nat2Z.is_nonneg | exact Hb ]).
  exact (fun x => x).
Qed.

Lemma hr_mul_eval `{Heap} (globals : list (Ident.t * SemanticsSpec.value))
    (locals : Malfunction.Ident.Map.t) (h : heap) (e1 e2 : Malfunction.t) (x y : nat) :
  SemanticsSpec.eval globals locals h e1 h (value_Int (Int, Z.of_nat x)) ->
  SemanticsSpec.eval globals locals h e2 h (value_Int (Int, Z.of_nat y)) ->
  (Z.of_nat (x * y) < 2 ^ 62)%Z ->
  SemanticsSpec.eval globals locals h (hr_mul e1 e2) h (value_Int (Int, Z.of_nat (x * y))).
Proof.
  intros H1 H2 Hb.
  eassert (Hev : SemanticsSpec.eval globals locals h (hr_mul e1 e2) h _)
    by (unfold hr_mul; eapply eval_numop2; eassumption).
  revert Hev. cbn [as_ty inttype_eqb].
  rewrite <- Nat2Z.inj_mul. rewrite hr_truncate_small by (split; [ apply Nat2Z.is_nonneg | exact Hb ]).
  exact (fun x => x).
Qed.

(* Reading a local bound *under* a later binder. *)
Lemma hr_eval_var_skip `{Heap} (globals : list (Ident.t * SemanticsSpec.value))
    (locals : Malfunction.Ident.Map.t) (id id' : Ident.t)
    (v v' : SemanticsSpec.value) (h : heap) :
  id <> id' ->
  SemanticsSpec.eval globals locals h (Mvar id) h v ->
  SemanticsSpec.eval globals (Malfunction.Ident.Map.add id' v' locals) h (Mvar id) h v.
Proof.
  intros Hne Hev.
  eassert (Hnew : SemanticsSpec.eval globals
                    (Malfunction.Ident.Map.add id' v' locals) h (Mvar id) h _)
    by econstructor.
  revert Hnew.
  unfold Malfunction.Ident.Map.find, Malfunction.Ident.Map.add, Malfunction.Ident.eqb.
  change String.t with Malfunction.Ident.t in *.
  destruct (eqb_spec id id') as [-> | _]; [ now destruct (Hne eq_refl) | ].
  inversion Hev; subst. exact (fun x => x).
Qed.



(** ** Nodes *)

Definition hr_node `{Heap} (h : heap) (x : SemanticsSpec.value)
    (tag : nat) (fs : list SemanticsSpec.value) : Prop :=
  exists p, x = Vec (Array, p) /\ deref h p [Block (int_of_nat tag, fs)].

Definition hr_node_id `{Heap} (h : heap) (x : SemanticsSpec.value) (i : nat) : Prop :=
  exists tag fs, hr_node h x tag fs
              /\ (0 < List.length fs)%nat
              /\ (List.length fs <= int_to_nat PArray.max_length)%nat
              /\ nth 0 fs (fail "") = value_Int (Int, Z.of_nat i).

Lemma hr_payload_eval `{Heap} (globals : list (Ident.t * SemanticsSpec.value))
    (locals : Malfunction.Ident.Map.t) (h : heap) (e : Malfunction.t)
    (x : SemanticsSpec.value) (tag : nat) (fs : list SemanticsSpec.value) :
  SemanticsSpec.eval globals locals h e h x ->
  hr_node h x tag fs ->
  SemanticsSpec.eval globals locals h (hr_payload e) h (Block (int_of_nat tag, fs)).
Proof.
  intros He (p & -> & Hd). unfold hr_payload.
  eapply (hr_get globals locals h e p [Block (int_of_nat tag, fs)] (hc_num 0) 0);
    [ exact He | exact Hd | eapply hr_num_eval; exact hc_wb_0 | cbn; lia ].
Qed.

Lemma hr_fld_eval `{Heap} (globals : list (Ident.t * SemanticsSpec.value))
    (locals : Malfunction.Ident.Map.t) (h : heap) (e : Malfunction.t)
    (x : SemanticsSpec.value) (tag : nat) (fs : list SemanticsSpec.value) (i : nat) :
  SemanticsSpec.eval globals locals h e h x ->
  hr_node h x tag fs ->
  (i < List.length fs)%nat ->
  (List.length fs <= int_to_nat PArray.max_length)%nat ->
  (Z.of_nat i < Malfunction.Int63.wB)%Z ->
  SemanticsSpec.eval globals locals h (hr_fld i e) h (nth i fs (fail "")).
Proof.
  intros He Hn Hi Hml Hwb.
  assert (Hid : int_to_nat (int_of_nat i) = i).
  { unfold int_to_nat. rewrite (to_Z_int_of_nat i Hwb). apply Nat2Z.id. }
  unfold hr_fld.
  eassert (Hev : SemanticsSpec.eval globals locals h (Mfield (int_of_nat i, hr_payload e)) h _).
  { eapply eval_field.
    - eapply hr_payload_eval; eassumption.
    - exact Hml.
    - rewrite Hid. exact Hi. }
  revert Hev. rewrite Hid. exact (fun x => x).
Qed.

(** ** The memo key: the children's ids, read from their own blocks *)

Lemma hr_key_eval `{Heap} (globals : list (Ident.t * SemanticsSpec.value))
    (locals : Malfunction.Ident.Map.t) (h : heap) (K a b : nat)
    (x0 x1 : SemanticsSpec.value) :
  SemanticsSpec.eval globals locals h (Mvar hr_x0) h x0 ->
  SemanticsSpec.eval globals locals h (Mvar hr_x1) h x1 ->
  hr_node_id h x0 a -> hr_node_id h x1 b ->
  (Z.of_nat (a * K) < 2 ^ 62)%Z ->
  (Z.of_nat (a * K + b) < 2 ^ 62)%Z ->
  (Z.of_nat K < Malfunction.Int63.wB)%Z ->
  SemanticsSpec.eval globals locals h (hr_key_of K (Mvar hr_x0) (Mvar hr_x1)) h
    (value_Int (Int, Z.of_nat (a * K + b))).
Proof.
  intros Hv0 Hv1 (t0 & f0 & Hn0 & Hl0 & Hm0 & Hi0) (t1 & f1 & Hn1 & Hl1 & Hm1 & Hi1)
         HbM HbK HKwb.
  unfold hr_key_of.
  eapply hr_add_eval; [ | | exact HbK ].
  - eapply hr_mul_eval; [ | | exact HbM ].
    + rewrite <- Hi0.
      eapply hr_fld_eval; [ exact Hv0 | exact Hn0 | exact Hl0 | exact Hm0 | exact hc_wb_0 ].
    + eapply hr_num_eval. exact HKwb.
  - rewrite <- Hi1.
    eapply hr_fld_eval; [ exact Hv1 | exact Hn1 | exact Hl1 | exact Hm1 | exact hc_wb_0 ].
Qed.

Lemma hr_lt_true `{Heap} (globals : list (Ident.t * SemanticsSpec.value))
    (locals : Malfunction.Ident.Map.t) (h : heap) (a b : Malfunction.t) (m n : nat) :
  SemanticsSpec.eval globals locals h a h (value_Int (Int, Z.of_nat m)) ->
  SemanticsSpec.eval globals locals h b h (value_Int (Int, Z.of_nat n)) ->
  (m < n)%nat ->
  SemanticsSpec.eval globals locals h (hr_lt a b) h (value_Int (Int, 1%Z)).
Proof.
  intros Ha Hb Hlt. unfold hr_lt.
  eassert (Hev : SemanticsSpec.eval globals locals h
                   (Mnumop2 (embed_binary_comparison Lt, embed_inttype Int, a, b)) h _)
    by (eapply eval_numop2; [ exact Ha | exact Hb ]).
  cbv beta iota delta [as_ty inttype_eqb binary_comparison_eqb comparison_eqb] in Hev.
  replace (Z.compare (Z.of_nat m) (Z.of_nat n)) with Datatypes.Lt in Hev
    by (symmetry; apply Z.compare_lt_iff; lia).
  exact Hev.
Qed.

Lemma hr_lt_false `{Heap} (globals : list (Ident.t * SemanticsSpec.value))
    (locals : Malfunction.Ident.Map.t) (h : heap) (a b : Malfunction.t) (m n : nat) :
  SemanticsSpec.eval globals locals h a h (value_Int (Int, Z.of_nat m)) ->
  SemanticsSpec.eval globals locals h b h (value_Int (Int, Z.of_nat n)) ->
  (n <= m)%nat ->
  SemanticsSpec.eval globals locals h (hr_lt a b) h (value_Int (Int, 0%Z)).
Proof.
  intros Ha Hb Hge. unfold hr_lt.
  eassert (Hev : SemanticsSpec.eval globals locals h
                   (Mnumop2 (embed_binary_comparison Lt, embed_inttype Int, a, b)) h _)
    by (eapply eval_numop2; [ exact Ha | exact Hb ]).
  cbv beta iota delta [as_ty inttype_eqb binary_comparison_eqb comparison_eqb] in Hev.
  destruct (Nat.eq_dec m n) as [-> | Hne].
  - replace (Z.compare (Z.of_nat n) (Z.of_nat n)) with Datatypes.Eq in Hev
      by (symmetry; apply Z.compare_eq_iff; lia).
    exact Hev.
  - replace (Z.compare (Z.of_nat m) (Z.of_nat n)) with Datatypes.Gt in Hev
      by (symmetry; apply Z.compare_gt_iff; lia).
    exact Hev.
Qed.

(** ** The un-memoised path

    One allocation, no table traffic at all: the node carries the sentinel id. *)

Section hr_plain.
  Context `{Heap}.
  Context (HF : HeapFacts).
  Variable globals : list (Ident.t * SemanticsSpec.value).

  Lemma hr_plain_eval (locals : Malfunction.Ident.Map.t)
      (h hA hB : heap) (K tag : nat) (cptr : pointer)
      (x0 x1 : SemanticsSpec.value) :
    SemanticsSpec.eval globals locals h (Mvar hr_x0) h x0 ->
    SemanticsSpec.eval globals locals h (Mvar hr_x1) h x1 ->
    (Z.of_nat K < Malfunction.Int63.wB)%Z ->
    (Z.of_nat tag < Malfunction.Int63.wB)%Z ->
    (3 < int_to_nat PArray.max_length)%nat ->
    fresh h cptr hA ->
    update hA cptr [Block (int_of_nat tag, [hr_int K; x0; x1])] hB ->
    SemanticsSpec.eval globals locals h (hr_alloc_plain K tag) hB
      (Vec (Array, cptr)).
  Proof.
    intros He0 He1 HKwb Htag Hml Hfr HuA.
    unfold hr_alloc_plain.
    eapply eval_vecnew_array.
    - eapply hr_num_eval; exact hc_wb_1.
    - apply Nat2Z.is_nonneg.
    - rewrite Nat2Z.id. eapply Nat.le_trans;
        [ | apply Nat.lt_le_incl; exact Hml ]; repeat constructor.
    - eapply eval_block.
      + repeat (econstructor;
                [ solve [ eapply hr_num_eval; exact HKwb | exact He0 | exact He1 ] | ]).
        econstructor.
      + cbn. exact Hml.
    - exact Hfr.
    - rewrite Nat2Z.id. cbn. exact HuA.
  Qed.
End hr_plain.

(** ** [Pair], hot path *)

(* Read a variable out of whatever chain of [add]s we are under; the last step
   may land in an abstract [locals], hence the [eval_Mvar] branch. *)
Ltac hr_var :=
  first [ eapply hc_eval_var
        | eapply eval_Mvar; symmetry; eassumption
        | eapply hr_eval_var_skip; [ discriminate | hr_var ] ].

Section hr_hit.
  Context `{Heap}.
  Variable globals : list (Ident.t * SemanticsSpec.value).
  Variable hptr mptr : pointer.
  Hypothesis Hin_h : In (hr_has,  Vec (Array, hptr)) globals.
  Hypothesis Hin_m : In (hr_memo, Vec (Array, mptr)) globals.

  Lemma hr_pair_hit (locals : Malfunction.Ident.Map.t) (h : heap) (K a b : nat)
      (has memo : list SemanticsSpec.value) (x0 x1 : SemanticsSpec.value) :
    deref h hptr has -> deref h mptr memo ->
    Malfunction.Ident.Map.find hr_x0 locals = x0 ->
    Malfunction.Ident.Map.find hr_x1 locals = x1 ->
    hr_node_id h x0 a -> hr_node_id h x1 b ->
    (Z.of_nat (a * K) < 2 ^ 62)%Z ->
    (Z.of_nat (a * K + b) < 2 ^ 62)%Z ->
    (Z.of_nat K < Malfunction.Int63.wB)%Z ->
    (a * K + b < List.length has)%nat ->
    (a * K + b < List.length memo)%nat ->
    nth (a * K + b) has (fail "") = value_Int (Int, 1%Z) ->
    SemanticsSpec.eval globals locals h (hr_pair_memo K) h
      (nth (a * K + b) memo (fail "")).
  Proof.
    intros Hdh Hdm He0 He1 Hn0 Hn1 HbM HbK HKwb Hlth Hltm Hhas.
    unfold hr_pair_memo.
    eapply eval_let_named.
    { eapply (hr_key_eval globals locals h K a b x0 x1);
        [ eapply eval_Mvar; symmetry; exact He0
        | eapply eval_Mvar; symmetry; exact He1 | exact Hn0 | exact Hn1
        | exact HbM | exact HbK | exact HKwb ]. }
    eapply eval_let_body.
    eapply eval_switch.
    - eapply hr_get;
        [ eapply eval_global; exact Hin_h | exact Hdh | hr_var | exact Hlth ].
    - rewrite Hhas. cbn [find_match List.existsb cond hc_at].
      rewrite (to_Z_int_of_nat 0 hc_wb_0), (to_Z_int_of_nat 1 hc_wb_1).
      cbn. reflexivity.
    - eapply hr_get;
        [ eapply eval_global; exact Hin_m | exact Hdm | hr_var | exact Hltm ].
  Qed.
End hr_hit.

(** ** [Pair], cold path: allocate the node, record it, bump the counter

    The node is one [Mvecnew] whose default is the payload block, so there are
    no field writes: the only stores are to the three (unowned) tables. *)

Section hr_miss.
  Context `{Heap}.
  Context (HF : HeapFacts).
  Variable globals : list (Ident.t * SemanticsSpec.value).
  Variable hptr mptr nptr : pointer.
  Hypothesis Hin_h : In (hr_has,  Vec (Array, hptr)) globals.
  Hypothesis Hin_m : In (hr_memo, Vec (Array, mptr)) globals.
  Hypothesis Hin_n : In (hr_next, Vec (Array, nptr)) globals.
  Hypothesis Hmh : mptr <> hptr.
  Hypothesis Hnh : nptr <> hptr.
  Hypothesis Hnm : nptr <> mptr.

  Lemma hr_pair_miss (locals : Malfunction.Ident.Map.t)
      (h hA hB hC hD hE : heap) (K a b nid : nat)
      (has memo nxt : list SemanticsSpec.value) (cptr : pointer)
      (x0 x1 : SemanticsSpec.value) :
    deref h hptr has -> deref h mptr memo -> deref h nptr nxt ->
    hf_alloc h hptr -> hf_alloc h mptr -> hf_alloc h nptr ->
    Malfunction.Ident.Map.find hr_x0 locals = x0 ->
    Malfunction.Ident.Map.find hr_x1 locals = x1 ->
    hr_node_id h x0 a -> hr_node_id h x1 b ->
    (Z.of_nat (a * K) < 2 ^ 62)%Z ->
    (Z.of_nat (a * K + b) < 2 ^ 62)%Z ->
    (Z.of_nat (nid + 1) < 2 ^ 62)%Z ->
    (Z.of_nat K < Malfunction.Int63.wB)%Z ->
    (a * K + b < List.length has)%nat ->
    (a * K + b < List.length memo)%nat ->
    nth (a * K + b) has (fail "") = value_Int (Int, 0%Z) ->
    (0 < List.length nxt)%nat ->
    nth 0 nxt (fail "") = value_Int (Int, Z.of_nat nid) ->
    (nid < K)%nat ->
    (3 < int_to_nat PArray.max_length)%nat ->
    fresh h cptr hA ->
    update hA cptr
      [Block (int_of_nat 1, [value_Int (Int, Z.of_nat nid); x0; x1])] hB ->
    update hB mptr (List.set memo (a * K + b) (Vec (Array, cptr))) hC ->
    update hC hptr (List.set has  (a * K + b) (value_Int (Int, 1%Z))) hD ->
    update hD nptr (List.set nxt 0 (value_Int (Int, Z.of_nat (nid + 1)))) hE ->
    SemanticsSpec.eval globals locals h (hr_pair_memo K) hE
      (Vec (Array, cptr)).
  Proof.
    intros Hdh Hdm Hdn Hah Ham Han He0 He1 Hn0 Hn1 HbM HbK Hb1 HKwb
           Hlth Hltm Hhas Hltn Hnxt HnidK Hml Hfr HuA HuB HuC HuD.
    pose proof (hf_fresh_new _ _ _ Hfr) as Hnew.
    assert (Hch : cptr <> hptr) by (intros ->; exact (Hnew Hah)).
    assert (Hcm : cptr <> mptr) by (intros ->; exact (Hnew Ham)).
    assert (Hcn : cptr <> nptr) by (intros ->; exact (Hnew Han)).
    (* the tables survive the allocation and the writes before them *)
    assert (HdmB : deref hB mptr memo)
      by (eapply hf_update_other; [ exact HuA | congruence | ];
          eapply hf_fresh_deref; eauto).
    assert (HdhC : deref hC hptr has)
      by (eapply hf_update_other; [ exact HuB | congruence | ];
          eapply hf_update_other; [ exact HuA | congruence | ];
          eapply hf_fresh_deref; eauto).
    assert (HdnD : deref hD nptr nxt)
      by (eapply hf_update_other; [ exact HuC | congruence | ];
          eapply hf_update_other; [ exact HuB | congruence | ];
          eapply hf_update_other; [ exact HuA | congruence | ];
          eapply hf_fresh_deref; eauto).
    unfold hr_pair_memo.
    eapply eval_let_named.
    { eapply (hr_key_eval globals locals h K a b x0 x1);
        [ eapply eval_Mvar; symmetry; exact He0
        | eapply eval_Mvar; symmetry; exact He1 | exact Hn0 | exact Hn1
        | exact HbM | exact HbK | exact HKwb ]. }
    eapply eval_let_body.
    eapply eval_switch.
    - eapply hr_get;
        [ eapply eval_global; exact Hin_h | exact Hdh | hr_var | exact Hlth ].
    - rewrite Hhas. cbn [find_match List.existsb cond hc_at].
      rewrite (to_Z_int_of_nat 0 hc_wb_0). cbn. reflexivity.
    - (* allocate *)
      eapply eval_let_named.
      { eapply hr_get; [ eapply eval_global; exact Hin_n | exact Hdn
                       | eapply hr_num_eval; exact hc_wb_0 | exact Hltn ]. }
      rewrite Hnxt.
      eapply eval_let_body.
      (* is there an id left? *)
      eapply eval_switch.
      { eapply hr_lt_true;
          [ hr_var | eapply hr_num_eval; exact HKwb | exact HnidK ]. }
      { cbn [find_match List.existsb cond hc_at].
        rewrite (to_Z_int_of_nat 0 hc_wb_0), (to_Z_int_of_nat 1 hc_wb_1).
        cbn. reflexivity. }
      unfold hr_intern.
      eapply eval_let_named.
      { eapply eval_vecnew_array.
        - eapply hr_num_eval; exact hc_wb_1.
        - apply Nat2Z.is_nonneg.
        - rewrite Nat2Z.id. eapply Nat.le_trans;
            [ | apply Nat.lt_le_incl; exact Hml ]; repeat constructor.
        - eapply eval_block.
          + repeat (econstructor;
                    [ solve [ hr_var
                            | hr_var ] | ]).
            econstructor.
          + cbn. exact Hml.
        - exact Hfr.
        - rewrite Nat2Z.id. cbn. exact HuA. }
      eapply eval_let_body.
      eapply eval_let_unnamed.
      { eapply hr_set; [ eapply eval_global; exact Hin_m | exact HdmB
                       | eapply hr_eval_var_skip; [ discriminate | ];
                         eapply hr_eval_var_skip; [ discriminate | ];
                         hr_var
                       | exact Hltm | hr_var | exact HuB ]. }
      eapply eval_let_unnamed.
      { eapply hr_set; [ eapply eval_global; exact Hin_h | exact HdhC
                       | eapply hr_eval_var_skip; [ discriminate | ];
                         eapply hr_eval_var_skip; [ discriminate | ];
                         hr_var
                       | exact Hlth | eapply hr_num_eval; exact hc_wb_1 | exact HuC ]. }
      eapply eval_let_unnamed.
      { eapply hr_set; [ eapply eval_global; exact Hin_n | exact HdnD
                       | eapply hr_num_eval; exact hc_wb_0 | exact Hltn
                       | | exact HuD ].
        eapply hr_add_eval;
          [ hr_var
          | eapply hr_num_eval; exact hc_wb_1 | exact Hb1 ]. }
      eapply eval_let_body. hr_var.
  Qed.

  (* Key in range, slot empty, but the counter has run out: fall back to an
     un-memoised node.  This is the branch that keeps the layer total. *)
  Lemma hr_pair_full (locals : Malfunction.Ident.Map.t)
      (h hA hB : heap) (K a b nid : nat)
      (has nxt : list SemanticsSpec.value) (cptr : pointer)
      (x0 x1 : SemanticsSpec.value) :
    deref h hptr has -> deref h nptr nxt ->
    Malfunction.Ident.Map.find hr_x0 locals = x0 ->
    Malfunction.Ident.Map.find hr_x1 locals = x1 ->
    hr_node_id h x0 a -> hr_node_id h x1 b ->
    (Z.of_nat (a * K) < 2 ^ 62)%Z ->
    (Z.of_nat (a * K + b) < 2 ^ 62)%Z ->
    (Z.of_nat K < Malfunction.Int63.wB)%Z ->
    (a * K + b < List.length has)%nat ->
    nth (a * K + b) has (fail "") = value_Int (Int, 0%Z) ->
    (0 < List.length nxt)%nat ->
    nth 0 nxt (fail "") = value_Int (Int, Z.of_nat nid) ->
    (K <= nid)%nat ->
    (3 < int_to_nat PArray.max_length)%nat ->
    fresh h cptr hA ->
    update hA cptr [Block (int_of_nat 1, [hr_int K; x0; x1])] hB ->
    SemanticsSpec.eval globals locals h (hr_pair_memo K) hB (Vec (Array, cptr)).
  Proof.
    intros Hdh Hdn He0 He1 Hn0 Hn1 HbM HbK HKwb Hlth Hhas Hltn Hnxt HnidK
           Hml Hfr HuA.
    unfold hr_pair_memo.
    eapply eval_let_named.
    { eapply (hr_key_eval globals locals h K a b x0 x1);
        [ eapply eval_Mvar; symmetry; exact He0
        | eapply eval_Mvar; symmetry; exact He1 | exact Hn0 | exact Hn1
        | exact HbM | exact HbK | exact HKwb ]. }
    eapply eval_let_body.
    eapply eval_switch.
    - eapply hr_get;
        [ eapply eval_global; exact Hin_h | exact Hdh | hr_var | exact Hlth ].
    - rewrite Hhas. cbn [find_match List.existsb cond hc_at].
      rewrite (to_Z_int_of_nat 0 hc_wb_0). cbn. reflexivity.
    - eapply eval_let_named.
      { eapply hr_get; [ eapply eval_global; exact Hin_n | exact Hdn
                       | eapply hr_num_eval; exact hc_wb_0 | exact Hltn ]. }
      rewrite Hnxt.
      eapply eval_let_body.
      eapply eval_switch.
      + eapply hr_lt_false;
          [ hr_var | eapply hr_num_eval; exact HKwb | exact HnidK ].
      + cbn [find_match List.existsb cond hc_at].
        rewrite (to_Z_int_of_nat 0 hc_wb_0). cbn. reflexivity.
      + eapply hr_plain_eval with (x0 := x0) (x1 := x1) (tag := 1);
          [ hr_var | hr_var | exact HKwb | exact hc_wb_1
          | exact Hml | exact Hfr | exact HuA ].
  Qed.

End hr_miss.

(** ** The graph invariant

    [hr_denotes W h x v] says the node graph reachable from [x] in [h] encodes
    the source value [v].  Every cell it mentions is **owned**, which is what
    makes it survive [wlek] -- and hence what makes it usable as [inv]. *)

Definition hr_backend : Type := unit.
Definition hr_vbackend : EWcbvEvalNamed.value -> hr_backend := fun _ => tt.

Inductive hr_denotes `{Heap} (mine : Kernames.inductive)
    (W : world hr_backend) (h : heap)
  : SemanticsSpec.value -> EWcbvEvalNamed.value -> Prop :=
| hrd_done p i :
    W p = Some tt ->
    deref h p [Block (int_of_nat 0, [value_Int (Int, Z.of_nat i)])] ->
    hr_denotes mine W h (Vec (Array, p)) (vConstruct mine 0 [])
| hrd_pair p i y0 y1 v0 v1 :
    W p = Some tt ->
    deref h p [Block (int_of_nat 1, [value_Int (Int, Z.of_nat i); y0; y1])] ->
    hr_denotes mine W h y0 v0 ->
    hr_denotes mine W h y1 v1 ->
    hr_denotes mine W h (Vec (Array, p)) (vConstruct mine 1 [v0; v1]).

(* The payoff of putting nodes in owned cells: the whole graph survives. *)
Lemma hr_denotes_wlek `{Heap} (mine : Kernames.inductive)
    (W W' : world hr_backend) (h h' : heap) (x : SemanticsSpec.value)
    (v : EWcbvEvalNamed.value) :
  wlek tt W h W' h' -> hr_denotes mine W h x v -> hr_denotes mine W' h' x v.
Proof.
  intros [Hx Hp] Hd. induction Hd.
  - eapply hrd_done; [ now apply Hx | now apply Hp ].
  - eapply hrd_pair; [ now apply Hx | now apply Hp | exact IHHd1 | exact IHHd2 ].
Qed.


(** ** The eliminator selects the branch matching the node's tag *)

Lemma hr_int_of_nat_inj (j k : nat) :
  (Z.of_nat j < Malfunction.Int63.wB)%Z -> (Z.of_nat k < Malfunction.Int63.wB)%Z ->
  int_of_nat j = int_of_nat k -> j = k.
Proof.
  intros Hj Hk Heq. apply Nat2Z.inj.
  rewrite <- (to_Z_int_of_nat j Hj), <- (to_Z_int_of_nat k Hk), Heq. reflexivity.
Qed.

(* The branch body is a parameter: the proof never looks at it, and a second
   layer with a different branch shape reuses this unchanged. *)
Lemma hr_find_match `{Pointer}
    (F : list Ident.t -> Malfunction.t -> Malfunction.t)
    (brs : list (list Ident.t * Malfunction.t)) (m : nat)
    (nms : list Ident.t) (br : Malfunction.t) (k : nat)
    (fs : list SemanticsSpec.value) :
  nth_error brs m = Some (nms, br) ->
  (Z.of_nat (k + m) < Malfunction.Int63.wB)%Z ->
  find_match (Block (int_of_nat (k + m), fs))
             (mapi_rec (fun i '(nms0, b) => ([Tag (int_of_nat i)], F nms0 b))
                       brs k)
  = Some (F nms br).
Proof.
  revert m k. induction brs as [ | [nms0 b0] brs IH ]; intros m k Hnth Hwb.
  - destruct m; cbn in Hnth; discriminate.
  - destruct m as [ | m ]; cbn [mapi_rec find_match List.existsb].
    + cbn in Hnth. injection Hnth as <- <-.
      rewrite Nat.add_0_r. cbn [cond]. rewrite Uint63.eqb_refl. reflexivity.
    + cbn in Hnth. cbn [cond].
      replace (Int63.eqb (int_of_nat k) (int_of_nat (k + S m))) with false.
      2: { symmetry. destruct (Int63.eqb (int_of_nat k) (int_of_nat (k + S m))) eqn:E;
             [ | reflexivity ].
           exfalso. apply Uint63.eqb_spec in E.
           assert (k = k + S m) as Hc.
           { eapply hr_int_of_nat_inj; [ | exact Hwb | exact E ].
             eapply Z.le_lt_trans; [ | exact Hwb ].
             apply Nat2Z.inj_le. lia. }
           lia. }
      cbn [orb].
      replace (k + S m)%nat with (S k + m)%nat in * by lia.
      eapply IH; [ exact Hnth | exact Hwb ].
Qed.

(** ** The transformer *)

Definition hr_uci (K : nat) (mine : Kernames.inductive)
    (inner : Kernames.inductive -> list nat -> nat -> constr_impl)
    : Kernames.inductive -> list nat -> nat -> constr_impl :=
  fun i num_args m es => if i == mine then hr_constr K m es else inner i num_args m es.

Definition hr_uei (mine : Kernames.inductive)
    (inner : Kernames.inductive -> list nat -> elim_impl)
    : Kernames.inductive -> list nat -> elim_impl :=
  fun i num_args => if i == mine then hr_elim else inner i num_args.

Definition hr_upi (mine : Kernames.inductive)
    (inner : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl)
    : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl := inner.

(** ** A denoting node is a legitimate representation

    Both of [vr_construct]'s guards come from [hr_denotes_wlek]: the graph is
    owned, so it is intact at every future heap.  The [elim_hit] guard also has
    to *produce* the field values -- that is what the recursive case adds over
    the enumeration. *)

Section hr_vr.
  Context `{Heap}.
  Variable K : nat.
  Variable mine : Kernames.inductive.
  Variable Sigma : EAst.global_declarations.
  Variable num_args : list nat.
  Variable inner_uci : Kernames.inductive -> list nat -> nat -> constr_impl.
  Variable inner_uei : Kernames.inductive -> list nat -> elim_impl.
  Variable inner_upi : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl.
  Variable inv : world hr_backend -> heap -> EWcbvEvalNamed.value ->
                 SemanticsSpec.value -> Prop.

  Hypothesis Hlk : lookup_constructor_args Sigma mine = Some num_args.
  Hypothesis Hinv_mine : forall W h x v, hr_denotes mine W h x v -> inv W h v x.
  Hypothesis Hml : (3 <= int_to_nat PArray.max_length)%nat.

  Local Notation UCI := (hr_uci K mine inner_uci).
  Local Notation UEI := (hr_uei mine inner_uei).
  Local Notation UPI := (hr_upi mine inner_upi).
  Local Notation VR := (val_rel Sigma UCI UEI UPI hr_backend hr_vbackend inv).

  Lemma hr_val_rel (W : world hr_backend) (h : heap)
      (x : SemanticsSpec.value) (v : EWcbvEvalNamed.value) :
    hr_denotes mine W h x v ->
    forall (W' : world hr_backend) (h' : heap),
      wlek tt W h W' h' -> VR W' h' v x.
  Proof.
    intros Hd. induction Hd as [ p i Hown Hdr | p i y0 y1 v0 v1 Hown Hdr Hd0 IH0 Hd1 IH1 ];
      intros W' h' Hw.
    - (* Done *)
      assert (Hd' : hr_denotes mine W' h' (Vec (Array, p)) (vConstruct mine 0 []))
        by (eapply hr_denotes_wlek; [ exact Hw | eapply hrd_done; eassumption ]).
      econstructor; [ exact Hlk | | ].
      + intros W2 h2 Hw2. eapply Hinv_mine.
        eapply hr_denotes_wlek; [ exact Hw2 | exact Hd' ].
      + intros W2 h2 Hw2.
        assert (Hd2 : hr_denotes mine W2 h2 (Vec (Array, p)) (vConstruct mine 0 []))
          by (eapply hr_denotes_wlek; [ exact Hw2 | exact Hd' ]).
        inversion Hd2 as [ p2 i2 Hown2 Hdr2 Heq1 Heq2 | ]; subst.
        intros globals locals discr brs nms br Hdiscr Hnth Hnms Hdup Hna Hwbn Hmlx.
        exists []. split; [ constructor | split; [ reflexivity | ] ].
        intros h'' vv Hbr.
        destruct nms as [ | nm nms ]; [ | cbn in Hnms; discriminate ].
        unfold UEI, hr_uei. rewrite eqb_refl. unfold hr_elim.
        eapply eval_switch.
        * eapply hr_payload_eval; [ eapply Hdiscr | eexists; split; [ reflexivity | exact Hdr2 ] ].
        * unfold mapi. eapply (hr_find_match (hr_br discr) brs 0 [] br 0); [ exact Hnth | ].
          cbn. eapply Z.le_lt_trans; [ | exact hc_wb_1 ].
          apply (proj1 (Z.leb_le _ _)); reflexivity.
        * cbn in Hbr. exact Hbr.
    - (* Pair *)
      assert (Hd' : hr_denotes mine W' h' (Vec (Array, p)) (vConstruct mine 1 [v0; v1]))
        by (eapply hr_denotes_wlek; [ exact Hw | eapply hrd_pair; eassumption ]).
      econstructor; [ exact Hlk | | ].
      + intros W2 h2 Hw2. eapply Hinv_mine.
        eapply hr_denotes_wlek; [ exact Hw2 | exact Hd' ].
      + intros W2 h2 Hw2.
        assert (Hdr2 : deref h2 p [Block (int_of_nat 1,
                                          [value_Int (Int, Z.of_nat i); y0; y1])]).
        { destruct Hw as [Hx1 Hp1], Hw2 as [Hx2 Hp2].
          apply Hp2; [ now apply Hx1 | now apply Hp1 ]. }
        assert (Hwtr : wlek tt W h W2 h2) by (eapply wlek_trans; eassumption).
        intros globals locals discr brs nms br Hdiscr Hnth Hnms Hdup Hna Hwbn Hmlx.
        exists [y0; y1]. split; [ | split; [ reflexivity | ] ].
        { constructor; [ eapply IH0; exact Hwtr | ].
          constructor; [ eapply IH1; exact Hwtr | constructor ]. }
        intros h'' vv Hbr.
        unfold UEI, hr_uei. rewrite eqb_refl. unfold hr_elim.
        eapply eval_switch.
        * eapply hr_payload_eval; [ eapply Hdiscr | eexists; split; [ reflexivity | exact Hdr2 ] ].
        * unfold mapi. eapply (hr_find_match (hr_br discr) brs 1 nms br 0); [ exact Hnth | ].
          cbn. eapply Z.le_lt_trans; [ | exact hc_wb_1 ].
          apply (proj1 (Z.leb_le _ _)); reflexivity.
        * unfold hr_br. destruct nms as [ | nm nms ]; [ cbn in Hnms; discriminate | ].
          eapply eval_apply_lambda; [ cbn in Hnms |- *; lia | exact Hdup | | exact Hbr ].
          constructor.
          { eapply (hr_fld_eval globals locals h2 discr (Vec (Array, p)) 1
                      [value_Int (Int, Z.of_nat i); y0; y1] 1);
              [ eapply Hdiscr | eexists; split; [ reflexivity | exact Hdr2 ]
              | cbn; repeat constructor | cbn; exact Hml | exact hc_wb_1 ]. }
          constructor; [ | constructor ].
          { eapply (hr_fld_eval globals locals h2 discr (Vec (Array, p)) 1
                      [value_Int (Int, Z.of_nat i); y0; y1] 2);
              [ eapply Hdiscr | eexists; split; [ reflexivity | exact Hdr2 ]
              | cbn; repeat constructor | cbn; exact Hml
              | exact (hc_small 2 ltac:(repeat constructor)) ]. }
  Qed.
End hr_vr.

(** ** The world invariant

    [hr_wf_world] is what the three global tables have to satisfy between steps.
    Its heart is [hr_ids_det]: an id determines the cell it names.  That is what
    makes a memo hit sound, and it is the real content of hash-cons correctness.

    It is stated over *cells* rather than over denotations on purpose.  An
    allocation then re-establishes it by comparing the new cell's id against the
    frontier, with no need to invert [hr_denotes] at the new heap -- which would
    require a no-dangling-pointers argument we do not have.

    The tables are *unowned* ([W p = None]): the backend writes them at every
    allocation, so they must lie outside the region [wlek] freezes.  The nodes,
    conversely, are owned -- see [hr_denotes]. *)


Definition hr_slot `{Heap} (arr : list SemanticsSpec.value) (key : nat) :=
  nth key arr (fail "").

(* [p] is an owned node cell with id [i], tag [tag] and fields [fs]. *)
(* The tag is the raw [int] the block carries: comparing two cells by id has to
   conclude the tags are equal, and [int_of_nat] is injective only under a
   bound that an arbitrary cell does not carry. *)
Definition hr_node_at `{Heap} (W : world hr_backend) (h : heap) (p : pointer)
    (i : nat) (tag : Malfunction.Int63.int)
    (fs : list SemanticsSpec.value) : Prop :=
  W p = Some tt /\ deref h p [Block (tag, hr_int i :: fs)].

Definition hr_wf_world `{Heap} (HF : HeapFacts)
    (K : nat) (hptr mptr nptr : pointer)
    (Leaf : world hr_backend -> heap -> Prop)
    (W : world hr_backend) (h : heap) : Prop :=
  exists (nxt : nat) (flags memo nxtc : list SemanticsSpec.value),
    (* the three tables are distinct, present, sized, allocated, and unowned *)
       W hptr = None /\ W mptr = None /\ W nptr = None
    /\ hptr <> mptr /\ hptr <> nptr /\ mptr <> nptr
    /\ hf_alloc h hptr /\ hf_alloc h mptr /\ hf_alloc h nptr
    /\ deref h hptr flags /\ List.length flags = K * K
    /\ deref h mptr memo  /\ List.length memo  = K * K
    /\ deref h nptr nxtc  /\ List.length nxtc = 1
    /\ nth 0 nxtc (fail "") = hr_int nxt
    (* the counter stops at [K]: past that, nodes take the sentinel id *)
    /\ nxt <= K
    (* whatever the layer keeps besides the memo: stage 2's pre-allocated
       [Done] node, stage 3's leaf table.  Abstract, so that both layers share
       this invariant and every lemma about it. *)
    /\ Leaf W h
    (* ids name cells: this is the whole content of hash-cons correctness, and
       it is stated over *cells*, not over denotations, so that an allocation
       re-establishes it without having to invert [hr_denotes] at the new heap *)
    /\ (forall p q i tag fs tag' fs',
          i < K ->
          hr_node_at W h p i tag fs -> hr_node_at W h q i tag' fs' ->
          tag = tag' /\ fs = fs')
    (* every id is either interned (below the frontier) or the sentinel *)
    /\ (forall p i tag fs, hr_node_at W h p i tag fs -> i < nxt \/ i = K)
    (* Memo soundness, stated over *cells*: a set flag means the slot holds a
       pair node whose two children are the cells with ids [i0] and [i1].  No
       denotation relation appears here -- which is what lets a second layer,
       with a different notion of denotation, reuse this invariant and every
       lemma about it unchanged. *)
    /\ (forall key, key < K * K -> hr_slot flags key = hr_int 1 ->
          exists i0 i1 p0 p1 q j t0 f0 t1 f1,
               hr_node_at W h p0 i0 t0 f0 /\ hr_node_at W h p1 i1 t1 f1
            /\ i0 < K /\ i1 < K /\ key = i0 * K + i1
            /\ hr_slot memo key = Vec (Array, q)
            /\ hr_node_at W h q j (int_of_nat 1)
                 [Vec (Array, p0); Vec (Array, p1)])
    (* flags really are flags *)
    /\ (forall key, key < K * K ->
          hr_slot flags key = hr_int 0 \/ hr_slot flags key = hr_int 1)
    (* owned cells are allocated (so a fresh pointer is not one of them) and
       readable (so a forward-transferred [deref] can be inverted) *)
    /\ (forall p, W p = Some tt -> hf_alloc h p)
    /\ (forall p, W p = Some tt -> exists ws, deref h p ws).

(* Stage 2's layer data: the pre-allocated [Done] node. *)
Definition hr_leaf `{Heap} (dptr hptr mptr nptr : pointer)
    (W : world hr_backend) (h : heap) : Prop :=
     dptr <> hptr /\ dptr <> mptr /\ dptr <> nptr
  /\ hr_node_at W h dptr 0 (int_of_nat 0) [].



(* What the [Pair] machinery needs of the global environment: the three memo
   tables, and nothing layer-specific. *)
Definition hr_tables_ok `{Heap} (hptr mptr nptr : pointer)
    (globals : list (Ident.t * SemanticsSpec.value)) : Prop :=
     In (hr_has,  Vec (Array, hptr)) globals
  /\ In (hr_memo, Vec (Array, mptr)) globals
  /\ In (hr_next, Vec (Array, nptr)) globals.

Definition hr_globals_ok `{Heap} (hptr mptr nptr dptr : pointer)
    (globals : list (Ident.t * SemanticsSpec.value)) : Prop :=
     In (hr_has,  Vec (Array, hptr)) globals
  /\ In (hr_memo, Vec (Array, mptr)) globals
  /\ In (hr_next, Vec (Array, nptr)) globals
  /\ In (hr_done, Vec (Array, dptr)) globals.

(* The perfect index really is injective, which is what makes a memo hit sound. *)
Lemma hr_key_inj (K i0 i1 j0 j1 : nat) :
  i1 < K -> j1 < K -> i0 * K + i1 = j0 * K + j1 -> i0 = j0 /\ i1 = j1.
Proof.
  intros Hi Hj Heq.
  assert (i0 = j0).
  { destruct (Nat.lt_trichotomy i0 j0) as [Hlt | [Heq0 | Hgt]]; [ | exact Heq0 | ].
    - exfalso. assert ((i0 + 1) * K <= j0 * K) by (apply Nat.mul_le_mono_r; lia). nia.
    - exfalso. assert ((j0 + 1) * K <= i0 * K) by (apply Nat.mul_le_mono_r; lia). nia. }
  split; [ assumption | nia ].
Qed.

(* A node in the graph always has a readable id. *)
Lemma hr_denotes_node_id `{Heap} mine W h x v :
  (3 <= int_to_nat PArray.max_length)%nat ->
  hr_denotes mine W h x v -> exists i, hr_node_id h x i.
Proof.
  intros Hml Hd. destruct Hd as [ p i Hown Hdr | p i y0 y1 v0 v1 Hown Hdr _ _ ].
  - exists i, 0, [hr_int i]. split; [ eexists; split; [ reflexivity | exact Hdr ] | ].
    (* never [repeat constructor] against [int_to_nat max_length]: [le_S]
       applies forever.  Bound it by [Hml] first. *)
    cbn. split; [ repeat constructor | ].
    split; [ eapply Nat.le_trans; [ | exact Hml ]; repeat constructor
           | reflexivity ].
  - exists i, 1, [hr_int i; y0; y1].
    split; [ eexists; split; [ reflexivity | exact Hdr ] | ].
    cbn. split; [ repeat constructor | ].
    split; [ exact Hml | reflexivity ].
Qed.

(* [Done] is always available, so the nullary constructor needs no allocation. *)
Lemma hr_wf_done `{Heap} (HF : HeapFacts) mine K hptr mptr nptr dptr W h :
  hr_wf_world HF K hptr mptr nptr (hr_leaf dptr hptr mptr nptr) W h ->
  hr_denotes mine W h (Vec (Array, dptr)) (vConstruct mine 0 []).
Proof.
  intros Hwf.
  destruct Hwf as (nxt & flags & memo & nxtc & _ & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Hc) & _).
  destruct Hc as [Hown Hdr]. eapply hrd_done; [ exact Hown | exact Hdr ].
Qed.

Lemma hr_tag01 : int_of_nat 0 <> int_of_nat 1.
Proof.
  intros Heq.
  assert (0 = 1) by
    (eapply hr_int_of_nat_inj; [ exact hc_wb_0 | exact hc_wb_1 | exact Heq ]).
  discriminate.
Qed.

(* A stable inversion principle: [inversion]'s own naming shifts depending on
   which indices unify, which makes patterns over [hr_denotes] fragile. *)
Lemma hr_denotes_cases `{Heap} mine W h p v :
  hr_denotes mine W h (Vec (Array, p)) v ->
  (exists i, v = vConstruct mine 0 [] /\ W p = Some tt
          /\ deref h p [Block (int_of_nat 0, [hr_int i])])
  \/ (exists i y0 y1 v0 v1, v = vConstruct mine 1 [v0; v1] /\ W p = Some tt
          /\ deref h p [Block (int_of_nat 1, [hr_int i; y0; y1])]
          /\ hr_denotes mine W h y0 v0 /\ hr_denotes mine W h y1 v1).
Proof. intros Hd; inversion Hd; subst; [ left | right ]; eauto 10. Qed.

Lemma hr_denotes_shape `{Heap} mine W h y w :
  hr_denotes mine W h y w -> exists p, y = Vec (Array, p).
Proof. intros Hd; inversion Hd; subst; eexists; reflexivity. Qed.

(* A cell denotes at most one value.  This needs no invariant: the cell pins
   the tag and the children, and the children pin their values by induction. *)
Lemma hr_denotes_det `{Heap} (HF : HeapFacts) mine W h x v v' :
  hr_denotes mine W h x v -> hr_denotes mine W h x v' -> v = v'.
Proof.
  intros Hd. revert v'.
  induction Hd as [ p i Hown Hdr | p i y0 y1 v0 v1 Hown Hdr Hd0 IH0 Hd1 IH1 ];
    intros v' Hd';
    destruct (hr_denotes_cases _ _ _ _ _ Hd')
      as [ (j & -> & Hoq & Hdq) | (j & z0 & z1 & w0 & w1 & -> & Hoq & Hdq & Hq0 & Hq1) ].
  - reflexivity.
  - exfalso. pose proof (hf_deref_det _ _ _ _ Hdr Hdq) as Heq. discriminate Heq.
  - exfalso. pose proof (hf_deref_det _ _ _ _ Hdr Hdq) as Heq. discriminate Heq.
  - pose proof (hf_deref_det _ _ _ _ Hdr Hdq) as Heq.
    (* the tags are syntactically equal, so injection drops that equation *)
    injection Heq as Hi Hz0 Hz1. subst z0 z1.
    f_equal. f_equal; [ eapply IH0; exact Hq0 | f_equal; eapply IH1; exact Hq1 ].
Qed.

(* Read a denotation as the cell it is rooted at, at the id the caller names. *)
Lemma hr_denotes_cell `{Heap} (HF : HeapFacts) mine W h y w j :
  hr_denotes mine W h y w -> hr_node_id h y j ->
  exists p tag fs, y = Vec (Array, p) /\ hr_node_at W h p j tag fs.
Proof.
  intros Hdy Hjy.
  destruct (hr_denotes_shape _ _ _ _ _ Hdy) as [p ->].
  destruct (hr_denotes_cases _ _ _ _ _ Hdy)
    as [ (k & -> & Hown & Hdr)
       | (k & z0 & z1 & w0 & w1 & -> & Hown & Hdr & _ & _) ];
    [ exists p, (int_of_nat 0), [] | exists p, (int_of_nat 1), [z0; z1] ];
    (split; [ reflexivity | split; [ exact Hown | ] ];
     destruct Hjy as (t & f & (p' & Hxp & Hdp) & _ & _ & Hn0);
     injection Hxp as <-;
     pose proof (hf_deref_det _ _ _ _ Hdr Hdp) as Heq;
     injection Heq as Ht Hf; rewrite <- Hf in Hn0; cbn [nth] in Hn0;
     unfold hr_int; rewrite <- Hn0; exact Hdr).
Qed.

(* Two cells holding the same block denote the same values.  This is the step
   that lets the memo be stated over cells: the slot names *a* pair node with
   the right children, and this moves a denotation onto it. *)
Lemma hr_denotes_same_cell `{Heap} (HF : HeapFacts) mine W h p q i tag fs v :
  hr_node_at W h p i tag fs -> hr_node_at W h q i tag fs ->
  hr_denotes mine W h (Vec (Array, p)) v ->
  hr_denotes mine W h (Vec (Array, q)) v.
Proof.
  intros [Hop Hdp] [Hoq Hdq] Hd.
  destruct (hr_denotes_cases _ _ _ _ _ Hd)
    as [ (k & -> & Ho & Hdr) | (k & z0 & z1 & w0 & w1 & -> & Ho & Hdr & Hq0 & Hq1) ].
  - pose proof (hf_deref_det _ _ _ _ Hdr Hdp) as Heq.
    injection Heq as Ht Hk Hfs.
    rewrite <- Ht, <- Hfs in Hdq. unfold hr_int in Hdq. rewrite <- Hk in Hdq.
    eapply hrd_done; [ exact Hoq | exact Hdq ].
  - pose proof (hf_deref_det _ _ _ _ Hdr Hdp) as Heq.
    injection Heq as Ht Hk Hfs.
    rewrite <- Ht, <- Hfs in Hdq. unfold hr_int in Hdq. rewrite <- Hk in Hdq.
    eapply hrd_pair; [ exact Hoq | exact Hdq | exact Hq0 | exact Hq1 ].
Qed.

(* An id below [K] determines the value.  This is what makes a memo hit sound:
   the invariant says the id pins the *cell*, and a cell pins its value. *)
Lemma hr_same_id `{Heap} (HF : HeapFacts) mine K hptr mptr nptr Leaf W h :
  hr_wf_world HF K hptr mptr nptr Leaf W h ->
  forall x x' v v' i, i < K ->
    hr_denotes mine W h x v -> hr_denotes mine W h x' v' ->
    hr_node_id h x i -> hr_node_id h x' i -> v = v'.
Proof.
  intros Hwf.
  destruct Hwf as (nxt & flags & memo & nxtc & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hdet & _).
  intros x x' v v' i HiK Hd Hd' Hi Hi'.
  pose proof (hr_denotes_cell HF mine W h) as Hcell.
  destruct (Hcell _ _ _ Hd Hi) as (p & tag & fs & -> & Hcp).
  destruct (Hcell _ _ _ Hd' Hi') as (q & tag' & fs' & -> & Hcq).
  destruct (Hdet _ _ _ _ _ _ _ HiK Hcp Hcq) as [<- <-].
  (* the two cells hold the same block, so the second denotation transfers *)
  assert (Hd'p : hr_denotes mine W h (Vec (Array, p)) v').
  { destruct Hcp as [Hop Hdp]. destruct Hcq as [Hoq Hdq].
    destruct (hr_denotes_cases _ _ _ _ _ Hd')
      as [ (j & -> & Hoq' & Hdq') | (j & z0 & z1 & w0 & w1 & -> & Hoq' & Hdq' & Hq0 & Hq1) ].
    - pose proof (hf_deref_det _ _ _ _ Hdq' Hdq) as Heq.
      injection Heq as Ht Hj Hfs.
      eapply hrd_done; [ exact Hop | ].
      rewrite Ht. rewrite <- Hfs in Hdp. exact Hdp.
    - pose proof (hf_deref_det _ _ _ _ Hdq' Hdq) as Heq.
      injection Heq as Ht Hj Hfs.
      eapply hrd_pair; [ exact Hop | | exact Hq0 | exact Hq1 ].
      rewrite Ht. rewrite <- Hfs in Hdp. exact Hdp. }
  eapply hr_denotes_det; [ exact HF | exact Hd | exact Hd'p ].
Qed.

Section hr_correct.
  Context `{Heap}.
  Context (HF : HeapFacts).
  Variable mine : Kernames.inductive.
  Variable K : nat.
  Variable hptr mptr nptr dptr : pointer.
  Variable Leaf : world hr_backend -> heap -> Prop.
  Variable Sigma : EAst.global_declarations.
  Variable num_args : list nat.
  Variable inner_uci : Kernames.inductive -> list nat -> nat -> constr_impl.
  Variable inner_uei : Kernames.inductive -> list nat -> elim_impl.
  Variable inner_upi : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl.
  Variable inv : world hr_backend -> heap -> EWcbvEvalNamed.value ->
                 SemanticsSpec.value -> Prop.

  Hypothesis Hlk : lookup_constructor_args Sigma mine = Some num_args.
  Hypothesis Hinv_mine :
    forall W h x v, inv W h v x <-> hr_denotes mine W h x v.
  Hypothesis Hml : (3 <= int_to_nat PArray.max_length)%nat.

  Local Notation UCI := (hr_uci K mine inner_uci).
  Local Notation UEI := (hr_uei mine inner_uei).
  Local Notation UPI := (hr_upi mine inner_upi).
  Local Notation VR := (val_rel Sigma UCI UEI UPI hr_backend hr_vbackend inv).
  Local Notation WP := (wpres Sigma UCI UEI UPI hr_backend hr_vbackend inv).
  Local Notation WF :=
    (hr_wf_world HF K hptr mptr nptr (hr_leaf dptr hptr mptr nptr)).

  Lemma hr_backend_dec : forall k1 k2 : hr_backend, {k1 = k2} + {k1 <> k2}.
  Proof. intros [] []. now left. Qed.

  (* Only owned cells matter, and an allocation leaves them alone, so every
     step this layer takes is a [wpres] step. *)
  Lemma hr_wpres_of_wlek W h W' h' : wlek tt W h W' h' -> WP W h W' h'.
  Proof.
    intros Hw. eapply wpres_step with (k := tt).
    - exact hr_backend_dec.
    - exact (proj1 Hw).
    - intros k0 Hne. destruct k0. congruence.
    - intros i m args x _ Hi W2 h2 H2. apply Hi. eapply wlek_trans; eassumption.
    - intros i na m args x _ Hh W2 h2 H2. apply Hh. eapply wlek_trans; eassumption.
  Qed.

  Lemma hr_inv_denotes W h x v : hr_denotes mine W h x v -> inv W h v x.
  Proof. intros Hd. apply Hinv_mine. exact Hd. Qed.

  Lemma hr_vr W h x v : hr_denotes mine W h x v -> VR W h v x.
  Proof.
    intros Hd. eapply hr_val_rel;
      [ exact Hlk | intros; now apply hr_inv_denotes | exact Hml | exact Hd
      | apply wlek_refl ].
  Qed.

  (* [Done] allocates nothing: it is the pre-interned global node. *)
  Lemma hr_uci_correct_done globals locals (args : list EWcbvEvalNamed.value)
      es W h Wn hn xs cn :
    hr_globals_ok hptr mptr nptr dptr globals ->
    nth_error num_args 0 = Some cn ->
    cn = 0%nat ->
    (List.length args <= cn)%nat ->
    Forall2_acc (SemanticsSpec.eval globals locals) h es hn xs ->
    WP W h Wn hn ->
    WF Wn hn ->
    Forall2 (VR Wn hn) args xs ->
    exists W' h' x,
      SemanticsSpec.eval globals locals h (hr_constr K 0 es) h' x /\
      WP Wn hn W' h' /\ WF W' h' /\ VR W' h' (vConstruct mine 0 args) x.
  Proof.
    intros (Hh & Hm & Hn & Hdn) Hcn -> Hlen Hacc Hwp Hwf Hrel.
    (* arity 0 forces the argument list, hence the emitted code, to be empty *)
    destruct args as [ | a args ]; [ | cbn in Hlen; lia ].
    inversion Hrel; subst.
    destruct es as [ | e es ]; [ | inversion Hacc; subst; inversion H6 ].
    inversion Hacc; subst.
    exists Wn, hn, (Vec (Array, dptr)).
    split; [ | split; [ apply wpres_refl | split; [ exact Hwf | ] ] ].
    - cbn. unfold hr_constr_done. econstructor. exact Hdn.
    - apply hr_vr. eapply hr_wf_done. exact Hwf.
  Qed.
End hr_correct.






(** ** Entering the constructor, and the range guard *)

Lemma hr_id_eval `{Heap} (globals : list (Ident.t * SemanticsSpec.value))
    (locals : Malfunction.Ident.Map.t) (h : heap) (e : Malfunction.t)
    (x : SemanticsSpec.value) (i : nat) :
  SemanticsSpec.eval globals locals h e h x ->
  hr_node_id h x i ->
  SemanticsSpec.eval globals locals h (hr_fld 0 e) h (value_Int (Int, Z.of_nat i)).
Proof.
  intros Hv (t0 & f0 & Hn & Hl & Hm & Hi). rewrite <- Hi.
  eapply hr_fld_eval; [ exact Hv | exact Hn | exact Hl | exact Hm | exact hc_wb_0 ].
Qed.

Section hr_enter.
  Context `{Heap}.
  Variable globals : list (Ident.t * SemanticsSpec.value).

  (* Binding by application: both arguments run under the caller's locals. *)
  Lemma hr_enter (locals : Malfunction.Ident.Map.t) (h0 h1 h hz : heap)
      (K : nat) (e0 e1 : Malfunction.t) (x0 x1 v : SemanticsSpec.value) :
    SemanticsSpec.eval globals locals h0 e0 h1 x0 ->
    SemanticsSpec.eval globals locals h1 e1 h x1 ->
    SemanticsSpec.eval globals
      (Malfunction.Ident.Map.add hr_x1 x1 (Malfunction.Ident.Map.add hr_x0 x0 locals))
      h (hr_pair_body K) hz v ->
    SemanticsSpec.eval globals locals h0 (hr_constr_pair K e0 e1) hz v.
  Proof.
    intros He0 He1 Hb. unfold hr_constr_pair.
    eapply eval_app. eapply eval_app_sing; [ | exact He1 | exact Hb ].
    eapply eval_app_sing; [ | exact He0 | eapply eval_lambda_sing ].
    eapply eval_lambda. cbn; lia.
  Qed.

  (* The guard picks a branch by comparing each id against [K]. *)
  Lemma hr_body_step (locals : Malfunction.Ident.Map.t) (h hz : heap)
      (K a b : nat) (x0 x1 v : SemanticsSpec.value) :
    Malfunction.Ident.Map.find hr_x0 locals = x0 ->
    Malfunction.Ident.Map.find hr_x1 locals = x1 ->
    hr_node_id h x0 a -> hr_node_id h x1 b ->
    (Z.of_nat K < Malfunction.Int63.wB)%Z ->
    (if andb (Nat.ltb a K) (Nat.ltb b K)
     then SemanticsSpec.eval globals locals h (hr_pair_memo K) hz v
     else SemanticsSpec.eval globals locals h (hr_alloc_plain K 1) hz v) ->
    SemanticsSpec.eval globals locals h (hr_pair_body K) hz v.
  Proof.
    intros He0 He1 Hn0 Hn1 HKwb Hpath. unfold hr_pair_body.
    assert (Hx0 : SemanticsSpec.eval globals locals h (Mvar hr_x0) h x0)
      by (eapply eval_Mvar; symmetry; exact He0).
    assert (Hx1 : SemanticsSpec.eval globals locals h (Mvar hr_x1) h x1)
      by (eapply eval_Mvar; symmetry; exact He1).
    destruct (Nat.ltb_spec a K) as [Ha | Ha]; cbn in Hpath.
    - (* first id in range: descend into the second test *)
      eapply eval_switch.
      + eapply hr_lt_true;
          [ eapply hr_id_eval; [ exact Hx0 | exact Hn0 ]
          | eapply hr_num_eval; exact HKwb | exact Ha ].
      + cbn [find_match List.existsb cond hc_at].
        rewrite (to_Z_int_of_nat 0 hc_wb_0), (to_Z_int_of_nat 1 hc_wb_1).
        cbn. reflexivity.
      + destruct (Nat.ltb_spec b K) as [Hb | Hb]; cbn in Hpath.
        * eapply eval_switch.
          -- eapply hr_lt_true;
               [ eapply hr_id_eval; [ exact Hx1 | exact Hn1 ]
               | eapply hr_num_eval; exact HKwb | exact Hb ].
          -- cbn [find_match List.existsb cond hc_at].
             rewrite (to_Z_int_of_nat 0 hc_wb_0), (to_Z_int_of_nat 1 hc_wb_1).
             cbn. reflexivity.
          -- exact Hpath.
        * eapply eval_switch.
          -- eapply hr_lt_false;
               [ eapply hr_id_eval; [ exact Hx1 | exact Hn1 ]
               | eapply hr_num_eval; exact HKwb | exact Hb ].
          -- cbn [find_match List.existsb cond hc_at].
             rewrite (to_Z_int_of_nat 0 hc_wb_0). cbn. reflexivity.
          -- exact Hpath.
    - (* first id out of range: no memo at all *)
      eapply eval_switch.
      + eapply hr_lt_false;
          [ eapply hr_id_eval; [ exact Hx0 | exact Hn0 ]
          | eapply hr_num_eval; exact HKwb | exact Ha ].
      + cbn [find_match List.existsb cond hc_at].
        rewrite (to_Z_int_of_nat 0 hc_wb_0). cbn. reflexivity.
      + exact Hpath.
  Qed.
End hr_enter.

(** ** Extending the world with a freshly allocated node *)

Definition hr_own `{Heap} (HF : HeapFacts) (W : world hr_backend)
    (p : pointer) : world hr_backend :=
  fun q => if hf_ptr_dec q p then Some tt else W q.

Lemma hr_own_here `{Heap} (HF : HeapFacts) W p : hr_own HF W p p = Some tt.
Proof. unfold hr_own. destruct (hf_ptr_dec p p); congruence. Qed.

Lemma hr_own_other `{Heap} (HF : HeapFacts) W p q :
  q <> p -> hr_own HF W p q = W q.
Proof. intros Hne. unfold hr_own. destruct (hf_ptr_dec q p); congruence. Qed.

Lemma hr_own_wext `{Heap} (HF : HeapFacts) W p :
  W p = None -> wext W (hr_own HF W p).
Proof.
  intros Hp q k Hq. unfold hr_own.
  destruct (hf_ptr_dec q p) as [-> | Hne]; congruence.
Qed.

(* An old owned cell is untouched by allocating [cptr] and writing the tables. *)
Lemma hr_own_inv `{Heap} (HF : HeapFacts) W p q :
  hr_own HF W p q = Some tt -> q = p \/ W q = Some tt.
Proof.
  unfold hr_own. destruct (hf_ptr_dec q p) as [-> | Hne]; [ now left | now right ].
Qed.

(* It survives an allocation: the [Done] cell is owned, hence not the fresh
   pointer, and it is none of the three memo tables. *)
Lemma hr_leaf_step `{Heap} (HF : HeapFacts) dptr hptr mptr nptr :
  forall (W : world hr_backend) (h h' : heap) (c : pointer),
    W c = None -> ~ hf_alloc h c ->
    W hptr = None -> W mptr = None -> W nptr = None ->
    (forall q, hf_alloc h q -> hf_alloc h' q) ->
    (forall p ws, p <> c -> p <> hptr -> p <> mptr -> p <> nptr ->
       deref h p ws -> deref h' p ws) ->
    hr_leaf dptr hptr mptr nptr W h ->
    hr_leaf dptr hptr mptr nptr (hr_own HF W c) h'.
Proof.
  intros W h h' c Hc Hnew Hoh Hom Hon Halloc Hkeep (H1 & H2 & H3 & Ho & Hd).
  assert (Hdc : dptr <> c) by (intros ->; congruence).
  repeat split; try assumption.
  - rewrite hr_own_other by exact Hdc. exact Ho.
  - apply Hkeep; assumption.
Qed.

(** ** Re-establishing the invariant after an allocation

    The two table conjuncts are passed through -- they are what the two callers
    differ on -- so this lemma does only the interesting part: that the fresh
    cell cannot collide with an old one.

    It covers both allocation paths.  The memoised one takes [nid] to be the old
    frontier and moves the frontier to [nid + 1]; the un-memoised one takes
    [nid = K] and leaves the frontier alone. *)

Section hr_step.
  Context `{Heap}.
  Context (HF : HeapFacts).
  Variable K : nat.
  Variable hptr mptr nptr dptr : pointer.
  Variable Leaf : world hr_backend -> heap -> Prop.

  Local Notation WF := (hr_wf_world HF K hptr mptr nptr Leaf).
  Local Notation OWN W cptr := (hr_own HF W cptr).

  Lemma hr_wf_step (W : world hr_backend) (h hE : heap) (cptr : pointer)
      (nid nxt' tag : nat) (nfs : list SemanticsSpec.value)
      (flags' memo' : list SemanticsSpec.value) :
    WF W h ->
    (* the frontier moves forward but never past [K] *)
    (forall nxt, deref h nptr [hr_int nxt] -> nxt <= nxt' /\ (nid < K -> nxt <= nid)) ->
    nxt' <= K ->
    (nid < nxt' \/ nid = K) ->
    W cptr = None ->
    cptr <> hptr -> cptr <> mptr -> cptr <> nptr ->
    hf_alloc hE cptr ->
    (forall q, hf_alloc h q -> hf_alloc hE q) ->
    (forall p ws, W p = Some tt -> deref h p ws -> deref hE p ws) ->
    deref hE cptr [Block (int_of_nat tag, hr_int nid :: nfs)] ->
    deref hE hptr flags' -> List.length flags' = K * K ->
    deref hE mptr memo'  -> List.length memo'  = K * K ->
    deref hE nptr [hr_int nxt'] ->
    (forall key, key < K * K -> hr_slot flags' key = hr_int 1 ->
       exists i0 i1 p0 p1 q j t0 f0 t1 f1,
            hr_node_at (OWN W cptr) hE p0 i0 t0 f0
         /\ hr_node_at (OWN W cptr) hE p1 i1 t1 f1
         /\ i0 < K /\ i1 < K /\ key = i0 * K + i1
         /\ hr_slot memo' key = Vec (Array, q)
         /\ hr_node_at (OWN W cptr) hE q j (int_of_nat 1)
              [Vec (Array, p0); Vec (Array, p1)]) ->
    (forall key, key < K * K ->
       hr_slot flags' key = hr_int 0 \/ hr_slot flags' key = hr_int 1) ->
    (* the layer's own data, re-established by the caller *)
    Leaf (OWN W cptr) hE ->
    WF (OWN W cptr) hE.
  Proof.
    intros Hwf Hfront HnxK' Hnid Hfree Hch Hcm Hcn Hacpt Halloc Hfwd Hdc
           Hdh' Llh' Hdm' Llm' Hdn' Hmemo' Hflg' HLeafE.
    destruct Hwf as (nxt & flags & memo & nxtc & Hhn & Hmn & Hnn & Hhm & Hhp & Hmp & Hah & Ham & Han & Hdh & Llh & Hdm & Llm & Hdn & Lln & Hn0 & HnxK & HLeaf & Hdet & Hlt & Hmemo & Hflg & Hoal & Hder).
    (* the frontier the invariant knows is the one the caller bounded *)
    assert (Hnxtc : nxtc = [hr_int nxt]).
    { destruct nxtc as [ | a [ | b l ] ]; cbn in Lln; try discriminate.
      cbn in Hn0. now rewrite Hn0. }
    subst nxtc.
    destruct (Hfront nxt Hdn) as [Hmono Hge].
    (* an owned cell at the new world is either the fresh one or an old one,
       and an old one still reads the same *)
    assert (Hback : forall p ws, OWN W cptr p = Some tt -> p <> cptr ->
                      deref hE p ws -> W p = Some tt /\ deref h p ws).
    { intros p ws Hown Hne Hd.
      rewrite hr_own_other in Hown by exact Hne.
      destruct (Hder _ Hown) as [ws0 Hd0].
      pose proof (Hfwd _ _ Hown Hd0) as Hd0'.
      pose proof (hf_deref_det _ _ _ _ Hd Hd0') as <-.
      split; [ exact Hown | exact Hd0 ]. }
    (* the fresh cell's id *)
    assert (Hcid : forall i t f, hr_node_at (OWN W cptr) hE cptr i t f -> i = nid).
    { intros i t f [_ Hd].
      pose proof (hf_deref_det _ _ _ _ Hd Hdc) as Heq.
      injection Heq as Ht Hi Hfs. now apply Nat2Z.inj in Hi. }
    exists nxt', flags', memo', [hr_int nxt'].
    repeat apply conj.
    - rewrite hr_own_other by (intros ->; congruence). exact Hhn.
    - rewrite hr_own_other by (intros ->; congruence). exact Hmn.
    - rewrite hr_own_other by (intros ->; congruence). exact Hnn.
    - exact Hhm.
    - exact Hhp.
    - exact Hmp.
    - now apply Halloc.
    - now apply Halloc.
    - now apply Halloc.
    - exact Hdh'.
    - exact Llh'.
    - exact Hdm'.
    - exact Llm'.
    - exact Hdn'.
    - reflexivity.
    - reflexivity.
    - exact HnxK'.
    - exact HLeafE.
    - (* ids below [K] still determine cells *)
      intros p q i tag0 fs tag0' fs' HiK Hcp Hcq.
      destruct Hcp as [Hop Hdp]. destruct Hcq as [Hoq Hdq].
      destruct (hf_ptr_dec p cptr) as [-> | Hpne];
        destruct (hf_ptr_dec q cptr) as [-> | Hqne].
      + pose proof (hf_deref_det _ _ _ _ Hdp Hdq) as Heq.
        injection Heq as Ht Hf. split; [ exact Ht | exact Hf ].
      + exfalso.
        pose proof (Hcid _ _ _ (conj Hop Hdp)) as ->.
        destruct (Hback _ _ Hoq Hqne Hdq) as [Hoq' Hdq'].
        destruct (Hlt q nid tag0' fs' (conj Hoq' Hdq')) as [Hq1 | Hq2];
          [ specialize (Hge HiK); lia | lia ].
      + exfalso.
        pose proof (Hcid _ _ _ (conj Hoq Hdq)) as ->.
        destruct (Hback _ _ Hop Hpne Hdp) as [Hop' Hdp'].
        destruct (Hlt p nid tag0 fs (conj Hop' Hdp')) as [Hq1 | Hq2];
          [ specialize (Hge HiK); lia | lia ].
      + destruct (Hback _ _ Hop Hpne Hdp) as [Hop' Hdp'].
        destruct (Hback _ _ Hoq Hqne Hdq) as [Hoq' Hdq'].
        exact (Hdet p q i tag0 fs tag0' fs' HiK (conj Hop' Hdp') (conj Hoq' Hdq')).
    - (* ids are interned or the sentinel *)
      intros p i tag0 fs Hcp.
      destruct Hcp as [Hop Hdp].
      destruct (hf_ptr_dec p cptr) as [-> | Hpne].
      + pose proof (Hcid _ _ _ (conj Hop Hdp)) as ->. exact Hnid.
      + destruct (Hback _ _ Hop Hpne Hdp) as [Hop' Hdp'].
        destruct (Hlt p i tag0 fs (conj Hop' Hdp')) as [Hq1 | Hq2];
          [ left; lia | now right ].
    - exact Hmemo'.
    - exact Hflg'.
    - intros p Hop.
      destruct (hf_ptr_dec p cptr) as [-> | Hpne]; [ exact Hacpt | ].
      rewrite hr_own_other in Hop by exact Hpne. now apply Halloc, Hoal.
    - intros p Hop.
      destruct (hf_ptr_dec p cptr) as [-> | Hpne]; [ now eexists | ].
      rewrite hr_own_other in Hop by exact Hpne.
      destruct (Hder _ Hop) as [ws Hws]. exists ws. now apply Hfwd.
  Qed.
End hr_step.

(** ** Shape lemmas for the two-argument case

    [inversion] on [Forall2] / [Forall2_acc] names things unpredictably, so pin
    the shape once and use it. *)

Lemma Forall2_pair {A B} (R : A -> B -> Prop) a0 a1 bs :
  Forall2 R [a0; a1] bs -> exists b0 b1, bs = [b0; b1] /\ R a0 b0 /\ R a1 b1.
Proof.
  intros HF. inversion HF as [ | x0 y0 l0 l0' H0 HF1 ]; subst.
  inversion HF1 as [ | x1 y1 l1 l1' H1 HF2 ]; subst.
  inversion HF2; subst. exists y0, y1. now repeat split.
Qed.

Lemma Forall2_acc_pair {X A B} (R : X -> A -> X -> B -> Prop) x es z b0 b1 :
  Forall2_acc R x es z [b0; b1] ->
  exists e0 e1 y, es = [e0; e1] /\ R x e0 y b0 /\ R y e1 z b1.
Proof.
  intros HF. inversion HF as [ | x0 y0 z0 a0 c0 l0 l0' H0 HF1 ]; subst.
  inversion HF1 as [ | x1 y1 z1 a1 c1 l1 l1' H1 HF2 ]; subst.
  inversion HF2; subst. exists a0, a1, y0. now repeat split.
Qed.

(** ** Allocating an un-memoised node, at the level of worlds *)

Lemma hr_node_at_mono `{Heap} (HF : HeapFacts) W h W' h' p i t f :
  wlek tt W h W' h' -> hr_node_at W h p i t f -> hr_node_at W' h' p i t f.
Proof. intros [Hx Hp] [Ho Hd]. split; [ now apply Hx | now apply Hp ]. Qed.

Section hr_plain_world.
  Context `{Heap}.
  Context (HF : HeapFacts).
  Variable K : nat.
  Variable hptr mptr nptr dptr : pointer.
  Variable Leaf : world hr_backend -> heap -> Prop.

  Local Notation WF := (hr_wf_world HF K hptr mptr nptr Leaf).

  (* The layer's own data survives an allocation that writes only the fresh
     cell and the three memo tables.  Stage 2's [Done] node and stage 3's leaf
     table both satisfy this. *)
  Hypothesis Leaf_step :
    forall (W : world hr_backend) (h h' : heap) (c : pointer),
      W c = None -> ~ hf_alloc h c ->
      W hptr = None -> W mptr = None -> W nptr = None ->
      (forall q, hf_alloc h q -> hf_alloc h' q) ->
      (forall p ws, p <> c -> p <> hptr -> p <> mptr -> p <> nptr ->
         deref h p ws -> deref h' p ws) ->
      Leaf W h -> Leaf (hr_own HF W c) h'.

  Hypothesis Hroom : forall h : heapGen SemanticsSpec.value, hf_room h.

  Lemma hr_plain_world (Wn : world hr_backend) (hn : heap)
      (y0 y1 : SemanticsSpec.value) :
    WF Wn hn ->
    exists cptr hA hB,
      fresh hn cptr hA /\
      update hA cptr [Block (int_of_nat 1, [hr_int K; y0; y1])] hB /\
      wlek tt Wn hn (hr_own HF Wn cptr) hB /\
      WF (hr_own HF Wn cptr) hB /\
      hr_node_at (hr_own HF Wn cptr) hB cptr K (int_of_nat 1) [y0; y1].
  Proof.
    intros Hwf.
    pose proof Hwf as Hwf0.
    destruct Hwf as (nxt & flags & memo & nxtc & Hhn & Hmn & Hnn & Hhm & Hhp & Hmp & Hah & Ham & Han & Hdh & Llh & Hdm & Llm & Hdn & Lln & Hn0 & HnxK & HLeaf & Hdet & Hlt & Hmemo & Hflg & Hoal & Hder).
    destruct (hf_fresh_exists hn (Hroom hn)) as (cptr & hA & Hfr).
    destruct (hf_update_exists hA cptr
                [Block (int_of_nat 1, [hr_int K; y0; y1])]) as (hB & HuB).
    pose proof (hf_fresh_new _ _ _ Hfr) as Hnew.
    (* a fresh cell is owned by nobody and is none of the tables *)
    assert (Hfree : Wn cptr = None).
    { destruct (Wn cptr) as [ [] | ] eqn:E; [ | reflexivity ].
      exfalso. exact (Hnew (Hoal _ E)). }
    assert (Hch : cptr <> hptr) by (intros ->; exact (Hnew Hah)).
    assert (Hcm : cptr <> mptr) by (intros ->; exact (Hnew Ham)).
    assert (Hcn : cptr <> nptr) by (intros ->; exact (Hnew Han)).
    (* every cell but the fresh one reads the same; owned or not *)
    assert (Htbl : forall p ws, p <> cptr -> deref hn p ws -> deref hB p ws).
    { intros p ws Hne Hdp.
      eapply hf_update_other; [ exact HuB | exact Hne | ].
      eapply hf_fresh_deref; eauto. }
    assert (Hfwd : forall p ws, Wn p = Some tt -> deref hn p ws -> deref hB p ws).
    { intros p ws Hop Hdp. apply Htbl; [ | exact Hdp ].
      intros ->. exact (Hnew (Hoal _ Hop)). }
    assert (Halloc : forall q, hf_alloc hn q -> hf_alloc hB q).
    { intros q Hq. eapply hf_update_alloc'; [ exact HuB | ].
      eapply hf_fresh_alloc; eauto. }
    assert (Hwlek : wlek tt Wn hn (hr_own HF Wn cptr) hB).
    { split; [ now apply hr_own_wext | exact Hfwd ]. }
    exists cptr, hA, hB.
    split; [ exact Hfr | split; [ exact HuB | split; [ exact Hwlek | split ] ] ].
    - (* the invariant, with the sentinel id and an unmoved frontier *)
      eapply (hr_wf_step HF K hptr mptr nptr Leaf Wn hn hB cptr K nxt 1
                [y0; y1] flags memo).
      + exact Hwf0.
      + intros nxt0 Hd.
        destruct nxtc as [ | a [ | b l ] ]; cbn in Lln; try discriminate.
        pose proof (hf_deref_det _ _ _ _ Hdn Hd) as Heq.
        injection Heq as Ha. cbn in Hn0. rewrite Hn0 in Ha.
        unfold hr_int in Ha. injection Ha as Hz. apply Nat2Z.inj in Hz.
        subst nxt0. split; [ lia | intros Hbad; lia ].
      + exact HnxK.
      + now right.
      + exact Hfree.
      + exact Hch.
      + exact Hcm.
      + exact Hcn.
      + eapply hf_update_alloc; exact HuB.
      + exact Halloc.
      + exact Hfwd.
      + eapply hf_update_same; exact HuB.
      + apply Htbl; [ congruence | exact Hdh ].
      + exact Llh.
      + apply Htbl; [ congruence | exact Hdm ].
      + exact Llm.
      + destruct nxtc as [ | a [ | b l ] ]; cbn in Lln; try discriminate.
        cbn in Hn0. rewrite <- Hn0. apply Htbl; [ congruence | exact Hdn ].
      + (* the memo still holds what it held; all of it is cell-level now *)
        intros key Hkey Hset.
        destruct (Hmemo key Hkey Hset)
          as (j0 & j1 & p0 & p1 & q & j & t0 & f0 & t1 & f1 &
              Hc0 & Hc1 & Hj0 & Hj1 & Hk & Hslot & Hcq).
        exists j0, j1, p0, p1, q, j, t0, f0, t1, f1.
        split; [ eapply hr_node_at_mono; [ exact HF | exact Hwlek | exact Hc0 ] | ].
        split; [ eapply hr_node_at_mono; [ exact HF | exact Hwlek | exact Hc1 ] | ].
        split; [ exact Hj0 | ]. split; [ exact Hj1 | ]. split; [ exact Hk | ].
        split; [ exact Hslot | ].
        eapply hr_node_at_mono; [ exact HF | exact Hwlek | exact Hcq ].
      + exact Hflg.
      + eapply Leaf_step;
          [ exact Hfree | exact Hnew | exact Hhn | exact Hmn | exact Hnn
          | exact Halloc | | exact HLeaf ].
        intros p ws H1 _ _ _ Hd. now apply Htbl.
    - split; [ apply hr_own_here | eapply hf_update_same; exact HuB ].
  Qed.
End hr_plain_world.

(** ** Interning a node, at the level of worlds

    Same allocation as [hr_plain_world], plus the two table writes and the
    counter bump -- so the memo conjunct has to be re-proved for the slot that
    just changed as well as carried for the ones that did not. *)

Section hr_intern_world.
  Context `{Heap}.
  Context (HF : HeapFacts).
  Variable K : nat.
  Variable hptr mptr nptr dptr : pointer.
  Variable Leaf : world hr_backend -> heap -> Prop.

  Local Notation WF := (hr_wf_world HF K hptr mptr nptr Leaf).

  (* The layer's own data survives an allocation that writes only the fresh
     cell and the three memo tables.  Stage 2's [Done] node and stage 3's leaf
     table both satisfy this. *)
  Hypothesis Leaf_step :
    forall (W : world hr_backend) (h h' : heap) (c : pointer),
      W c = None -> ~ hf_alloc h c ->
      W hptr = None -> W mptr = None -> W nptr = None ->
      (forall q, hf_alloc h q -> hf_alloc h' q) ->
      (forall p ws, p <> c -> p <> hptr -> p <> mptr -> p <> nptr ->
         deref h p ws -> deref h' p ws) ->
      Leaf W h -> Leaf (hr_own HF W c) h'.

  Lemma hr_intern_world (Wn : world hr_backend) (hn : heap)
      (p0 p1 : pointer) (i0 i1 nid : nat)
      (t0 t1 : Malfunction.Int63.int) (f0 f1 : list SemanticsSpec.value)
      (flags memo nxtc : list SemanticsSpec.value)
      (cptr : pointer) (hA hB hC hD hE : heap) :
    WF Wn hn ->
    hr_node_at Wn hn p0 i0 t0 f0 -> hr_node_at Wn hn p1 i1 t1 f1 ->
    i0 < K -> i1 < K -> nid < K ->
    deref hn hptr flags -> deref hn mptr memo -> deref hn nptr nxtc ->
    nth 0 nxtc (fail "") = hr_int nid ->
    fresh hn cptr hA ->
    update hA cptr
      [Block (int_of_nat 1, [hr_int nid; Vec (Array, p0); Vec (Array, p1)])] hB ->
    update hB mptr (List.set memo (i0 * K + i1) (Vec (Array, cptr))) hC ->
    update hC hptr (List.set flags (i0 * K + i1) (hr_int 1)) hD ->
    update hD nptr (List.set nxtc 0 (hr_int (nid + 1))) hE ->
    wlek tt Wn hn (hr_own HF Wn cptr) hE
    /\ WF (hr_own HF Wn cptr) hE
    /\ hr_node_at (hr_own HF Wn cptr) hE cptr nid (int_of_nat 1)
         [Vec (Array, p0); Vec (Array, p1)].
  Proof.
    intros Hwf Hc0 Hc1 Hi0K Hi1K HnidK Hdh Hdm Hdn Hnxt
           Hfr HuA HuB HuC HuD.
    pose proof Hwf as Hwf0.
    destruct Hwf as (nxt & flags0 & memo0 & nxtc0 & Hhn & Hmn & Hnn & Hhm & Hhp & Hmp & Hah & Ham & Han & Hdh0 & Llh & Hdm0 & Llm & Hdn0 & Lln & Hn0 & HnxK & HLeaf & Hdet & Hlt & Hmemo & Hflg & Hoal & Hder).
    pose proof (hf_deref_det _ _ _ _ Hdh0 Hdh) as ->.
    pose proof (hf_deref_det _ _ _ _ Hdm0 Hdm) as ->.
    pose proof (hf_deref_det _ _ _ _ Hdn0 Hdn) as ->.
    assert (Hnxtnid : nxt = nid).
    { rewrite Hn0 in Hnxt. unfold hr_int in Hnxt.
      injection Hnxt as Hz. now apply Nat2Z.inj. }
    subst nxt.
    set (key := i0 * K + i1).
    assert (HkeyKK : key < K * K) by (unfold key; clear - Hi0K Hi1K; nia).
    pose proof (hf_fresh_new _ _ _ Hfr) as Hnew.
    assert (Hfree : Wn cptr = None).
    { destruct (Wn cptr) as [ [] | ] eqn:E; [ | reflexivity ].
      exfalso. exact (Hnew (Hoal _ E)). }
    assert (Hch : cptr <> hptr) by (intros ->; exact (Hnew Hah)).
    assert (Hcm : cptr <> mptr) by (intros ->; exact (Hnew Ham)).
    assert (Hcn : cptr <> nptr) by (intros ->; exact (Hnew Han)).
    assert (Hkeep : forall p ws, p <> cptr -> p <> mptr -> p <> hptr -> p <> nptr ->
                      deref hn p ws -> deref hE p ws).
    { intros p ws H1 H2 H3 H4 Hdp.
      eapply hf_update_other; [ exact HuD | exact H4 | ].
      eapply hf_update_other; [ exact HuC | exact H3 | ].
      eapply hf_update_other; [ exact HuB | exact H2 | ].
      eapply hf_update_other; [ exact HuA | exact H1 | ].
      eapply hf_fresh_deref; eauto. }
    assert (Hfwd : forall p ws, Wn p = Some tt -> deref hn p ws -> deref hE p ws).
    { intros p ws Hop Hdp. apply Hkeep; try assumption;
        intros ->; congruence || exact (Hnew (Hoal _ Hop)). }
    assert (Halloc : forall q, hf_alloc hn q -> hf_alloc hE q).
    { intros q Hq. eapply hf_update_alloc'; [ exact HuD | ].
      eapply hf_update_alloc'; [ exact HuC | ].
      eapply hf_update_alloc'; [ exact HuB | ].
      eapply hf_update_alloc'; [ exact HuA | ].
      eapply hf_fresh_alloc; eauto. }
    assert (Hwlek : wlek tt Wn hn (hr_own HF Wn cptr) hE).
    { split; [ now apply hr_own_wext | exact Hfwd ]. }
    assert (HdhE : deref hE hptr (List.set flags key (hr_int 1))).
    { eapply hf_update_other; [ exact HuD | congruence | ].
      eapply hf_update_same; exact HuC. }
    assert (HdmE : deref hE mptr (List.set memo key (Vec (Array, cptr)))).
    { eapply hf_update_other; [ exact HuD | congruence | ].
      eapply hf_update_other; [ exact HuC | congruence | ].
      eapply hf_update_same; exact HuB. }
    assert (HdnE : deref hE nptr (List.set nxtc 0 (hr_int (nid + 1)))).
    { eapply hf_update_same; exact HuD. }
    assert (Hnxtc1 : List.set nxtc 0 (hr_int (nid + 1)) = [hr_int (nid + 1)]).
    { destruct nxtc as [ | a [ | b l ] ]; cbn in Lln; try discriminate. reflexivity. }
    rewrite Hnxtc1 in HdnE.
    assert (Hcnew : hr_node_at (hr_own HF Wn cptr) hE cptr nid (int_of_nat 1)
                      [Vec (Array, p0); Vec (Array, p1)]).
    { split; [ apply hr_own_here | ].
      eapply hf_update_other; [ exact HuD | congruence | ].
      eapply hf_update_other; [ exact HuC | congruence | ].
      eapply hf_update_other; [ exact HuB | congruence | ].
      eapply hf_update_same; exact HuA. }
    split; [ exact Hwlek | split; [ | exact Hcnew ] ].
    eapply (hr_wf_step HF K hptr mptr nptr Leaf Wn hn hE cptr nid (nid + 1) 1
              [Vec (Array, p0); Vec (Array, p1)]
              (List.set flags key (hr_int 1))
              (List.set memo key (Vec (Array, cptr)))).
    - exact Hwf0.
    - intros nxt0 Hd.
      destruct nxtc as [ | a [ | b l ] ]; cbn in Lln; try discriminate.
      pose proof (hf_deref_det _ _ _ _ Hdn Hd) as Heq.
      injection Heq as Ha. cbn in Hn0. rewrite Hn0 in Ha.
      unfold hr_int in Ha. injection Ha as Hz. apply Nat2Z.inj in Hz.
      subst nxt0. split; [ clear - HnidK; lia | intros _; clear - HnidK; lia ].
    - clear - HnidK; lia.
    - left; clear - HnidK; lia.
    - exact Hfree.
    - exact Hch.
    - exact Hcm.
    - exact Hcn.
    - eapply hf_update_alloc'; [ exact HuD | ].
      eapply hf_update_alloc'; [ exact HuC | ].
      eapply hf_update_alloc'; [ exact HuB | ].
      eapply hf_update_alloc; exact HuA.
    - exact Halloc.
    - exact Hfwd.
    - exact (proj2 Hcnew).
    - exact HdhE.
    - rewrite List.length_set. exact Llh.
    - exact HdmE.
    - rewrite List.length_set. exact Llm.
    - exact HdnE.
    - (* the memo, slot by slot *)
      intros key' Hkey' Hset.
      destruct (Nat.eq_dec key' key) as [-> | Hne].
      + exists i0, i1, p0, p1, cptr, nid, t0, f0, t1, f1.
        split; [ eapply hr_node_at_mono; [ exact HF | exact Hwlek | exact Hc0 ] | ].
        split; [ eapply hr_node_at_mono; [ exact HF | exact Hwlek | exact Hc1 ] | ].
        split; [ exact Hi0K | ]. split; [ exact Hi1K | ].
        split; [ reflexivity | ].
        split; [ unfold hr_slot;
                 rewrite List.nth_set_same by (rewrite Llm; exact HkeyKK);
                 reflexivity | ].
        exact Hcnew.
      + unfold hr_slot in Hset.
        rewrite List.nth_set_other in Hset by (now apply not_eq_sym).
        destruct (Hmemo key' Hkey' Hset)
          as (j0 & j1 & q0 & q1 & q & j & u0 & g0 & u1 & g1 &
              Hq0 & Hq1 & Hj0 & Hj1 & Hk & Hslot & Hcq).
        exists j0, j1, q0, q1, q, j, u0, g0, u1, g1.
        split; [ eapply hr_node_at_mono; [ exact HF | exact Hwlek | exact Hq0 ] | ].
        split; [ eapply hr_node_at_mono; [ exact HF | exact Hwlek | exact Hq1 ] | ].
        split; [ exact Hj0 | ]. split; [ exact Hj1 | ]. split; [ exact Hk | ].
        split; [ unfold hr_slot;
                 rewrite List.nth_set_other by (now apply not_eq_sym);
                 exact Hslot | ].
        eapply hr_node_at_mono; [ exact HF | exact Hwlek | exact Hcq ].
    - intros key' Hkey'.
      destruct (Nat.eq_dec key' key) as [-> | Hne].
      + right. unfold hr_slot.
        now rewrite List.nth_set_same by (rewrite Llh; exact HkeyKK).
      + unfold hr_slot. rewrite List.nth_set_other by (now apply not_eq_sym).
        exact (Hflg key' Hkey').
    - eapply Leaf_step;
        [ exact Hfree | exact Hnew | exact Hhn | exact Hmn | exact Hnn
        | exact Halloc | | exact HLeaf ].
      intros p ws H1 H2 H3 H4 Hd. apply Hkeep; assumption.
  Qed.
End hr_intern_world.

(* A cell's id, read back as a [hr_node_id]. *)
Lemma hr_node_at_id `{Heap} (HF : HeapFacts) mine W h p v i t f :
  (3 <= int_to_nat PArray.max_length)%nat ->
  hr_denotes mine W h (Vec (Array, p)) v ->
  hr_node_at W h p i t f ->
  hr_node_id h (Vec (Array, p)) i.
Proof.
  intros Hml Hd [Ho Hdp].
  destruct (hr_denotes_node_id _ _ _ _ _ Hml Hd) as [j Hj].
  assert (j = i).
  { destruct Hj as (tg & fs & (p' & Hxp & Hdq) & _ & _ & Hn0).
    injection Hxp as <-.
    pose proof (hf_deref_det _ _ _ _ Hdq Hdp) as Heq.
    injection Heq as Ht Hf. rewrite Hf in Hn0. cbn [nth] in Hn0.
    unfold hr_int in Hn0. injection Hn0 as Hz. symmetry. now apply Nat2Z.inj. }
  now subst.
Qed.

(** ** Building a [Pair]: the four paths, assembled *)

Section hr_pair_build.
  Context `{Heap}.
  Context (HF : HeapFacts).
  Variable mine : Kernames.inductive.
  Variable K : nat.
  Variable hptr mptr nptr dptr : pointer.
  Variable Leaf : world hr_backend -> heap -> Prop.
  Hypothesis Leaf_step :
    forall (W : world hr_backend) (h h' : heap) (c : pointer),
      W c = None -> ~ hf_alloc h c ->
      W hptr = None -> W mptr = None -> W nptr = None ->
      (forall q, hf_alloc h q -> hf_alloc h' q) ->
      (forall p ws, p <> c -> p <> hptr -> p <> mptr -> p <> nptr ->
         deref h p ws -> deref h' p ws) ->
      Leaf W h -> Leaf (hr_own HF W c) h'.
  Variable globals : list (Ident.t * SemanticsSpec.value).

  Hypothesis Hgo : hr_tables_ok hptr mptr nptr globals.
  Hypothesis Hroom : forall h : heapGen SemanticsSpec.value, hf_room h.
  Hypothesis HKwb : (Z.of_nat K < Malfunction.Int63.wB)%Z.
  Hypothesis HKK : (Z.of_nat (K * K) < 2 ^ 62)%Z.
  Hypothesis Hml : (3 < int_to_nat PArray.max_length)%nat.

  Local Notation WF := (hr_wf_world HF K hptr mptr nptr Leaf).

  Lemma hr_pair_build (locals : Malfunction.Ident.Map.t)
      (Wn : world hr_backend) (hn : heap)
      (y0 y1 : SemanticsSpec.value) (v0 v1 : EWcbvEvalNamed.value) :
    WF Wn hn ->
    hr_denotes mine Wn hn y0 v0 -> hr_denotes mine Wn hn y1 v1 ->
    Malfunction.Ident.Map.find hr_x0 locals = y0 ->
    Malfunction.Ident.Map.find hr_x1 locals = y1 ->
    exists W' h' x,
      SemanticsSpec.eval globals locals hn (hr_pair_body K) h' x /\
      wlek tt Wn hn W' h' /\ WF W' h' /\
      hr_denotes mine W' h' x (vConstruct mine 1 [v0; v1]).
  Proof.
    intros Hwf Hd0 Hd1 He0 He1.
    destruct Hgo as (Hgh & Hgm & Hgn).
    assert (Hml3 : (3 <= int_to_nat PArray.max_length)%nat)
      by (apply Nat.lt_le_incl; exact Hml).
    assert (Hx0 : SemanticsSpec.eval globals locals hn (Mvar hr_x0) hn y0)
      by (eapply eval_Mvar; symmetry; exact He0).
    assert (Hx1 : SemanticsSpec.eval globals locals hn (Mvar hr_x1) hn y1)
      by (eapply eval_Mvar; symmetry; exact He1).
    destruct (hr_denotes_node_id _ _ _ _ _ Hml3 Hd0) as [i0 Hi0].
    destruct (hr_denotes_node_id _ _ _ _ _ Hml3 Hd1) as [i1 Hi1].
    (* the children, as cells *)
    destruct (hr_denotes_cell HF mine Wn hn _ _ _ Hd0 Hi0)
      as (r0 & u0 & g0 & Hy0 & Hcr0).
    destruct (hr_denotes_cell HF mine Wn hn _ _ _ Hd1 Hi1)
      as (r1 & u1 & g1 & Hy1 & Hcr1).
    (* the un-memoised fallback, used by three of four paths *)
    destruct (hr_plain_world HF K hptr mptr nptr Leaf Leaf_step Hroom Wn hn y0 y1 Hwf)
      as (cp & hAp & hBp & Hfrp & HuAp & Hwlekp & Hwfp & Hcellp).
    assert (Hevp : SemanticsSpec.eval globals locals hn (hr_alloc_plain K 1) hBp
                     (Vec (Array, cp)))
      by (eapply hr_plain_eval with (x0 := y0) (x1 := y1) (tag := 1);
          [ exact Hx0 | exact Hx1 | exact HKwb | exact hc_wb_1
          | exact Hml | exact Hfrp | exact HuAp ]).
    assert (Hdenp : hr_denotes mine (hr_own HF Wn cp) hBp (Vec (Array, cp))
                      (vConstruct mine 1 [v0; v1])).
    { eapply hrd_pair;
        [ exact (proj1 Hcellp) | exact (proj2 Hcellp)
        | eapply hr_denotes_wlek; [ exact Hwlekp | exact Hd0 ]
        | eapply hr_denotes_wlek; [ exact Hwlekp | exact Hd1 ] ]. }
    destruct (Nat.ltb_spec i0 K) as [Hi0K | Hi0K];
      [ destruct (Nat.ltb_spec i1 K) as [Hi1K | Hi1K] | ].
    - (* both ids in range: consult the memo *)
      pose proof Hwf as Hwf0.
      destruct Hwf as (nfr & flags & memo & nxtc & Hhn & Hmn & Hnn & Hhm & Hhp & Hmp & Hah & Ham & Han & Hdh & Llh & Hdm & Llm & Hdn & Lln & Hn0 & HnxK & HLeaf & Hdet & Hlt & Hmemo & Hflg & Hoal & Hder).
      assert (HkeyKK : i0 * K + i1 < K * K) by (clear - Hi0K Hi1K; nia).
      assert (HbM : (Z.of_nat (i0 * K) < 2 ^ 62)%Z)
        by (eapply Z.le_lt_trans; [ | exact HKK ];
            apply (proj1 (Nat2Z.inj_le _ _)); clear - HkeyKK; nia).
      assert (HbK : (Z.of_nat (i0 * K + i1) < 2 ^ 62)%Z)
        by (eapply Z.le_lt_trans; [ | exact HKK ];
            apply (proj1 (Nat2Z.inj_le _ _)); clear - HkeyKK; nia).
      assert (Hlthk : i0 * K + i1 < List.length flags)
        by (rewrite Llh; exact HkeyKK).
      assert (Hltmk : i0 * K + i1 < List.length memo)
        by (rewrite Llm; exact HkeyKK).
      assert (Hltn : 0 < List.length nxtc)
        by (rewrite Lln; repeat constructor).
      destruct (Hflg _ HkeyKK) as [Hmiss | Hhit].
      + destruct (Nat.ltb_spec nfr K) as [HnfrK | HnfrK].
        * (* room left: intern *)
          assert (Hnfr1 : (Z.of_nat (nfr + 1) < 2 ^ 62)%Z)
            by (eapply Z.le_lt_trans; [ | exact HKK ];
                apply (proj1 (Nat2Z.inj_le _ _)); clear - HnfrK HkeyKK; nia).
          destruct (hf_fresh_exists hn (Hroom hn)) as (cptr & hA & Hfr).
          destruct (hf_update_exists hA cptr
                      [Block (int_of_nat 1,
                              [hr_int nfr; Vec (Array, r0); Vec (Array, r1)])])
            as (hB & HuA).
          destruct (hf_update_exists hB mptr
                      (List.set memo (i0 * K + i1) (Vec (Array, cptr)))) as (hC & HuB).
          destruct (hf_update_exists hC hptr
                      (List.set flags (i0 * K + i1) (hr_int 1))) as (hD & HuC).
          destruct (hf_update_exists hD nptr
                      (List.set nxtc 0 (hr_int (nfr + 1)))) as (hE & HuD).
          destruct (hr_intern_world HF K hptr mptr nptr Leaf Leaf_step Wn hn r0 r1 i0 i1 nfr
                      u0 u1 g0 g1 flags memo nxtc cptr hA hB hC hD hE
                      Hwf0 Hcr0 Hcr1 Hi0K Hi1K HnfrK Hdh Hdm Hdn Hn0
                      Hfr HuA HuB HuC HuD) as (Hwlek & Hwf' & Hcnew).
          exists (hr_own HF Wn cptr), hE, (Vec (Array, cptr)).
          split; [ | split; [ exact Hwlek | split; [ exact Hwf' | ] ] ].
          -- eapply hr_body_step; [ exact He0 | exact He1 | exact Hi0 | exact Hi1
                                  | exact HKwb | ].
             rewrite (proj2 (Nat.ltb_lt _ _) Hi0K),
                     (proj2 (Nat.ltb_lt _ _) Hi1K); cbn [andb].
             rewrite <- Hy0, <- Hy1 in HuA.
             eapply hr_pair_miss with (hptr := hptr) (mptr := mptr) (nptr := nptr)
               (x0 := y0) (x1 := y1) (a := i0) (b := i1) (nid := nfr)
               (has := flags) (memo := memo) (nxt := nxtc) (cptr := cptr)
               (hA := hA) (hB := hB) (hC := hC) (hD := hD).
             all: solve [ assumption | now apply not_eq_sym | exact Hnfr1 ].
          -- eapply hrd_pair;
               [ exact (proj1 Hcnew) | exact (proj2 Hcnew)
               | rewrite <- Hy0; eapply hr_denotes_wlek; [ exact Hwlek | exact Hd0 ]
               | rewrite <- Hy1; eapply hr_denotes_wlek; [ exact Hwlek | exact Hd1 ] ].
        * (* counter exhausted: fall back *)
          exists (hr_own HF Wn cp), hBp, (Vec (Array, cp)).
          split; [ | split; [ exact Hwlekp | split; [ exact Hwfp | exact Hdenp ] ] ].
          eapply hr_body_step; [ exact He0 | exact He1 | exact Hi0 | exact Hi1
                               | exact HKwb | ].
          rewrite (proj2 (Nat.ltb_lt _ _) Hi0K),
                  (proj2 (Nat.ltb_lt _ _) Hi1K); cbn [andb].
          eapply hr_pair_full with (hptr := hptr) (nptr := nptr)
            (x0 := y0) (x1 := y1) (a := i0) (b := i1) (nid := nfr)
            (has := flags) (nxt := nxtc) (cptr := cp) (hA := hAp).
          all: solve [ assumption | now apply not_eq_sym ].
      + (* the slot is taken: reuse the memoised node *)
        destruct (Hmemo _ HkeyKK Hhit)
          as (j0 & j1 & q0 & q1 & q & j & w0 & gq0 & w1 & gq1 &
              Hq0 & Hq1 & Hj0 & Hj1 & Hk & Hslot & Hcq).
        destruct (hr_key_inj K i0 i1 j0 j1 Hi1K Hj1 Hk) as [<- <-].
        (* my children and the memo's carry the same ids, so by the invariant
           they hold the same block, and the denotation moves across *)
        destruct (Hdet _ _ _ _ _ _ _ Hi0K Hcr0 Hq0) as [Ht0 Hf0].
        destruct (Hdet _ _ _ _ _ _ _ Hi1K Hcr1 Hq1) as [Ht1 Hf1].
        assert (Hd0q : hr_denotes mine Wn hn (Vec (Array, q0)) v0).
        { eapply (hr_denotes_same_cell HF mine Wn hn r0 q0 i0 u0 g0);
            [ exact Hcr0 | rewrite Ht0, Hf0; exact Hq0 | rewrite <- Hy0; exact Hd0 ]. }
        assert (Hd1q : hr_denotes mine Wn hn (Vec (Array, q1)) v1).
        { eapply (hr_denotes_same_cell HF mine Wn hn r1 q1 i1 u1 g1);
            [ exact Hcr1 | rewrite Ht1, Hf1; exact Hq1 | rewrite <- Hy1; exact Hd1 ]. }
        exists Wn, hn, (Vec (Array, q)).
        split; [ | split; [ apply wlek_refl | split; [ exact Hwf0 | ] ] ].
        * eapply hr_body_step; [ exact He0 | exact He1 | exact Hi0 | exact Hi1
                               | exact HKwb | ].
          rewrite (proj2 (Nat.ltb_lt _ _) Hi0K),
                  (proj2 (Nat.ltb_lt _ _) Hi1K); cbn [andb].
          rewrite <- Hslot.
          eapply hr_pair_hit with (hptr := hptr) (mptr := mptr)
            (x0 := y0) (x1 := y1) (a := i0) (b := i1)
            (has := flags) (memo := memo).
          all: solve [ assumption | now apply not_eq_sym ].
        * eapply hrd_pair;
            [ exact (proj1 Hcq) | exact (proj2 Hcq) | exact Hd0q | exact Hd1q ].
    - (* second id out of range *)
      exists (hr_own HF Wn cp), hBp, (Vec (Array, cp)).
      split; [ | split; [ exact Hwlekp | split; [ exact Hwfp | exact Hdenp ] ] ].
      eapply hr_body_step; [ exact He0 | exact He1 | exact Hi0 | exact Hi1
                           | exact HKwb | ].
      rewrite (proj2 (Nat.ltb_lt _ _) Hi0K), (proj2 (Nat.ltb_ge _ _) Hi1K).
      cbn [andb]. exact Hevp.
    - (* first id out of range *)
      exists (hr_own HF Wn cp), hBp, (Vec (Array, cp)).
      split; [ | split; [ exact Hwlekp | split; [ exact Hwfp | exact Hdenp ] ] ].
      eapply hr_body_step; [ exact He0 | exact He1 | exact Hi0 | exact Hi1
                           | exact HKwb | ].
      rewrite (proj2 (Nat.ltb_ge _ _) Hi0K). cbn [andb]. exact Hevp.
  Qed.
End hr_pair_build.

(** ** [uci_correct] for [Pair] *)

Section hr_correct_pair.
  Context `{Heap}.
  Context (HF : HeapFacts).
  Variable mine : Kernames.inductive.
  Variable K : nat.
  Variable hptr mptr nptr dptr : pointer.
  Variable Sigma : EAst.global_declarations.
  Variable num_args : list nat.
  Variable inner_uci : Kernames.inductive -> list nat -> nat -> constr_impl.
  Variable inner_uei : Kernames.inductive -> list nat -> elim_impl.
  Variable inner_upi : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl.
  Variable inv : world hr_backend -> heap -> EWcbvEvalNamed.value ->
                 SemanticsSpec.value -> Prop.

  Hypothesis Hlk : lookup_constructor_args Sigma mine = Some num_args.
  Hypothesis Hinv_mine : forall W h x v, inv W h v x <-> hr_denotes mine W h x v.
  Hypothesis Hml : (3 < int_to_nat PArray.max_length)%nat.
  Hypothesis Hna1 : nth_error num_args 1 = Some 2.
  Hypothesis HKwb : (Z.of_nat K < Malfunction.Int63.wB)%Z.
  Hypothesis HKK : (Z.of_nat (K * K) < 2 ^ 62)%Z.
  Hypothesis Hroom : forall h : heapGen SemanticsSpec.value, hf_room h.

  (* The framework is untyped: [wf_value] records arities, not argument types
     (CompileCorrect.v:665), so nothing in [uci_correct]'s hypotheses says a
     [Pair]'s children are themselves [mine]-values -- and a layer that reads
     its arguments' ids needs exactly that.  The enumeration layer never did,
     being all-nullary.  This is the typing side condition a type-preserving
     erasure would discharge. *)
  Hypothesis Hpair_typed :
    forall v0 v1, wf_value Sigma (vConstruct mine 1 [v0; v1]) ->
      (exists m0 a0, v0 = vConstruct mine m0 a0)
      /\ (exists m1 a1, v1 = vConstruct mine m1 a1).

  Local Notation UCI := (hr_uci K mine inner_uci).
  Local Notation UEI := (hr_uei mine inner_uei).
  Local Notation UPI := (hr_upi mine inner_upi).
  Local Notation VR := (val_rel Sigma UCI UEI UPI hr_backend hr_vbackend inv).
  Local Notation WP := (wpres Sigma UCI UEI UPI hr_backend hr_vbackend inv).
  Local Notation WF :=
    (hr_wf_world HF K hptr mptr nptr (hr_leaf dptr hptr mptr nptr)).

  Lemma hr_vr' W h x v : hr_denotes mine W h x v -> VR W h v x.
  Proof.
    intros Hd. eapply hr_val_rel;
      [ exact Hlk | intros; now apply Hinv_mine | apply Nat.lt_le_incl; exact Hml
      | exact Hd | apply wlek_refl ].
  Qed.

  Lemma hr_vr_inv W h v x :
    (exists m a, v = vConstruct mine m a) -> VR W h v x -> hr_denotes mine W h x v.
  Proof.
    intros [m [a ->]] Hr. inversion Hr; subst. apply Hinv_mine.
    match goal with
    | Hg : forall W2 h2, wlek _ _ _ _ _ -> inv _ _ _ _ |- _ =>
        apply Hg; apply wlek_refl
    end.
  Qed.

  Lemma hr_wpres_of_wlek' W h W' h' : wlek tt W h W' h' -> WP W h W' h'.
  Proof.
    intros Hw. eapply wpres_step with (k := tt).
    - intros [] []. now left.
    - exact (proj1 Hw).
    - intros k0 Hne. destruct k0. congruence.
    - intros i m args x _ Hi W2 h2 H2. apply Hi. eapply wlek_trans; eassumption.
    - intros i na m args x _ Hh W2 h2 H2. apply Hh. eapply wlek_trans; eassumption.
  Qed.

  Lemma hr_uci_correct_pair globals locals (args : list EWcbvEvalNamed.value)
      es W h Wn hn xs cn :
    hr_globals_ok hptr mptr nptr dptr globals ->
    nth_error num_args 1 = Some cn ->
    nth_error num_args 1 = Some (List.length args) ->
    Forall2_acc (SemanticsSpec.eval globals locals) h es hn xs ->
    WP W h Wn hn ->
    WF Wn hn ->
    Forall2 (VR Wn hn) args xs ->
    Forall (wf_value Sigma) args ->
    exists W' h' x,
      SemanticsSpec.eval globals locals h (hr_constr K 1 es) h' x /\
      WP Wn hn W' h' /\ WF W' h' /\ VR W' h' (vConstruct mine 1 args) x.
  Proof.
    intros Hgo Hcn Hfull Hacc Hwp Hwf Hrel Hwfargs.
    (* full application pins the argument list to two *)
    rewrite Hna1 in Hfull. injection Hfull as Hlen2.
    destruct args as [ | v0 [ | v1 [ | v2 args ] ] ]; cbn in Hlen2; try discriminate.
    destruct (Forall2_pair _ _ _ _ Hrel) as (y0 & y1 & -> & Hr0 & Hr1).
    destruct (Forall2_acc_pair _ _ _ _ _ _ Hacc) as (e0 & e1 & h1 & -> & He0 & He1).
    (* the children are [mine]-values, so [inv] pins their denotations *)
    assert (Hwfc : wf_value Sigma (vConstruct mine 1 [v0; v1]))
      by (econstructor; [ exact Hlk | exact Hna1 | exact Hwfargs ]).
    destruct (Hpair_typed _ _ Hwfc) as [Hty0 Hty1].
    pose proof (hr_vr_inv _ _ _ _ Hty0 Hr0) as Hd0.
    pose proof (hr_vr_inv _ _ _ _ Hty1 Hr1) as Hd1.
    (* build the node under the two bound arguments *)
    destruct (hr_pair_build HF mine K hptr mptr nptr
                (hr_leaf dptr hptr mptr nptr) (hr_leaf_step HF dptr hptr mptr nptr)
                globals (conj (proj1 Hgo)
                              (conj (proj1 (proj2 Hgo)) (proj1 (proj2 (proj2 Hgo)))))
                Hroom HKwb HKK Hml
                (Malfunction.Ident.Map.add hr_x1 y1
                   (Malfunction.Ident.Map.add hr_x0 y0 locals))
                Wn hn y0 y1 v0 v1 Hwf Hd0 Hd1 eq_refl eq_refl)
      as (W' & h' & x & Hev & Hwlek & Hwf' & Hden).
    exists W', h', x.
    split; [ | split; [ now apply hr_wpres_of_wlek'
                      | split; [ exact Hwf' | now apply hr_vr' ] ] ].
    cbn [hr_constr].
    eapply hr_enter; [ exact He0 | exact He1 | exact Hev ].
  Qed.
End hr_correct_pair.

(** ** The layer's [uci_correct], and its composition with the inner backend *)

Section hr_correct_all.
  Context `{Heap}.
  Context (HF : HeapFacts).
  Variable mine : Kernames.inductive.
  Variable K : nat.
  Variable hptr mptr nptr dptr : pointer.
  Variable Sigma : EAst.global_declarations.
  Variable num_args : list nat.
  Variable inner_uci : Kernames.inductive -> list nat -> nat -> constr_impl.
  Variable inner_uei : Kernames.inductive -> list nat -> elim_impl.
  Variable inner_upi : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl.
  Variable inv : world hr_backend -> heap -> EWcbvEvalNamed.value ->
                 SemanticsSpec.value -> Prop.

  Hypothesis Hlk : lookup_constructor_args Sigma mine = Some num_args.
  Hypothesis Hinv_mine : forall W h x v, inv W h v x <-> hr_denotes mine W h x v.
  Hypothesis Hml : (3 < int_to_nat PArray.max_length)%nat.
  (* [mine] is exactly [Done | Pair of (t * t)].  Stated by projection, not as
     [num_args = [0; 2]]: [subst] fires on the latter and clears the section
     variable, which then breaks every lemma of this section that mentions it. *)
  Hypothesis Hna0 : nth_error num_args 0 = Some 0.
  Hypothesis Hna1 : nth_error num_args 1 = Some 2.
  Hypothesis Hnalen : List.length num_args = 2.
  Hypothesis HKwb : (Z.of_nat K < Malfunction.Int63.wB)%Z.
  Hypothesis HKK : (Z.of_nat (K * K) < 2 ^ 62)%Z.
  Hypothesis Hroom : forall h : heapGen SemanticsSpec.value, hf_room h.
  Hypothesis Hpair_typed :
    forall v0 v1, wf_value Sigma (vConstruct mine 1 [v0; v1]) ->
      (exists m0 a0, v0 = vConstruct mine m0 a0)
      /\ (exists m1 a1, v1 = vConstruct mine m1 a1).

  Local Notation UCI := (hr_uci K mine inner_uci).
  Local Notation UEI := (hr_uei mine inner_uei).
  Local Notation UPI := (hr_upi mine inner_upi).
  Local Notation VR := (val_rel Sigma UCI UEI UPI hr_backend hr_vbackend inv).
  Local Notation WP := (wpres Sigma UCI UEI UPI hr_backend hr_vbackend inv).
  Local Notation WF :=
    (hr_wf_world HF K hptr mptr nptr (hr_leaf dptr hptr mptr nptr)).

  Lemma hr_vr2 W h x v : hr_denotes mine W h x v -> VR W h v x.
  Proof.
    intros Hd. eapply hr_val_rel;
      [ exact Hlk | intros; now apply Hinv_mine
      | apply Nat.lt_le_incl; exact Hml | exact Hd | apply wlek_refl ].
  Qed.

  (* [Done] is the pre-allocated global node: no evaluation, no allocation. *)
  Lemma hr_uci_correct_done' globals locals (args : list EWcbvEvalNamed.value)
      es W h Wn hn xs :
    hr_globals_ok hptr mptr nptr dptr globals ->
    nth_error num_args 0 = Some (List.length args) ->
    Forall2_acc (SemanticsSpec.eval globals locals) h es hn xs ->
    WP W h Wn hn -> WF Wn hn ->
    Forall2 (VR Wn hn) args xs ->
    exists W' h' x,
      SemanticsSpec.eval globals locals h (hr_constr K 0 es) h' x /\
      WP Wn hn W' h' /\ WF W' h' /\ VR W' h' (vConstruct mine 0 args) x.
  Proof.
    intros (Hgh & Hgm & Hgn & Hgd) Hfull Hacc Hwp Hwf Hrel.
    rewrite Hna0 in Hfull. injection Hfull as Hlen0.
    destruct args as [ | a args ]; cbn in Hlen0; try discriminate.
    inversion Hrel; subst.
    destruct es as [ | e es ]; [ | inversion Hacc; subst; inversion H6 ].
    inversion Hacc; subst.
    exists Wn, hn, (Vec (Array, dptr)).
    split; [ | split; [ apply wpres_refl | split; [ exact Hwf | ] ] ].
    - cbn. unfold hr_constr_done. econstructor. exact Hgd.
    - apply hr_vr2. eapply hr_wf_done; exact Hwf.
  Qed.

  Lemma hr_uci_correct_mine globals locals i num_args' m args es W h Wn hn xs cn :
    i = mine ->
    hr_globals_ok hptr mptr nptr dptr globals ->
    lookup_constructor_args Sigma i = Some num_args' ->
    nth_error num_args' m = Some cn ->
    nth_error num_args' m = Some (List.length args) ->
    Forall2_acc (SemanticsSpec.eval globals locals) h es hn xs ->
    WP W h Wn hn -> WF Wn hn ->
    Forall2 (VR Wn hn) args xs ->
    Forall (wf_value Sigma) args ->
    exists W' h' x,
      SemanticsSpec.eval globals locals h (UCI i num_args' m es) h' x /\
      WP Wn hn W' h' /\ WF W' h' /\ VR W' h' (vConstruct i m args) x.
  Proof.
    intros -> Hgo Hlk' Hcn Hfull Hacc Hwp Hwf Hrel Hwfargs.
    rewrite Hlk in Hlk'. injection Hlk' as <-.
    unfold hr_uci. rewrite eqb_refl.
    destruct m as [ | [ | m ] ].
    - eapply hr_uci_correct_done'; eassumption.
    - eapply hr_uci_correct_pair
        with (num_args := num_args) (cn := cn) (xs := xs) (W := W);
        try assumption.
    - exfalso.
      assert (Hnone : nth_error num_args (S (S m)) = None)
        by (apply nth_error_None; rewrite Hnalen;
            apply le_n_S, le_n_S, Nat.le_0_l).
      rewrite Hnone in Hcn. discriminate.
  Qed.

  (* The transformer: this layer owns [mine] and hands every other inductive to
     the inner backend, whose correctness is hypothesised under [i <> mine].
     The delegation branch must be [exact (inner_uci_correct <all args>)] --
     [eapply …; eassumption] segfaults Rocq on a statement this size. *)
  Hypothesis inner_uci_correct :
    forall globals locals i num_args' m args es W h Wn hn xs cn,
      i <> mine ->
      hr_globals_ok hptr mptr nptr dptr globals ->
      lookup_constructor_args Sigma i = Some num_args' ->
      nth_error num_args' m = Some cn ->
      (List.length args <= cn)%nat ->
      nth_error num_args' m = Some (List.length args) ->
      (List.length num_args' < BinInt.Z.to_nat Malfunction.Int63.wB)%nat ->
      (List.length args < int_to_nat PArray.max_length)%nat ->
      Forall2_acc (SemanticsSpec.eval globals locals) h es hn xs ->
      WP W h Wn hn ->
      WF Wn hn ->
      Forall2 (VR Wn hn) args xs ->
      Forall (wf_value Sigma) args ->
      exists W' h' x,
        SemanticsSpec.eval globals locals h (inner_uci i num_args' m es) h' x /\
        WP Wn hn W' h' /\ WF W' h' /\ VR W' h' (vConstruct i m args) x.

  Lemma hr_uci_correct :
    forall globals locals i num_args' m args es W h Wn hn xs cn,
      hr_globals_ok hptr mptr nptr dptr globals ->
      lookup_constructor_args Sigma i = Some num_args' ->
      nth_error num_args' m = Some cn ->
      (List.length args <= cn)%nat ->
      nth_error num_args' m = Some (List.length args) ->
      (List.length num_args' < BinInt.Z.to_nat Malfunction.Int63.wB)%nat ->
      (List.length args < int_to_nat PArray.max_length)%nat ->
      Forall2_acc (SemanticsSpec.eval globals locals) h es hn xs ->
      WP W h Wn hn ->
      WF Wn hn ->
      Forall2 (VR Wn hn) args xs ->
      Forall (wf_value Sigma) args ->
      exists W' h' x,
        SemanticsSpec.eval globals locals h (UCI i num_args' m es) h' x /\
        WP Wn hn W' h' /\ WF W' h' /\ VR W' h' (vConstruct i m args) x.
  Proof.
    intros globals locals i num_args' m args es W h Wn hn xs cn
           Hgo Hlk' Hcn Hcnle Hfull Hwb Hmlen Hes Hp Hww Hrel Hwfargs.
    destruct (eqb_spec i mine) as [-> | Hne].
    - eapply hr_uci_correct_mine
        with (num_args' := num_args') (cn := cn) (xs := xs) (W := W);
        try assumption; reflexivity.
    - unfold hr_uci.
      destruct (eqb_spec i mine) as [Hc | _]; [ now destruct (Hne Hc) | ].
      exact (inner_uci_correct globals locals i num_args' m args es W h Wn hn xs cn
               Hne Hgo Hlk' Hcn Hcnle Hfull Hwb Hmlen Hes Hp Hww Hrel Hwfargs).
  Qed.

End hr_correct_all.

(** ** Sharing: the second build of a pair finds the first

    This is the point of the exercise, and the recursive analogue of
    [hc_shares].  Building [Pair] once allocates a node and records it; building
    it again at the resulting heap returns **the same value** and **leaves the
    heap untouched** -- a hit, not a second allocation. *)

Section hr_share.
  Context `{Heap}.
  Context (HF : HeapFacts).
  Variable globals : list (Ident.t * SemanticsSpec.value).
  Variable hptr mptr nptr : pointer.
  Hypothesis Hin_h : In (hr_has,  Vec (Array, hptr)) globals.
  Hypothesis Hin_m : In (hr_memo, Vec (Array, mptr)) globals.
  Hypothesis Hin_n : In (hr_next, Vec (Array, nptr)) globals.
  Hypothesis Hmh : mptr <> hptr.
  Hypothesis Hnh : nptr <> hptr.
  Hypothesis Hnm : nptr <> mptr.

  (* One whole [Pair] build, cold path: the lambda that binds the two
     arguments, the range guard, and the memo miss.  Chaining these is what a
     nested term does. *)
  Lemma hr_pair_miss_full (locals : Malfunction.Ident.Map.t)
      (h0 h1 h hA hB hC hD hE : heap) (K a b nid : nat)
      (has memo nxt : list SemanticsSpec.value) (cptr : pointer)
      (e0 e1 : Malfunction.t) (x0 x1 : SemanticsSpec.value) :
    SemanticsSpec.eval globals locals h0 e0 h1 x0 ->
    SemanticsSpec.eval globals locals h1 e1 h x1 ->
    deref h hptr has -> deref h mptr memo -> deref h nptr nxt ->
    hf_alloc h hptr -> hf_alloc h mptr -> hf_alloc h nptr ->
    hr_node_id h x0 a -> hr_node_id h x1 b ->
    (a < K)%nat -> (b < K)%nat ->
    (Z.of_nat (a * K) < 2 ^ 62)%Z ->
    (Z.of_nat (a * K + b) < 2 ^ 62)%Z ->
    (Z.of_nat (nid + 1) < 2 ^ 62)%Z ->
    (Z.of_nat K < Malfunction.Int63.wB)%Z ->
    (a * K + b < List.length has)%nat ->
    (a * K + b < List.length memo)%nat ->
    nth (a * K + b) has (fail "") = value_Int (Int, 0%Z) ->
    (0 < List.length nxt)%nat ->
    nth 0 nxt (fail "") = value_Int (Int, Z.of_nat nid) ->
    (nid < K)%nat ->
    (3 < int_to_nat PArray.max_length)%nat ->
    fresh h cptr hA ->
    update hA cptr
      [Block (int_of_nat 1, [value_Int (Int, Z.of_nat nid); x0; x1])] hB ->
    update hB mptr (List.set memo (a * K + b) (Vec (Array, cptr))) hC ->
    update hC hptr (List.set has  (a * K + b) (value_Int (Int, 1%Z))) hD ->
    update hD nptr (List.set nxt 0 (value_Int (Int, Z.of_nat (nid + 1)))) hE ->
    SemanticsSpec.eval globals locals h0 (hr_constr_pair K e0 e1) hE
      (Vec (Array, cptr)).
  Proof.
    intros He0 He1 Hdh Hdm Hdn Hah Ham Han Hn0 Hn1 HaK HbK HbM HbKey Hb1 HKwb
           Hlth Hltm Hhas Hltn Hnxt HnidK Hml Hfr HuA HuB HuC HuD.
    eapply hr_enter; [ exact He0 | exact He1 | ].
    (* [x0]/[x1]/[a]/[b] appear only in hypotheses, so [eapply] leaves them as
       evars and [with] binds them positionally; apply explicitly instead *)
    refine (hr_body_step globals
              (Malfunction.Ident.Map.add hr_x1 x1
                 (Malfunction.Ident.Map.add hr_x0 x0 locals))
              h hE K a b x0 x1 (Vec (Array, cptr))
              eq_refl eq_refl Hn0 Hn1 HKwb _).
    rewrite (proj2 (Nat.ltb_lt _ _) HaK), (proj2 (Nat.ltb_lt _ _) HbK);
      cbn [andb].
    eapply hr_pair_miss with (hptr := hptr) (mptr := mptr) (nptr := nptr)
      (x0 := x0) (x1 := x1) (a := a) (b := b) (nid := nid)
      (has := has) (memo := memo) (nxt := nxt) (cptr := cptr)
      (hA := hA) (hB := hB) (hC := hC) (hD := hD).
    all: solve [ assumption | now apply not_eq_sym | reflexivity ].
  Qed.

  Lemma hr_shares (locals : Malfunction.Ident.Map.t)
      (h hA hB hC hD hE : heap) (K a b nid : nat)
      (has memo nxt : list SemanticsSpec.value) (cptr : pointer)
      (x0 x1 : SemanticsSpec.value) :
    deref h hptr has -> deref h mptr memo -> deref h nptr nxt ->
    hf_alloc h hptr -> hf_alloc h mptr -> hf_alloc h nptr ->
    Malfunction.Ident.Map.find hr_x0 locals = x0 ->
    Malfunction.Ident.Map.find hr_x1 locals = x1 ->
    hr_node_id h x0 a -> hr_node_id h x1 b ->
    (* the argument nodes are still readable afterwards: they are owned cells,
       which the allocation and the table writes leave alone *)
    hr_node_id hE x0 a -> hr_node_id hE x1 b ->
    (Z.of_nat (a * K) < 2 ^ 62)%Z ->
    (Z.of_nat (a * K + b) < 2 ^ 62)%Z ->
    (Z.of_nat (nid + 1) < 2 ^ 62)%Z ->
    (Z.of_nat K < Malfunction.Int63.wB)%Z ->
    (a * K + b < List.length has)%nat ->
    (a * K + b < List.length memo)%nat ->
    nth (a * K + b) has (fail "") = value_Int (Int, 0%Z) ->
    (0 < List.length nxt)%nat ->
    nth 0 nxt (fail "") = value_Int (Int, Z.of_nat nid) ->
    (nid < K)%nat ->
    (3 < int_to_nat PArray.max_length)%nat ->
    fresh h cptr hA ->
    update hA cptr
      [Block (int_of_nat 1, [value_Int (Int, Z.of_nat nid); x0; x1])] hB ->
    update hB mptr (List.set memo (a * K + b) (Vec (Array, cptr))) hC ->
    update hC hptr (List.set has  (a * K + b) (value_Int (Int, 1%Z))) hD ->
    update hD nptr (List.set nxt 0 (value_Int (Int, Z.of_nat (nid + 1)))) hE ->
    (* first build: allocates *)
    SemanticsSpec.eval globals locals h  (hr_pair_memo K) hE (Vec (Array, cptr))
    (* second build: finds it, same value, same heap *)
    /\ SemanticsSpec.eval globals locals hE (hr_pair_memo K) hE (Vec (Array, cptr)).
  Proof.
    intros Hdh Hdm Hdn Hah Ham Han He0 He1 Hn0 Hn1 Hn0E Hn1E
           HbM HbK Hb1 HKwb Hlth Hltm Hhas Hltn Hnxt HnidK Hml Hfr HuA HuB HuC HuD.
    split.
    - eapply hr_pair_miss; eassumption.
    - (* the tables, after the three writes *)
      assert (HdhE : deref hE hptr (List.set has (a * K + b) (value_Int (Int, 1%Z))))
        by (eapply hf_update_other; [ exact HuD | congruence | ];
            eapply hf_update_same; exact HuC).
      assert (HdmE : deref hE mptr (List.set memo (a * K + b) (Vec (Array, cptr))))
        by (eapply hf_update_other; [ exact HuD | congruence | ];
            eapply hf_update_other; [ exact HuC | congruence | ];
            eapply hf_update_same; exact HuB).
      eassert (Hhit : SemanticsSpec.eval globals locals hE (hr_pair_memo K) hE _).
      { eapply hr_pair_hit;
          [ exact Hin_h | exact Hin_m
          | exact HdhE | exact HdmE | exact He0 | exact He1
          | exact Hn0E | exact Hn1E | exact HbM | exact HbK | exact HKwb
          | rewrite List.length_set; exact Hlth
          | rewrite List.length_set; exact Hltm
          | rewrite List.nth_set_same by exact Hlth; reflexivity ]. }
      revert Hhit. rewrite List.nth_set_same by exact Hltm. exact (fun x => x).
  Qed.
End hr_share.
