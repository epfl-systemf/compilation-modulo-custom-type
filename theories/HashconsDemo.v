(** * Demos for the hash-consing backends.

    What each one emits, then three runs on a concrete heap. *)

Set Warnings "-masking-absolute-name".
From Stdlib Require Import List Strings.String ZArith Lia.
Require Import CeresBS.CeresFormat.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Common Require Import Kernames Universes BasicAst.
From MetaRocq.Erasure Require Import EAst.
From Malfunction Require Import Malfunction utils_array Serialize Compile
     CompileDefault SemanticsSpec HeapFacts CompileCorrect
     Hashcons HashconsRec HashconsBool.
Import ListNotations.

(* printed output is [String.string]; the rest of the file is [bs] *)
Open Scope string_scope.

Definition show (t : Malfunction.t) : String.string :=
  bytestring.String.to_string (string_of_sexp (to_sexp_t t)).

(** ** What the backends emit *)

Compute show (hc_constr 3).
(*
  (switch (load $def_$hc_flags 3)
    ((0 0) (let ($$hc_new (makevec 1 3))
             (let (_ (store $def_$hc_vals 3 $$hc_new))
                  (_ (store $def_$hc_flags 3 1))
               $$hc_new)))
    ((1 1) (load $def_$hc_vals 3)))
*)

Definition demo_brs : list (list Ident.t * Malfunction.t) :=
  [ ([], Mnum (numconst_Int (int_of_nat 10)))
  ; ([], Mnum (numconst_Int (int_of_nat 20)))
  ; ([], Mnum (numconst_Int (int_of_nat 30))) ].

Compute show (hc_elim (Mvar discr_ident) demo_brs).
(*
  (switch (load $$discr 0) ((0 0) 10) ((1 1) 20) ((2 2) 30))
*)

(** Two calls at the same tag return the identical value. *)

About hc_shares.
Print Assumptions hc_shares.

(** [t = Done | Pair of (t * t)]. *)

Compute show (hr_constr 16 0 []).
Compute show (hr_constr 16 1 [Mvar "a"%bs; Mvar "b"%bs]).
Compute show (hr_elim (Mvar discr_ident)
                [ ([], Mnum (numconst_Int (int_of_nat 99)))
                ; (["l"%bs; "r"%bs], Mvar "l"%bs) ]).

(** [u = B of bool | Pair of (u * u)]: [B] switches on the inner backend's
    representation, used only as a table index. *)

Compute show (hb_constr 16 0 [Mvar "b"%bs]).
Compute show (hb_elim (Mvar discr_ident)
                [ (["p"%bs], Mvar "p"%bs)
                ; (["l"%bs; "r"%bs], Mvar "l"%bs) ]).

(** * Runs on a concrete heap *)

Local Existing Instance CanonicalPointer.
Local Existing Instance CanonicalHeapFixed.

Open Scope bs.

(** [CanonicalHeapFixed]'s [fresh] and [update] as functions, shared below. *)

Definition P (n : nat) : @pointer CanonicalPointer := int_of_nat n.

Definition mk_fresh (h : heapGen SemanticsSpec.value)
    (p : @pointer CanonicalPointer) : heapGen SemanticsSpec.value := (p, snd h).

Definition mk_upd (h : heapGen SemanticsSpec.value) (p : @pointer CanonicalPointer)
    (arr : list SemanticsSpec.value) : heapGen SemanticsSpec.value :=
  (int_of_nat (max (int_to_nat (fst h)) (int_to_nat p)),
   fun p' => if Int63.eqb p p' then arr else snd h p').

Lemma mk_fresh_spec h p :
  Int63.ltb (fst h) p = true -> fresh h p (mk_fresh h p).
Proof. destruct h as [w f]; cbn. intros Hlt. now repeat split. Qed.

Lemma mk_upd_spec h p arr : update h p arr (mk_upd h p arr).
Proof. destruct h as [w f]; cbn. split; reflexivity. Qed.

Ltac ptr_ne := intros Heq; apply (f_equal Int63.to_Z) in Heq;
               vm_compute in Heq; discriminate.
Ltac z_le := apply (proj1 (Z.leb_le _ _)); vm_compute; reflexivity.

(** ** Run 1: [Done | Pair], sharing a pair *)

Definition d_hp := P 1.
Definition d_mp := P 2.
Definition d_np := P 3.
Definition d_dp := P 4.
Definition d_cp := P 5.

Definition d_K : nat := 4.                       
Definition d_zeros : list SemanticsSpec.value := List.repeat (hr_int 0) 16.
Definition d_done_block : SemanticsSpec.value := Block (int_of_nat 0, [hr_int 0]).

Definition d_globals : list (Ident.t * SemanticsSpec.value) :=
  [ (hr_has,  Vec (Array, d_hp))
  ; (hr_memo, Vec (Array, d_mp))
  ; (hr_next, Vec (Array, d_np))
  ; (hr_done, Vec (Array, d_dp)) ].

Definition d_locals : Malfunction.Ident.Map.t :=
  Malfunction.Ident.Map.add hr_x1 (Vec (Array, d_dp))
    (Malfunction.Ident.Map.add hr_x0 (Vec (Array, d_dp)) (fun _ => fail "")).

Definition d_cells (p : @pointer CanonicalPointer) : list SemanticsSpec.value :=
  if Int63.eqb p d_hp then d_zeros
  else if Int63.eqb p d_mp then d_zeros
  else if Int63.eqb p d_np then [hr_int 1]        
  else if Int63.eqb p d_dp then [d_done_block]
  else [].

Definition d_h0 : heapGen SemanticsSpec.value := (P 4, d_cells).

Definition d_node : SemanticsSpec.value :=
  Block (int_of_nat 1, [value_Int (Int, Z.of_nat 1);
                        Vec (Array, d_dp); Vec (Array, d_dp)]).
Definition d_hA := mk_fresh d_h0 d_cp.
Definition d_hB := mk_upd d_hA d_cp [d_node].
Definition d_hC := mk_upd d_hB d_mp (List.set d_zeros 0 (Vec (Array, d_cp))).
Definition d_hD := mk_upd d_hC d_hp (List.set d_zeros 0 (value_Int (Int, 1%Z))).
Definition d_hE := mk_upd d_hD d_np
                     (List.set [hr_int 1] 0 (value_Int (Int, Z.of_nat (1 + 1)))).

(** Build [Pair (Done, Done)] twice: same pointer, heap untouched. *)
Theorem hashcons_demo_shares (Hml : (3 < int_to_nat PArray.max_length)%nat) :
  SemanticsSpec.eval d_globals d_locals d_h0 (hr_pair_memo d_K) d_hE
    (Vec (Array, d_cp))
  /\ SemanticsSpec.eval d_globals d_locals d_hE (hr_pair_memo d_K) d_hE
       (Vec (Array, d_cp)).
Proof.
  assert (Hml1 : (1 <= int_to_nat PArray.max_length)%nat)
    by (eapply Nat.le_trans; [ | apply Nat.lt_le_incl; exact Hml ];
        repeat constructor).
  (* [Done] is a readable node with id 0, before and after the writes *)
  assert (Hid : forall h : heapGen SemanticsSpec.value,
             snd h d_dp = [d_done_block] ->
             hr_node_id h (Vec (Array, d_dp)) 0).
  { intros [w f] Hf. exists (0%nat), [hr_int 0].
    split; [ eexists; split; [ reflexivity | exact Hf ] | ].
    cbn. split; [ repeat constructor | ].
    split; [ exact Hml1 | reflexivity ]. }
  (* [eapply] alone would leave the tables, ids and heaps as evars *)
  eapply (hr_shares _ d_globals d_hp d_mp d_np) with
    (locals := d_locals) (h := d_h0) (K := d_K) (a := 0%nat) (b := 0%nat)
    (nid := 1%nat) (has := d_zeros) (memo := d_zeros) (nxt := [hr_int 1])
    (cptr := d_cp) (hA := d_hA) (hB := d_hB) (hC := d_hC) (hD := d_hD)
    (x0 := Vec (Array, d_dp)) (x1 := Vec (Array, d_dp)).
  (* [exact Hml] first: [cbn] on that goal expands [max_length] to a unary numeral *)
  all: solve [ exact Hml
             | reflexivity
             | ptr_ne
             | cbn; tauto
             | apply Hid; vm_compute; reflexivity
             | apply (proj1 (Z.leb_le _ _)); vm_compute; reflexivity
             | apply (proj1 (Z.ltb_lt _ _)); vm_compute; reflexivity
             | repeat constructor
             | apply mk_fresh_spec; vm_compute; reflexivity
             | apply mk_upd_spec ].
Qed.

(** ** Run 2: [B bool | Pair], sharing a leaf *)

Definition e_lf := P 1.                       
Definition e_lv := P 2.                       
Definition e_np := P 3.                       
Definition e_cp := P 4.                       

Definition e_K : nat := 4.
Definition e_n : nat := 1.                    

Definition e_globals : list (Ident.t * SemanticsSpec.value) :=
  [ (hb_lflags, Vec (Array, e_lf))
  ; (hb_lvals,  Vec (Array, e_lv))
  ; (hr_next,   Vec (Array, e_np)) ].

Definition e_lf0 : list SemanticsSpec.value := [hr_int 0; hr_int 0].
Definition e_lv0 : list SemanticsSpec.value := [hr_int 0; hr_int 0].

Definition e_cells (p : @pointer CanonicalPointer) : list SemanticsSpec.value :=
  if Int63.eqb p e_lf then e_lf0
  else if Int63.eqb p e_lv then e_lv0
  else if Int63.eqb p e_np then [hr_int 0]     
  else [].

Definition e_h0 : heapGen SemanticsSpec.value := (P 3, e_cells).

Definition e_node : SemanticsSpec.value :=
  Block (int_of_nat 0, [value_Int (Int, Z.of_nat 0);
                        value_Int (Int, Z.of_nat e_n)]).
Definition e_hA := mk_fresh e_h0 e_cp.
Definition e_hB := mk_upd e_hA e_cp [e_node].
Definition e_hC := mk_upd e_hB e_lv (List.set e_lv0 e_n (Vec (Array, e_cp))).
Definition e_hD := mk_upd e_hC e_lf (List.set e_lf0 e_n (value_Int (Int, 1%Z))).
Definition e_hE := mk_upd e_hD e_np
                     (List.set [hr_int 0] 0 (value_Int (Int, Z.of_nat (0 + 1)))).

(** Build [B b] twice: the first interns it, the second finds it. *)
Theorem hashcons_bool_demo_shares
    (Hml : (3 < int_to_nat PArray.max_length)%nat) :
  SemanticsSpec.eval e_globals (fun _ => fail "") e_h0
    (hb_constr_b e_K (hc_num e_n)) e_hE (Vec (Array, e_cp))
  /\ SemanticsSpec.eval e_globals (fun _ => fail "") e_hE
       (hb_constr_b e_K (hc_num e_n)) e_hE (Vec (Array, e_cp)).
Proof.
  assert (Hnum : forall h : heapGen SemanticsSpec.value,
             SemanticsSpec.eval e_globals (fun _ => fail "") h (hc_num e_n) h
               (value_Int (Int, Z.of_nat e_n))).
  { intros h. eapply hr_num_eval.
    apply (proj1 (Z.ltb_lt _ _)); vm_compute; reflexivity. }
  eapply (hb_shares _ e_globals e_lf e_lv e_np) with
    (locals := fun _ => fail "") (h := e_h0) (K := e_K) (n := e_n)
    (nid := 0%nat) (lf := e_lf0) (lv := e_lv0) (nxtc := [hr_int 0])
    (cptr := e_cp) (hA := e_hA) (hB := e_hB) (hC := e_hC) (hD := e_hD).
  all: solve [ exact Hml
             | reflexivity
             | ptr_ne
             | cbn; tauto
             | apply Hnum
             | apply (proj1 (Z.leb_le _ _)); vm_compute; reflexivity
             | apply (proj1 (Z.ltb_lt _ _)); vm_compute; reflexivity
             | repeat constructor
             | apply mk_fresh_spec; vm_compute; reflexivity
             | apply mk_upd_spec ].
Qed.

(** ** Run 3: [P (B b, P (B b, B b))], both layers stacked

    Five constructor applications, three cells. *)

Definition t_hp := P 1.   Definition t_mp := P 2.   Definition t_np := P 3.
Definition t_lf := P 4.   Definition t_lv := P 5.
Definition t_c1 := P 6.   Definition t_c2 := P 7.   Definition t_c3 := P 8.

Definition t_K : nat := 4.
Definition t_n : nat := 1.                     

Definition t_globals : list (Ident.t * SemanticsSpec.value) :=
  [ (hr_has,    Vec (Array, t_hp))
  ; (hr_memo,   Vec (Array, t_mp))
  ; (hr_next,   Vec (Array, t_np))
  ; (hb_lflags, Vec (Array, t_lf))
  ; (hb_lvals,  Vec (Array, t_lv)) ].

Definition t_has0  : list SemanticsSpec.value := List.repeat (hr_int 0) 16.
Definition t_memo0 : list SemanticsSpec.value := List.repeat (hr_int 0) 16.
Definition t_lf0   : list SemanticsSpec.value := [hr_int 0; hr_int 0].
Definition t_lv0   : list SemanticsSpec.value := [hr_int 0; hr_int 0].

Definition t_cells (p : @pointer CanonicalPointer) : list SemanticsSpec.value :=
  if Int63.eqb p t_hp then t_has0
  else if Int63.eqb p t_mp then t_memo0
  else if Int63.eqb p t_np then [hr_int 0]
  else if Int63.eqb p t_lf then t_lf0
  else if Int63.eqb p t_lv then t_lv0
  else [].

Definition t_h0 : heapGen SemanticsSpec.value := (P 5, t_cells).

Definition t_leaf : SemanticsSpec.value :=
  Block (int_of_nat 0, [value_Int (Int, Z.of_nat 0); value_Int (Int, Z.of_nat t_n)]).
Definition t_in : SemanticsSpec.value :=
  Block (int_of_nat 1, [value_Int (Int, Z.of_nat 1);
                        Vec (Array, t_c1); Vec (Array, t_c1)]).
Definition t_out : SemanticsSpec.value :=
  Block (int_of_nat 1, [value_Int (Int, Z.of_nat 2);
                        Vec (Array, t_c1); Vec (Array, t_c2)]).

(* step 1: intern the leaf.  counter 0 -> 1 *)
Definition t_nxt1 := List.set [hr_int 0] 0 (value_Int (Int, Z.of_nat (0 + 1))).
Definition t_h1A := mk_fresh t_h0 t_c1.
Definition t_h1B := mk_upd t_h1A t_c1 [t_leaf].
Definition t_h1C := mk_upd t_h1B t_lv (List.set t_lv0 t_n (Vec (Array, t_c1))).
Definition t_h1D := mk_upd t_h1C t_lf (List.set t_lf0 t_n (value_Int (Int, 1%Z))).
Definition t_h1  := mk_upd t_h1D t_np t_nxt1.

(* step 2: the inner pair, key 0.  counter 1 -> 2 *)
Definition t_memo1 := List.set t_memo0 (0 * t_K + 0) (Vec (Array, t_c2)).
Definition t_has1  := List.set t_has0  (0 * t_K + 0) (value_Int (Int, 1%Z)).
Definition t_nxt2  := List.set t_nxt1 0 (value_Int (Int, Z.of_nat (1 + 1))).
Definition t_h2A := mk_fresh t_h1 t_c2.
Definition t_h2B := mk_upd t_h2A t_c2 [t_in].
Definition t_h2C := mk_upd t_h2B t_mp t_memo1.
Definition t_h2D := mk_upd t_h2C t_hp t_has1.
Definition t_h2  := mk_upd t_h2D t_np t_nxt2.

(* step 3: the outer pair, key 1.  counter 2 -> 3 *)
Definition t_memo2 := List.set t_memo1 (0 * t_K + 1) (Vec (Array, t_c3)).
Definition t_has2  := List.set t_has1  (0 * t_K + 1) (value_Int (Int, 1%Z)).
Definition t_nxt3  := List.set t_nxt2 0 (value_Int (Int, Z.of_nat (2 + 1))).
Definition t_h3A := mk_fresh t_h2 t_c3.
Definition t_h3B := mk_upd t_h3A t_c3 [t_out].
Definition t_h3C := mk_upd t_h3B t_mp t_memo2.
Definition t_h3D := mk_upd t_h3C t_hp t_has2.
Definition t_h3  := mk_upd t_h3D t_np t_nxt3.

(** [t_term] is not written out: it is [compile] applied to [t_src]. *)

Definition mk_ind (nm : ident) (ars : list nat) : one_inductive_body :=
  {| ind_name := nm;
     ind_propositional := false;
     ind_kelim := IntoAny;
     ind_ctors := List.map (fun n => {| cstr_name := nm; cstr_nargs := n |}) ars;
     ind_projs := [] |}.

Definition kn_u : kername := (MPfile ["Demo"], "u").
Definition kn_b : kername := (MPfile ["Demo"], "bool").
Definition ind_u : inductive := {| inductive_mind := kn_u; inductive_ind := 0 |}.
Definition ind_b : inductive := {| inductive_mind := kn_b; inductive_ind := 0 |}.

(* [u = B of bool | Pair of (u * u)] has arities [1; 2]; [bool] has [0; 0]. *)
Definition t_Sigma : global_declarations :=
  [ (kn_u, InductiveDecl {| ind_finite := Finite; ind_npars := 0;
                            ind_bodies := [mk_ind "u" [1; 2]] |})
  ; (kn_b, InductiveDecl {| ind_finite := Finite; ind_npars := 0;
                            ind_bodies := [mk_ind "bool" [0; 0]] |}) ].

Definition src_b : term := tConstruct ind_b 1 [].          
Definition t_src : term :=                                 
  tConstruct ind_u 1
    [ tConstruct ind_u 0 [src_b]
    ; tConstruct ind_u 1 [ tConstruct ind_u 0 [src_b]
                         ; tConstruct ind_u 0 [src_b] ] ].

(* The stack: the leaf/pair layer on top, the default backend underneath. *)
Definition t_uci := hb_uci t_K ind_u uci.
Definition t_uei := hb_uei ind_u uei.
Definition t_upi := hb_upi ind_u upi.

Definition t_b : Malfunction.t := hc_num t_n.

Definition t_term : Malfunction.t := compile t_Sigma t_uci t_uei t_upi t_src.

(* the [bool] went through the default backend and became the immediate [1] *)
Lemma t_term_shape :
  t_term = hr_constr_pair t_K (hb_constr_b t_K t_b)
             (hr_constr_pair t_K (hb_constr_b t_K t_b) (hb_constr_b t_K t_b)).
Proof. reflexivity. Qed.

(** The three [B b] occurrences are one cell, visible in the two blocks. *)
Theorem hashcons_tree_shares (Hml : (3 < int_to_nat PArray.max_length)%nat) :
  SemanticsSpec.eval t_globals (fun _ => fail "") t_h0 t_term t_h3
    (Vec (Array, t_c3))
  /\ snd t_h3 t_c2 = [t_in]
  /\ snd t_h3 t_c3 = [t_out].
Proof.
  assert (Hnum : forall h : heapGen SemanticsSpec.value,
             SemanticsSpec.eval t_globals (fun _ => fail "") h t_b h
               (value_Int (Int, Z.of_nat t_n)))
    by (intros h; eapply hr_num_eval;
        apply (proj1 (Z.ltb_lt _ _)); vm_compute; reflexivity).
  assert (Hid : forall (h : heapGen SemanticsSpec.value) c i rest,
             snd h c = [Block (int_of_nat 1, value_Int (Int, Z.of_nat i) :: rest)] ->
             (List.length rest <= 2)%nat ->
             hr_node_id h (Vec (Array, c)) i).
  { intros [w f] c i rest Hf Hlen. cbn in Hf.
    exists 1%nat, (value_Int (Int, Z.of_nat i) :: rest).
    split; [ eexists; split; [ reflexivity | exact Hf ] | ].
    split; [ cbn [List.length]; apply Nat.lt_0_succ | ].
    split; [ | reflexivity ].
    cbn [List.length]. eapply Nat.le_trans;
      [ apply le_n_S; exact Hlen | apply Nat.lt_le_incl; exact Hml ]. }
  assert (Hidleaf : forall h : heapGen SemanticsSpec.value,
             snd h t_c1 = [t_leaf] -> hr_node_id h (Vec (Array, t_c1)) 0).
  { intros [w f] Hf. cbn in Hf.
    exists 0%nat, [value_Int (Int, Z.of_nat 0); value_Int (Int, Z.of_nat t_n)].
    split; [ eexists; split; [ reflexivity | exact Hf ] | ].
    split; [ cbn [List.length]; apply Nat.lt_0_succ | ].
    split; [ | reflexivity ].
    cbn [List.length]. eapply Nat.le_trans;
      [ | apply Nat.lt_le_incl; exact Hml ]; repeat constructor. }
  assert (Hleaf1 : SemanticsSpec.eval t_globals (fun _ => fail "") t_h0
                     (hb_constr_b t_K t_b) t_h1 (Vec (Array, t_c1))).
  { eapply (hb_leaf_miss _ t_globals t_lf t_lv t_np) with
      (locals := fun _ => fail "") (h := t_h0) (K := t_K) (n := t_n)
      (nid := 0%nat) (lf := t_lf0) (lv := t_lv0) (nxtc := [hr_int 0])
      (cptr := t_c1) (hA := t_h1A) (hB := t_h1B) (hC := t_h1C) (hD := t_h1D).
    all: solve [ exact Hml | reflexivity | ptr_ne | cbn; tauto | apply Hnum
               | apply (proj1 (Z.leb_le _ _)); vm_compute; reflexivity
               | apply (proj1 (Z.ltb_lt _ _)); vm_compute; reflexivity
               | repeat constructor
               | apply mk_fresh_spec; vm_compute; reflexivity
               | apply mk_upd_spec ]. }
  assert (Hhit : forall h : heapGen SemanticsSpec.value,
             snd h t_lf = List.set t_lf0 t_n (value_Int (Int, 1%Z)) ->
             snd h t_lv = List.set t_lv0 t_n (Vec (Array, t_c1)) ->
             SemanticsSpec.eval t_globals (fun _ => fail "") h
               (hb_constr_b t_K t_b) h (Vec (Array, t_c1))).
  { intros [w f] Hf Hv. cbn in Hf, Hv.
    eassert (Hh : SemanticsSpec.eval t_globals (fun _ => fail "") (w, f)
                    (hb_constr_b t_K t_b) (w, f) _).
    { eapply (hb_leaf_hit t_globals t_lf t_lv) with
        (locals := fun _ => fail "") (K := t_K) (n := t_n)
        (lf := List.set t_lf0 t_n (value_Int (Int, 1%Z)))
        (lv := List.set t_lv0 t_n (Vec (Array, t_c1))).
      all: solve [ reflexivity | ptr_ne | cbn; tauto | apply Hnum
                 | exact Hf | exact Hv | repeat constructor
                 | vm_compute; reflexivity ]. }
    revert Hh. vm_compute (nth t_n (List.set t_lv0 t_n (Vec (Array, t_c1)))
                             (fail "")). exact (fun x => x). }
  assert (Hinner : SemanticsSpec.eval t_globals (fun _ => fail "") t_h1
                     (hr_constr_pair t_K (hb_constr_b t_K t_b)
                        (hb_constr_b t_K t_b)) t_h2 (Vec (Array, t_c2))).
  { eapply (hr_pair_miss_full _ t_globals t_hp t_mp t_np) with
      (locals := fun _ => fail "") (h0 := t_h1) (h1 := t_h1) (h := t_h1)
      (K := t_K) (a := 0%nat) (b := 0%nat) (nid := 1%nat)
      (has := t_has0) (memo := t_memo0) (nxt := t_nxt1)
      (cptr := t_c2) (hA := t_h2A) (hB := t_h2B) (hC := t_h2C) (hD := t_h2D)
      (x0 := Vec (Array, t_c1)) (x1 := Vec (Array, t_c1)).
    all: solve [ exact Hml | reflexivity | ptr_ne | cbn; tauto
               | apply Hhit; reflexivity
               | apply Hidleaf; reflexivity
               | apply (proj1 (Z.leb_le _ _)); vm_compute; reflexivity
               | apply (proj1 (Z.ltb_lt _ _)); vm_compute; reflexivity
               | repeat constructor
               | apply mk_fresh_spec; vm_compute; reflexivity
               | apply mk_upd_spec ]. }
  split; [ | split; [ vm_compute; reflexivity | vm_compute; reflexivity ] ].
  rewrite t_term_shape.
  eapply (hr_pair_miss_full _ t_globals t_hp t_mp t_np) with
    (locals := fun _ => fail "") (h0 := t_h0) (h1 := t_h1) (h := t_h2)
    (K := t_K) (a := 0%nat) (b := 1%nat) (nid := 2%nat)
    (has := t_has1) (memo := t_memo1) (nxt := t_nxt2)
    (cptr := t_c3) (hA := t_h3A) (hB := t_h3B) (hC := t_h3C) (hD := t_h3D)
    (x0 := Vec (Array, t_c1)) (x1 := Vec (Array, t_c2)).
  all: solve [ exact Hml | exact Hleaf1 | exact Hinner | reflexivity | ptr_ne
             | cbn; tauto
             | apply Hidleaf; reflexivity
             | eapply Hid; [ reflexivity | repeat constructor ]
             | apply (proj1 (Z.leb_le _ _)); vm_compute; reflexivity
             | apply (proj1 (Z.ltb_lt _ _)); vm_compute; reflexivity
             | repeat constructor
             | apply mk_fresh_spec; vm_compute; reflexivity
             | apply mk_upd_spec ].
Qed.

