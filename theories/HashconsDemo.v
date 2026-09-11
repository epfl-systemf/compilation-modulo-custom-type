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
     Hashcons HashconsRec HashconsBool DefaultCorrect.
From MetaRocq Require Import EWcbvEvalNamed.
From MetaRocq.Erasure Require Import EWcbvEval EPrimitive.
From MetaRocq.Common Require Import Primitive.
From MetaRocq.Utils Require Import utils.
From Equations Require Import Equations.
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

(** * Source program, compiled, with the correctness theorem applied

    The simplest hash-consing backend: an all-nullary enumeration, from
    [Hashcons.v].  Everything the *inner* backend owes is a hypothesis. *)

Local Existing Instance CanonicalPointer.
Local Existing Instance CanonicalHeapFixed.
Open Scope bs.

Definition mk_ind (nm : ident) (ars : list nat) : one_inductive_body :=
  {| ind_name := nm;
     ind_propositional := false;
     ind_kelim := IntoAny;
     ind_ctors := List.map (fun n => {| cstr_name := nm; cstr_nargs := n |}) ars;
     ind_projs := [] |}.

Definition kn_c : kername := (MPfile ["Demo"], "colour").
Definition ind_c : inductive := {| inductive_mind := kn_c; inductive_ind := 0 |}.

(* [colour = Red | Green | Blue] *)
Definition c_Sigma : global_declarations :=
  [ (kn_c, InductiveDecl {| ind_finite := Finite; ind_npars := 0;
                            ind_bodies := [mk_ind "colour" [0; 0; 0]] |}) ].

Definition c_src : term := tConstruct ind_c 2 [].
Definition c_val : EWcbvEvalNamed.value := vConstruct ind_c 2 [].

Definition c_uci := hc_uci ind_c uci.
Definition c_uei := hc_uei ind_c uei.
Definition c_upi := hc_upi ind_c upi.

Definition c_term : Malfunction.t := compile c_Sigma c_uci c_uei c_upi c_src.

Lemma c_src_eval : EWcbvEvalNamed.eval c_Sigma [] c_src c_val.
Proof. eapply EWcbvEvalNamed.eval_construct_block_empty. reflexivity. Qed.

Lemma small_lt_wB (n : nat) :
  (Z.of_nat n < Malfunction.Int63.wB)%Z ->
  (n < BinInt.Z.to_nat Malfunction.Int63.wB)%nat.
Proof.
  intros Hn. apply (proj2 (Nat2Z.inj_lt _ _)).
  rewrite Z2Nat.id by apply wB_nonneg. exact Hn.
Qed.

Section Correct.
  Context `{Heap}.
  Context (HF : HeapFacts).
  Variable fptr vptr : pointer.
  Variable inv : world hc_backend -> heap -> EWcbvEvalNamed.value ->
                 SemanticsSpec.value -> Prop.

  Local Notation VR :=
    (val_rel c_Sigma c_uci c_uei c_upi hc_backend hc_vbackend inv).
  Local Notation WP :=
    (wpres c_Sigma c_uci c_uei c_upi hc_backend hc_vbackend inv).
  Local Notation WF := (hc_wf_world fptr vptr 3 HF).
  Local Notation GO := (hc_globals_ok fptr vptr).

  Hypothesis inv_mine : forall W h m x,
    inv W h (vConstruct ind_c m []) x <-> hc_rep W h m x.
  Hypothesis Hml : (1 <= int_to_nat PArray.max_length)%nat.
  Hypothesis hf_room_all : forall h : heapGen SemanticsSpec.value, hf_room h.

  (* what the inner backend owes *)
  Hypothesis inner_uci_correct :
    forall globals locals i num_args m args es W h Wn hn xs cn,
      i <> ind_c -> GO globals ->
      lookup_constructor_args c_Sigma i = Some num_args ->
      nth_error num_args m = Some cn ->
      (List.length args <= cn)%nat ->
      nth_error num_args m = Some (List.length args) ->
      (List.length num_args < BinInt.Z.to_nat Malfunction.Int63.wB)%nat ->
      (List.length args < int_to_nat PArray.max_length)%nat ->
      Forall2_acc (SemanticsSpec.eval globals locals) h es hn xs ->
      WP W h Wn hn -> WF Wn hn ->
      Forall2 (VR Wn hn) args xs ->
      Forall (wf_value c_Sigma) args ->
      exists W' h' x,
        SemanticsSpec.eval globals locals h (uci i num_args m es) h' x /\
        WP Wn hn W' h' /\ WF W' h' /\ VR W' h' (vConstruct i m args) x.
  Hypothesis inner_uci_wf :
    forall i num_args m es t', uci i num_args m es <> Malfunction.Mapply (t', []).
  Hypothesis inner_uei_wf :
    forall i num_args discr brs t',
      uei i num_args discr brs <> Malfunction.Mapply (t', []).
  Hypothesis upi_wf :
    forall i args nargs e t', c_upi i args nargs e <> Malfunction.Mapply (t', []).
  Hypothesis uprim_strings :
    forall globals locals h a p' Gamma,
      EWcbvEval.eval_primitive (EWcbvEvalNamed.eval c_Sigma Gamma)
        (Primitive.primString; EPrimitive.primStringModel a) p' ->
      SemanticsSpec.eval globals locals h
        (compile c_Sigma c_uci c_uei c_upi
           (tPrim (Primitive.primString; EPrimitive.primStringModel a)))
        h (to_primitive p').
  Hypothesis uprim_arrays :
    forall globals locals h a p' Gamma,
      EWcbvEval.eval_primitive (EWcbvEvalNamed.eval c_Sigma Gamma)
        (Primitive.primArray; EPrimitive.primArrayModel a) p' ->
      SemanticsSpec.eval globals locals h
        (compile c_Sigma c_uci c_uei c_upi
           (tPrim (Primitive.primArray; EPrimitive.primArrayModel a)))
        h (to_primitive p').

  Theorem c_correct (Sigma' : list (Ident.t * SemanticsSpec.value))
      (Gamma' : Malfunction.Ident.Map.t)
      (W : world hc_backend) (h : heap) :
    env_rel (VR W h) [] Gamma' ->
    malfunction_env_rel c_Sigma c_uci c_uei c_upi hc_backend hc_vbackend inv
      Sigma' W h ->
    GO Sigma' ->
    WF W h ->
    exists v W' h',
      SemanticsSpec.eval Sigma' Gamma' h c_term h' v
      /\ WP W h W' h'
      /\ WF W' h'
      /\ VR W' h' c_val v.
  Proof.
    intros HG HS Hgo Hww.
    unfold c_term.
    eapply forward_sim; try eassumption.
    - (* the layer's obligation, given the inner backend's *)
      eapply hc_uci_correct; try eassumption.
      + intros num_args k n Hlk Hn.
        vm_compute in Hlk. inversion Hlk; subst; clear Hlk.
        destruct k as [ | [ | [ | k ] ] ]; cbn in Hn.
        1-3: inversion Hn; subst; (split; [ reflexivity | repeat constructor ]).
        destruct k; cbn in Hn; discriminate.
      + apply hc_small; repeat constructor.
    - intros i num_args m es t'. unfold c_uci, hc_uci.
      destruct (i == ind_c); [ apply hc_constr_wf | apply inner_uci_wf ].
    - intros i mb ob Hlk.
      unfold c_Sigma, EGlobalEnv.lookup_inductive,
             EGlobalEnv.lookup_minductive in Hlk.
      cbn in Hlk.
      destruct (eqb_spec (inductive_mind i) kn_c) as [Eu | Nu]; cbn in Hlk;
        [ | discriminate ].
      destruct (inductive_ind i) as [ | k ]; cbn in Hlk;
        [ | destruct k; cbn in Hlk; discriminate ].
      inversion Hlk; subst; clear Hlk.
      split; [ apply small_lt_wB; apply hc_small; repeat constructor | ].
      intros n b Hn. destruct n as [ | [ | [ | n ] ] ];
        cbn [nth_error mk_ind EAst.ind_ctors List.map] in Hn.
      1-3: inversion Hn; subst; cbn [EAst.cstr_nargs];
           eapply Nat.lt_le_trans; [ | exact Hml ]; repeat constructor.
      destruct n; cbn in Hn; discriminate.
    - intros c decl body Hd.
      unfold c_Sigma, EGlobalEnv.declared_constant in Hd. cbn in Hd.
      destruct (eqb_spec c kn_c); cbn in Hd; discriminate.
    - reflexivity.
    - constructor.
    - repeat constructor.
    - reflexivity.
    - constructor.
    - exact c_src_eval.
  Qed.
End Correct.
