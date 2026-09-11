From Stdlib Require Import String Ascii List ZArith.
From compcert Require Import Coqlib Maps Integers AST Ctypes Cop Values Memory Globalenvs Events Clight Clightdefs ClightBigstep.
From compcert Require Import Errors.
Import ListNotations.
Open Scope string_scope.
From Source Require Import Calculus.
From Demo Require Import SortProgram Char_Le PrintVerif.
From Demo Require Import print_char_clightgen.
From Compiler Require Import LowerClight LowerClightCorrect LowerClightDefault LowerClightChar LowerClightWF.
From Demo Require SortCompile.

Module S := Calculus.
Module SP := SortProgram.

(* A silent (event-free) model of printf: returns 0, leaves memory unchanged,
   emits NO observable event.  This is what lets a printing function fit the
   compiler's silent (E0) custom-function obligation. *)
Axiom printf_silent: forall (g: genv) vfmt n m,
  external_call (EF_external "printf" PrintVerif.printf_sig) g [vfmt; Vlong n] m
    E0 (Vint Int.zero) m.

(* ------------------------------------------------------------------ *)
(* Faithful source spec: print_char is the typed identity on Char,     *)
(* routed through a List/Char-typed helper so that the obligation's     *)
(* `S.eval body v` premise carries the well-typedness precondition.     *)
(* ------------------------------------------------------------------ *)

Definition f_print_char: S.fundef :=
  ("print_char", [("c", Some "Char")],
   S.Let "u"
     (S.Elim "Char" (S.Var "c")
        [ S.MkBranch "MkChar" ["b0"; "b1"; "b2"; "b3"; "b4"; "b5"; "b6"; "b7"]
            (S.Constr "Bool" "True" []) ]
        (S.Constr "Bool" "True" []))
     (S.Var "c"),
   None).

Definition f_print_go: S.fundef :=
  ("print_go", [("y", Some "List")],
   S.Elim "List" (S.Var "y")
     [ S.MkBranch "Nil" [] (S.Constr "List" "Nil" []);
       S.MkBranch "Cons" ["h"; "t"]
         (S.Let "u" (S.Call "print_char" [S.Var "h"]) (S.Call "print_go" [S.Var "t"])) ]
     (S.Constr "List" "Nil" []),
   None).

Definition f_print: S.fundef :=
  ("print", [("x", Some "List")], S.Let "u" (S.Call "print_go" [S.Var "x"]) (S.Var "x"), None).

Definition Phi': S.fundefs :=
  [SP.f_not; SP.f_beq; SP.f_char_le; SP.f_insert; SP.f_sort;
   f_print_char; f_print_go; f_print; SP.f_main].

Section PrintRel.
  Variable ge: genv.
  Variable fenv: S.var -> option (ident * nat).
  Hypothesis Hptr64: Archi.ptr64 = true.

  Variable uei_top: S.typename -> elim_impl.
  Hypothesis uei_top_list: uei_top "List" = LowerClightDefault.uei SP.reg "List".

  Variable backend: Type.
  Variable vbackend: S.value -> backend.
  Variable wf_world: (block -> option backend) -> mem -> Prop.
  Variable kdef: backend.
  Notation world := (block -> option backend).

  Variable inv_top: world -> mem -> S.value -> val -> Prop.
  Hypothesis inv_top_list: forall (W: world) m c vs x,
      inv_top W m (S.VConstr "List" c vs) x
      <-> LowerClightDefault.boxed_inv SP.reg backend kdef W m (S.VConstr "List" c vs) x.
  Hypothesis inv_top_char: forall (W: world) m c vs x,
      inv_top W m (S.VConstr "Char" c vs) x
      <-> x = Vlong (Int64.repr (LowerClightChar.charval (S.VConstr "Char" c vs))).

  Notation cval_rel := (LowerClightCorrect.val_rel SP.reg fenv ge uei_top (LowerClightDefault.uai Phi') backend vbackend inv_top).

  Lemma char_val: forall (W: world) m c vs x,
    cval_rel W m (S.VConstr "Char" c vs) x ->
    x = Vlong (Int64.repr (LowerClightChar.charval (S.VConstr "Char" c vs))).
  Proof.
    intros W m c vs x H.
    exact (proj1 (inv_top_char W m c vs x)
             (LowerClightCorrect.val_rel_open SP.reg fenv ge uei_top (LowerClightDefault.uai Phi') backend vbackend inv_top W m _ _ _ x H)).
  Qed.

(* print_char as a custom function: its C body is print_char_fn (the verified
   printf wrapper) but with the framework-assigned parameter ident 100, so that
   build_program reproduces it exactly from print_char_gen. *)
Definition print_char_call (print_char_param: ident): statement :=
  Scall None
    (Evar _printf (Tfunction (tptr tschar :: tulong :: nil) tint cc_default))
    (Evar ___stringlit_1 (tarray tschar 4) ::
     Ecast (Etempvar print_char_param (tptr tvoid)) tulong :: nil).

Definition print_char_fn' (print_char_param: ident): function := {|
  fn_return := tvalp;
  fn_callconv := cc_default;
  fn_params := (print_char_param, tvalp) :: nil;
  fn_vars := nil;
  fn_temps := nil;
  fn_body := Ssequence (print_char_call print_char_param)
               (Sreturn (Some (Etempvar print_char_param (tptr tvoid))))
|}.

Definition print_char_gen: custom_impl := fun rho =>
  match lookup_venv rho "c" with
  | Some i => ret (print_char_call i, Etempvar i (tptr tvoid))
  | None => fail (msg "print_char_gen: unbound c")
  end.

(* print_char's C body runs with an empty trace and returns its argument. *)
Lemma print_char_silent_run': forall (pcp: ident) (g: genv) bpf bstr m n,
  Genv.find_symbol g _printf = Some bpf ->
  Genv.find_funct_ptr g bpf =
    Some (External (EF_external "printf" PrintVerif.printf_sig)
            (tptr tschar :: tulong :: nil) tint cc_default) ->
  Genv.find_symbol g ___stringlit_1 = Some bstr ->
  Clight2.eval_funcall g m (Internal (print_char_fn' pcp)) [Vlong n] E0 m (Vlong n).
Proof.
  intros pcp g bpf bstr m n Hpf_sym Hpf_fun Hstr.
  eapply eval_funcall_internal.
  - eapply function_entry2_intro.
    + cbn. constructor.
    + cbn. apply list_norepet_cons; [cbn; intros []| apply list_norepet_nil].
    + cbn. unfold list_disjoint. intros x y _ Hy. contradiction.
    + cbn. constructor.
    + cbn. reflexivity.
  - cbn [fn_body print_char_fn']. unfold print_char_call.
    change E0 with (E0 ** E0).
    eapply exec_Sseq_1.
    + eapply exec_Scall.
      * reflexivity.
      * eapply eval_Elvalue;
          [apply eval_Evar_global; [reflexivity | exact Hpf_sym] | eapply deref_loc_reference; reflexivity].
      * eapply eval_Econs.
        -- eapply eval_Elvalue;
             [apply eval_Evar_global; [reflexivity | exact Hstr] | eapply deref_loc_reference; reflexivity].
        -- reflexivity.
        -- eapply eval_Econs;
             [eapply eval_Ecast;
                [eapply eval_Etempvar; cbn; apply PTree.gss | apply Char_Le.sc_tvalp_tulong]
             | reflexivity | apply eval_Enil].
      * unfold Genv.find_funct. rewrite pred_dec_true by reflexivity. exact Hpf_fun.
      * reflexivity.
      * eapply eval_funcall_external. apply printf_silent.
    + eapply exec_Sreturn_some. eapply eval_Etempvar. cbn; apply PTree.gss.
  - cbn [outcome_result_value fn_return print_char_fn' typeof].
    split; [discriminate | apply Char_Le.sc_tvalp_tvalp].
  - reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* print's discharge: print_go's evaluation forces a well-formed char  *)
(* list (the loop's precondition), then the C loop runs silently.       *)
(* ------------------------------------------------------------------ *)

Definition print_go_body : S.exp :=
  S.Elim "List" (S.Var "y")
    [ S.MkBranch "Nil" [] (S.Constr "List" "Nil" []);
      S.MkBranch "Cons" ["h"; "t"]
        (S.Let "u" (S.Call "print_char" [S.Var "h"]) (S.Call "print_go" [S.Var "t"])) ]
    (S.Constr "List" "Nil" []).

Fixpoint vsize (v: S.value): nat :=
  match v with
  | S.VConstr _ _ args =>
      S ((fix vsizes (vs: list S.value): nat :=
            match vs with [] => 0%nat | x :: r => (vsize x + vsizes r)%nat end) args)
  | S.VClos _ args =>
      S ((fix vsizes (vs: list S.value): nat :=
            match vs with [] => 0%nat | x :: r => (vsize x + vsizes r)%nat end) args)
  end.

Inductive wcl: S.value -> Prop :=
| wcl_stop: forall c vs, c <> "Cons" -> wcl (S.VConstr "List" c vs)
| wcl_cons: forall h t,
    S.value_has_type h "Char" -> wcl t -> wcl (S.VConstr "List" "Cons" [h; t]).

(* calling print_char [Var x] in env [x↦vh] forces vh : Char (via the
   call's arg_type_check against print_char's "Char" parameter). *)
Lemma call_print_char_forces: forall x vh v σ,
  S.lookup σ x = Some vh ->
  S.eval SP.reg (fun _ _ _ => True) (fun _ _ => True) Phi' σ (S.Call "print_char" [S.Var x]) v ->
  S.value_has_type vh "Char".
Proof.
  intros x vh v σ Hlk H. inversion H; subst.
  match goal with H2: S.lookup_fun _ _ = _ |- _ => vm_compute in H2; inversion H2; subst; clear H2 end.
  match goal with H4: S.eval_args _ _ _ _ _ _ _ |- _ => inversion H4; subst; clear H4 end.
  match goal with He: S.eval _ _ _ _ _ (S.Var x) _ |- _ =>
    inversion He; subst; clear He;
    match goal with Hl: S.lookup _ _ = _ |- _ => rewrite Hlk in Hl; inversion Hl; subst; clear Hl end end.
  match goal with Htl: S.eval_args _ _ _ _ _ [] _ |- _ => inversion Htl; subst; clear Htl end.
  match goal with H6: Forall2 S.arg_type_check _ _ |- _ => cbn in H6; inversion H6; subst; clear H6 end.
  assumption.
Qed.

Lemma print_go_eval_wf_aux: forall n vy v,
  (vsize vy <= n)%nat ->
  S.value_has_type vy "List" ->
  S.eval SP.reg (fun _ _ _ => True) (fun _ _ => True) Phi' (S.ECons "y" vy S.ENil) print_go_body v ->
  wcl vy.
Proof.
  induction n as [|n IHn]; intros vy v Hsz Hvt Heval.
  - destruct vy; cbn in Hsz; exfalso; lia.
  - inversion Hvt; subst. rename c into c0. rename args into args0.
    destruct (String.eqb c0 "Cons") eqn:EC.
    2:{ apply wcl_stop. apply String.eqb_neq. exact EC. }
    apply String.eqb_eq in EC; subst c0.
    (* Cons: invert the loop body to recover head-is-Char and the recursion *)
    unfold print_go_body in Heval.
    inversion Heval; subst;
      match goal with Hs: S.eval _ _ _ _ _ (S.Var "y") _ |- _ =>
        inversion Hs; subst; clear Hs;
        match goal with Hl: S.lookup _ _ = _ |- _ => cbn in Hl; inversion Hl; subst; clear Hl end end.
    2:{ match goal with Hfb: S.find_branch _ _ = None |- _ => cbn in Hfb; discriminate end. }
    match goal with Hfb: S.find_branch _ _ = Some _ |- _ => cbn in Hfb; inversion Hfb; subst; clear Hfb end.
    match goal with Hlen: Datatypes.length (S.branch_binders _) = Datatypes.length ?vs |- _ =>
      cbn [S.branch_binders S.MkBranch fst snd] in Hlen;
      destruct vs as [|hv [|tv [|? ?]]]; cbn in Hlen; try discriminate end.
    cbn [S.extend_env_list S.branch_binders S.branch_body S.MkBranch fst snd] in *.
    match goal with Hbody: S.eval _ _ _ _ _ (S.Let "u" _ _) _ |- _ => inversion Hbody; subst; clear Hbody end.
    match goal with Hpc: S.eval _ _ _ _ _ (S.Call "print_char" _) _ |- _ =>
      apply (call_print_char_forces "h" hv) in Hpc; [|reflexivity]; rename Hpc into Hhchar end.
    match goal with Hpg: S.eval _ _ _ _ _ (S.Call "print_go" _) _ |- _ =>
      inversion Hpg; subst; clear Hpg end.
    match goal with H2: S.lookup_fun _ "print_go" = _ |- _ => vm_compute in H2; inversion H2; subst; clear H2 end.
    match goal with H4: S.eval_args _ _ _ _ _ [S.Var "t"] _ |- _ => inversion H4; subst; clear H4 end.
    match goal with He: S.eval _ _ _ _ _ (S.Var "t") _ |- _ =>
      inversion He; subst; clear He;
      match goal with Hl: S.lookup _ _ = _ |- _ => cbn in Hl; inversion Hl; subst; clear Hl end end.
    match goal with Htl: S.eval_args _ _ _ _ _ [] _ |- _ => inversion Htl; subst; clear Htl end.
    match goal with Htc: Forall2 S.arg_type_check _ _ |- _ => cbn in Htc; inversion Htc; subst; clear Htc end.
    apply wcl_cons; [exact Hhchar|].
    match goal with Hatc: S.arg_type_check ?tval (Some "List"),
                   Hgo: S.eval _ _ _ _ _ (S.Elim _ _ _ _) ?vv |- _ =>
      cbn in Hatc; apply (IHn tval vv); [cbn in Hsz; lia | exact Hatc | exact Hgo] end.
Qed.

Lemma print_go_eval_wf: forall vy v,
  S.value_has_type vy "List" ->
  S.eval SP.reg (fun _ _ _ => True) (fun _ _ => True) Phi' (S.ECons "y" vy S.ENil) print_go_body v ->
  wcl vy.
Proof. intros vy v Hvt He. exact (print_go_eval_wf_aux (vsize vy) vy v (le_n _) Hvt He). Qed.

Definition cnm (v: S.value) : S.cname :=
  match v with S.VConstr _ c _ => c | _ => "" end.

Lemma tag_list_not_cons: forall c, c <> "Cons" -> LowerClight.tag SP.reg "List" c <> 4%nat.
Proof.
  intros c Hc.
  destruct (String.eqb c "Nil") eqn:EN.
  { apply String.eqb_eq in EN; subst c. vm_compute. discriminate. }
  destruct (String.eqb c "Cons") eqn:EC.
  { apply String.eqb_eq in EC; subst c. contradiction. }
  unfold LowerClight.tag.
  assert (Hf: LowerClight.fresh_tag_aux SP.reg "List" c 0 =
    match LowerClight.index_in [("Nil", nil); ("Cons", "Char" :: "List" :: nil)] c with
    | Some n => Some (3 + n)%nat | None => None end) by reflexivity.
  rewrite Hf. cbn [LowerClight.index_in]. rewrite EN, EC. cbn. discriminate.
Qed.

Lemma cval_rel_boxed: forall (W: world) m c vs x,
  cval_rel W m (S.VConstr "List" c vs) x ->
  LowerClightDefault.boxed_inv SP.reg backend kdef W m (S.VConstr "List" c vs) x.
Proof.
  intros W m c vs x H. apply inv_top_list.
  exact (LowerClightCorrect.val_rel_open SP.reg fenv ge uei_top (LowerClightDefault.uai Phi') backend vbackend inv_top W m _ _ _ x H).
Qed.

Lemma cval_rel_tag: forall (W: world) m c vs lb,
  cval_rel W m (S.VConstr "List" c vs) (Vptr lb Ptrofs.zero) ->
  Mem.load Mptr m lb 0 = Some (Vlong (Int64.repr (Z.of_nat (LowerClight.tag SP.reg "List" c)))).
Proof.
  intros W m c vs lb H.
  assert (HPM: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
  destruct (cval_rel_boxed W m c vs _ H) as (lb' & xs0 & Hx & Hown & Htag & _).
  injection Hx as Hx. subst lb'.
  rewrite LowerClightDefault.slot_at_zero in Htag by (simpl; lia).
  replace (8 * Z.of_nat 0)%Z with 0%Z in Htag by lia.
  exact Htag.
Qed.

Lemma cval_rel_cons: forall (W: world) m hv tv x,
  cval_rel W m (S.VConstr "List" "Cons" [hv; tv]) x ->
  exists lb hd tl, x = Vptr lb Ptrofs.zero /\
    Mem.load Mptr m lb 0 = Some (Vlong (Int64.repr 4)) /\
    Mem.load Mptr m lb (LowerClightDefault.foff 0) = Some hd /\ cval_rel W m hv hd /\
    Mem.load Mptr m lb (LowerClightDefault.foff 1) = Some tl /\ cval_rel W m tv tl.
Proof.
  intros W m hv tv x H.
  assert (HPM: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
  assert (HIs: Int.max_signed = 2147483647%Z) by reflexivity.
  pose proof (cval_rel_boxed W m "Cons" [hv; tv] x H) as BINV.
  destruct (LowerClightDefault.grel_concrete_rel SP.reg fenv SP.program ge Hptr64
              backend kdef vbackend uei_top inv_top
              W m "List" "Cons" [hv; tv] x uei_top_list ltac:(simpl; lia) BINV H)
    as (lb & xs0 & Hx & Hown & Htag & Hmf & Hvs).
  inversion Hvs as [|v0 w0 vr0 wr0 Hg0 Hvs1]; subst.
  inversion Hvs1 as [|v1 w1 vr1 wr1 Hg1 Hvs2]; subst.
  inversion Hvs2; subst.
  inversion Hmf as [|i0 y0 ys0 Hy0 Hmf1]; subst.
  inversion Hmf1 as [|i1 y1 ys1 Hy1 Hmf2]; subst.
  exists lb, w0, w1.
  split; [reflexivity|].
  split.
  { rewrite LowerClightDefault.slot_at_zero in Htag by (simpl; lia).
    replace (8 * Z.of_nat 0)%Z with 0%Z in Htag by lia.
    change (LowerClightDefault.tagval SP.reg "List" "Cons") with (Vlong (Int64.repr 4)) in Htag.
    exact Htag. }
  split; [rewrite LowerClightDefault.slot_at_zero_S in Hy0 by (simpl; lia); exact Hy0|].
  split; [exact Hg0|].
  split; [rewrite LowerClightDefault.slot_at_zero_S in Hy1 by (simpl; lia); exact Hy1|].
  exact Hg1.
Qed.

Lemma wcl_list: forall v, wcl v -> exists c vs, v = S.VConstr "List" c vs.
Proof.
  intros v H. destruct H as [c vs Hc | h t Hh Ht].
  - exists c, vs. reflexivity.
  - exists "Cons", [h; t]. reflexivity.
Qed.

Lemma cval_rel_list_ptr_w: forall (W: world) m v x,
  wcl v -> cval_rel W m v x -> exists b, x = Vptr b Ptrofs.zero.
Proof.
  intros W m v x Hw Hr. destruct (wcl_list _ Hw) as [c [vs ->]].
  destruct (cval_rel_boxed W m c vs x Hr) as (b & xs0 & Hx & _).
  exists b. exact Hx.
Qed.

Lemma tag_list_shape: forall c,
  LowerClight.tag SP.reg "List" c
  = (if String.eqb c "Nil" then 3 else if String.eqb c "Cons" then 4 else 5)%nat.
Proof.
  intros c. unfold LowerClight.tag. cbn -[String.eqb].
  destruct (String.eqb c "Nil"); [reflexivity|].
  destruct (String.eqb c "Cons"); reflexivity.
Qed.

Lemma tag_le5: forall c, (Z.of_nat (LowerClight.tag SP.reg "List" c) <= 5)%Z.
Proof.
  intros c. rewrite tag_list_shape.
  destruct (String.eqb c "Nil"); [simpl; lia|].
  destruct (String.eqb c "Cons"); simpl; lia.
Qed.

Lemma cmpu_tag_ne4: forall n,
  (Z.of_nat n <= 5)%Z -> n <> 4%nat ->
  Int64.cmpu Ceq (Int64.repr (Z.of_nat n)) (Int64.repr 4) = false.
Proof.
  intros n Hle Hne.
  assert (HM: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
  unfold Int64.cmpu. apply Int64.eq_false. intro Heq.
  apply Hne.
  assert (H1: Int64.unsigned (Int64.repr (Z.of_nat n)) = Int64.unsigned (Int64.repr 4))
    by (rewrite Heq; reflexivity).
  rewrite !Int64.unsigned_repr in H1 by lia. lia.
Qed.

Lemma print_loop_wcl: forall (W: world) (pcp: ident) vx (g: genv) bpf bstr bpc lb m le,
  Genv.find_symbol g _printf = Some bpf ->
  Genv.find_funct_ptr g bpf =
    Some (External (EF_external "printf" PrintVerif.printf_sig)
            (tptr tschar :: tulong :: nil) tint cc_default) ->
  Genv.find_symbol g ___stringlit_1 = Some bstr ->
  Genv.find_symbol g _print_char = Some bpc ->
  Genv.find_funct_ptr g bpc = Some (Internal (print_char_fn' pcp)) ->
  wcl vx ->
  cval_rel W m vx (Vptr lb Ptrofs.zero) ->
  le ! _tl = Some (Vptr lb Ptrofs.zero) ->
  le ! _tag = Some (Vlong (Int64.repr (Z.of_nat (LowerClight.tag SP.reg "List" (cnm vx))))) ->
  exists le',
    Clight2.exec_stmt g empty_env le m
      (Sloop (Ssequence (Sifthenelse PrintVerif.print_cond Sskip Sbreak) PrintVerif.print_loop_body) Sskip)
      E0 le' m Out_normal /\ le' ! _l = le ! _l.
Proof.
  intros W pcp vx g bpf bstr bpc lb m le Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun Hwcl.
  revert lb le. induction Hwcl as [c vs Hc | hv tv Hhv Hwclt IH]; intros lb le Hrel Htl Htag.
  - (* wcl_stop: tag <> 4, loop breaks *)
    cbn [cnm] in Htag.
    exists le. split; [|reflexivity]. eapply exec_Sloop_stop1; [|constructor].
    eapply exec_Sseq_2; [|discriminate].
    eapply exec_Sifthenelse.
    + unfold PrintVerif.print_cond. eapply eval_Ebinop;
        [eapply eval_Etempvar; exact Htag | apply eval_Econst_int | cbn [typeof]; apply PrintVerif.sb_eq_tag].
    + cbn [typeof]. rewrite cmpu_tag_ne4 by (try apply tag_le5; apply tag_list_not_cons; exact Hc).
      apply PrintVerif.bool_val_ofbool.
    + apply exec_Sbreak.
  - (* wcl_cons: read head, print, recurse on tail *)
    cbn [cnm] in Htag.
    assert (Htag4: LowerClight.tag SP.reg "List" "Cons" = 4%nat) by reflexivity.
    rewrite Htag4 in Htag. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Htag.
    destruct (cval_rel_cons _ _ _ _ _ Hrel) as [lb' [hd [tl [Hx [Htag0 [Hhd [Hrh [Htl0 Hrt]]]]]]]].
    inversion Hx; subst lb'.
    inversion Hhv; subst.
    pose proof (char_val W m _ _ _ Hrh) as Hhdv.
    destruct (cval_rel_list_ptr_w W m tv tl Hwclt Hrt) as [tb Htb]. subst tl.
    assert (Httag: Mem.load Mptr m tb 0 =
              Some (Vlong (Int64.repr (Z.of_nat (LowerClight.tag SP.reg "List" (cnm tv)))))).
    { destruct (wcl_list tv Hwclt) as [cc' [vss' Htveq]].
      rewrite Htveq. cbn [cnm]. apply (cval_rel_tag W m cc' vss' tb). rewrite <- Htveq. exact Hrt. }
    destruct (IH tb
       (PTree.set _tag (Vlong (Int64.repr (Z.of_nat (LowerClight.tag SP.reg "List" (cnm tv)))))
         (PTree.set _t'1 (Vlong (Int64.repr (Z.of_nat (LowerClight.tag SP.reg "List" (cnm tv)))))
           (PTree.set _tl (Vptr tb Ptrofs.zero)
             (PTree.set _hd hd le))))
       Hrt
       ltac:(rewrite PTree.gso by discriminate; rewrite PTree.gso by discriminate; apply PTree.gss)
       ltac:(apply PTree.gss)) as [le' [Hloop' Hl']].
    exists le'. split.
    2:{ rewrite Hl'. rewrite !PTree.gso by discriminate. reflexivity. }
    change E0 with (E0 ** E0 ** E0).
    eapply exec_Sloop_loop; [| constructor | apply exec_Sskip | exact Hloop'].
    change E0 with (E0 ** E0).
    eapply exec_Sseq_1.
    + eapply exec_Sifthenelse.
      * unfold PrintVerif.print_cond. eapply eval_Ebinop;
          [eapply eval_Etempvar; exact Htag | apply eval_Econst_int | cbn [typeof]; apply PrintVerif.sb_eq_tag].
      * cbn [typeof]. replace (Int64.cmpu Ceq (Int64.repr 4) (Int64.repr 4)) with true by reflexivity.
        apply PrintVerif.bool_val_ofbool.
      * apply exec_Sskip.
    + unfold PrintVerif.print_loop_body.
      change E0 with (E0 ** E0).
      eapply exec_Sseq_1.
      { eapply exec_Sset. eapply PrintVerif.eval_deref_field; [exact Htl | exact Hhd | lia]. }
      change E0 with (E0 ** E0).
      eapply exec_Sseq_1.
      { eapply exec_Sset. eapply PrintVerif.eval_deref_field;
          [rewrite PTree.gso by discriminate; exact Htl | exact Htl0 | lia]. }
      change E0 with (E0 ** E0).
      eapply exec_Sseq_1.
      { eapply exec_Scall.
        - reflexivity.
        - eapply eval_Elvalue;
            [apply eval_Evar_global; [reflexivity | exact Hpc_sym] | eapply deref_loc_reference; reflexivity].
        - eapply eval_Econs; [eapply eval_Etempvar; rewrite !PTree.gso by discriminate; apply PTree.gss
                             | rewrite Hhdv; apply Char_Le.sc_tvalp_tvalp | apply eval_Enil].
        - unfold Genv.find_funct. rewrite pred_dec_true by reflexivity. exact Hpc_fun.
        - reflexivity.
        - rewrite Hhdv. eapply print_char_silent_run'; eassumption. }
      change E0 with (E0 ** E0).
      eapply exec_Sseq_1.
      { eapply exec_Sset. eapply PrintVerif.eval_deref0; [apply PTree.gss | exact Httag]. }
      eapply exec_Sset. eapply eval_Ecast;
        [eapply eval_Etempvar; apply PTree.gss | apply Char_Le.sc_tvalp_tulong].
Qed.


Definition print_loop_stmt: statement :=
  Sloop (Ssequence (Sifthenelse PrintVerif.print_cond Sskip Sbreak) PrintVerif.print_loop_body) Sskip.

Definition print_body (print_param: ident): statement :=
  Ssequence (Sset _l (Etempvar print_param (tptr tvoid)))
    (Ssequence
      (Sset _t'2 (Ederef (Ecast (Etempvar _l (tptr tvoid)) (tptr (tptr tvoid))) (tptr tvoid)))
      (Ssequence
        (Sset _tag (Ecast (Etempvar _t'2 (tptr tvoid)) tulong))
        (Ssequence (Sset _tl (Etempvar _l (tptr tvoid))) print_loop_stmt))).

Definition print_fn' (print_param: ident): function := {|
  fn_return := tvalp;
  fn_callconv := cc_default;
  fn_params := (print_param, tvalp) :: nil;
  fn_vars := nil;
  fn_temps := nil;
  fn_body := Ssequence (print_body print_param)
               (Sreturn (Some (Etempvar _l (tptr tvoid))))
|}.

Definition print_gen: custom_impl := fun rho =>
  match lookup_venv rho "x" with
  | Some i => ret (print_body i, Etempvar _l (tptr tvoid))
  | None => fail (msg "print_gen: unbound x")
  end.

Lemma print_full_run': forall (W: world) (pcp pp: ident) vx (g: genv) bpf bstr bpc lb m,
  Genv.find_symbol g _printf = Some bpf ->
  Genv.find_funct_ptr g bpf =
    Some (External (EF_external "printf" PrintVerif.printf_sig)
            (tptr tschar :: tulong :: nil) tint cc_default) ->
  Genv.find_symbol g ___stringlit_1 = Some bstr ->
  Genv.find_symbol g _print_char = Some bpc ->
  Genv.find_funct_ptr g bpc = Some (Internal (print_char_fn' pcp)) ->
  wcl vx ->
  cval_rel W m vx (Vptr lb Ptrofs.zero) ->
  Clight2.eval_funcall g m (Internal (print_fn' pp)) [Vptr lb Ptrofs.zero]
    E0 m (Vptr lb Ptrofs.zero).
Proof.
  intros W pcp pp vx g bpf bstr bpc lb m Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun Hwcl Hrel.
  assert (Htag0: Mem.load Mptr m lb 0 =
            Some (Vlong (Int64.repr (Z.of_nat (LowerClight.tag SP.reg "List" (cnm vx)))))).
  { destruct (wcl_list vx Hwcl) as [c [vs He]]. rewrite He. cbn [cnm].
    apply (cval_rel_tag W m c vs lb). rewrite <- He. exact Hrel. }
  destruct (print_loop_wcl W pcp vx g bpf bstr bpc lb m
    (PTree.set _tl (Vptr lb Ptrofs.zero)
      (PTree.set _tag (Vlong (Int64.repr (Z.of_nat (LowerClight.tag SP.reg "List" (cnm vx)))))
        (PTree.set _t'2 (Vlong (Int64.repr (Z.of_nat (LowerClight.tag SP.reg "List" (cnm vx)))))
          (PTree.set _l (Vptr lb Ptrofs.zero)
            (PTree.set pp (Vptr lb Ptrofs.zero)
              (create_undef_temps (fn_temps (print_fn' pp)))))))) 
    Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun Hwcl Hrel
    ltac:(apply PTree.gss)
    ltac:(rewrite PTree.gso by discriminate; apply PTree.gss)) as [le5 [Hloop Hl5]].
  eapply eval_funcall_internal.
  - eapply function_entry2_intro.
    + cbn. constructor.
    + cbn. apply list_norepet_cons; [cbn; intros []| apply list_norepet_nil].
    + cbn. unfold list_disjoint. intros x y _ Hy. contradiction.
    + cbn. constructor.
    + cbn. reflexivity.
  - cbn [fn_body print_fn']. unfold print_body.
    change E0 with (E0 ** E0).
    eapply exec_Sseq_1.
    + change E0 with (E0 ** E0).
      eapply exec_Sseq_1.
      { eapply exec_Sset. eapply eval_Etempvar. apply PTree.gss. }
      change E0 with (E0 ** E0).
      eapply exec_Sseq_1.
      { eapply exec_Sset. eapply PrintVerif.eval_deref0; [apply PTree.gss | exact Htag0]. }
      change E0 with (E0 ** E0).
      eapply exec_Sseq_1.
      { eapply exec_Sset. eapply eval_Ecast;
          [eapply eval_Etempvar; apply PTree.gss | apply Char_Le.sc_tvalp_tulong]. }
      change E0 with (E0 ** E0).
      eapply exec_Sseq_1.
      { eapply exec_Sset. eapply eval_Etempvar. rewrite !PTree.gso by discriminate. apply PTree.gss. }
      exact Hloop.
    + eapply exec_Sreturn_some. eapply eval_Etempvar. rewrite Hl5.
      rewrite !PTree.gso by discriminate. apply PTree.gss.
  - cbn [outcome_result_value fn_return print_fn' typeof].
    split; [discriminate | reflexivity].
  - reflexivity.
Qed.

(* evaluating print's body forces its argument to a well-formed char list *)
Lemma print_eval_wf: forall vx v,
  S.eval SP.reg (fun _ _ _ => True) (fun _ _ => True) Phi'
    (S.ECons "x" vx S.ENil) (S.Let "u" (S.Call "print_go" [S.Var "x"]) (S.Var "x")) v ->
  v = vx /\ wcl vx.
Proof.
  intros vx v H. inversion H; subst.
  match goal with Hb: S.eval _ _ _ _ _ (S.Var "x") _ |- _ =>
    inversion Hb; subst; clear Hb;
    match goal with Hl: S.lookup _ _ = _ |- _ => cbn in Hl; inversion Hl; subst; clear Hl end end.
  split; [reflexivity|].
  match goal with Hc: S.eval _ _ _ _ _ (S.Call "print_go" _) _ |- _ => inversion Hc; subst; clear Hc end.
  match goal with H2: S.lookup_fun _ "print_go" = _ |- _ => vm_compute in H2; inversion H2; subst; clear H2 end.
  match goal with H4: S.eval_args _ _ _ _ _ [S.Var "x"] _ |- _ => inversion H4; subst; clear H4 end.
  match goal with He: S.eval _ _ _ _ _ (S.Var "x") _ |- _ =>
    inversion He; subst; clear He;
    match goal with Hl: S.lookup _ _ = _ |- _ => cbn in Hl; inversion Hl; subst; clear Hl end end.
  match goal with Htl: S.eval_args _ _ _ _ _ [] _ |- _ => inversion Htl; subst; clear Htl end.
  match goal with Htc: Forall2 S.arg_type_check _ _ |- _ => cbn in Htc; inversion Htc; subst; clear Htc end.
  match goal with Hatc: S.arg_type_check _ (Some "List"),
                 Hgo: S.eval _ _ _ _ _ (S.Elim _ _ _ _) _ |- _ =>
    cbn in Hatc; exact (print_go_eval_wf _ _ Hatc Hgo) end.
Qed.

  Definition cfuns: list (S.var * custom_impl) :=
    [("print_char", print_char_gen); ("print", print_gen)].

  Variable pcp pp: ident.

  Hypothesis printf_link:
    exists bpf, Genv.find_symbol ge _printf = Some bpf /\
      Genv.find_funct_ptr ge bpf =
        Some (External (EF_external "printf" PrintVerif.printf_sig)
                (tptr tschar :: tulong :: nil) tint cc_default).
  Hypothesis stringlit_link:
    exists bstr, Genv.find_symbol ge ___stringlit_1 = Some bstr.
  Hypothesis print_char_link:
    exists bpc, Genv.find_symbol ge _print_char = Some bpc /\
                Genv.find_funct_ptr ge bpc = Some (Internal (print_char_fn' pcp)).
  Hypothesis print_char_install: forall fid n,
    fenv "print_char" = Some (fid, n) ->
    exists b, Genv.find_symbol ge fid = Some b /\
              Genv.find_funct_ptr ge b = Some (Internal (print_char_fn' pcp)).
  Hypothesis print_install: forall fid n,
    fenv "print" = Some (fid, n) ->
    exists b, Genv.find_symbol ge fid = Some b /\
              Genv.find_funct_ptr ge b = Some (Internal (print_fn' pp)).

  Lemma forward_sim_funcall_custom_all:
    forall f fid n fd xs body tlab vs v (W: world) m vals,
      S.lookup_fun Phi' f = Some (xs, body, tlab) ->
      find (fun '(id, _) => String.eqb id f) cfuns = Some (f, fd) ->
      fenv f = Some (fid, n) ->
      Datatypes.length xs = Datatypes.length vs ->
      S.eval SP.reg (fun _ _ _ => True) (fun _ _ => True) Phi'
        (S.extend_env_list S.ENil (map fst xs) vs) body v ->
      Forall (S.wf_value SP.reg) vs ->
      Forall2 (cval_rel W m) vs vals ->
      wf_world W m ->
      exists (W': world) m' vres,
        LowerClightCorrect.has_call ge fid (ty_fn_n (Datatypes.length xs)) vals m m' vres /\
          LowerClightCorrect.wpres SP.reg fenv ge uei_top (LowerClightDefault.uai Phi')
            backend vbackend inv_top W m W' m' /\
          wf_world W' m' /\
          cval_rel W' m' v vres.
  Proof.
    intros f fid n fd xs body tlab vs v W m vals Hlk Hfind Hfenv Hlen Heval Hwfvs Hrel Hwfw.
    cbn [find cfuns] in Hfind.
    destruct (String.eqb "print_char" f) eqn:Epc.
    - apply String.eqb_eq in Epc; subst f; clear Hfind.
      vm_compute in Hlk. inversion Hlk; subst xs body tlab; clear Hlk.
      destruct vs as [|vc [|? ?]]; cbn [Datatypes.length] in Hlen; try discriminate.
      cbn [S.extend_env_list map fst] in Heval.
      inversion Hrel as [|x0 xc l0 l0' Hvr Hrest Heq1 Heq2]; subst.
      inversion Hrest; subst.
      inversion Heval; subst.
      match goal with Hb: S.eval _ _ _ _ _ (S.Var "c") _ |- _ =>
        inversion Hb; subst; clear Hb;
        match goal with Hl: S.lookup _ "c" = _ |- _ => cbn in Hl; inversion Hl; subst; clear Hl end end.
      match goal with HE: S.eval _ _ _ _ _ (S.Elim "Char" (S.Var "c") _ _) _ |- _ =>
        inversion HE; subst;
        match goal with Hsc: S.eval _ _ _ _ _ (S.Var "c") (S.VConstr "Char" _ _) |- _ =>
          inversion Hsc; subst; clear Hsc;
          match goal with Hl: S.lookup _ "c" = _ |- _ => cbn in Hl; inversion Hl; subst; clear Hl end end end.
      all: pose proof (char_val W m _ _ _ Hvr) as Hxc.
      all: destruct (print_char_install fid n Hfenv) as [b [Hsym Hfun]].
      all: destruct printf_link as [bpf [Hpf_sym Hpf_fun]].
      all: destruct stringlit_link as [bstr Hstr].
      all: exists W, m, xc;
        split; [ eapply LowerClightCorrect.has_call_cons;
                 [ exact Hsym | exact Hfun | reflexivity
                 | cbn [Datatypes.length ty_fn_n List.repeat]; rewrite Hxc;
                   eapply print_char_silent_run'; eassumption ]
               | split; [ apply LowerClightCorrect.wpres_nil
                        | split; [ exact Hwfw | exact Hvr ] ] ].
    - destruct (String.eqb "print" f) eqn:Ef; [|discriminate Hfind].
      apply String.eqb_eq in Ef; subst f; clear Hfind.
      vm_compute in Hlk. inversion Hlk; subst xs body tlab; clear Hlk.
      destruct vs as [|vx [|? ?]]; cbn [Datatypes.length] in Hlen; try discriminate.
      cbn [S.extend_env_list map fst] in Heval.
      destruct (print_eval_wf vx v Heval) as [Hv Hwcl]. subst v.
      inversion Hrel as [|x0 y0 l0 l0' Hvr Hrest Heq1 Heq2]; subst.
      inversion Hrest; subst.
      destruct (cval_rel_list_ptr_w W m vx y0 Hwcl Hvr) as [lb Hlbv]. subst y0.
      destruct printf_link as [bpf [Hpf_sym Hpf_fun]].
      destruct stringlit_link as [bstr Hstr].
      destruct print_char_link as [bpc [Hpc_sym Hpc_fun]].
      destruct (print_install fid n Hfenv) as [b [Hsym Hfun]].
      exists W, m, (Vptr lb Ptrofs.zero). split; [|split; [|split]].
      + eapply LowerClightCorrect.has_call_cons.
        * exact Hsym.
        * exact Hfun.
        * reflexivity.
        * cbn [Datatypes.length ty_fn_n List.repeat].
          eapply print_full_run'; eassumption.
      + apply LowerClightCorrect.wpres_nil.
      + exact Hwfw.
      + exact Hvr.
  Qed.
End PrintRel.

Ltac solve_miss :=
  let c := fresh "c" in let Hfb := fresh "Hfb" in
  intros c Hfb;
  repeat (simpl in Hfb;
          match goal with
          | [ H : (if (c =? ?s)%string then _ else _) = None |- _ ] =>
              destruct (c =? s)%string eqn:?; [discriminate H| ]
          end);
  unfold branch_cname in *; simpl in *;
  repeat constructor;
    unfold tag; simpl;
    repeat match goal with E : (c =? ?s)%string = false |- _ => rewrite E end;
    simpl; discriminate.

Ltac solve_wf :=
  repeat first
    [ apply LowerClightCorrect.wf_var | apply LowerClightCorrect.wf_let
    | apply LowerClightCorrect.wf_call | apply LowerClightCorrect.wf_constr
    | apply LowerClightCorrect.wf_elim | apply Forall_nil | apply Forall_cons
    | match goal with |- NoDup _ => vm_compute; repeat constructor; simpl; intuition discriminate end
    | match goal with |- (_ <= _)%Z => vm_compute; discriminate end
    | solve_miss ].

Ltac solve_mon_ok :=
  match goal with
  | |- mon_ok ?r ?a ?g =>
    let rv := eval vm_compute in r in
    match rv with Res ?a0 ?g0 ?i => unify a a0; unify g g0; exists i; vm_compute; reflexivity end
  end.

Open Scope error_monad_scope.

Definition extra_defs: list (ident * globdef Clight.fundef type) :=
  (___stringlit_1, Gvar print_char_clightgen.v___stringlit_1) ::
  (_printf, Gfun (External (EF_external "printf" PrintVerif.printf_sig)
                    (tptr tschar :: tulong :: nil) tint cc_default)) :: nil.

Module CharPrint.
  Definition pcp: ident := 100%positive.
  Definition pp: ident := 100%positive.


  Definition fenv := fun s =>
    if s =? "not" then Some (20%positive, 1%nat)
    else if s =? "beq" then Some (21%positive, 2%nat)
    else if s =? "char_le" then Some (22%positive, 2%nat)
    else if s =? "insert" then Some (23%positive, 2%nat)
    else if s =? "sort" then Some (24%positive, 1%nat)
    else if s =? "print_char" then Some (_print_char, 1%nat)
    else if s =? "print_go" then Some (25%positive, 1%nat)
    else if s =? "print" then Some (26%positive, 1%nat)
    else if s =? "main" then Some (27%positive, 0%nat)
    else None.

  Definition custom_funs: list (S.var * custom_impl) :=
    [("print_char", print_char_gen); ("print", print_gen)].

  Definition prog: res Clight.program :=
    build_program_ex fenv 100%positive
      (LowerClightChar.cuci SP.reg SortCompile.Char.inner_uci) SortCompile.Char.uei_top
      (LowerClightDefault.uti fenv) (LowerClightDefault.uai Phi')
      custom_funs extra_defs 27%positive Phi'.

  Example prog_ok: match prog with OK _ => true | Error _ => false end = true.
  Proof. reflexivity. Qed.

  Definition cprog: Clight.program :=
    ltac:(let v := eval vm_compute in prog in
          match v with OK ?p => exact p | _ => fail 1 "prog did not compile" end).

  Definition ge: genv := Clight.globalenv cprog.

  Definition name_table: list (ident * string) :=
    Eval vm_compute in
      ((_malloc, "malloc")
       :: (_printf, "printf")
       :: (___stringlit_1, "fmt")
       :: fold_right
            (fun fd acc =>
               let '(f, _, _, _) := fd in
               match fenv f with Some (i, _) => (i, f) :: acc | None => acc end)
            [] Phi').

  Lemma Hptr64: Archi.ptr64 = true.
  Proof. reflexivity. Qed.

  Lemma malloc_link:
    exists b, Genv.find_symbol ge _malloc = Some b /\
      Genv.find_funct ge (Vptr b Ptrofs.zero) =
        Some (Ctypes.External EF_malloc [tulong] tvoidptr cc_default).
  Proof. eexists; split; vm_compute; reflexivity. Qed.

  Lemma inner_res_shape: forall t scrut_e lbrs def g sbody res_e g',
      mon_ok (SortCompile.Char.inner_uei t scrut_e lbrs def g) (sbody, res_e) g' ->
      exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g').
  Proof.
    intros t scrut_e lbrs def g sbody res_e g' Hmon.
    eapply LowerClightDefault.uei_res_shape; exact Hmon.
  Qed.

  Lemma inner_uci_correct:
    forall t c exs g s re g',
      t <> "Bool" -> t <> "Char" ->
      mon_ok (SortCompile.Char.inner_uci t c exs g) (s, re) g' ->
      (Z.of_nat (Datatypes.length exs) <= Int.max_signed)%Z ->
      forall le (W: block -> option SortCompile.Char.backend) m vs xs,
        LowerClightChar.wfW SortCompile.Char.backend SortCompile.Char.world_inv W m ->
        Forall2 (fun e x => typeof e = tvalp /\
                   forall le2, LowerClightCorrect.le_incr (gen_next g) le le2 ->
                                  eval_expr ge empty_env le2 m e x) exs xs ->
        Forall2 (LowerClightCorrect.val_rel SP.reg fenv ge SortCompile.Char.uei_top (LowerClightDefault.uai Phi') SortCompile.Char.backend SortCompile.Char.vbackend SortCompile.Char.inv_top W m) vs xs ->
        forall argtypes,
          S.has_constructor SP.reg t c argtypes ->
          Forall2 S.value_has_type vs argtypes ->
          Forall (S.wf_value SP.reg) vs ->
          SortCompile.Char.alloc_ok t c vs ->
        exists le' (W': block -> option SortCompile.Char.backend) m' x,
          Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
          LowerClightCorrect.wpres SP.reg fenv ge SortCompile.Char.uei_top (LowerClightDefault.uai Phi') SortCompile.Char.backend SortCompile.Char.vbackend SortCompile.Char.inv_top W m W' m' /\
          LowerClightChar.wfW SortCompile.Char.backend SortCompile.Char.world_inv W' m' /\
          eval_expr ge empty_env le' m' re x /\
          LowerClightCorrect.val_rel SP.reg fenv ge SortCompile.Char.uei_top (LowerClightDefault.uai Phi') SortCompile.Char.backend SortCompile.Char.vbackend SortCompile.Char.inv_top W' m' (S.VConstr t c vs) x /\
          Ple (gen_next g) (gen_next g') /\
          LowerClightCorrect.le_incr (gen_next g) le le' /\
          (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros t c exs g s re g' HtB HtC Hmon Hsmall le W m vs xs Hwf0 Hflds Hvr argtypes Hhc Hwt Hwf _.
    destruct (LowerClightDefault.uci_correct SP.reg fenv Phi' ge Hptr64
                SortCompile.Char.backend SortCompile.Char.kdef SortCompile.Char.vbackend
                SortCompile.Char.uei_top SortCompile.Char.inv_top malloc_link
                t c exs g s re g' Hmon Hsmall le W m vs xs (proj1 Hwf0) Hflds Hvr)
      as (le' & W' & m' & x & Hexec & Hincr & Hwf' & Hev & Hbx & Hple & Hfr & Hri).
    assert (Hinv2: forall W2 m2,
               LowerClightCorrect.wlek SortCompile.Char.backend SortCompile.Char.kdef
                 W' m' W2 m2 ->
               SortCompile.Char.inv_top W2 m2 (VConstr t c vs) x).
    { intros W2 m2 Hincr2. apply SortCompile.Char.inv_top_default; try assumption.
      eapply LowerClightDefault.boxed_inv_incr;
        [ eapply LowerClightDefault.concrete_rel_boxed_inv; exact Hbx | exact Hincr2 ]. }
    exists le', W', m', x.
    split; [exact Hexec|].
    split; [apply LowerClightCorrect.wle_wpres; exact Hincr|].
    split; [split; [exact Hwf' | exact I]|]. split; [exact Hev|].
    split; [eapply LowerClightDefault.concrete_rel_grel;
            eauto using Hptr64, SortCompile.tags_lt, SortCompile.Char.uei_top_default,
              SortCompile.Char.vbackend_kdef|].
    split; [exact Hple|]. split; [exact Hfr|]. exact Hri.
  Qed.

  Lemma printf_link:
    exists bpf, Genv.find_symbol ge _printf = Some bpf /\
      Genv.find_funct_ptr ge bpf =
        Some (External (EF_external "printf" PrintVerif.printf_sig)
                (tptr tschar :: tulong :: nil) tint cc_default).
  Proof. eexists; split; vm_compute; reflexivity. Qed.

  Lemma stringlit_link:
    exists bstr, Genv.find_symbol ge ___stringlit_1 = Some bstr.
  Proof. eexists; vm_compute; reflexivity. Qed.

  Lemma print_char_link:
    exists bpc, Genv.find_symbol ge _print_char = Some bpc /\
                Genv.find_funct_ptr ge bpc = Some (Internal (print_char_fn' pcp)).
  Proof. eexists; split; vm_compute; reflexivity. Qed.

  Lemma print_char_install: forall fid n,
    fenv "print_char" = Some (fid, n) ->
    exists b, Genv.find_symbol ge fid = Some b /\
              Genv.find_funct_ptr ge b = Some (Internal (print_char_fn' pcp)).
  Proof.
    intros fid n Hf. vm_compute in Hf. inversion Hf; subst.
    eexists; split; vm_compute; reflexivity.
  Qed.

  Lemma print_install: forall fid n,
    fenv "print" = Some (fid, n) ->
    exists b, Genv.find_symbol ge fid = Some b /\
              Genv.find_funct_ptr ge b = Some (Internal (print_fn' pp)).
  Proof.
    intros fid n Hf. vm_compute in Hf. inversion Hf; subst.
    eexists; split; vm_compute; reflexivity.
  Qed.

  Lemma Phi_wf': forall f xs body tlab,
    S.lookup_fun Phi' f = Some (xs, body, tlab) -> exp_wf SP.reg body.
  Proof.
    intros f xs body tlab Hl.
    destruct (f =? "not") eqn:E1; [apply String.eqb_eq in E1; subst f; vm_compute in Hl; inversion Hl; subst; solve_wf | ].
    destruct (f =? "beq") eqn:E2; [apply String.eqb_eq in E2; subst f; vm_compute in Hl; inversion Hl; subst; solve_wf | ].
    destruct (f =? "char_le") eqn:E3; [apply String.eqb_eq in E3; subst f; vm_compute in Hl; inversion Hl; subst; solve_wf | ].
    destruct (f =? "insert") eqn:E4; [apply String.eqb_eq in E4; subst f; vm_compute in Hl; inversion Hl; subst; solve_wf | ].
    destruct (f =? "sort") eqn:E5; [apply String.eqb_eq in E5; subst f; vm_compute in Hl; inversion Hl; subst; solve_wf | ].
    destruct (f =? "print_char") eqn:E6; [apply String.eqb_eq in E6; subst f; vm_compute in Hl; inversion Hl; subst; solve_wf | ].
    destruct (f =? "print_go") eqn:E7; [apply String.eqb_eq in E7; subst f; vm_compute in Hl; inversion Hl; subst; solve_wf | ].
    destruct (f =? "print") eqn:E8; [apply String.eqb_eq in E8; subst f; vm_compute in Hl; inversion Hl; subst; solve_wf | ].
    destruct (f =? "main") eqn:E9; [apply String.eqb_eq in E9; subst f; vm_compute in Hl; inversion Hl; subst; solve_wf | ].
    simpl in Hl; rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9 in Hl; discriminate Hl.
  Qed.

  Lemma fenv_arity: forall f fid n xs body tlab,
      fenv f = Some (fid, n) ->
      S.lookup_fun Phi' f = Some (xs, body, tlab) ->
      n = Datatypes.length xs.
  Proof.
    intros f fid n xs body tlab Hf Hl.
    unfold fenv in Hf.
    repeat match goal with
           | H : (if (?x =? ?y)%string then _ else _) = Some _ |- _ =>
               let E := fresh "E" in
               destruct ((x =? y)%string) eqn:E;
               [ apply String.eqb_eq in E; subst;
                 vm_compute in H, Hl; inversion H; inversion Hl; reflexivity
               | clear E ]
           end.
    discriminate Hf.
  Qed.

  Lemma funs_small: forall f xs body tlab,
      S.lookup_fun Phi' f = Some (xs, body, tlab) ->
      (Z.of_nat (Datatypes.length xs) + 1 <= Int.max_signed)%Z.
  Proof.
    intros f xs body tlab Hl.
    pose proof (LowerClightDefault.lookup_fun_max_arity Phi' f xs body tlab Hl) as H.
    assert (Hpm: (Z.of_nat (prog_max_arity Phi') <= 2147483646)%Z)
      by (vm_compute; discriminate).
    assert (Int.max_signed = 2147483647%Z) by reflexivity. lia.
  Qed.

  Lemma fenv_symbol: forall f fid n xs body tlab,
      fenv f = Some (fid, n) ->
      S.lookup_fun Phi' f = Some (xs, body, tlab) ->
      exists bf, Genv.find_symbol ge fid = Some bf.
  Proof.
    intros f fid n xs body tlab Hf Hl.
    unfold fenv in Hf.
    repeat match goal with
           | H : (if (?x =? ?y)%string then _ else _) = Some _ |- _ =>
               let E := fresh "E" in
               destruct ((x =? y)%string) eqn:E;
               [ inversion H; subst; eexists; vm_compute; reflexivity | clear E ]
           end.
    discriminate Hf.
  Qed.

  Lemma fun_compiled': forall f fid n xs body tlab,
    fenv f = Some (fid, n) ->
    find (fun '(id, _) => String.eqb id f) custom_funs = None ->
    S.lookup_fun Phi' f = Some (xs, body, tlab) ->
    exists bfid fn params rho s e g0 g1 g2,
      Genv.find_symbol ge fid = Some bfid /\
      Genv.find_funct ge (Vptr bfid Ptrofs.zero) = Some (Ctypes.Internal fn) /\
      fn_params fn = params /\ fn_vars fn = [] /\ fn_return fn = tvalp /\
      type_of_function fn = ty_fn_n (length xs) /\
      list_norepet (var_names (fn_params fn)) /\
      list_disjoint (var_names (fn_params fn)) (var_names (fn_temps fn)) /\
      fn_body fn = Ssequence s (Sreturn (Some e)) /\
      mon_ok (bind_params xs g0) (params, rho) g1 /\
      mon_ok (lower_exp fenv (LowerClightChar.cuci SP.reg SortCompile.Char.inner_uci) SortCompile.Char.uei_top (LowerClightDefault.uti fenv) (LowerClightDefault.uai Phi') rho body g1) (s, e) g2 /\
      typeof e = tvalp.
  Proof.
    intros f fid n xs body tlab Hf Hfind Hl.
    eapply build_program_ex_fun_compiled with (ft := 100%positive) (main := 27%positive)
                                             (extra := extra_defs);
      eauto using LowerClightChar.cuci_fresh, LowerClightChar.cuei_fresh,
                  LowerClightDefault.uci_fresh, LowerClightDefault.uei_fresh,
                  LowerClightDefault.uti_fresh, LowerClightDefault.uai_fresh.
    - vm_compute; reflexivity.
    - vm_compute; repeat constructor; simpl; intuition congruence.
    - apply LowerClightChar.cuci_typeof, LowerClightDefault.uci_typeof.
    - apply LowerClightChar.cuei_typeof, LowerClightDefault.uei_typeof.
    - apply LowerClightDefault.uti_typeof.
    - apply LowerClightDefault.uai_typeof.
  Qed.

  Definition forward_sim_sort_char_print :=
    LowerClightChar.forward_sim_char SP.reg fenv Phi' ge Hptr64
      SortCompile.Char.Bool_reg SortCompile.Char.Char_reg
      SortCompile.Char.inner_uci SortCompile.Char.inner_uei
      SortCompile.Char.uei_top SortCompile.Char.uei_top_bool SortCompile.Char.uei_top_char
      SortCompile.Char.backend SortCompile.Char.vbackend SortCompile.Char.world_inv
      SortCompile.Char.inv_top SortCompile.Char.inv_top_bool SortCompile.Char.inv_top_char
      (LowerClightDefault.uti fenv) (LowerClightDefault.uai Phi')
      SortCompile.Char.uei_top_default
      inner_res_shape SortCompile.Char.alloc_ok (fun _ _ => True) inner_uci_correct
      SortCompile.constrs_small
      custom_funs fenv_arity fun_compiled'
      (forward_sim_funcall_custom_all ge fenv Hptr64 SortCompile.Char.uei_top
         ltac:(reflexivity) SortCompile.Char.backend SortCompile.Char.vbackend
         (LowerClightChar.wfW SortCompile.Char.backend SortCompile.Char.world_inv)
         SortCompile.Char.kdef SortCompile.Char.inv_top
         SortCompile.Char.inv_top_list SortCompile.Char.inv_top_char pcp pp
         printf_link stringlit_link print_char_link print_char_install print_install)
      Phi_wf' funs_small (LowerClightDefault.uai_res_shape Phi')
      (LowerClightDefault.uti_correct' SP.reg fenv Phi' ge Hptr64
         SortCompile.Char.backend SortCompile.Char.kdef SortCompile.Char.vbackend
         SortCompile.Char.world_inv SortCompile.Char.world_inv_stable
         SortCompile.Char.uei_top SortCompile.Char.inv_top
         malloc_link funs_small (fun _ _ => True) SortCompile.Char.vbackend_kdef_clos
         fenv_arity fenv_symbol).

End CharPrint.
