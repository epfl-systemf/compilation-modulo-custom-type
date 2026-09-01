From Stdlib Require Import String Ascii List ZArith Bool Lia.
From compcert Require Import Coqlib Maps Integers Floats AST Ctypes Cop Values Memory Globalenvs Events Clight Clightdefs ClightBigstep.
Import Clightdefs.ClightNotations.
Import ListNotations.

From Source Require Import Calculus.
From Demo Require Import SortProgram SortProof.
From Compiler Require Import LowerClight LowerClightCorrect LowerClightDefault LowerClightChar.

Module S := Calculus.
Module SP := SortProgram.

Section EvalDet.
  Variable reg: S.type_registry.
  Variable alloc_ok: S.typename -> S.cname -> list S.value -> Prop.
  Variable alloc_ok_thunk: S.var -> list S.value -> Prop.
  Variable Phi: S.fundefs.

  Lemma eval_deterministic:
    (forall sigma e v1, S.eval reg alloc_ok alloc_ok_thunk Phi sigma e v1 ->
        forall v2, S.eval reg alloc_ok alloc_ok_thunk Phi sigma e v2 -> v1 = v2)
    /\ (forall sigma es vs1, S.eval_args reg alloc_ok alloc_ok_thunk Phi sigma es vs1 ->
        forall vs2, S.eval_args reg alloc_ok alloc_ok_thunk Phi sigma es vs2 -> vs1 = vs2).
  Proof.
    apply (S.eval_mut reg alloc_ok alloc_ok_thunk Phi
      (fun sigma e v1 => forall v2, S.eval reg alloc_ok alloc_ok_thunk Phi sigma e v2 -> v1 = v2)
      (fun sigma es vs1 => forall vs2, S.eval_args reg alloc_ok alloc_ok_thunk Phi sigma es vs2 -> vs1 = vs2)).
    - intros sigma x v Hl v2 H2. inversion H2; subst. congruence.
    - intros sigma x e1 e2 v1 v He1 IH1 He2 IH2 v2 H2.
      clear He1 He2. inversion H2; subst.
      match goal with H: S.eval _ _ _ _ _ e1 _ |- _ => apply IH1 in H; subst end.
      match goal with H: S.eval _ _ _ _ _ e2 _ |- _ => apply IH2 in H; exact H end.
    - intros sigma f xs body tlab args vs v Hlf Hlen Hea IHea Hft Hbody IHbody v2 H2.
      clear Hea Hbody. inversion H2; subst.
      match goal with
      | HA: S.lookup_fun Phi ?g = Some ?a, HB: S.lookup_fun Phi ?g = Some ?b |- _ =>
          assert (Heq: a = b) by congruence; inversion Heq; subst end.
      match goal with H: S.eval_args _ _ _ _ _ args _ |- _ => apply IHea in H; subst end.
      match goal with H: S.eval _ _ _ _ _ _ _ |- _ => apply IHbody in H; exact H end.
    - intros sigma t c targs vs Hcons Halloc Hea IHea Hvht v2 H2.
      clear Hea. inversion H2; subst.
      match goal with H: S.eval_args _ _ _ _ _ _ _ |- _ => apply IHea in H; subst end.
      reflexivity.
    - intros sigma t scrut branches default c vs br v Hscrut IHscrut Hfb Hlen Hbody IHbody v2 H2.
      clear Hscrut Hbody. inversion H2; subst.
      + match goal with H: S.eval _ _ _ _ _ scrut _ |- _ => apply IHscrut in H; inversion H; subst end.
        match goal with
        | HA: find_branch ?bs ?x = Some ?b1, HB: find_branch ?bs ?x = Some ?b2 |- _ =>
            assert (Hbe: b1 = b2) by congruence; subst end.
        match goal with H: S.eval _ _ _ _ _ _ _ |- _ => apply IHbody in H; exact H end.
      + match goal with H: S.eval _ _ _ _ _ scrut _ |- _ => apply IHscrut in H; inversion H; subst end.
        congruence.
    - intros sigma t scrut branches default c vs v Hscrut IHscrut Hfb Hdef IHdef v2 H2.
      clear Hscrut Hdef. inversion H2; subst.
      + match goal with H: S.eval _ _ _ _ _ scrut _ |- _ => apply IHscrut in H; inversion H; subst end.
        congruence.
      + match goal with H: S.eval _ _ _ _ _ scrut _ |- _ => apply IHscrut in H; inversion H; subst end.
        match goal with H: S.eval _ _ _ _ _ default _ |- _ => apply IHdef in H; exact H end.
    - intros sigma f args vs params body tlab Hea IHea Hlf Hlen Hao v2 H2.
      clear Hea. inversion H2; subst.
      match goal with H: S.eval_args _ _ _ _ _ _ _ |- _ => apply IHea in H; subst end.
      reflexivity.
    - intros sigma e_k args f vsc vsa params body tlab v Hek IHek Hargs IHargs Hlf Hlen Hft Hbody IHbody v2 H2.
      clear Hek Hargs Hbody. inversion H2; subst.
      match goal with H: S.eval _ _ _ _ _ e_k _ |- _ => apply IHek in H; inversion H; subst end.
      match goal with H: S.eval_args _ _ _ _ _ args _ |- _ => apply IHargs in H; subst end.
      match goal with
      | HA: S.lookup_fun Phi ?g = Some ?a, HB: S.lookup_fun Phi ?g = Some ?b |- _ =>
          assert (Heq: a = b) by congruence; inversion Heq; subst end.
      match goal with H: S.eval _ _ _ _ _ _ _ |- _ => apply IHbody in H; exact H end.
    - intros sigma vs2 H2. inversion H2; subst. reflexivity.
    - intros sigma e es v vs He IHe Hes IHes vs2 H2.
      clear He Hes. inversion H2; subst.
      match goal with H: S.eval _ _ _ _ _ e _ |- _ => apply IHe in H; subst end.
      match goal with H: S.eval_args _ _ _ _ _ es _ |- _ => apply IHes in H; subst end.
      reflexivity.
  Qed.
End EvalDet.

Lemma eval_det: forall reg alloc_ok alloc_ok_thunk Phi sigma e v1 v2,
  S.eval reg alloc_ok alloc_ok_thunk Phi sigma e v1 ->
  S.eval reg alloc_ok alloc_ok_thunk Phi sigma e v2 -> v1 = v2.
Proof.
  intros reg alloc_ok alloc_ok_thunk Phi sigma e v1 v2 H1 H2.
  exact (proj1 (eval_deterministic reg alloc_ok alloc_ok_thunk Phi) sigma e v1 H1 v2 H2).
Qed.

Local Open Scope Z_scope.

Definition bval (b: bool): Z := if b then 1 else 0.

Lemma bval_range: forall b, 0 <= bval b <= 1.
Proof. destruct b; cbn; lia. Qed.

Fixpoint weight (l: list bool): Z :=
  match l with
  | [] => 1
  | _ :: xs => 2 * weight xs
  end.

Fixpoint msbval (l: list bool): Z :=
  match l with
  | [] => 0
  | x :: xs => bval x * weight xs + msbval xs
  end.

Lemma weight_pos: forall l, 0 < weight l.
Proof. induction l as [|x xs IH]; cbn [weight]; lia. Qed.

Lemma weight_len: forall a b, length a = length b -> weight a = weight b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; cbn [length] in H; try discriminate.
  - reflexivity.
  - injection H as H. cbn [weight]. rewrite (IH _ H). reflexivity.
Qed.

Lemma msbval_nonneg: forall l, 0 <= msbval l.
Proof.
  induction l as [|x xs IH]; cbn [msbval].
  - lia.
  - pose proof (bval_range x). pose proof (weight_pos xs). nia.
Qed.

Lemma msbval_lt_weight: forall l, msbval l < weight l.
Proof.
  induction l as [|x xs IH]; cbn [msbval weight].
  - lia.
  - pose proof (bval_range x). pose proof (weight_pos xs).
    pose proof (msbval_nonneg xs). nia.
Qed.

Lemma leb_add_l: forall c p q, (c + p <=? c + q) = (p <=? q).
Proof.
  intros c p q. destruct (p <=? q) eqn:E.
  - apply Z.leb_le in E. apply Z.leb_le. lia.
  - apply Z.leb_gt in E. apply Z.leb_gt. lia.
Qed.

Lemma lex_eq_leb: forall a b,
  length a = length b -> lex a b = (msbval a <=? msbval b).
Proof.
  induction a as [|x a' IH]; intros [|y b'] Hlen; cbn in Hlen; try discriminate.
  - reflexivity.
  - injection Hlen as Hlen.
    assert (Hw: weight a' = weight b') by (apply weight_len; exact Hlen).
    pose proof (weight_pos a') as Hwa.
    pose proof (msbval_lt_weight a') as Hba.
    pose proof (msbval_lt_weight b') as Hbb.
    pose proof (msbval_nonneg a') as Hna.
    pose proof (msbval_nonneg b') as Hnb.
    cbn [lex msbval].
    destruct x; destruct y; cbn [bval Bool.eqb negb].
    + rewrite (IH _ Hlen), Hw.
      replace (1 * weight b') with (weight b') by lia.
      rewrite leb_add_l. reflexivity.
    + symmetry. apply Z.leb_gt. nia.
    + symmetry. apply Z.leb_le. nia.
    + rewrite (IH _ Hlen).
      replace (0 * weight a') with 0 by lia.
      replace (0 * weight b') with 0 by lia.
      rewrite !Z.add_0_l. reflexivity.
Qed.

Lemma cmpu_le_repr: forall p q,
  0 <= p < Int64.modulus -> 0 <= q < Int64.modulus ->
  Int64.cmpu Cle (Int64.repr p) (Int64.repr q) = (p <=? q).
Proof.
  intros p q Hp Hq.
  assert (Hmax: Int64.max_unsigned = Int64.modulus - 1) by reflexivity.
  replace (Int64.cmpu Cle (Int64.repr p) (Int64.repr q))
    with (negb (Int64.ltu (Int64.repr q) (Int64.repr p))) by reflexivity.
  unfold Int64.ltu. rewrite !Int64.unsigned_repr by lia.
  destruct (zlt q p) as [H|H]; cbn [negb].
  - symmetry. apply Z.leb_gt. lia.
  - symmetry. apply Z.leb_le. lia.
Qed.

Lemma boolval_b2v: forall b, LowerClightChar.boolval (b2v b) = bval b.
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma charval_c2v: forall a,
  LowerClightChar.charval (c2v a) = msbval (bits_msb a).
Proof.
  intros [a0 a1 a2 a3 a4 a5 a6 a7].
  cbn [c2v bits_msb LowerClightChar.charval LowerClightChar.packbits msbval weight].
  rewrite !boolval_b2v. ring.
Qed.

Lemma charval_c2v_bound: forall a,
  0 <= LowerClightChar.charval (c2v a) < Int64.modulus.
Proof.
  intros a. rewrite charval_c2v.
  pose proof (msbval_nonneg (bits_msb a)).
  pose proof (msbval_lt_weight (bits_msb a)).
  assert (Hw: weight (bits_msb a) = 256) by (destruct a; reflexivity).
  assert (Hm: Int64.modulus = 18446744073709551616) by reflexivity.
  lia.
Qed.

Lemma ble_cmpu: forall ax ay,
  Int64.cmpu Cle (Int64.repr (LowerClightChar.charval (c2v ax)))
                 (Int64.repr (LowerClightChar.charval (c2v ay)))
  = ble ax ay.
Proof.
  intros ax ay. unfold ble.
  rewrite cmpu_le_repr by apply charval_c2v_bound.
  rewrite !charval_c2v.
  symmetry. apply lex_eq_leb. destruct ax, ay; reflexivity.
Qed.

Lemma cil_bool: forall (b: bool),
  cast_int_long Signed (if b then Int.one else Int.zero) = Int64.repr (bval b).
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma is_boolv_b2v: forall b, LowerClightChar.is_boolv (b2v b).
Proof. destruct b; constructor. Qed.

Lemma is_charv_c2v: forall a, LowerClightChar.is_charv (c2v a).
Proof.
  intros [a0 a1 a2 a3 a4 a5 a6 a7].
  exists [b2v a0; b2v a1; b2v a2; b2v a3; b2v a4; b2v a5; b2v a6; b2v a7].
  split; [reflexivity|]. split.
  - repeat (apply Forall_cons; [apply is_boolv_b2v|]). apply Forall_nil.
  - cbn. lia.
Qed.

Lemma is_boolv_ex: forall b, LowerClightChar.is_boolv b -> exists x, b = b2v x.
Proof. intros b H; destruct H; [exists false | exists true]; reflexivity. Qed.

Lemma charv8_c2v: forall bs,
  Forall LowerClightChar.is_boolv bs -> length bs = 8%nat ->
  exists a, S.VConstr "Char" "MkChar" bs = c2v a.
Proof.
  intros bs HF Hlen.
  do 8 (destruct bs as [|? bs]; [discriminate Hlen|]).
  destruct bs as [|? ?]; [|discriminate Hlen].
  repeat match goal with H: Forall _ (_ :: _) |- _ => inversion H; subst; clear H end.
  repeat match goal with
  | H: LowerClightChar.is_boolv ?b |- _ => apply is_boolv_ex in H; destruct H as [? ->]
  end.
  eexists (Ascii.Ascii _ _ _ _ _ _ _ _). reflexivity.
Qed.

Definition char_le_expr (cl_a cl_b: ident): expr :=
  Ecast
    (Ecast
       (Ebinop Ole
          (Ecast (Etempvar cl_a tvalp) tulong)
          (Ecast (Etempvar cl_b tvalp) tulong) tint)
       tulong)
    tvalp.

Definition char_le_fn (cl_a cl_b: ident): function :=
  mkfunction tvalp cc_default
    [(cl_a, tvalp); (cl_b, tvalp)] [] []
    (Ssequence Sskip (Sreturn (Some (char_le_expr cl_a cl_b)))).

Lemma sc_tvalp_tulong: forall (m: mem) n,
  sem_cast (Vlong n) tvalp tulong m = Some (Vlong n).
Proof. reflexivity. Qed.

Lemma sc_tulong_tvalp: forall (m: mem) n,
  sem_cast (Vlong n) tulong tvalp m = Some (Vlong n).
Proof. reflexivity. Qed.

Lemma sc_tvalp_tvalp: forall (m: mem) n,
  sem_cast (Vlong n) tvalp tvalp m = Some (Vlong n).
Proof. reflexivity. Qed.

Lemma sc_tint_tulong: forall (m: mem) i,
  sem_cast (Vint i) tint tulong m = Some (Vlong (cast_int_long Signed i)).
Proof. reflexivity. Qed.

Lemma sb_ole: forall (cenv: composite_env) (m: mem) na nb,
  sem_binary_operation cenv Ole (Vlong na) tulong (Vlong nb) tulong m
  = Some (Val.of_bool (Int64.cmpu Cle na nb)).
Proof. reflexivity. Qed.

Lemma char_le_eval_expr: forall (cl_a cl_b: ident) ge e (le: temp_env) m ax ay,
  le ! cl_a = Some (Vlong (Int64.repr (LowerClightChar.charval (c2v ax)))) ->
  le ! cl_b = Some (Vlong (Int64.repr (LowerClightChar.charval (c2v ay)))) ->
  eval_expr ge e le m (char_le_expr cl_a cl_b)
    (Vlong (Int64.repr (LowerClightChar.boolval (b2v (ble ax ay))))).
Proof.
  intros cl_a cl_b ge e le m ax ay Ha Hb. unfold char_le_expr.
  assert (Hval:
    Vlong (Int64.repr (LowerClightChar.boolval (b2v (ble ax ay))))
  = Vlong (cast_int_long Signed
      (if Int64.cmpu Cle (Int64.repr (LowerClightChar.charval (c2v ax)))
                          (Int64.repr (LowerClightChar.charval (c2v ay)))
       then Int.one else Int.zero))).
  { rewrite ble_cmpu, boolval_b2v. f_equal. symmetry. apply cil_bool. }
  rewrite Hval.
  eapply eval_Ecast.
  2:{ cbn [typeof]. apply sc_tulong_tvalp. }
  eapply eval_Ecast.
  - eapply eval_Ebinop.
    + eapply eval_Ecast; [eapply eval_Etempvar; exact Ha | cbn [typeof]; apply sc_tvalp_tulong].
    + eapply eval_Ecast; [eapply eval_Etempvar; exact Hb | cbn [typeof]; apply sc_tvalp_tulong].
    + cbn [typeof]. apply sb_ole.
  - cbn [typeof]. unfold Val.of_bool.
    destruct (Int64.cmpu Cle (Int64.repr (LowerClightChar.charval (c2v ax)))
                              (Int64.repr (LowerClightChar.charval (c2v ay))));
      apply sc_tint_tulong.
Qed.

Lemma char_le_eval_funcall: forall (cl_a cl_b: ident) (ge: genv) m ax ay,
  cl_a <> cl_b ->
  Clight2.eval_funcall ge m (Internal (char_le_fn cl_a cl_b))
    [Vlong (Int64.repr (LowerClightChar.charval (c2v ax)));
     Vlong (Int64.repr (LowerClightChar.charval (c2v ay)))]
    E0 m
    (Vlong (Int64.repr (LowerClightChar.boolval (b2v (ble ax ay))))).
Proof.
  intros cl_a cl_b ge m ax ay Hne.
  eapply eval_funcall_internal.
  - eapply function_entry2_intro.
    + cbn. constructor.
    + cbn. apply list_norepet_cons.
      * cbn. intros [H|H]; [exact (Hne (eq_sym H)) | exact H].
      * apply list_norepet_cons; [cbn; intros H; exact H | apply list_norepet_nil].
    + cbn. unfold list_disjoint. intros x y _ Hy. contradiction.
    + cbn. constructor.
    + cbn. reflexivity.
  - cbn [fn_body char_le_fn]. eapply exec_Sseq_1 with (t1 := E0) (t2 := E0).
    + apply exec_Sskip.
    + eapply exec_Sreturn_some. eapply char_le_eval_expr.
      * cbn. rewrite PTree.gso by exact Hne. apply PTree.gss.
      * cbn. apply PTree.gss.
  - cbn [outcome_result_value fn_return char_le_fn typeof char_le_expr].
    split; [discriminate | apply sc_tvalp_tvalp].
  - reflexivity.
Qed.

Lemma char_le_has_call: forall (cl_a cl_b: ident) (ge: genv) (fid: ident) (b: block) m ax ay,
  cl_a <> cl_b ->
  Genv.find_symbol ge fid = Some b ->
  Genv.find_funct_ptr ge b = Some (Internal (char_le_fn cl_a cl_b)) ->
  LowerClightCorrect.has_call ge fid (ty_fn_n 2)
    [Vlong (Int64.repr (LowerClightChar.charval (c2v ax)));
     Vlong (Int64.repr (LowerClightChar.charval (c2v ay)))]
    m m
    (Vlong (Int64.repr (LowerClightChar.boolval (b2v (ble ax ay))))).
Proof.
  intros cl_a cl_b ge fid b m ax ay Hne Hsym Hfun.
  eapply LowerClightCorrect.has_call_cons.
  - exact Hsym.
  - exact Hfun.
  - reflexivity.
  - apply char_le_eval_funcall; exact Hne.
Qed.

Section Discharge.
  Variable ge: genv.
  Variable fenv: S.var -> option (ident * nat).
  Variable char_le_gen: custom_impl.
  Definition cfuns: list (S.var * custom_impl) := [("char_le", char_le_gen)].

  Hypothesis Hptr64: Archi.ptr64 = true.
  Hypothesis tags_lt: forall t c, (Z.of_nat (tag SP.reg t c) < Int64.modulus)%Z.
  Hypothesis Bool_reg:
    S.lookup_type SP.reg "Bool" = Some [("False", []); ("True", [])].
  Hypothesis Char_reg:
    S.lookup_type SP.reg "Char" = Some [("MkChar", repeat "Bool" 8%nat)].

  Variable inner_uei: S.typename -> elim_impl.

  Variable uei_top: S.typename -> elim_impl.
  Hypothesis uei_top_bool: uei_top "Bool" = LowerClightChar.cuei SP.reg inner_uei "Bool".
  Hypothesis uei_top_char: uei_top "Char" = LowerClightChar.cuei SP.reg inner_uei "Char".

  Variable backend: Type.
  Variable vbackend: S.value -> backend.
  Variable wf_extra: (block -> option backend) -> mem -> Prop.
  Notation world := (block -> option backend).

  Variable inv_top: world -> mem -> S.value -> val -> Prop.
  Hypothesis inv_top_bool: forall (W: world) m c vs x,
      inv_top W m (S.VConstr "Bool" c vs) x
      <-> x = Vlong (Int64.repr (LowerClightChar.boolval (S.VConstr "Bool" c vs))).
  Hypothesis inv_top_char: forall (W: world) m c vs x,
      inv_top W m (S.VConstr "Char" c vs) x
      <-> x = Vlong (Int64.repr (LowerClightChar.charval (S.VConstr "Char" c vs))).

  Variable uti: thunk_impl.
  Variable uai: apply_impl.

  Notation cval_rel := (LowerClightCorrect.val_rel SP.reg fenv ge uei_top uai backend vbackend inv_top).

  Lemma char_le_inputs_related: forall W m a,
    cval_rel W m (c2v a) (Vlong (Int64.repr (LowerClightChar.charval (c2v a)))).
  Proof.
    intros W m a. destruct (is_charv_c2v a) as (bs & Hbs & Hf & Hl).
    rewrite Hbs. eapply LowerClightChar.char_grel; eauto.
  Qed.

  Lemma char_le_output_related: forall W m b,
    cval_rel W m (b2v b) (Vlong (Int64.repr (LowerClightChar.boolval (b2v b)))).
  Proof.
    intros W m b. eapply LowerClightChar.boolv_grel; eauto using is_boolv_b2v.
  Qed.

  Lemma cval_rel_char: forall W m c vs x,
    S.wf_value SP.reg (S.VConstr "Char" c vs) ->
    cval_rel W m (S.VConstr "Char" c vs) x ->
    LowerClightChar.is_charv (S.VConstr "Char" c vs) /\
    x = Vlong (Int64.repr (LowerClightChar.charval (S.VConstr "Char" c vs))).
  Proof.
    intros W m c vs x Hwf Hrel. split.
    - inversion Hwf as [t0 c0 args0 ats Hhc Hwt Hwfa|]; subst.
      destruct (LowerClightChar.char_ctor SP.reg Char_reg c ats Hhc) as [Hc Hat].
      subst c ats.
      exists vs. split; [reflexivity|]. split.
      + eapply LowerClightChar.wf_fields_boolv; eauto.
      + apply Forall2_length in Hwt. rewrite repeat_length in Hwt. lia.
    - exact (proj1 (inv_top_char W m c vs x)
               (LowerClightCorrect.val_rel_open SP.reg fenv ge uei_top uai backend vbackend inv_top
                  W m _ _ _ x Hrel)).
  Qed.

  Variable cl_a cl_b: ident.
  Hypothesis cl_ne: cl_a <> cl_b.

  Hypothesis char_le_install: forall fid n,
    fenv "char_le" = Some (fid, n) ->
    exists b, Genv.find_symbol ge fid = Some b /\
              Genv.find_funct_ptr ge b = Some (Internal (char_le_fn cl_a cl_b)).

  Lemma forward_sim_funcall_custom_char_le:
    forall f fid n fd xs body tlab vs v (W: world) m vals,
      S.lookup_fun SP.program f = Some (xs, body, tlab) ->
      find (fun '(id, _) => String.eqb id f) cfuns = Some (f, fd) ->
      fenv f = Some (fid, n) ->
      Datatypes.length xs = Datatypes.length vs ->
      S.eval SP.reg (fun _ _ _ => True) (fun _ _ => True) SP.program
        (S.extend_env_list S.ENil (map fst xs) vs) body v ->
      Forall (S.wf_value SP.reg) vs ->
      Forall2 (cval_rel W m) vs vals ->
      LowerClightCorrect.wf_world backend wf_extra W m ->
      exists (W': world) m' vres,
        LowerClightCorrect.has_call ge fid (ty_fn_n (Datatypes.length xs)) vals m m' vres /\
          LowerClightCorrect.wpres SP.reg fenv ge uei_top uai backend vbackend inv_top W m W' m' /\
          LowerClightCorrect.wf_world backend wf_extra W' m' /\
          cval_rel W' m' v vres.
  Proof.
    intros f fid n fd xs body tlab vs v W m vals Hlookup Hfind Hfenv Hlen Hsrc Hwfvs Hrel Hwfw.
    unfold cfuns in Hfind. cbn [find] in Hfind.
    destruct (String.eqb "char_le" f) eqn:Ef; [|discriminate Hfind].
    apply String.eqb_eq in Ef. subst f. clear Hfind.
    vm_compute in Hlookup. inversion Hlookup; subst. clear Hlookup.
    destruct vs as [|v0 [|v1 [|? ?]]]; cbn in Hlen; try discriminate Hlen.
    inversion Hrel; subst.
    match goal with H: cval_rel _ _ v0 _ |- _ => rename H into Hcv0 end.
    inversion Hwfvs as [|? ? Hwf0 Hwfr]; subst.
    inversion Hwfr as [|? ? Hwf1 ?]; subst.
    match goal with H: Forall2 _ [v1] _ |- _ => inversion H; subst end.
    match goal with H: cval_rel _ _ v1 _ |- _ => rename H into Hcv1 end.
    match goal with H: Forall2 _ [] _ |- _ => inversion H; subst end.
    clear Hrel.
    cbn [map fst S.extend_env_list] in Hsrc.
    inversion Hsrc; subst;
      match goal with He: S.eval _ _ _ _ _ (S.Var "a") _ |- _ => inversion He end;
      match goal with Hl: S.lookup _ "a" = Some _ |- _ =>
        cbn in Hl; injection Hl as Hl; subst v0 end;
      apply (cval_rel_char _ _ _ _ _ Hwf0) in Hcv0;
      destruct Hcv0 as [[bs0 [Heqv0 [Hf0 Hlb0]]] Hx0];
      inversion Heqv0; subst.
    2:{ match goal with H: S.find_branch _ "MkChar" = None |- _ =>
          vm_compute in H; discriminate H end. }
    match goal with H: S.find_branch _ "MkChar" = Some _ |- _ =>
      vm_compute in H; injection H as H; subst end.
    unfold S.branch_body, S.branch_binders in *; cbn [fst snd] in *.
    match goal with H: Datatypes.length _ = Datatypes.length bs0 |- _ =>
      cbn in H; assert (Hl8: length bs0 = 8%nat) by lia; clear H end.
    do 8 (destruct bs0 as [|? bs0]; [discriminate Hl8|]).
    destruct bs0; [|discriminate Hl8].
    destruct (charv8_c2v _ Hf0 eq_refl) as [ax Hax0].
    match goal with Hb: S.eval _ _ _ _ _ (S.Elim "Char" (S.Var "b") _ _) _ |- _ =>
      cbn [S.extend_env_list] in Hb; inversion Hb; subst end;
      match goal with He: S.eval _ _ _ _ _ (S.Var "b") _ |- _ => inversion He end;
      match goal with Hl: S.lookup _ "b" = Some _ |- _ =>
        cbn in Hl; injection Hl as Hl; subst v1 end;
      apply (cval_rel_char _ _ _ _ _ Hwf1) in Hcv1;
      destruct Hcv1 as [[bs1 [Heqv1 [Hf1 Hlb1]]] Hx1];
      inversion Heqv1; subst.
    2:{ match goal with H: S.find_branch _ "MkChar" = None |- _ =>
          vm_compute in H; discriminate H end. }
    match goal with H: S.find_branch _ "MkChar" = Some _ |- _ =>
      vm_compute in H; injection H as H; subst end.
    unfold S.branch_body, S.branch_binders in *; cbn [fst snd] in *.
    match goal with H: Datatypes.length _ = Datatypes.length bs1 |- _ =>
      cbn in H; assert (Hl8b: length bs1 = 8%nat) by lia; clear H end.
    destruct (charv8_c2v bs1 Hf1 Hl8b) as [ay Hay].
    rewrite Hax0 in *. rewrite Hay in *.
    assert (Hcall: S.eval SP.reg talloc (fun _ _ => True) SP.program
       (S.ECons "a" (c2v ax) (S.ECons "b" (c2v ay) S.ENil))
       (S.Call "char_le" [S.Var "a"; S.Var "b"]) (b2v (ble ax ay))).
    { apply eval_char_le; apply S.eval_var; reflexivity. }
    inversion Hcall; subst.
    match goal with H: S.lookup_fun SP.program "char_le" = Some _ |- _ =>
      vm_compute in H; injection H as H; subst end.
    repeat match goal with H: S.eval_args _ _ _ _ _ (_ :: _) _ |- _ =>
      inversion H; subst; clear H end.
    repeat match goal with H: S.eval_args _ _ _ _ _ [] _ |- _ =>
      inversion H; subst; clear H end.
    repeat match goal with He: S.eval _ _ _ _ _ (S.Var _) _ |- _ =>
      inversion He; subst; clear He end.
    repeat match goal with Hl: S.lookup _ _ = Some _ |- _ =>
      cbn in Hl; injection Hl as Hl; subst end.
    clear Hcall.
    match goal with H: S.eval _ _ _ _ _ _ (b2v (ble ax ay)) |- _ => rename H into Hbe end.
    pose proof (eval_det _ _ _ _ _ _ _ _ Hsrc Hbe) as Hv.
    destruct (char_le_install fid n Hfenv) as [b [Hsym Hfun]].
    exists W, m, (Vlong (Int64.repr (LowerClightChar.boolval (b2v (ble ax ay))))).
    split; [|split; [|split]].
    - cbn [Datatypes.length].
      apply (char_le_has_call cl_a cl_b ge fid b m ax ay cl_ne Hsym Hfun).
    - apply LowerClightCorrect.wpres_nil.
    - exact Hwfw.
    - rewrite Hv. apply char_le_output_related.
  Qed.

End Discharge.
