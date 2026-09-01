From Stdlib Require Import String Ascii List ZArith.
From compcert Require Import Coqlib Maps Integers AST Ctypes Cop Values Memory Globalenvs Events Clight Clightdefs ClightBigstep.
Import ListNotations.
From Demo Require Import Char_Le.
From Demo Require Import print_char_clightgen.
From Compiler Require Import LowerClight.

Definition printf_call : statement :=
  Scall None
    (Evar _printf (Tfunction ((tptr tschar) :: nil) tint
                    {| cc_vararg := Some 1; cc_unproto := false; cc_structret := false |}))
    ((Evar ___stringlit_1 (tarray tschar 4)) ::
     (Ecast (Etempvar _c (tptr tvoid)) tulong) :: nil).

Lemma print_char_returns_if_printf_ok: forall (ge: genv) m n t m',
  Clight2.exec_stmt ge empty_env (PTree.set _c (Vlong n) (PTree.empty val)) m
     printf_call t (PTree.set _c (Vlong n) (PTree.empty val)) m' Out_normal ->
  Clight2.eval_funcall ge m (Internal print_char_clightgen.f_print_char)
     [Vlong n] t m' (Vlong n).
Proof.
  intros ge m n t m' Hprintf.
  eapply eval_funcall_internal.
  - eapply function_entry2_intro.
    + cbn. constructor.
    + cbn. apply list_norepet_cons; [cbn; intros []| apply list_norepet_nil].
    + cbn. unfold list_disjoint. intros x y _ Hy. contradiction.
    + cbn. constructor.
    + cbn. reflexivity.
  - cbn [fn_body print_char_clightgen.f_print_char].
    rewrite <- (E0_right t).
    eapply exec_Sseq_1.
    + exact Hprintf.
    + eapply exec_Sreturn_some. eapply eval_Etempvar. reflexivity.
  - cbn [outcome_result_value fn_return print_char_clightgen.f_print_char typeof].
    split; [discriminate | apply sc_tvalp_tvalp].
  - reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* An axiomatic model of the printf system call, in the spirit of     *)
(* CompCert's extcall_malloc_sem: printf records the value it is       *)
(* given as an output event, returns 0, and leaves memory unchanged.  *)
(* CompCert ties EF_external "printf" to the abstract Parameter        *)
(* external_functions_sem, so the model is supplied as an Axiom.       *)
(* ------------------------------------------------------------------ *)

Definition printf_sig : signature :=
  signature_of_type (tptr tschar :: tulong :: nil) tint cc_default.

Axiom printf_spec: forall (ge: genv) vfmt n m,
  external_call (EF_external "printf" printf_sig) ge [vfmt; Vlong n] m
    (Event_syscall "printf" (EVlong n :: nil) (EVint Int.zero) :: nil)
    (Vint Int.zero) m.

(* print_char, exactly as clightgen emits it, except printf is typed   *)
(* as a fixed 2-argument function (CompCert's eval_exprlist cannot     *)
(* step a vararg call: it requires |args| = |typelist|).               *)
Definition print_char_fn : function := {|
  fn_return := tptr tvoid;
  fn_callconv := cc_default;
  fn_params := (_c, tptr tvoid) :: nil;
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
    Ssequence
      (Scall None
         (Evar _printf (Tfunction (tptr tschar :: tulong :: nil) tint cc_default))
         (Evar ___stringlit_1 (tarray tschar 4)
          :: Ecast (Etempvar _c (tptr tvoid)) tulong :: nil))
      (Sreturn (Some (Etempvar _c (tptr tvoid))))
|}.

Lemma print_char_outputs: forall (ge: genv) bpf bstr m n,
  Genv.find_symbol ge _printf = Some bpf ->
  Genv.find_funct_ptr ge bpf =
    Some (External (EF_external "printf" printf_sig)
            (tptr tschar :: tulong :: nil) tint cc_default) ->
  Genv.find_symbol ge ___stringlit_1 = Some bstr ->
  Clight2.eval_funcall ge m (Internal print_char_fn) [Vlong n]
    (Event_syscall "printf" (EVlong n :: nil) (EVint Int.zero) :: nil)
    m (Vlong n).
Proof.
  intros ge bpf bstr m n Hpf_sym Hpf_fun Hstr_sym.
  eapply eval_funcall_internal.
  - eapply function_entry2_intro.
    + cbn. constructor.
    + cbn. apply list_norepet_cons; [cbn; intros []| apply list_norepet_nil].
    + cbn. unfold list_disjoint. intros x y _ Hy. contradiction.
    + cbn. constructor.
    + cbn. reflexivity.
  - cbn [fn_body print_char_fn].
    rewrite <- (E0_right (Event_syscall "printf" (EVlong n :: nil) (EVint Int.zero) :: nil)).
    eapply exec_Sseq_1.
    + eapply exec_Scall.
      * reflexivity.
      * eapply eval_Elvalue.
        -- apply eval_Evar_global; [reflexivity | exact Hpf_sym].
        -- eapply deref_loc_reference; reflexivity.
      * eapply eval_Econs.
        -- eapply eval_Elvalue.
           ++ apply eval_Evar_global; [reflexivity | exact Hstr_sym].
           ++ eapply deref_loc_reference; reflexivity.
        -- reflexivity.
        -- eapply eval_Econs.
           ++ eapply eval_Ecast; [eapply eval_Etempvar; reflexivity | apply sc_tvalp_tulong].
           ++ reflexivity.
           ++ apply eval_Enil.
      * unfold Genv.find_funct. rewrite pred_dec_true by reflexivity. exact Hpf_fun.
      * reflexivity.
      * eapply eval_funcall_external. apply printf_spec.
    + eapply exec_Sreturn_some. eapply eval_Etempvar. reflexivity.
  - cbn [outcome_result_value fn_return print_char_fn typeof].
    split; [discriminate | apply sc_tvalp_tvalp].
  - reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Verification of the list-traversal `print`, against the Char        *)
(* backend's boxed-List representation (cval_rel), using the verified  *)
(* print_char and the axiomatic printf.                                *)
(* ------------------------------------------------------------------ *)

From Demo Require Import SortProof.

Section PrintRel.
  Variable rge: genv.
  Variable fenv: S.var -> option (ident * nat).
  Hypothesis Hptr64_pv: Archi.ptr64 = true.

  Variable uei_top: S.typename -> elim_impl.
  Hypothesis uei_top_list: uei_top "List" = LowerClightDefault.uei SP.reg "List".

  Variable backend: Type.
  Variable vbackend: S.value -> backend.
  Variable wf_extra: (block -> option backend) -> mem -> Prop.
  Variable kdef: backend.
  Notation world := (block -> option backend).

  Variable inv_top: world -> mem -> S.value -> val -> Prop.
  Hypothesis inv_top_list: forall (W: world) m c vs x,
      inv_top W m (S.VConstr "List" c vs) x
      <-> LowerClightDefault.boxed_inv SP.reg backend kdef W m (S.VConstr "List" c vs) x.
  Hypothesis inv_top_char: forall (W: world) m c vs x,
      inv_top W m (S.VConstr "Char" c vs) x
      <-> x = Vlong (Int64.repr (LowerClightChar.charval (S.VConstr "Char" c vs))).

  Notation cval_rel := (LowerClightCorrect.val_rel SP.reg fenv rge uei_top (LowerClightDefault.uai SP.program) backend vbackend inv_top).

Lemma cons_tagval: LowerClightDefault.tagval SP.reg "List" "Cons" = Vlong (Int64.repr 4).
Proof. vm_compute; reflexivity. Qed.

Lemma nil_tagval: LowerClightDefault.tagval SP.reg "List" "Nil" = Vlong (Int64.repr 3).
Proof. vm_compute; reflexivity. Qed.

Lemma list_boxed: forall W m xs x,
  cval_rel W m (l2v xs) x ->
  LowerClightDefault.boxed_inv SP.reg backend kdef W m (l2v xs) x.
Proof.
  intros W m xs x H.
  destruct xs as [|a xs']; cbn [l2v] in *;
    apply inv_top_list;
    exact (LowerClightCorrect.val_rel_open SP.reg fenv rge uei_top (LowerClightDefault.uai SP.program) backend vbackend inv_top W m _ _ _ x H).
Qed.

Lemma cval_rel_nil_inv: forall W m x,
  cval_rel W m (l2v []) x ->
  exists lb, x = Vptr lb Ptrofs.zero /\ Mem.load Mptr m lb 0 = Some (Vlong (Int64.repr 3)).
Proof.
  intros W m x H.
  assert (HPM: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
  assert (HIs: Int.max_signed = 2147483647%Z) by reflexivity.
  destruct (list_boxed W m [] x H) as (lb & xs0 & Hx & Hown & Htag & Hmf & Hlen).
  exists lb. split; [exact Hx|].
  rewrite LowerClightDefault.slot_at_zero in Htag by (simpl; lia).
  replace (8 * Z.of_nat 0)%Z with 0%Z in Htag by lia.
  rewrite <- nil_tagval. exact Htag.
Qed.

Lemma cval_rel_cons_inv: forall W m a xs' x,
  cval_rel W m (l2v (a :: xs')) x ->
  exists lb xh xt,
    x = Vptr lb Ptrofs.zero /\
    Mem.load Mptr m lb 0 = Some (Vlong (Int64.repr 4)) /\
    Mem.load Mptr m lb (LowerClightDefault.foff 0) = Some xh /\
    cval_rel W m (c2v a) xh /\
    Mem.load Mptr m lb (LowerClightDefault.foff 1) = Some xt /\
    cval_rel W m (l2v xs') xt.
Proof.
  intros W m a xs' x H.
  assert (HPM: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
  assert (HIs: Int.max_signed = 2147483647%Z) by reflexivity.
  pose proof (list_boxed W m (a :: xs') x H) as BINV.
  assert (HB: (Z.of_nat (Datatypes.length [c2v a; l2v xs']) <= Int.max_signed)%Z)
    by (simpl; lia).
  destruct (LowerClightDefault.grel_concrete_rel SP.reg fenv SP.program rge Hptr64_pv
              backend kdef vbackend uei_top inv_top
              W m "List" "Cons" [c2v a; l2v xs'] x uei_top_list HB BINV H)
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
    rewrite <- cons_tagval. exact Htag. }
  split.
  { rewrite LowerClightDefault.slot_at_zero_S in Hy0 by (simpl; lia).
    exact Hy0. }
  split; [exact Hg0|].
  split.
  { rewrite LowerClightDefault.slot_at_zero_S in Hy1 by (simpl; lia).
    exact Hy1. }
  exact Hg1.
Qed.

Lemma cval_rel_char: forall W m c vs x,
  cval_rel W m (S.VConstr "Char" c vs) x ->
  x = Vlong (Int64.repr (LowerClightChar.charval (S.VConstr "Char" c vs))).
Proof.
  intros W m c vs x H.
  exact (proj1 (inv_top_char W m c vs x)
           (LowerClightCorrect.val_rel_open SP.reg fenv rge uei_top (LowerClightDefault.uai SP.program) backend vbackend inv_top W m _ _ _ x H)).
Qed.

Lemma eval_deref0: forall ge le m t b v,
  le ! t = Some (Vptr b Ptrofs.zero) ->
  Mem.load Mptr m b 0 = Some v ->
  eval_expr ge empty_env le m
    (Ederef (Ecast (Etempvar t (tptr tvoid)) (tptr (tptr tvoid))) (tptr tvoid)) v.
Proof.
  intros ge le m t b v Ht Hload.
  eapply eval_Elvalue.
  - eapply eval_Ederef. eapply eval_Ecast.
    + eapply eval_Etempvar. exact Ht.
    + reflexivity.
  - eapply deref_loc_value; [reflexivity|].
    unfold Mem.loadv. rewrite Ptrofs.unsigned_zero. exact Hload.
Qed.

Lemma sem_add_field: forall (cenv: composite_env) (m: mem) b k,
  (0 <= k <= 2)%Z ->
  sem_binary_operation cenv Oadd (Vptr b Ptrofs.zero) (tptr (tptr tvoid))
    (Vint (Int.repr k)) tint m
  = Some (Vptr b (Ptrofs.repr (8 * k))).
Proof.
  intros cenv m b k Hk.
  unfold sem_binary_operation, sem_add, sem_add_ptr_int.
  replace (classify_add (tptr (tptr tvoid)) tint)
    with (add_case_pi (tptr tvoid) Signed) by reflexivity.
  cbv beta iota zeta.
  do 2 f_equal.
  rewrite Ptrofs.add_zero_l.
  replace (sizeof cenv (tptr tvoid)) with 8 by reflexivity.
  unfold ptrofs_of_int, Ptrofs.of_ints. rewrite Int.signed_repr
    by (assert (Int.min_signed = -2147483648) by reflexivity;
        assert (Int.max_signed = 2147483647) by reflexivity; lia).
  unfold Ptrofs.mul. apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_mult; apply Ptrofs.eqm_sym; apply Ptrofs.eqm_unsigned_repr.
Qed.

Lemma eval_deref_field: forall ge le m t b k v,
  le ! t = Some (Vptr b Ptrofs.zero) ->
  Mem.load Mptr m b (8 * k) = Some v ->
  (0 <= k <= 2)%Z ->
  eval_expr ge empty_env le m
    (Ederef (Ebinop Oadd (Ecast (Etempvar t (tptr tvoid)) (tptr (tptr tvoid)))
               (Econst_int (Int.repr k) tint) (tptr (tptr tvoid))) (tptr tvoid))
    v.
Proof.
  intros ge le m t b k v Ht Hload Hk.
  assert (Hmax: Ptrofs.max_unsigned = 18446744073709551615) by reflexivity.
  eapply eval_Elvalue.
  - eapply eval_Ederef. eapply eval_Ebinop.
    + eapply eval_Ecast; [eapply eval_Etempvar; exact Ht | reflexivity].
    + apply eval_Econst_int.
    + cbn [typeof]. apply sem_add_field; exact Hk.
  - eapply deref_loc_value; [reflexivity|].
    unfold Mem.loadv. rewrite Ptrofs.unsigned_repr by lia. exact Hload.
Qed.

Definition list_tagZ (xs: list ascii) : Z := match xs with [] => 3 | _ :: _ => 4 end.

Definition char_event (a: ascii) : event :=
  Event_syscall "printf"
    (EVlong (Int64.repr (LowerClightChar.charval (c2v a))) :: nil)
    (EVint Int.zero).

Definition char_trace (xs: list ascii) : trace := map char_event xs.

Lemma sb_eq_tag: forall (cenv: composite_env) (m: mem) tagv,
  sem_binary_operation cenv Oeq (Vlong tagv) tulong (Vint (Int.repr 4)) tint m
  = Some (Val.of_bool (Int64.cmpu Ceq tagv (Int64.repr 4))).
Proof. reflexivity. Qed.

Lemma bool_val_ofbool: forall (m: mem) b, bool_val (Val.of_bool b) tint m = Some b.
Proof. intros m []; reflexivity. Qed.

Lemma cval_rel_list_ptr: forall W m xs x,
  cval_rel W m (l2v xs) x -> exists lb, x = Vptr lb Ptrofs.zero.
Proof.
  intros W m [|a xs'] x H.
  - apply cval_rel_nil_inv in H. destruct H as [lb [Hx _]]. exists lb; exact Hx.
  - apply cval_rel_cons_inv in H. destruct H as [lb [? [? [Hx _]]]]. exists lb; exact Hx.
Qed.

Lemma cval_rel_list_tag: forall W m xs lb,
  cval_rel W m (l2v xs) (Vptr lb Ptrofs.zero) ->
  Mem.load Mptr m lb 0 = Some (Vlong (Int64.repr (list_tagZ xs))).
Proof.
  intros W m [|a xs'] lb H.
  - apply cval_rel_nil_inv in H. destruct H as [lb' [Hx Hload]]. inversion Hx; subst. exact Hload.
  - apply cval_rel_cons_inv in H. destruct H as [lb' [? [? [Hx [Hload _]]]]].
    inversion Hx; subst. exact Hload.
Qed.

Lemma char_head_val: forall W m a xh,
  cval_rel W m (c2v a) xh ->
  xh = Vlong (Int64.repr (LowerClightChar.charval (c2v a))).
Proof.
  intros W m a xh H. destruct a as [a0 a1 a2 a3 a4 a5 a6 a7]. cbn [c2v] in H.
  apply cval_rel_char in H. exact H.
Qed.

Definition print_cond : expr :=
  Ebinop Oeq (Etempvar _tag tulong) (Econst_int (Int.repr 4) tint) tint.

Definition print_loop_body : statement :=
  Ssequence
    (Sset _hd (Ederef (Ebinop Oadd (Ecast (Etempvar _tl (tptr tvoid)) (tptr (tptr tvoid)))
                 (Econst_int (Int.repr 1) tint) (tptr (tptr tvoid))) (tptr tvoid)))
    (Ssequence
      (Sset _tl (Ederef (Ebinop Oadd (Ecast (Etempvar _tl (tptr tvoid)) (tptr (tptr tvoid)))
                   (Econst_int (Int.repr 2) tint) (tptr (tptr tvoid))) (tptr tvoid)))
      (Ssequence
        (Scall None
          (Evar _print_char (Tfunction ((tptr tvoid) :: nil) (tptr tvoid) cc_default))
          ((Etempvar _hd (tptr tvoid)) :: nil))
        (Ssequence
          (Sset _t'1 (Ederef (Ecast (Etempvar _tl (tptr tvoid)) (tptr (tptr tvoid))) (tptr tvoid)))
          (Sset _tag (Ecast (Etempvar _t'1 (tptr tvoid)) tulong))))).

Lemma print_loop_correct: forall xs (W: world) (ge: genv) bpf bstr bpc lb m le,
  Genv.find_symbol ge _printf = Some bpf ->
  Genv.find_funct_ptr ge bpf =
    Some (External (EF_external "printf" printf_sig)
            (tptr tschar :: tulong :: nil) tint cc_default) ->
  Genv.find_symbol ge ___stringlit_1 = Some bstr ->
  Genv.find_symbol ge _print_char = Some bpc ->
  Genv.find_funct_ptr ge bpc = Some (Internal print_char_fn) ->
  cval_rel W m (l2v xs) (Vptr lb Ptrofs.zero) ->
  le ! _tl = Some (Vptr lb Ptrofs.zero) ->
  le ! _tag = Some (Vlong (Int64.repr (list_tagZ xs))) ->
  exists le',
    Clight2.exec_stmt ge empty_env le m
      (Sloop (Ssequence (Sifthenelse print_cond Sskip Sbreak) print_loop_body) Sskip)
      (char_trace xs) le' m Out_normal /\ le' ! _l = le ! _l.
Proof.
  induction xs as [|a xs' IH]; intros W ge bpf bstr bpc lb m le
    Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun Hrel Htl Htag.
  - (* nil: tag = 3, condition false, break *)
    exists le. split; [| reflexivity]. eapply exec_Sloop_stop1; [| constructor].
    eapply exec_Sseq_2; [| discriminate].
    eapply exec_Sifthenelse.
    + unfold print_cond. eapply eval_Ebinop;
        [eapply eval_Etempvar; exact Htag | apply eval_Econst_int | cbn [typeof]; apply sb_eq_tag].
    + cbn [typeof].
      replace (Int64.cmpu Ceq (Int64.repr (list_tagZ [])) (Int64.repr 4)) with false
        by reflexivity.
      apply bool_val_ofbool.
    + apply exec_Sbreak.
  - (* cons: tag = 4, run body, recurse *)
    apply cval_rel_cons_inv in Hrel.
    destruct Hrel as [lb' [xh [xt [Hx [Htag0 [Hhd [Hrh [Htl0 Hrt]]]]]]]].
    inversion Hx; subst lb'.
    pose proof (char_head_val _ _ _ _ Hrh) as Hxh. subst xh.
    destruct (cval_rel_list_ptr _ _ _ _ Hrt) as [tb Hxt]. subst xt.
    pose proof (cval_rel_list_tag _ _ _ _ Hrt) as Httag.
    destruct (IH W ge bpf bstr bpc tb m
       (PTree.set _tag (Vlong (Int64.repr (list_tagZ xs')))
         (PTree.set _t'1 (Vlong (Int64.repr (list_tagZ xs')))
           (PTree.set _tl (Vptr tb Ptrofs.zero)
             (PTree.set _hd (Vlong (Int64.repr (LowerClightChar.charval (c2v a)))) le))))
       Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun Hrt
       ltac:(rewrite PTree.gso by discriminate; rewrite PTree.gso by discriminate; apply PTree.gss)
       ltac:(apply PTree.gss)) as [le' [Hloop' Hl']].
    exists le'. split.
    2:{ rewrite Hl'. rewrite !PTree.gso by discriminate. reflexivity. }
    change (char_trace (a :: xs'))
      with ((char_event a :: nil) ** E0 ** char_trace xs').
    eapply exec_Sloop_loop; [| constructor | apply exec_Sskip | exact Hloop'].
    change (char_event a :: nil) with (E0 ** (char_event a :: nil)).
    eapply exec_Sseq_1.
    + eapply exec_Sifthenelse.
      * unfold print_cond. eapply eval_Ebinop;
          [eapply eval_Etempvar; exact Htag | apply eval_Econst_int | cbn [typeof]; apply sb_eq_tag].
      * cbn [typeof].
        replace (Int64.cmpu Ceq (Int64.repr (list_tagZ (a :: xs'))) (Int64.repr 4)) with true
          by reflexivity.
        apply bool_val_ofbool.
      * apply exec_Sskip.
    + unfold print_loop_body.
      change (char_event a :: nil) with (E0 ** (char_event a :: nil)).
      eapply exec_Sseq_1.
      { eapply exec_Sset. eapply eval_deref_field; [exact Htl | exact Hhd | lia]. }
      change (char_event a :: nil) with (E0 ** (char_event a :: nil)).
      eapply exec_Sseq_1.
      { eapply exec_Sset. eapply eval_deref_field;
          [rewrite PTree.gso by discriminate; exact Htl | exact Htl0 | lia]. }
      change (char_event a :: nil) with ((char_event a :: nil) ** E0).
      eapply exec_Sseq_1.
      { eapply exec_Scall.
        - reflexivity.
        - eapply eval_Elvalue;
            [apply eval_Evar_global; [reflexivity | exact Hpc_sym] | eapply deref_loc_reference; reflexivity].
        - eapply eval_Econs; [eapply eval_Etempvar; rewrite !PTree.gso by discriminate; apply PTree.gss
                             | apply sc_tvalp_tvalp | apply eval_Enil].
        - unfold Genv.find_funct. rewrite pred_dec_true by reflexivity. exact Hpc_fun.
        - reflexivity.
        - eapply print_char_outputs; eassumption. }
      change E0 with (E0 ** E0).
      eapply exec_Sseq_1.
      { eapply exec_Sset. eapply eval_deref0;
          [apply PTree.gss | exact Httag]. }
      eapply exec_Sset. eapply eval_Ecast;
        [eapply eval_Etempvar; apply PTree.gss | apply sc_tvalp_tulong].
Qed.

Lemma print_tail: forall (W: world) xs (ge: genv) bpf bstr bpc lb m le,
  Genv.find_symbol ge _printf = Some bpf ->
  Genv.find_funct_ptr ge bpf =
    Some (External (EF_external "printf" printf_sig)
            (tptr tschar :: tulong :: nil) tint cc_default) ->
  Genv.find_symbol ge ___stringlit_1 = Some bstr ->
  Genv.find_symbol ge _print_char = Some bpc ->
  Genv.find_funct_ptr ge bpc = Some (Internal print_char_fn) ->
  cval_rel W m (l2v xs) (Vptr lb Ptrofs.zero) ->
  le ! _tl = Some (Vptr lb Ptrofs.zero) ->
  le ! _tag = Some (Vlong (Int64.repr (list_tagZ xs))) ->
  le ! _l = Some (Vptr lb Ptrofs.zero) ->
  exists le',
    Clight2.exec_stmt ge empty_env le m
      (Ssequence
        (Sloop (Ssequence (Sifthenelse print_cond Sskip Sbreak) print_loop_body) Sskip)
        (Sreturn (Some (Etempvar _l (tptr tvoid)))))
      (char_trace xs) le' m (Out_return (Some (Vptr lb Ptrofs.zero, tptr tvoid))).
Proof.
  intros W xs ge bpf bstr bpc lb m le Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun Hrel Htl Htag Hl.
  destruct (print_loop_correct xs W ge bpf bstr bpc lb m le
              Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun Hrel Htl Htag) as [le3 [Hwhile Hl3]].
  exists le3.
  rewrite <- (E0_right (char_trace xs)).
  eapply exec_Sseq_1; [exact Hwhile|].
  eapply exec_Sreturn_some. eapply eval_Etempvar. rewrite Hl3. exact Hl.
Qed.

Lemma print_correct: forall (W: world) (ge: genv) bpf bstr bpc lb m xs,
  Genv.find_symbol ge _printf = Some bpf ->
  Genv.find_funct_ptr ge bpf =
    Some (External (EF_external "printf" printf_sig)
            (tptr tschar :: tulong :: nil) tint cc_default) ->
  Genv.find_symbol ge ___stringlit_1 = Some bstr ->
  Genv.find_symbol ge _print_char = Some bpc ->
  Genv.find_funct_ptr ge bpc = Some (Internal print_char_fn) ->
  cval_rel W m (l2v xs) (Vptr lb Ptrofs.zero) ->
  Clight2.eval_funcall ge m (Internal print_char_clightgen.f_print) [Vptr lb Ptrofs.zero]
    (char_trace xs) m (Vptr lb Ptrofs.zero).
Proof.
  intros W ge bpf bstr bpc lb m xs Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun Hrel.
  pose proof (cval_rel_list_tag _ _ _ _ Hrel) as Htag0.
  destruct (print_tail W xs ge bpf bstr bpc lb m
    (PTree.set _tl (Vptr lb Ptrofs.zero)
      (PTree.set _tag (Vlong (Int64.repr (list_tagZ xs)))
        (PTree.set _t'2 (Vlong (Int64.repr (list_tagZ xs)))
          (PTree.set _l (Vptr lb Ptrofs.zero)
            (create_undef_temps (fn_temps print_char_clightgen.f_print))))))
    Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun Hrel
    ltac:(apply PTree.gss)
    ltac:(rewrite PTree.gso by discriminate; apply PTree.gss)
    ltac:(rewrite !PTree.gso by discriminate; apply PTree.gss)) as [le' Htail].
  eapply eval_funcall_internal.
  - eapply function_entry2_intro.
    + cbn. constructor.
    + cbn. apply list_norepet_cons; [cbn; intros []| apply list_norepet_nil].
    + cbn. unfold list_disjoint. intros x y Hx Hy. cbn in Hx, Hy.
      destruct Hx as [<-|[]].
      destruct Hy as [<-|[<-|[<-|[<-|[<-|[]]]]]]; discriminate.
    + cbn. constructor.
    + cbn. reflexivity.
  - cbn [fn_body print_char_clightgen.f_print].
    change (char_trace xs) with (E0 ** char_trace xs).
    eapply exec_Sseq_1.
    { change E0 with (E0 ** E0).
      eapply exec_Sseq_1.
      { eapply exec_Sset. eapply eval_deref0; [apply PTree.gss | exact Htag0]. }
      eapply exec_Sset. eapply eval_Ecast;
        [eapply eval_Etempvar; apply PTree.gss | apply sc_tvalp_tulong]. }
    change (char_trace xs) with (E0 ** char_trace xs).
    eapply exec_Sseq_1.
    { eapply exec_Sset. eapply eval_Etempvar.
      rewrite !PTree.gso by discriminate. apply PTree.gss. }
    exact Htail.
  - cbn [outcome_result_value fn_return print_char_clightgen.f_print typeof].
    split; [discriminate | reflexivity].
  - reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Integration: a concrete linked program containing the print        *)
(* functions and the axiomatic printf, with all global-installation    *)
(* facts discharged by computation, giving a closed correctness        *)
(* theorem for `print` over the Char backend's representation.         *)
(* ------------------------------------------------------------------ *)

Definition print_defs : list (ident * globdef (Ctypes.fundef function) type) :=
  (_print, Gfun (Internal print_char_clightgen.f_print)) ::
  (_print_char, Gfun (Internal print_char_fn)) ::
  (_printf, Gfun (External (EF_external "printf" printf_sig)
                    (tptr tschar :: tulong :: nil) tint cc_default)) ::
  (___stringlit_1, Gvar print_char_clightgen.v___stringlit_1) :: nil.

Definition print_prog : Clight.program :=
  ltac:(let v := eval vm_compute in
          (Ctypes.make_program nil print_defs (map fst print_defs) _print) in
        match v with Errors.OK ?p => exact p | _ => fail 1 "print_prog did not build" end).

Definition print_ge : genv := Clight.globalenv print_prog.

Theorem print_program_correct: forall (W: world) m lb xs,
  cval_rel W m (l2v xs) (Vptr lb Ptrofs.zero) ->
  Clight2.eval_funcall print_ge m (Internal print_char_clightgen.f_print)
    [Vptr lb Ptrofs.zero] (char_trace xs) m (Vptr lb Ptrofs.zero).
Proof.
  intros W m lb xs Hrel.
  assert (Hpf_sym: exists bpf, Genv.find_symbol print_ge _printf = Some bpf /\
            Genv.find_funct_ptr print_ge bpf =
              Some (External (EF_external "printf" printf_sig)
                      (tptr tschar :: tulong :: nil) tint cc_default))
    by (eexists; split; vm_compute; reflexivity).
  assert (Hpc_sym: exists bpc, Genv.find_symbol print_ge _print_char = Some bpc /\
            Genv.find_funct_ptr print_ge bpc = Some (Internal print_char_fn))
    by (eexists; split; vm_compute; reflexivity).
  assert (Hstr: exists bstr, Genv.find_symbol print_ge ___stringlit_1 = Some bstr)
    by (eexists; vm_compute; reflexivity).
  destruct Hpf_sym as [bpf [Hpf_sym Hpf_fun]].
  destruct Hpc_sym as [bpc [Hpc_sym Hpc_fun]].
  destruct Hstr as [bstr Hstr].
  apply (print_correct W print_ge bpf bstr bpc lb m xs
           Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun Hrel).
Qed.

End PrintRel.
