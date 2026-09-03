From Stdlib Require Import String Ascii List ZArith Lia.
From compcert Require Import Coqlib Maps Integers AST Ctypes Cop Values Memory Globalenvs Events Clight Clightdefs ClightBigstep.
Import ListNotations.
From Demo Require Import Char_Le SortProof PrintVerif.
From Demo Require Import print_char_array_clightgen.
Import print_char_array_clightgen.
From Compiler Require Import LowerClight LowerClightDefault LowerClightChar.
From Compiler Require LowerClightArray.

Section ArrRel.
  Variable rge: genv.
  Variable fenv: S.var -> option (ident * nat).
  Hypothesis Hptr64: Archi.ptr64 = true.
  Hypothesis malloc_link:
    exists b, Genv.find_symbol rge _malloc = Some b /\
      Genv.find_funct rge (Vptr b Ptrofs.zero)
        = Some (Ctypes.External EF_malloc [tulong] tvoidptr cc_default).
  Variable elt: S.typename.
  Hypothesis List_reg:
    S.lookup_type SP.reg "List" = Some [("Nil", []); ("Cons", [elt; "List"])].
  Hypothesis tags_lt: forall t c, (Z.of_nat (tag SP.reg t c) < Int64.modulus)%Z.

  Variable backend: Type.
  Variable vbackend: S.value -> backend.
  Variable wf_world: (block -> option backend) -> mem -> Prop.
  Variable karr: backend.
  Notation world := (block -> option backend).

  Variable inner_uci: S.typename -> S.cname -> constr_impl.
  Variable inner_uei: S.typename -> elim_impl.
  Variable inner_inv: world -> mem -> S.value -> val -> Prop.

  Variable uei_top: S.typename -> elim_impl.
  Hypothesis uei_top_list: uei_top "List" = LowerClightArray.ccuei SP.reg inner_uei "List".
  Hypothesis uei_top_default:
    forall t, t <> "List" -> uei_top t = inner_uei t.

  Variable inv_top: world -> mem -> S.value -> val -> Prop.
  Hypothesis inv_top_char: forall (W: world) m c vs x,
      inv_top W m (S.VConstr "Char" c vs) x
      <-> x = Vlong (Int64.repr (LowerClightChar.charval (S.VConstr "Char" c vs))).
  Hypothesis inv_top_list: forall (W: world) m c vs x,
      inv_top W m (S.VConstr "List" c vs) x
      <-> LowerClightArray.array_inv backend karr W m (S.VConstr "List" c vs) x.
  Hypothesis inv_top_default:
    forall (W: world) m t c vs x, t <> "List" ->
      inner_inv W m (S.VConstr t c vs) x ->
      inv_top W m (S.VConstr t c vs) x.

  Hypothesis vbackend_karr: forall c vs, vbackend (S.VConstr "List" c vs) = karr.

  Notation acval_rel := (LowerClightCorrect.val_rel SP.reg fenv rge uei_top (LowerClightDefault.uai SP.program) backend vbackend inv_top).
  Notation caelems := (LowerClightArray.caelems SP.reg fenv rge backend vbackend uei_top inv_top (LowerClightDefault.uai SP.program)).

Lemma int_add_repr: forall a b, Int.add (Int.repr a) (Int.repr b) = Int.repr (a + b).
Proof.
  intros a b. unfold Int.add. apply Int.eqm_samerepr.
  apply Int.eqm_add; apply Int.eqm_sym, Int.eqm_unsigned_repr.
Qed.

Lemma sem_add_int: forall (cenv: composite_env) (m: mem) a b,
  sem_binary_operation cenv Oadd (Vint a) tint (Vint b) tint m = Some (Vint (Int.add a b)).
Proof. reflexivity. Qed.

Lemma sem_add_ulong_idx: forall (cenv: composite_env) (m: mem) b q0 j,
  (0 <= j <= Int.max_signed)%Z ->
  sem_binary_operation cenv Oadd (Vptr b (Ptrofs.repr q0)) (tptr tulong)
    (Vint (Int.repr j)) tint m
  = Some (Vptr b (Ptrofs.repr (q0 + 8 * j))).
Proof.
  intros cenv m b q0 j Hj.
  unfold sem_binary_operation, sem_add, sem_add_ptr_int.
  replace (classify_add (tptr tulong) tint) with (add_case_pi tulong Signed) by reflexivity.
  cbv beta iota zeta.
  do 2 f_equal.
  replace (sizeof cenv tulong) with 8%Z by reflexivity.
  unfold ptrofs_of_int, Ptrofs.of_ints.
  rewrite Int.signed_repr
    by (assert (Int.min_signed = -2147483648)%Z by reflexivity; lia).
  unfold Ptrofs.mul, Ptrofs.add.
  apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_add.
  - apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
  - eapply Ptrofs.eqm_trans; [apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr|].
    apply Ptrofs.eqm_mult; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
Qed.

Lemma eval_content_at: forall (g: genv) le m b q0 ie j v,
  le ! _content = Some (Vptr b (Ptrofs.repr q0)) ->
  eval_expr g empty_env le m ie (Vint (Int.repr j)) ->
  typeof ie = tint ->
  (0 <= q0)%Z ->
  (0 <= j <= Int.max_signed)%Z ->
  (q0 + 8 * j + 8 <= Ptrofs.max_unsigned)%Z ->
  Mem.load Mint64 m b (q0 + 8 * j) = Some v ->
  eval_expr g empty_env le m
    (Ederef (Ebinop Oadd (Etempvar _content (tptr tulong)) ie (tptr tulong)) tulong) v.
Proof.
  intros g le m b q0 ie j v Hcont Hie Htyie Hq0 Hj Hfit Hload.
  eapply eval_Elvalue.
  - eapply eval_Ederef. eapply eval_Ebinop.
    + eapply eval_Etempvar; exact Hcont.
    + exact Hie.
    + cbn [typeof]. rewrite Htyie. apply sem_add_ulong_idx; lia.
  - eapply deref_loc_value; [reflexivity|].
    unfold Mem.loadv. rewrite Ptrofs.unsigned_repr by lia. exact Hload.
Qed.

Lemma eval_idx_cur: forall (g: genv) le m i,
  le ! _i = Some (Vint (Int.repr i)) ->
  eval_expr g empty_env le m
    (Ebinop Oadd (Etempvar _i tint) (Econst_int (Int.repr 1) tint) tint)
    (Vint (Int.repr (i + 1))).
Proof.
  intros g le m i Hi. eapply eval_Ebinop.
  - eapply eval_Etempvar; exact Hi.
  - apply eval_Econst_int.
  - cbn [typeof].
    replace (Int.repr (i + 1)) with (Int.add (Int.repr i) (Int.repr 1))
      by apply int_add_repr.
    apply sem_add_int.
Qed.

Lemma eval_idx_incr: forall (g: genv) le m i,
  le ! _i = Some (Vint (Int.repr i)) ->
  eval_expr g empty_env le m
    (Ebinop Oadd (Etempvar _i tint) (Econst_int (Int.repr 2) tint) tint)
    (Vint (Int.repr (i + 2))).
Proof.
  intros g le m i Hi. eapply eval_Ebinop.
  - eapply eval_Etempvar; exact Hi.
  - apply eval_Econst_int.
  - cbn [typeof].
    replace (Int.repr (i + 2)) with (Int.add (Int.repr i) (Int.repr 2))
      by apply int_add_repr.
    apply sem_add_int.
Qed.

Lemma bool_val_long_false: forall (m: mem),
  bool_val (Vlong (Int64.repr 0)) tulong m = Some false.
Proof. reflexivity. Qed.

Lemma bool_val_long_true: forall (m: mem) N,
  (0 < N < Int64.modulus)%Z -> bool_val (Vlong (Int64.repr N)) tulong m = Some true.
Proof.
  intros m N HN. unfold bool_val. cbn [classify_bool typeconv].
  replace (Int64.eq (Int64.repr N) Int64.zero) with false; [reflexivity|].
  symmetry. apply Int64.eq_false.
  intro Heq. apply (f_equal Int64.unsigned) in Heq.
  rewrite Int64.unsigned_repr in Heq
    by (assert (Int64.max_unsigned = Int64.modulus - 1)%Z by reflexivity; lia).
  rewrite Int64.unsigned_zero in Heq. lia.
Qed.

Lemma arel_char_headval: forall (W: world) m a x,
  acval_rel W m (c2v a) x ->
  x = Vlong (Int64.repr (LowerClightChar.charval (c2v a))).
Proof.
  intros W m a x H. destruct a as [a0 a1 a2 a3 a4 a5 a6 a7]. cbn [c2v] in H.
  exact (proj1 (inv_top_char W m "MkChar" _ x)
           (LowerClightCorrect.val_rel_open SP.reg fenv rge uei_top (LowerClightDefault.uai SP.program) backend vbackend inv_top W m _ _ _ x H)).
Qed.

Lemma list_elems_l2v: forall xs,
  LowerClightArray.list_elems (l2v xs) = Some (map c2v xs).
Proof.
  induction xs as [|a xs' IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma acval_rel_caelems: forall (W: world) m xs x,
  acval_rel W m (l2v xs) x ->
  exists b q ys,
    x = Vptr b (Ptrofs.repr q) /\ (0 <= q)%Z /\
    (q + 16 * (Z.of_nat (length xs) + 1) <= Ptrofs.max_unsigned)%Z /\
    caelems W m b q (map c2v xs) ys.
Proof.
  intros W m xs x H.
  assert (Hla: LowerClightArray.list_at SP.reg fenv rge backend karr vbackend uei_top inv_top
                 (LowerClightDefault.uai SP.program) W m (l2v xs) x)
    by (eapply (LowerClightArray.grel_list_inv SP.reg fenv rge Hptr64 elt backend karr vbackend
                  inner_uci inner_uei uei_top uei_top_list inv_top inv_top_list
                  (LowerClightDefault.uai SP.program));
        eauto using list_elems_l2v).
  destruct Hla as (b & q & es & ys & Hown & Hle & Hx & Hq0 & Hfit & Hae).
  rewrite (list_elems_l2v xs) in Hle. injection Hle as Hle. subst es.
  rewrite length_map in Hfit.
  exists b, q, ys. split; [exact Hx|]. split; [exact Hq0|].
  split; [exact Hfit | exact Hae].
Qed.

Definition arr_loop_body : statement :=
  Ssequence
    (Ssequence
      (Sset _t'2
        (Ederef (Ebinop Oadd (Etempvar _content (tptr tulong))
          (Ebinop Oadd (Etempvar _i tint) (Econst_int (Int.repr 1) tint) tint)
          (tptr tulong)) tulong))
      (Sifthenelse (Etempvar _t'2 tulong) Sskip Sbreak))
    (Ssequence
      (Sset _t'1
        (Ederef (Ebinop Oadd (Etempvar _content (tptr tulong))
          (Etempvar _i tint) (tptr tulong)) tulong))
      (Scall None
        (Evar _print_char (Tfunction ((tptr tvoid) :: nil) (tptr tvoid) cc_default))
        ((Ecast (Etempvar _t'1 tulong) (tptr tvoid)) :: nil))).

Definition arr_loop_incr : statement :=
  Sset _i (Ebinop Oadd (Etempvar _i tint) (Econst_int (Int.repr 2) tint) tint).

Lemma exec_seqE0: forall (g: genv) le m s1 le1 m1 s2 le2 m2 out,
  Clight2.exec_stmt g empty_env le m s1 E0 le1 m1 Out_normal ->
  Clight2.exec_stmt g empty_env le1 m1 s2 E0 le2 m2 out ->
  Clight2.exec_stmt g empty_env le m (Ssequence s1 s2) E0 le2 m2 out.
Proof. intros. change E0 with (E0 ** E0). eapply exec_Sseq_1; eauto. Qed.

Lemma exec_seq_ev: forall (g: genv) le m s1 le1 m1 s2 le2 m2 a out,
  Clight2.exec_stmt g empty_env le m s1 E0 le1 m1 Out_normal ->
  Clight2.exec_stmt g empty_env le1 m1 s2 (char_event a :: nil) le2 m2 out ->
  Clight2.exec_stmt g empty_env le m (Ssequence s1 s2) (char_event a :: nil) le2 m2 out.
Proof.
  intros. change (char_event a :: nil) with (E0 ** (char_event a :: nil)).
  eapply exec_Sseq_1; eauto.
Qed.

Lemma arr_loop_correct: forall xs (W: world) (g: genv) bpf bstr bpc b q0 i m le ys,
  Genv.find_symbol g _printf = Some bpf ->
  Genv.find_funct_ptr g bpf =
    Some (External (EF_external "printf" printf_sig)
            (tptr tschar :: tulong :: nil) tint cc_default) ->
  Genv.find_symbol g ___stringlit_1 = Some bstr ->
  Genv.find_symbol g _print_char = Some bpc ->
  Genv.find_funct_ptr g bpc = Some (Internal print_char_fn) ->
  le ! _content = Some (Vptr b (Ptrofs.repr q0)) ->
  le ! _i = Some (Vint (Int.repr i)) ->
  (0 <= q0)%Z ->
  (0 <= i)%Z ->
  caelems W m b (q0 + 8 * i) (map c2v xs) ys ->
  (q0 + 8 * i + 16 * Z.of_nat (length xs) + 16 <= Ptrofs.max_unsigned)%Z ->
  (i + 2 * Z.of_nat (length xs) + 2 <= Int.max_signed)%Z ->
  exists le',
    Clight2.exec_stmt g empty_env le m (Sloop arr_loop_body arr_loop_incr)
      (char_trace xs) le' m Out_normal /\ le' ! _l = le ! _l.
Proof.
  induction xs as [|a xs' IH]; intros W g bpf bstr bpc b q0 i m le ys
    Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun Hcont Hi Hq0 Hi0 Hcae Hfit Hint.
  - cbn [map] in Hcae. cbn [length] in Hfit, Hint.
    inversion Hcae as [q0' Hnil Hcur0|]; subst.
    exists (PTree.set _t'2 (Vlong (Int64.repr 0)) le).
    split; [| rewrite PTree.gso by discriminate; reflexivity].
    eapply exec_Sloop_stop1; [| constructor].
    eapply exec_Sseq_2; [| discriminate].
    eapply exec_seqE0.
    + eapply exec_Sset.
      apply (eval_content_at g le m b q0
               (Ebinop Oadd (Etempvar _i tint) (Econst_int (Int.repr 1) tint) tint)
               (i + 1) (Vlong (Int64.repr 0)) Hcont (eval_idx_cur g le m i Hi)
               ltac:(reflexivity) Hq0).
      * lia.
      * lia.
      * replace (q0 + 8 * (i + 1))%Z with (q0 + 8 * i + 8)%Z by lia. exact Hcur0.
    + eapply exec_Sifthenelse.
      * eapply eval_Etempvar. apply PTree.gss.
      * cbn [typeof]. apply bool_val_long_false.
      * apply exec_Sbreak.
  - cbn [map] in Hcae. inversion Hcae as [|q' e' es' x' xs'' Hhd Hcur Har Htail]; subst.
    pose proof (arel_char_headval _ _ _ _ Har) as Hxv. subst x'.
    assert (HPM: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HImod: Int64.modulus = 18446744073709551616%Z) by reflexivity.
    assert (HMint: Mptr = Mint64) by reflexivity.
    pose proof (Nat2Z.is_nonneg (length xs')) as Hnn.
    rewrite HMint in Hhd.
    rewrite length_map in Hcur.
    cbn [length] in Hfit, Hint. rewrite Nat2Z.inj_succ in Hfit, Hint.
    pose (le3 := PTree.set _i (Vint (Int.repr (i + 2)))
                   (PTree.set _t'1 (Vlong (Int64.repr (LowerClightChar.charval (c2v a))))
                     (PTree.set _t'2 (Vlong (Int64.repr (Z.of_nat (S (length xs'))))) le))).
    destruct (IH W g bpf bstr bpc b q0 (i + 2) m le3 xs''
                Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun
                ltac:(unfold le3; rewrite !PTree.gso by discriminate; exact Hcont)
                ltac:(unfold le3; apply PTree.gss)
                Hq0 ltac:(lia)
                ltac:(replace (q0 + 8 * (i + 2))%Z with (q0 + 8 * i + 16)%Z by lia; exact Htail)
                ltac:(lia) ltac:(lia)) as [le' [Hloop' Hl']].
    exists le'. split.
    2:{ rewrite Hl'. unfold le3. rewrite !PTree.gso by discriminate. reflexivity. }
    change (char_trace (a :: xs'))
      with ((char_event a :: nil) ** E0 ** char_trace xs').
    eapply exec_Sloop_loop.
    + eapply exec_seq_ev.
      * eapply exec_seqE0.
        { eapply exec_Sset.
          apply (eval_content_at g le m b q0
                   (Ebinop Oadd (Etempvar _i tint) (Econst_int (Int.repr 1) tint) tint)
                   (i + 1) (Vlong (Int64.repr (Z.of_nat (S (length xs'))))) Hcont
                   (eval_idx_cur g le m i Hi) ltac:(reflexivity) Hq0).
          - lia.
          - lia.
          - replace (q0 + 8 * (i + 1))%Z with (q0 + 8 * i + 8)%Z by lia. exact Hcur. }
        eapply exec_Sifthenelse.
        -- eapply eval_Etempvar. apply PTree.gss.
        -- cbn [typeof]. apply bool_val_long_true. rewrite Nat2Z.inj_succ. lia.
        -- apply exec_Sskip.
      * eapply exec_seq_ev.
        { eapply exec_Sset.
          apply (eval_content_at g
                   (PTree.set _t'2 (Vlong (Int64.repr (Z.of_nat (S (length xs'))))) le) m b q0
                   (Etempvar _i tint) i (Vlong (Int64.repr (LowerClightChar.charval (c2v a))))
                   ltac:(rewrite PTree.gso by discriminate; exact Hcont)
                   ltac:(eapply eval_Etempvar; rewrite PTree.gso by discriminate; exact Hi)
                   ltac:(reflexivity) Hq0).
          - lia.
          - lia.
          - exact Hhd. }
        unfold char_event.
        eapply exec_Scall.
        -- reflexivity.
        -- eapply eval_Elvalue;
             [apply eval_Evar_global; [reflexivity | exact Hpc_sym]
             | eapply deref_loc_reference; reflexivity].
        -- eapply eval_Econs.
           ++ eapply eval_Ecast;
                [eapply eval_Etempvar; apply PTree.gss | cbn [typeof]; apply sc_tulong_tvalp].
           ++ cbn [typeof]. apply sc_tvalp_tvalp.
           ++ apply eval_Enil.
        -- unfold Genv.find_funct. rewrite pred_dec_true by reflexivity. exact Hpc_fun.
        -- reflexivity.
        -- eapply print_char_outputs; eassumption.
    + constructor.
    + eapply exec_Sset.
      apply eval_idx_incr.
      cbn [set_opttemp]. rewrite !PTree.gso by discriminate. exact Hi.
    + cbn [set_opttemp]. exact Hloop'.
Qed.

Lemma arr_print_correct: forall (W: world) (g: genv) bpf bstr bpc lb m xs,
  Genv.find_symbol g _printf = Some bpf ->
  Genv.find_funct_ptr g bpf =
    Some (External (EF_external "printf" printf_sig)
            (tptr tschar :: tulong :: nil) tint cc_default) ->
  Genv.find_symbol g ___stringlit_1 = Some bstr ->
  Genv.find_symbol g _print_char = Some bpc ->
  Genv.find_funct_ptr g bpc = Some (Internal print_char_fn) ->
  acval_rel W m (l2v xs) (Vptr lb Ptrofs.zero) ->
  (2 * Z.of_nat (length xs) + 2 <= Int.max_signed)%Z ->
  Clight2.eval_funcall g m (Internal f_print) [Vptr lb Ptrofs.zero]
    (char_trace xs) m (Vptr lb Ptrofs.zero).
Proof.
  intros W g bpf bstr bpc lb m xs Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun Hrel Hint.
  destruct (acval_rel_caelems W m xs _ Hrel) as [b [q [ys [Heq [Hq0 [Hfit Hcae]]]]]].
  injection Heq as Hb Hoff. subst b.
  pose proof (Nat2Z.is_nonneg (length xs)) as Hnn.
  assert (Hqle: (q <= Ptrofs.max_unsigned)%Z) by lia.
  assert (Hq: q = 0%Z).
  { assert (Hu: Ptrofs.unsigned Ptrofs.zero = Ptrofs.unsigned (Ptrofs.repr q)) by exact Hoff.
    rewrite Ptrofs.unsigned_zero in Hu.
    rewrite Ptrofs.unsigned_repr in Hu by lia. lia. }
  subst q.
  destruct (arr_loop_correct xs W g bpf bstr bpc lb 0 0 m
              (PTree.set _i (Vint (Int.repr 0))
                (PTree.set _content (Vptr lb Ptrofs.zero)
                  (PTree.set _l (Vptr lb Ptrofs.zero)
                    (create_undef_temps (fn_temps f_print))))) ys
              Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun
              ltac:(rewrite PTree.gso by discriminate; apply PTree.gss)
              ltac:(apply PTree.gss)
              ltac:(lia) ltac:(lia)
              ltac:(replace (0 + 8 * 0)%Z with 0%Z by lia; exact Hcae)
              ltac:(lia) ltac:(lia)) as [le' [Hloop Hl']].
  eapply eval_funcall_internal.
  - eapply function_entry2_intro.
    + cbn. constructor.
    + cbn. apply list_norepet_cons; [cbn; intros []| apply list_norepet_nil].
    + cbn. unfold list_disjoint. intros x y Hx Hy. cbn in Hx, Hy.
      destruct Hx as [<-|[]].
      destruct Hy as [<-|[<-|[<-|[<-|[]]]]]; discriminate.
    + cbn. constructor.
    + cbn. reflexivity.
  - cbn [fn_body f_print].
    change (char_trace xs) with (E0 ** char_trace xs).
    eapply exec_Sseq_1.
    { eapply exec_Sset. eapply eval_Etempvar. apply PTree.gss. }
    rewrite <- (E0_right (char_trace xs)).
    eapply exec_Sseq_1.
    { change (char_trace xs) with (E0 ** char_trace xs).
      eapply exec_Sseq_1.
      { eapply exec_Sset. apply eval_Econst_int. }
      exact Hloop. }
    eapply exec_Sreturn_some. eapply eval_Etempvar.
    rewrite Hl'. rewrite !PTree.gso by discriminate. apply PTree.gss.
  - cbn [outcome_result_value fn_return f_print typeof].
    split; [discriminate | reflexivity].
  - reflexivity.
Qed.

Definition arr_print_defs : list (ident * globdef (Ctypes.fundef function) type) :=
  (_print, Gfun (Internal f_print)) ::
  (_print_char, Gfun (Internal print_char_fn)) ::
  (_printf, Gfun (External (EF_external "printf" printf_sig)
                    (tptr tschar :: tulong :: nil) tint cc_default)) ::
  (___stringlit_1, Gvar v___stringlit_1) :: nil.

Definition arr_print_prog : Clight.program :=
  ltac:(let v := eval vm_compute in
          (Ctypes.make_program nil arr_print_defs (map fst arr_print_defs) _print) in
        match v with Errors.OK ?p => exact p | _ => fail 1 "arr_print_prog did not build" end).

Definition arr_print_ge : genv := Clight.globalenv arr_print_prog.

Theorem arr_print_program_correct: forall (W: world) m lb xs,
  acval_rel W m (l2v xs) (Vptr lb Ptrofs.zero) ->
  (2 * Z.of_nat (length xs) + 2 <= Int.max_signed)%Z ->
  Clight2.eval_funcall arr_print_ge m (Internal f_print)
    [Vptr lb Ptrofs.zero] (char_trace xs) m (Vptr lb Ptrofs.zero).
Proof.
  intros W m lb xs Hrel Hint.
  assert (Hpf: exists bpf, Genv.find_symbol arr_print_ge _printf = Some bpf /\
            Genv.find_funct_ptr arr_print_ge bpf =
              Some (External (EF_external "printf" printf_sig)
                      (tptr tschar :: tulong :: nil) tint cc_default))
    by (eexists; split; vm_compute; reflexivity).
  assert (Hpc: exists bpc, Genv.find_symbol arr_print_ge _print_char = Some bpc /\
            Genv.find_funct_ptr arr_print_ge bpc = Some (Internal print_char_fn))
    by (eexists; split; vm_compute; reflexivity).
  assert (Hstr: exists bstr, Genv.find_symbol arr_print_ge ___stringlit_1 = Some bstr)
    by (eexists; vm_compute; reflexivity).
  destruct Hpf as [bpf [Hpf_sym Hpf_fun]].
  destruct Hpc as [bpc [Hpc_sym Hpc_fun]].
  destruct Hstr as [bstr Hstr].
  apply (arr_print_correct W arr_print_ge bpf bstr bpc lb m xs
           Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun Hrel Hint).
Qed.

End ArrRel.
