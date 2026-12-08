From Stdlib Require Import String ZArith List Lia.
Import ListNotations.

From compcert Require Import Coqlib Maps Integers Values Memory AST Ctypes Cop.
From compcert Require Import Clight ClightBigstep Events Globalenvs.
From Compiler Require Import LowerClight.

Definition aslot (p: ident) (ie: expr) : expr :=
  Ederef (Ebinop Oadd (Etempvar p (Tpointer tvalp noattr)) ie (Tpointer tvalp noattr)) tvalp.

Section ArrayCopy.

  Variable ge: genv.
  Hypothesis Hptr64: Archi.ptr64 = true.

  Lemma sizeof_tvalp: sizeof ge tvalp = 8%Z.
  Proof. unfold tvalp; cbn; rewrite Hptr64; reflexivity. Qed.

  Lemma ptrofs_add_repr: forall a b,
      Ptrofs.add (Ptrofs.repr a) (Ptrofs.repr b) = Ptrofs.repr (a + b).
  Proof.
    intros a b. unfold Ptrofs.add. apply Ptrofs.eqm_samerepr.
    apply Ptrofs.eqm_add; apply Ptrofs.eqm_sym; apply Ptrofs.eqm_unsigned_repr.
  Qed.

  Lemma sem_add_tvalp_repr: forall m b ob n,
      (0 <= n <= Int64.max_unsigned)%Z ->
      sem_binary_operation ge Oadd (Vptr b ob) (Tpointer tvalp noattr)
                           (Vlong (Int64.repr n)) tulong m
        = Some (Vptr b (Ptrofs.add ob (Ptrofs.repr (8 * n)))).
  Proof.
    intros m b ob n Hn.
    assert (HPM: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIM: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
    unfold tulong.
    cbn [sem_binary_operation].
    unfold sem_add, classify_add, typeconv, remove_attributes, change_attributes.
    cbv iota beta.
    unfold sem_add_ptr_long.
    rewrite sizeof_tvalp.
    unfold Ptrofs.mul, Ptrofs.of_int64.
    rewrite (Int64.unsigned_repr n) by lia.
    rewrite (Ptrofs.unsigned_repr 8) by lia.
    rewrite (Ptrofs.unsigned_repr n) by lia.
    reflexivity.
  Qed.

  Lemma aslot_addr: forall p ie b ob q le m,
      le ! p = Some (Vptr b ob) ->
      eval_expr ge empty_env le m ie (Vlong (Int64.repr q)) ->
      typeof ie = tulong ->
      (0 <= q <= Int64.max_unsigned)%Z ->
      eval_lvalue ge empty_env le m (aslot p ie) b (Ptrofs.add ob (Ptrofs.repr (8 * q))) Full.
  Proof.
    intros p ie b ob q le m Hp Hie Hty Hq.
    assert (HPM: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIM: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
    unfold aslot. apply eval_Ederef. eapply eval_Ebinop.
    - apply eval_Etempvar; exact Hp.
    - exact Hie.
    - cbn [typeof]. rewrite Hty. unfold tulong.
      cbn [sem_binary_operation].
      unfold sem_add, classify_add, typeconv, remove_attributes, change_attributes.
      cbv iota beta.
      unfold sem_add_ptr_long.
      rewrite sizeof_tvalp.
      unfold Ptrofs.mul, Ptrofs.of_int64.
      rewrite (Int64.unsigned_repr q) by lia.
      rewrite (Ptrofs.unsigned_repr 8) by lia.
      rewrite (Ptrofs.unsigned_repr q) by lia.
      reflexivity.
  Qed.

  Lemma int64_add1: forall C, Int64.add (Int64.repr C) (Int64.repr 1) = Int64.repr (C + 1).
  Proof.
    intros C. unfold Int64.add.
    apply Int64.eqm_samerepr. apply Int64.eqm_add; apply Int64.eqm_sym; apply Int64.eqm_unsigned_repr.
  Qed.

  Lemma sem_add_ulong: forall (m: mem) a b,
      sem_binary_operation ge Oadd (Vlong a) tulong (Vlong b) tulong m
      = Some (Vlong (Int64.add a b)).
  Proof. intros. cbn. reflexivity. Qed.

  Lemma load_result_tvalp: forall v, val_casted v tvalp -> Val.load_result Mptr v = v.
  Proof.
    intros v Hc. unfold Mptr; rewrite Hptr64.
    inversion Hc; subst; cbn.
    - rewrite Hptr64; reflexivity.
    - congruence.
    - reflexivity.
  Qed.

  Lemma sem_cast_tvalp_self: forall v m, val_casted v tvalp -> sem_cast v tvalp tvalp m = Some v.
  Proof.
    intros v m Hc. inversion Hc; subst; cbn in *; try reflexivity; congruence.
  Qed.

  Lemma int64_ltu_repr: forall a b,
      (0 <= a <= Int64.max_unsigned)%Z -> (0 <= b <= Int64.max_unsigned)%Z ->
      Int64.ltu (Int64.repr a) (Int64.repr b) = Z.ltb a b.
  Proof.
    intros a b Ha Hb. unfold Int64.ltu.
    rewrite !Int64.unsigned_repr by assumption.
    destruct (zlt a b); symmetry.
    - apply Z.ltb_lt; lia.
    - apply Z.ltb_ge; lia.
  Qed.

  Definition copy_cond (i n: ident) : expr :=
    Ebinop Olt (Etempvar i tulong) (Etempvar n tulong) tint.

  Definition copy_loop (dstp srcp i n: ident) : statement :=
    Sloop
      (Ssequence
         (Sifthenelse (copy_cond i n) Sskip Sbreak)
         (Ssequence
            (Sassign (aslot dstp (Etempvar i tulong)) (aslot srcp (Etempvar i tulong)))
            (Sset i (Ebinop Oadd (Etempvar i tulong) (Econst_long (Int64.repr 1) tulong) tulong))))
      Sskip.

  Lemma cond_eval: forall le m i n C N,
      le ! i = Some (Vlong (Int64.repr C)) ->
      le ! n = Some (Vlong (Int64.repr N)) ->
      (0 <= C <= Int64.max_unsigned)%Z ->
      (0 <= N <= Int64.max_unsigned)%Z ->
      eval_expr ge empty_env le m (copy_cond i n)
                (Vint (if Z.ltb C N then Int.one else Int.zero)) /\
      bool_val (Vint (if Z.ltb C N then Int.one else Int.zero)) tint m
        = Some (Z.ltb C N).
  Proof.
    intros le m i n C N Hi Hn HC HN. split.
    - eapply eval_Ebinop.
      + apply eval_Etempvar; exact Hi.
      + apply eval_Etempvar; exact Hn.
      + cbn [typeof]. unfold tulong, sem_binary_operation, sem_cmp, classify_cmp,
          typeconv, remove_attributes, change_attributes.
        cbv iota beta.
        unfold sem_binarith, sem_cast, classify_cast, classify_binarith, binarith_type.
        cbn. rewrite Hptr64. rewrite int64_ltu_repr by assumption.
        destruct (Z.ltb C N); reflexivity.
    - cbn. destruct (Z.ltb C N); reflexivity.
  Qed.

  Lemma exec_seq_E0: forall le m s1 s2 le1 m1 le2 m2 out,
      Clight2.exec_stmt ge empty_env le m s1 E0 le1 m1 Out_normal ->
      Clight2.exec_stmt ge empty_env le1 m1 s2 E0 le2 m2 out ->
      Clight2.exec_stmt ge empty_env le m (Ssequence s1 s2) E0 le2 m2 out.
  Proof.
    intros. replace E0 with (E0 ** E0) by reflexivity. eapply exec_Sseq_1; eauto.
  Qed.

  Lemma exec_loop_loop_E0: forall le m s1 s2 le1 m1 le2 m2 le3 m3 out,
      Clight2.exec_stmt ge empty_env le m s1 E0 le1 m1 Out_normal ->
      Clight2.exec_stmt ge empty_env le1 m1 s2 E0 le2 m2 Out_normal ->
      Clight2.exec_stmt ge empty_env le2 m2 (Sloop s1 s2) E0 le3 m3 out ->
      Clight2.exec_stmt ge empty_env le m (Sloop s1 s2) E0 le3 m3 out.
  Proof.
    intros le m s1 s2 le1 m1 le2 m2 le3 m3 out H1 H2 H3.
    replace E0 with (E0 ** E0 ** E0) by reflexivity.
    eapply exec_Sloop_loop; [exact H1 | constructor | exact H2 | exact H3].
  Qed.

  Lemma exec_loop_stop_E0: forall le m s1 s2 le' m',
      Clight2.exec_stmt ge empty_env le m s1 E0 le' m' Out_break ->
      Clight2.exec_stmt ge empty_env le m (Sloop s1 s2) E0 le' m' Out_normal.
  Proof.
    intros. eapply exec_Sloop_stop1; [exact H | constructor].
  Qed.

  Lemma copy_loop_correct:
    forall rem dstp srcp i n dstb srcb da sa,
      dstb <> srcb ->
      i <> n -> i <> dstp -> i <> srcp ->
      (0 <= da)%Z -> (0 <= sa)%Z -> (8 | da)%Z ->
      forall C le m,
        le ! i = Some (Vlong (Int64.repr C)) ->
        le ! n = Some (Vlong (Int64.repr (C + Z.of_nat rem))) ->
        le ! dstp = Some (Vptr dstb (Ptrofs.repr da)) ->
        le ! srcp = Some (Vptr srcb (Ptrofs.repr sa)) ->
        (0 <= C)%Z ->
        (da + 8 * (C + Z.of_nat rem) <= Ptrofs.max_unsigned)%Z ->
        (sa + 8 * (C + Z.of_nat rem) <= Ptrofs.max_unsigned)%Z ->
        Mem.range_perm m dstb (da + 8 * C) (da + 8 * (C + Z.of_nat rem)) Cur Writable ->
        (forall j, (C <= j < C + Z.of_nat rem)%Z ->
            exists v, Mem.load Mptr m srcb (sa + 8 * j) = Some v /\ val_casted v tvalp) ->
        exists le' m',
          Clight2.exec_stmt ge empty_env le m (copy_loop dstp srcp i n) E0 le' m' Out_normal /\
          (forall j, (C <= j < C + Z.of_nat rem)%Z ->
              Mem.load Mptr m' dstb (da + 8 * j) = Mem.load Mptr m srcb (sa + 8 * j)) /\
          (forall b ofs ch, b <> dstb -> Mem.load ch m' b ofs = Mem.load ch m b ofs) /\
          (forall ofs ch, (ofs + size_chunk ch <= da + 8 * C)%Z \/ (da + 8 * (C + Z.of_nat rem) <= ofs)%Z ->
              Mem.load ch m' dstb ofs = Mem.load ch m dstb ofs) /\
          (forall k, k <> i -> le' ! k = le ! k) /\
          Mem.nextblock m' = Mem.nextblock m /\
          Mem.unchanged_on (fun b _ => b <> dstb) m m'.
  Proof.
    assert (HPM: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIM: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (Hsz: size_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    assert (Hal: align_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    induction rem as [|r IH]; intros dstp srcp i n dstb srcb da sa Hdsne Hin Hidp Hisp
      Hda0 Hsa0 Hda8 C le m Hi Hn Hdp Hsp HC0 Hboundd Hbounds Hperm Hsrc.
    - exists le, m.
      split.
      { unfold copy_loop. apply exec_loop_stop_E0.
        eapply exec_Sseq_2.
        - eapply exec_Sifthenelse.
          + apply (proj1 (cond_eval le m i n C (C + Z.of_nat 0) Hi Hn ltac:(lia) ltac:(lia))).
          + apply (proj2 (cond_eval le m i n C (C + Z.of_nat 0) Hi Hn ltac:(lia) ltac:(lia))).
          + replace (Z.ltb C (C + Z.of_nat 0)) with false
              by (symmetry; apply Z.ltb_ge; lia).
            apply exec_Sbreak.
        - intro Hc; discriminate. }
      split; [intros j Hj; lia|].
      split; [reflexivity|].
      split; [reflexivity|].
      split; [reflexivity|].
      split; [reflexivity | apply Mem.unchanged_on_refl].
    - set (N := (C + Z.of_nat (S r))%Z) in *.
      assert (HCltN: (C < N)%Z) by (unfold N; lia).
      assert (HCb: (0 <= C <= Int64.max_unsigned)%Z) by (unfold N in Hboundd; lia).
      assert (HNb: (0 <= N <= Int64.max_unsigned)%Z) by (unfold N in *; lia).
      assert (HltbT: Z.ltb C N = true) by (apply Z.ltb_lt; exact HCltN).
      destruct (Hsrc C ltac:(unfold N; lia)) as [v [Hloadsrc Hvcast]].
      assert (Hva: Mem.valid_access m Mptr dstb (da + 8 * C) Writable).
      { split.
        - intros ofs Hofs. apply Hperm. rewrite Hsz in Hofs. unfold N in *. lia.
        - rewrite Hal. apply Z.divide_add_r; [exact Hda8 | apply Z.divide_factor_l]. }
      destruct (Mem.valid_access_store m Mptr dstb (da + 8 * C) v Hva) as [m1 Hstore].
      set (le1 := PTree.set i (Vlong (Int64.repr (C + 1))) le) in *.
      assert (Hi1: le1 ! i = Some (Vlong (Int64.repr (C + 1)))) by apply PTree.gss.
      assert (Hn1: le1 ! n = Some (Vlong (Int64.repr (C + 1 + Z.of_nat r)))).
      { unfold le1. rewrite PTree.gso by (apply not_eq_sym; exact Hin).
        rewrite Hn. f_equal. f_equal. f_equal. lia. }
      assert (Hdp1: le1 ! dstp = Some (Vptr dstb (Ptrofs.repr da))).
      { unfold le1. rewrite PTree.gso by (apply not_eq_sym; exact Hidp). exact Hdp. }
      assert (Hsp1: le1 ! srcp = Some (Vptr srcb (Ptrofs.repr sa))).
      { unfold le1. rewrite PTree.gso by (apply not_eq_sym; exact Hisp). exact Hsp. }
      assert (Hperm1: Mem.range_perm m1 dstb (da + 8 * (C + 1)) (da + 8 * (C + 1 + Z.of_nat r)) Cur Writable).
      { intros ofs Hofs. eapply Mem.perm_store_1; [exact Hstore|].
        apply Hperm. unfold N in *. lia. }
      assert (Hsrc1: forall j, (C + 1 <= j < C + 1 + Z.of_nat r)%Z ->
                  exists w, Mem.load Mptr m1 srcb (sa + 8 * j) = Some w /\ val_casted w tvalp).
      { intros j Hj. destruct (Hsrc j ltac:(unfold N; lia)) as [w [Hw Hwc]].
        exists w. split; [|exact Hwc].
        rewrite <- Hw. eapply Mem.load_store_other; [exact Hstore|]. left. exact (not_eq_sym Hdsne). }
      destruct (IH dstp srcp i n dstb srcb da sa Hdsne Hin Hidp Hisp Hda0 Hsa0 Hda8 (C + 1) le1 m1
                  Hi1 Hn1 Hdp1 Hsp1 ltac:(lia)
                  ltac:(unfold N in Hboundd; lia) ltac:(unfold N in Hbounds; lia) Hperm1 Hsrc1)
        as (le' & m' & Hexec' & Hcopy' & Hpresb' & Hpresd' & Hframe' & Hnb' & Hun').
      exists le', m'.
      assert (Hload_dstC: Mem.load Mptr m1 dstb (da + 8 * C) = Some v).
      { rewrite (Mem.load_store_same _ _ _ _ _ _ Hstore). f_equal. apply load_result_tvalp; exact Hvcast. }
      split.
      { unfold copy_loop. eapply exec_loop_loop_E0.
        - eapply exec_seq_E0.
          + eapply exec_Sifthenelse.
            * apply (proj1 (cond_eval le m i n C N Hi Hn HCb HNb)).
            * apply (proj2 (cond_eval le m i n C N Hi Hn HCb HNb)).
            * rewrite HltbT. apply exec_Sskip.
          + eapply exec_seq_E0.
            * eapply exec_Sassign.
              -- apply aslot_addr;
                   [exact Hdp | apply eval_Etempvar; exact Hi | reflexivity | lia].
              -- eapply eval_Elvalue.
                 ++ apply aslot_addr;
                      [exact Hsp | apply eval_Etempvar; exact Hi | reflexivity | lia].
                 ++ eapply deref_loc_value; [reflexivity|].
                    unfold Mem.loadv. rewrite ptrofs_add_repr.
                    rewrite (Ptrofs.unsigned_repr (sa + 8 * C)) by (unfold N in *; lia).
                    exact Hloadsrc.
              -- cbn [typeof]. apply sem_cast_tvalp_self; exact Hvcast.
              -- eapply assign_loc_value; [reflexivity|].
                 unfold Mem.storev. rewrite ptrofs_add_repr.
                 rewrite (Ptrofs.unsigned_repr (da + 8 * C)) by (unfold N in *; lia).
                 exact Hstore.
            * apply exec_Sset. eapply eval_Ebinop.
              -- apply eval_Etempvar; exact Hi.
              -- apply eval_Econst_long.
              -- cbn [typeof]. rewrite sem_add_ulong, int64_add1. reflexivity.
        - apply exec_Sskip.
        - exact Hexec'. }
      split.
      { intros j Hj.
        destruct (Z.eq_dec j C) as [->|Hne].
        - rewrite (Hpresd' (da + 8 * C) Mptr) by (left; rewrite Hsz; lia).
          rewrite Hload_dstC. symmetry; exact Hloadsrc.
        - rewrite (Hcopy' j ltac:(unfold N in *; lia)).
          eapply Mem.load_store_other; [exact Hstore|]. left. exact (not_eq_sym Hdsne). }
      split.
      { intros b ofs ch Hb. rewrite (Hpresb' b ofs ch Hb).
        eapply Mem.load_store_other; [exact Hstore|]. left. exact Hb. }
      split.
      { intros ofs ch Hofs.
        rewrite (Hpresd' ofs ch).
        - eapply Mem.load_store_other; [exact Hstore|]. right.
          rewrite Hsz. unfold N in *. lia.
        - unfold N in *. lia. }
      split.
      { intros k Hk. rewrite (Hframe' k Hk). unfold le1. rewrite PTree.gso by exact Hk.
        reflexivity. }
      split.
      { rewrite Hnb'. eapply Mem.nextblock_store; exact Hstore. }
      eapply Mem.unchanged_on_trans; [| exact Hun'].
      eapply Mem.store_unchanged_on; [exact Hstore|].
      intros j _ Hc. apply Hc. reflexivity.
  Qed.

End ArrayCopy.
