From Stdlib Require Import String ZArith List Lia.
Import ListNotations.

From Source Require Import Calculus.
From compcert Require Import Coqlib Maps Integers Values Memory AST Ctypes Cop.
From compcert Require Import Clight ClightBigstep Events Globalenvs Errors.
From Compiler Require Import LowerClight LowerClightCorrect.

Module S := Calculus.

Section Default.

  Variable reg: S.type_registry.
  Variable fenv: S.var -> option ident.
  Variable Phi: S.fundefs.
  Variable ge: genv.
  Hypothesis Hptr64: Archi.ptr64 = true.

  Lemma load_result_tvalp: forall x,
    val_casted x tvalp -> Val.load_result Mptr x = x.
  Proof.
    intros x Hc. unfold Mptr; rewrite Hptr64.
    inversion Hc; subst.
    - simpl. rewrite Hptr64; reflexivity.
    - congruence.
    - reflexivity.
  Qed.

  Definition tagval (t: S.typename) (c: S.cname): val :=
    Vlong (Int64.repr (Z.of_nat (tag reg t c))).

  Definition foff (i: nat): Z := (8 * (Z.of_nat i + 1))%Z.

  Variable leaf_dec : S.value -> bool.
  Variable leaf_rel : mem -> S.value -> val -> Prop.
  Hypothesis leaf_incr : forall m v x,
      leaf_rel m v x -> forall m', mem_incr m m' -> leaf_rel m' v x.
  Hypothesis leaf_casted : forall m v x,
      leaf_rel m v x -> val_casted x tvalp.

  Inductive val_rel (m: mem): type -> S.value -> val -> Prop :=
  | vr_leaf: forall v x,
      leaf_dec v = true ->
      leaf_rel m v x ->
      val_rel m tvalp v x
  | vr_constr: forall t c vs b xs,
      leaf_dec (S.VConstr t c vs) = false ->
      Mem.load Mptr m b 0%Z = Some (tagval t c) ->
      vfields m b 0 vs xs ->
      val_rel m tvalp (S.VConstr t c vs) (Vptr b Ptrofs.zero)
  with vfields (m: mem): block -> nat -> list S.value -> list val -> Prop :=
  | vf_nil: forall b i, vfields m b i [] []
  | vf_cons: forall b i v vs x xs,
      Mem.load Mptr m b (foff i) = Some x ->
      val_rel m tvalp v x ->
      vfields m b (S i) vs xs ->
      vfields m b i (v :: vs) (x :: xs).

  Scheme val_rel_mind := Minimality for val_rel Sort Prop
    with vfields_mind := Minimality for vfields Sort Prop.
  Combined Scheme val_rel_mut from val_rel_mind, vfields_mind.

  Lemma val_rel_incr_mut: forall m,
    (forall ty v x, val_rel m ty v x ->
       forall m', mem_incr m m' -> val_rel m' ty v x) /\
    (forall b i vs xs, vfields m b i vs xs ->
       forall m', mem_incr m m' -> vfields m' b i vs xs).
  Proof.
    intros m. apply val_rel_mut.
    - intros v x Hdec Hlf m' Hincr.
      eapply vr_leaf; [exact Hdec | eapply leaf_incr; [exact Hlf | exact Hincr]].
    - intros t c vs b xs Hdec Htag Hvf IHvf m' Hincr.
      eapply vr_constr.
      + exact Hdec.
      + apply Hincr; exact Htag.
      + apply IHvf; exact Hincr.
    - intros b i m' Hincr. apply vf_nil.
    - intros b i v vs x xs Hload Hvr IHvr Hvf IHvf m' Hincr.
      eapply vf_cons.
      + apply Hincr; exact Hload.
      + apply IHvr; exact Hincr.
      + apply IHvf; exact Hincr.
  Qed.

  Lemma val_rel_incr: forall m ty v x,
    val_rel m ty v x -> forall m', mem_incr m m' -> val_rel m' ty v x.
  Proof. intros m. exact (proj1 (val_rel_incr_mut m)). Qed.

  Lemma val_rel_casted: forall m ty v x,
    val_rel m ty v x -> val_casted x ty.
  Proof.
    intros m ty v x H. inversion H; subst.
    - match goal with Hl: leaf_rel _ _ _ |- _ => exact (leaf_casted _ _ _ Hl) end.
    - apply val_casted_ptr_ptr.
  Qed.

  Hypothesis malloc_link:
    exists b, Genv.find_symbol ge _malloc = Some b /\
      Genv.find_funct ge (Vptr b Ptrofs.zero)
        = Some (Ctypes.External EF_malloc [tulong] tvoidptr cc_default).

  Lemma mem_incr_alloc:
    forall m lo hi m' b, Mem.alloc m lo hi = (m', b) -> mem_incr m m'.
  Proof.
    unfold mem_incr. intros m lo hi m' b Ha chunk b0 ofs v Hl.
    eapply Mem.load_alloc_other; eauto.
  Qed.

  Lemma mem_incr_store_fresh:
    forall chunk m1 b ofs v m2 m,
      mem_incr m m1 -> Ple (Mem.nextblock m) b ->
      Mem.store chunk m1 b ofs v = Some m2 -> mem_incr m m2.
  Proof.
    unfold mem_incr.
    intros chunk m1 b ofs v m2 m Hincr Hge Hstore chunk0 b0 ofs0 v0 Hl.
    assert (Hvb: Mem.valid_block m b0).
    { eapply Mem.valid_access_valid_block.
      eapply Mem.valid_access_implies; [ eapply Mem.load_valid_access; exact Hl | constructor ]. }
    erewrite Mem.load_store_other; [ apply Hincr; exact Hl | exact Hstore | ].
    left. unfold Mem.valid_block, Plt, Ple in *. lia.
  Qed.

  Lemma exec_malloc:
    forall le m r ty,
    exists b m',
      Clight2.exec_stmt ge empty_env le m
        (Scall (Some r) (Evar _malloc ty_malloc) [Esizeof ty tulong])
        E0 (PTree.set r (Vptr b Ptrofs.zero) le) m' Out_normal /\
      mem_incr m m' /\ Ple (Mem.nextblock m) b /\
      Mem.range_perm m' b 0 (Ptrofs.unsigned (Ptrofs.repr (sizeof ge ty))) Cur Freeable.
  Proof.
    intros le m r ty.
    destruct malloc_link as [bm [Hsym Hfunct]].
    set (sz := Ptrofs.repr (sizeof ge ty)).
    destruct (Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned sz)) as [m1 b] eqn:Halloc.
    assert (Hva: Mem.valid_access m1 Mptr b (- size_chunk Mptr) Writable).
    { eapply Mem.valid_access_implies;
        [ eapply Mem.valid_access_alloc_same;
            [ exact Halloc
            | lia
            | pose proof (Ptrofs.unsigned_range sz); lia
            | apply Z.divide_opp_r; apply align_size_chunk_divides ]
        | constructor ]. }
    destruct (Mem.valid_access_store m1 Mptr b (- size_chunk Mptr) (Vptrofs sz) Hva) as [m2 Hstore].
    pose proof (Mem.alloc_result _ _ _ _ _ Halloc) as Hbr.
    exists b, m2. split; [| split; [| split]].
    - eapply exec_Scall with (optid := Some r) (vres := Vptr b Ptrofs.zero).
      + reflexivity.
      + eapply eval_Elvalue;
          [ apply eval_Evar_global; [ apply PTree.gempty | exact Hsym ]
          | apply deref_loc_reference; reflexivity ].
      + eapply eval_Econs; [ apply eval_Esizeof | | apply eval_Enil ].
        unfold Vptrofs; rewrite Hptr64; reflexivity.
      + exact Hfunct.
      + reflexivity.
      + eapply eval_funcall_external.
        eapply extcall_malloc_sem_intro; [ exact Halloc | exact Hstore ].
    - eapply mem_incr_store_fresh; [ eapply mem_incr_alloc; exact Halloc | | exact Hstore ].
      rewrite Hbr. apply Ple_refl.
    - rewrite Hbr. apply Ple_refl.
    - intros ofs Hofs. eapply Mem.perm_store_1; [ exact Hstore |].
      eapply Mem.perm_alloc_2; [ exact Halloc |].
      pose proof (size_chunk_pos Mptr). lia.
  Qed.

  Definition c_long (z: Z): expr := Econst_long (Int64.repr z) tulong.

  Definition slot (p: ident) (i: nat): expr :=
    Ederef (Ebinop Oadd (Etempvar p (Tpointer tvalp noattr))
                        (c_int (Z.of_nat i)) (Tpointer tvalp noattr)) tvalp.

  Fixpoint store_fields (p: ident) (i: nat) (exs: list expr): statement :=
    match exs with
    | [] => Sskip
    | e :: rest => Ssequence (Sassign (slot p (S i)) e) (store_fields p (S i) rest)
    end.

  Definition uci (t: S.typename) (c: S.cname): constr_impl :=
    fun exs =>
      p <- gensym tvalp ;;
      ret (Ssequence
             (Scall (Some p) (Evar _malloc ty_malloc)
                    [Esizeof (Tarray tvalp (Z.of_nat (S (length exs))) noattr) tulong])
             (Ssequence
                (Sassign (slot p 0) (c_long (Z.of_nat (tag reg t c))))
                (store_fields p 0 exs)),
           Etempvar p tvalp).

  Lemma sizeof_tvalp: sizeof ge tvalp = 8%Z.
  Proof. unfold tvalp, sizeof. rewrite Hptr64. reflexivity. Qed.

  Lemma slot_sem: forall (m: mem) b i,
      (Z.of_nat i <= Int.max_signed)%Z ->
      sem_binary_operation ge Oadd (Vptr b Ptrofs.zero) (Tpointer tvalp noattr)
        (Vint (Int.repr (Z.of_nat i))) tint m
      = Some (Vptr b (Ptrofs.repr (8 * Z.of_nat i))).
  Proof.
    intros m b i Hi.
    assert (HMu: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIs: Int.max_signed = 2147483647%Z) by reflexivity.
    change (Some (Vptr b (Ptrofs.add Ptrofs.zero
              (Ptrofs.mul (Ptrofs.repr (sizeof ge tvalp)) (Ptrofs.of_ints (Int.repr (Z.of_nat i))))))
            = Some (Vptr b (Ptrofs.repr (8 * Z.of_nat i)))).
    rewrite Ptrofs.add_zero_l, sizeof_tvalp.
    unfold Ptrofs.of_ints. rewrite Int.signed_repr by (pose proof Int.min_signed_neg; lia).
    unfold Ptrofs.mul.
    rewrite (Ptrofs.unsigned_repr 8) by lia.
    rewrite (Ptrofs.unsigned_repr (Z.of_nat i)) by lia.
    reflexivity.
  Qed.

  Lemma slot_addr: forall p0 b i le1 mm,
    le1 ! p0 = Some (Vptr b Ptrofs.zero) ->
    (Z.of_nat i <= Int.max_signed)%Z ->
    eval_lvalue ge empty_env le1 mm (slot p0 i) b (Ptrofs.repr (8 * Z.of_nat i)) Full.
  Proof.
    intros p0 b i le1 mm Hp0 Hi.
    unfold slot. apply eval_Ederef. eapply eval_Ebinop.
    - apply eval_Etempvar. exact Hp0.
    - apply eval_Econst_int.
    - apply slot_sem. exact Hi.
  Qed.

  Lemma sem_cast_tulong_tvalp: forall (m: mem) n,
      sem_cast (Vlong n) tulong tvalp m = Some (Vlong n).
  Proof. intros m n. unfold sem_cast. simpl. rewrite Hptr64. reflexivity. Qed.

  Lemma store_fields_correct:
    forall exs xs p0 b le1 m,
      le1 ! p0 = Some (Vptr b Ptrofs.zero) ->
      Ple (Mem.nextblock m) b ->
      Forall2 (fun e x => typeof e = tvalp /\
                 forall m2, mem_incr m m2 -> eval_expr ge empty_env le1 m2 e x) exs xs ->
      forall vs, Forall2 (val_rel m tvalp) vs xs ->
      forall i m1,
        mem_incr m m1 ->
        (Z.of_nat (i + length exs) <= Int.max_signed)%Z ->
        Mem.range_perm m1 b (foff i) (foff (i + length exs)) Cur Writable ->
        exists m',
          Clight2.exec_stmt ge empty_env le1 m1 (store_fields p0 i exs) E0 le1 m' Out_normal /\
          mem_incr m m' /\
          vfields m' b i vs xs /\
          (forall ch ofs w, (ofs + size_chunk ch <= foff i)%Z ->
                            Mem.load ch m1 b ofs = Some w -> Mem.load ch m' b ofs = Some w).
  Proof.
    intros exs xs p0 b le1 m Hp0 Hbfresh HS.
    assert (HMu: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIs: Int.max_signed = 2147483647%Z) by reflexivity.
    assert (Hsz: size_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    assert (Hal: align_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    induction HS as [| e x exs' xs' [Htye Hstab] HS' IH];
      intros vs HV i m1 Hincr1 Hbnd Hperm.
    - inversion HV; subst; simpl.
      exists m1. split; [apply exec_Sskip|]. split; [exact Hincr1|].
      split; [apply vf_nil|]. intros; assumption.
    - inversion HV as [| v0 y0 vs0 ys0 Hvr0 HV0]; subst.
      simpl in Hbnd, Hperm.
      assert (Hfeq: (8 * Z.of_nat (S i) = foff i)%Z) by (unfold foff; lia).
      assert (HSi_lt: (Z.of_nat (S i) <= Int.max_signed)%Z) by lia.
      assert (Hfoff_ub: (foff i <= Ptrofs.max_unsigned)%Z) by (unfold foff in *; lia).
      assert (Hxc: val_casted x tvalp) by (eapply val_rel_casted; exact Hvr0).
      assert (Hva: Mem.valid_access m1 Mptr b (foff i) Writable).
      { split.
        - intros ofs Hofs. apply Hperm. rewrite Hsz in Hofs. unfold foff in *. lia.
        - rewrite Hal. unfold foff. apply Z.divide_factor_l. }
      destruct (Mem.valid_access_store m1 Mptr b (foff i) x Hva) as [m2 Hst].
      pose proof (slot_addr p0 b (S i) le1 m1 Hp0 HSi_lt) as Hlv.
      rewrite Hfeq in Hlv.
      assert (Hld: Mem.load Mptr m2 b (foff i) = Some x).
      { rewrite (Mem.load_store_same _ _ _ _ _ _ Hst). f_equal. apply load_result_tvalp; exact Hxc. }
      assert (Hexec1: Clight2.exec_stmt ge empty_env le1 m1
                         (Sassign (slot p0 (S i)) e) E0 le1 m2 Out_normal).
      { eapply exec_Sassign.
        - exact Hlv.
        - exact (Hstab m1 Hincr1).
        - rewrite Htye. apply cast_val_casted. eapply val_rel_casted; exact Hvr0.
        - eapply assign_loc_value; [reflexivity|].
          unfold Mem.storev. rewrite (Ptrofs.unsigned_repr (foff i)) by lia. exact Hst. }
      assert (Hincr2: mem_incr m m2)
        by (eapply mem_incr_store_fresh; [exact Hincr1 | exact Hbfresh | exact Hst]).
      assert (Hperm2: Mem.range_perm m2 b (foff (S i)) (foff (S i + length exs')) Cur Writable).
      { intros ofs Hofs. eapply Mem.perm_store_1; [exact Hst|].
        apply Hperm. unfold foff in *. lia. }
      assert (Hbnd2: (Z.of_nat (S i + length exs') <= Int.max_signed)%Z) by lia.
      destruct (IH vs0 HV0 (S i) m2 Hincr2 Hbnd2 Hperm2)
        as (m' & Hexec' & Hincr' & Hvf' & Hpres').
      exists m'. split.
      { simpl. eapply exec_Sseq_E0; [exact Hexec1 | exact Hexec']. }
      split; [exact Hincr'|].
      split.
      { eapply vf_cons.
        - apply Hpres'; [ rewrite Hsz; unfold foff; lia | exact Hld ].
        - eapply val_rel_incr; [exact Hvr0 | exact Hincr'].
        - exact Hvf'. }
      intros ch ofs w Hofs Hl.
      assert (Hl2: Mem.load ch m2 b ofs = Some w).
      { erewrite Mem.load_store_other; [exact Hl | exact Hst | right; left; exact Hofs]. }
      apply Hpres'; [ unfold foff in *; lia | exact Hl2 ].
  Qed.

  Lemma uci_correct:
    forall t c exs g s re g',
      mon_ok (uci t c exs g) (s, re) g' ->
      (Z.of_nat (Datatypes.length exs) <= Int.max_signed)%Z ->
      forall le m vs xs,
        Forall2 (fun e x => typeof e = tvalp /\
                   forall le2 m2, (forall j, Plt j (gen_next g) -> le2 ! j = le ! j) ->
                                  mem_incr m m2 -> eval_expr ge empty_env le2 m2 e x) exs xs ->
        Forall2 (val_rel m tvalp) vs xs ->
        leaf_dec (S.VConstr t c vs) = false ->
        exists le' m' x,
          Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
          mem_incr m m' /\
          eval_expr ge empty_env le' m' re x /\
          val_rel m' tvalp (S.VConstr t c vs) x /\
          Ple (gen_next g) (gen_next g') /\
          (forall j, Plt j (gen_next g) -> le' ! j = le ! j) /\
          (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros t c exs g s re g' Hmon Hsmall le m vs xs Hflds Hvr Hleaf.
    assert (HMu: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIs: Int.max_signed = 2147483647%Z) by reflexivity.
    assert (Hsz: size_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    assert (Hal: align_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    unfold uci in Hmon. monadInv Hmon. monadInv EQ. monadInv Hmon.
    set (p0 := gen_next g) in *.
    assert (Hp0eq: p0 = gen_next g) by reflexivity.
    destruct (exec_malloc le m p0 (Tarray tvalp (Z.of_nat (S (length exs))) noattr))
      as (b & m1 & Hexecmal & Hincr1 & Hbfresh & Hperm0).
    set (le1 := PTree.set p0 (Vptr b Ptrofs.zero) le) in *.
    assert (Hp0le1: le1 ! p0 = Some (Vptr b Ptrofs.zero)) by (apply PTree.gss).
    assert (Hszt: sizeof ge (Tarray tvalp (Z.of_nat (S (length exs))) noattr)
                   = (8 * Z.of_nat (S (length exs)))%Z).
    { change (sizeof ge tvalp * Z.max 0 (Z.of_nat (S (length exs)))
              = 8 * Z.of_nat (S (length exs)))%Z.
      rewrite sizeof_tvalp, Z.max_r by lia. reflexivity. }
    rewrite Hszt, (Ptrofs.unsigned_repr (8 * Z.of_nat (S (length exs)))) in Hperm0 by lia.
    assert (Hva0: Mem.valid_access m1 Mptr b 0 Writable).
    { split.
      - intros ofs Hofs. eapply Mem.perm_implies; [apply Hperm0|constructor].
        rewrite Hsz in Hofs. lia.
      - rewrite Hal. apply Z.divide_0_r. }
    destruct (Mem.valid_access_store m1 Mptr b 0 (tagval t c) Hva0) as [m2 Hsttag].
    assert (Hincr2: mem_incr m m2)
      by (eapply mem_incr_store_fresh; [exact Hincr1|exact Hbfresh|exact Hsttag]).
    assert (Hexectag: Clight2.exec_stmt ge empty_env le1 m1
                         (Sassign (slot p0 0) (c_long (Z.of_nat (tag reg t c)))) E0 le1 m2 Out_normal).
    { eapply exec_Sassign.
      - pose proof (slot_addr p0 b 0 le1 m1 Hp0le1 ltac:(simpl; lia)) as Hlv0.
        replace (8 * Z.of_nat 0)%Z with 0%Z in Hlv0 by lia. exact Hlv0.
      - apply eval_Econst_long.
      - apply sem_cast_tulong_tvalp.
      - eapply assign_loc_value; [reflexivity|].
        unfold Mem.storev. rewrite (Ptrofs.unsigned_repr 0) by lia. exact Hsttag. }
    assert (Hflds1: Forall2 (fun e x => typeof e = tvalp /\
                       forall m2', mem_incr m m2' -> eval_expr ge empty_env le1 m2' e x) exs xs).
    { eapply Forall2_impl; [|exact Hflds].
      intros e0 x0 [Hty Hev]. split; [exact Hty|]. intros m2' Hi.
      apply Hev; [|exact Hi]. intros j Hj. unfold le1.
      rewrite PTree.gso; [reflexivity|].
      intro Hc. subst j. rewrite Hp0eq in Hj. unfold Plt in Hj. lia. }
    assert (Hpermsf: Mem.range_perm m2 b (foff 0) (foff (0 + length exs)) Cur Writable).
    { intros ofs Hofs. eapply Mem.perm_store_1; [exact Hsttag|].
      eapply Mem.perm_implies; [apply Hperm0|constructor].
      unfold foff in Hofs. lia. }
    destruct (store_fields_correct exs xs p0 b le1 m Hp0le1 Hbfresh Hflds1 vs Hvr 0 m2 Hincr2
                ltac:(simpl; lia) Hpermsf)
      as (m' & Hexecsf & Hincr' & Hvf & Hpres).
    assert (Hldtag: Mem.load Mptr m' b 0 = Some (tagval t c)).
    { apply Hpres; [ unfold foff; rewrite Hsz; lia |].
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hsttag).
      unfold tagval, Mptr. rewrite Hptr64. reflexivity. }
    exists le1, m', (Vptr b Ptrofs.zero). split.
    { eapply exec_Sseq_E0; [exact Hexecmal|].
      eapply exec_Sseq_E0; [exact Hexectag|]. exact Hexecsf. }
    split; [exact Hincr'|].
    split; [apply eval_Etempvar; exact Hp0le1|].
    split.
    { eapply vr_constr; [exact Hleaf|exact Hldtag|exact Hvf]. }
    split; [apply Ple_succ|].
    split.
    { intros j Hj. unfold le1. rewrite PTree.gso; [reflexivity|].
      intro Hc. subst j. rewrite Hp0eq in Hj. unfold Plt in Hj. lia. }
    exists p0. split; [reflexivity | apply Plt_succ].
  Qed.

  Fixpoint bind_fields (sv: ident) (i: nat) (binds: list (var * ident)): statement :=
    match binds with
    | [] => Sskip
    | (_, id) :: rest =>
        Ssequence (Sset id (slot sv (S i))) (bind_fields sv (S i) rest)
    end.

  Definition branch_arm (sv res: ident) (binds: list (var * ident))
      (body: statement * expr): statement :=
    Ssequence (bind_fields sv 0 binds)
      (Ssequence (fst body) (Sset res (snd body))).

  Fixpoint cascade (sv tg res: ident) (t: S.typename)
      (lbrs: list (S.cname * list (var * ident) * (statement * expr)))
      (default_arm: statement): statement :=
    match lbrs with
    | [] => default_arm
    | (c, binds, body) :: rest =>
        Sifthenelse
          (Ebinop Oeq (Etempvar tg tulong) (c_long (Z.of_nat (tag reg t c))) tint)
          (branch_arm sv res binds body)
          (cascade sv tg res t rest default_arm)
    end.

  Definition uei (t: S.typename): elim_impl :=
    fun scrut_e lbrs default_body =>
      sv  <- gensym tvalp ;;
      tg  <- gensym tulong ;;
      res <- gensym tvalp ;;
      ret (Ssequence (Sset sv scrut_e)
             (Ssequence (Sset tg (slot sv 0))
               (cascade sv tg res t lbrs (branch_arm sv res [] default_body))),
           Etempvar res tvalp).

  Lemma sem_eq_ulong: forall (m: mem) a b,
      sem_binary_operation ge Oeq (Vlong a) tulong (Vlong b) tulong m
      = Some (Val.of_bool (Int64.eq a b)).
  Proof. intros. reflexivity. Qed.

  Lemma cond_eval: forall tg ta tb le m,
    le ! tg = Some (Vlong (Int64.repr ta)) ->
    eval_expr ge empty_env le m
      (Ebinop Oeq (Etempvar tg tulong) (c_long tb) tint)
      (Val.of_bool (Int64.eq (Int64.repr ta) (Int64.repr tb))).
  Proof.
    intros tg ta tb le m Htg.
    eapply eval_Ebinop.
    - apply eval_Etempvar. exact Htg.
    - apply eval_Econst_long.
    - apply sem_eq_ulong.
  Qed.

  Lemma cascade_hit:
    forall sv tg res t le m pre c binds body post default_arm,
      le ! tg = Some (Vlong (Int64.repr (Z.of_nat (tag reg t c)))) ->
      Forall (fun lb => Int64.eq (Int64.repr (Z.of_nat (tag reg t c)))
                (Int64.repr (Z.of_nat (tag reg t (fst (fst lb))))) = false) pre ->
      forall le' m' o,
        Clight2.exec_stmt ge empty_env le m (branch_arm sv res binds body) E0 le' m' o ->
        Clight2.exec_stmt ge empty_env le m
          (cascade sv tg res t (pre ++ (c, binds, body) :: post) default_arm) E0 le' m' o.
  Proof.
    intros sv tg res t le m pre.
    induction pre as [|lb pre IH];
      intros c binds body post default_arm Htg Hpre le' m' o Harm.
    - simpl. eapply exec_Sifthenelse.
      + apply cond_eval; exact Htg.
      + rewrite Int64.eq_true. reflexivity.
      + exact Harm.
    - destruct lb as [[c' binds'] body']. simpl.
      inversion Hpre as [|lb0 pre0 Hlbf Hpre']; subst.
      eapply exec_Sifthenelse.
      + apply cond_eval; exact Htg.
      + simpl in Hlbf. rewrite Hlbf. reflexivity.
      + apply IH; [exact Htg | exact Hpre' | exact Harm].
  Qed.

  Lemma cascade_miss:
    forall sv tg res t le m lbrs c0 default_arm,
      le ! tg = Some (Vlong (Int64.repr (Z.of_nat (tag reg t c0)))) ->
      Forall (fun lb => Int64.eq (Int64.repr (Z.of_nat (tag reg t c0)))
                (Int64.repr (Z.of_nat (tag reg t (fst (fst lb))))) = false) lbrs ->
      forall le' m' o,
        Clight2.exec_stmt ge empty_env le m default_arm E0 le' m' o ->
        Clight2.exec_stmt ge empty_env le m (cascade sv tg res t lbrs default_arm) E0 le' m' o.
  Proof.
    intros sv tg res t le m lbrs c0 default_arm Htg.
    induction lbrs as [|lb lbrs IH]; intros Hall le' m' o Hdef.
    - exact Hdef.
    - destruct lb as [[c' binds'] body']. simpl.
      inversion Hall as [|lb0 lbrs0 Hlbf Hall']; subst.
      eapply exec_Sifthenelse.
      + apply cond_eval; exact Htg.
      + simpl in Hlbf. rewrite Hlbf. reflexivity.
      + apply IH; [exact Hall' | exact Hdef].
  Qed.

  Lemma bind_fields_correct:
    forall vs xs b sv m binds i le,
      le ! sv = Some (Vptr b Ptrofs.zero) ->
      ~ In sv (map snd binds) ->
      NoDup (map snd binds) ->
      vfields m b i vs xs ->
      Datatypes.length binds = Datatypes.length vs ->
      (Z.of_nat (i + Datatypes.length binds) <= Int.max_signed)%Z ->
      exists le',
        Clight2.exec_stmt ge empty_env le m (bind_fields sv i binds) E0 le' m Out_normal /\
        Forall2 (fun bd w => le' ! (snd bd) = Some w) binds xs /\
        (forall j, ~ In j (map snd binds) -> le' ! j = le ! j).
  Proof.
    intros vs xs b sv m binds. revert vs xs.
    induction binds as [|[x0 id0] binds IH];
      intros vs xs i le Hsv Hsvnin Hnd Hvf Hlen Hbnd.
    - destruct vs; [|simpl in Hlen; lia].
      inversion Hvf; subst.
      exists le. split; [apply exec_Sskip|]. split; [constructor|]. intros; reflexivity.
    - destruct vs as [|v0 vs']; [simpl in Hlen; lia|].
      inversion Hvf as [|b1 i1 v1 vs1 x1 xs1 Hld Hvr Hvf' E1 E2 E3 E4]; subst.
      simpl in Hsvnin, Hnd, Hlen, Hbnd.
      assert (HSi: (Z.of_nat (S i) <= Int.max_signed)%Z).
      { etransitivity; [| exact Hbnd]. rewrite <- Nat2Z.inj_le. lia. }
      assert (Hlen': Datatypes.length binds = Datatypes.length vs') by lia.
      assert (Hbnd': (Z.of_nat (S i + Datatypes.length binds) <= Int.max_signed)%Z).
      { etransitivity; [| exact Hbnd]. rewrite <- Nat2Z.inj_le. lia. }
      assert (Heval: eval_expr ge empty_env le m (slot sv (S i)) x1).
      { eapply eval_Elvalue.
        - apply slot_addr; [exact Hsv | exact HSi].
        - eapply deref_loc_value; [reflexivity|].
          unfold Mem.loadv.
          rewrite (Ptrofs.unsigned_repr (8 * Z.of_nat (S i)))
            by (assert (HM: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity;
                assert (HI: Int.max_signed = 2147483647%Z) by reflexivity; lia).
          replace (8 * Z.of_nat (S i))%Z with (foff i) by (unfold foff; lia). exact Hld. }
      inversion Hnd as [|? ? Hid0 Hnd']; subst.
      assert (Hsetsv: (PTree.set id0 x1 le) ! sv = Some (Vptr b Ptrofs.zero)).
      { rewrite PTree.gso; [exact Hsv|]. intro; subst; apply Hsvnin; left; reflexivity. }
      destruct (IH vs' xs1 (S i) (PTree.set id0 x1 le) Hsetsv
                   ltac:(intro Hc; apply Hsvnin; right; exact Hc) Hnd' Hvf'
                   Hlen' Hbnd')
        as (le' & Hexec' & Hbf' & Hfr').
      exists le'. split.
      { eapply exec_Sseq_E0; [apply exec_Sset; exact Heval | exact Hexec']. }
      split.
      { constructor.
        - rewrite Hfr' by exact Hid0. apply PTree.gss.
        - exact Hbf'. }
      intros j Hjnin. simpl in Hjnin.
      rewrite Hfr' by (intro Hc; apply Hjnin; right; exact Hc).
      rewrite PTree.gso; [reflexivity| intro; subst; apply Hjnin; left; reflexivity].
  Qed.

  Lemma vfields_val_rel: forall m b i vs xs,
    vfields m b i vs xs -> Forall2 (val_rel m tvalp) vs xs.
  Proof. intros m b i vs xs H. induction H; constructor; assumption. Qed.

  Hypothesis tags_lt: forall t c, (Z.of_nat (tag reg t c) < Int64.modulus)%Z.

  Lemma tageq_neq: forall t c1 c2,
    tag reg t c1 <> tag reg t c2 ->
    Int64.eq (Int64.repr (Z.of_nat (tag reg t c1)))
             (Int64.repr (Z.of_nat (tag reg t c2))) = false.
  Proof.
    intros t c1 c2 Hne. apply Int64.eq_false. intro Heq. apply Hne.
    apply Nat2Z.inj. apply (f_equal Int64.unsigned) in Heq.
    rewrite !Int64.unsigned_repr in Heq
      by (pose proof (tags_lt t c1); pose proof (tags_lt t c2);
          unfold Int64.max_unsigned; lia).
    exact Heq.
  Qed.

  Lemma uei_hit:
    forall t scrut_e lbrs sd def_e g sbody res_e g',
      mon_ok (uei t scrut_e lbrs (sd, def_e) g) (sbody, res_e) g' ->
      forall le m c vs vk v binds_c sb_c eb_c nbody pre post,
        eval_expr ge empty_env le m scrut_e vk ->
        val_rel m tvalp (S.VConstr t c vs) vk ->
        leaf_dec (S.VConstr t c vs) = false ->
        lbrs = pre ++ (c, binds_c, (sb_c, eb_c)) :: post ->
        Forall (fun lb => tag reg t (fst (fst lb)) <> tag reg t c) pre ->
        Datatypes.length binds_c = Datatypes.length vs ->
        (Z.of_nat (Datatypes.length binds_c) <= Int.max_signed)%Z ->
        NoDup (map snd binds_c) ->
        (forall i, In i (map snd binds_c) -> Plt i (gen_next g)) ->
        Ple nbody (gen_next g) ->
        (forall le0 ws,
            Forall2 (val_rel m tvalp) vs ws ->
            Forall2 (fun b w => le0 ! (snd b) = Some w) binds_c ws ->
            (forall j, ~ In j (map snd binds_c) -> Plt j (gen_next g) -> le0 ! j = le ! j) ->
            exists le' m' x,
              Clight2.exec_stmt ge empty_env le0 m sb_c E0 le' m' Out_normal /\
              mem_incr m m' /\
              eval_expr ge empty_env le' m' eb_c x /\
              val_rel m' tvalp v x /\
              (forall j, Plt j nbody -> le' ! j = le0 ! j)) ->
        exists le' m' x,
          Clight2.exec_stmt ge empty_env le m sbody E0 le' m' Out_normal /\
          mem_incr m m' /\
          eval_expr ge empty_env le' m' res_e x /\
          val_rel m' tvalp v x /\
          Ple (gen_next g) (gen_next g') /\
          (forall j, ~ In j (map snd binds_c) -> Plt j nbody -> le' ! j = le ! j) /\
          (exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros t scrut_e lbrs sd def_e g sbody res_e g' Hmon
           le m c vs vk v binds_c sb_c eb_c nbody pre post
           Hevscrut Hvrk Hleaf Hlbrs Hpredist Hlen Hlenb Hnd Hbndg Hnb Hbranch.
    assert (HMu: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIs: Int.max_signed = 2147483647%Z) by reflexivity.
    inversion Hvrk as [va xa Hdeca Hlfa | t1 c1 vs1 b xs Hdec1 Hldtag Hvf]; subst;
      [ congruence | ].
    unfold uei in Hmon.
    do 3 (monadInv Hmon; monadInv EQ). monadInv Hmon.
    rewrite ?gen_next_mk.
    set (res0 := Pos.succ (Pos.succ (gen_next g))) in *.
    set (tg0 := Pos.succ (gen_next g)) in *.
    set (sv0 := gen_next g) in *.
    assert (Hsv0: sv0 = gen_next g) by reflexivity.
    assert (Etg0: tg0 = Pos.succ (gen_next g)) by reflexivity.
    assert (Eres0: res0 = Pos.succ (Pos.succ (gen_next g))) by reflexivity.
    set (le1 := PTree.set sv0 (Vptr b Ptrofs.zero) le) in *.
    set (le2 := PTree.set tg0 (tagval t c) le1) in *.
    assert (Hsvtg: sv0 <> tg0) by (rewrite Hsv0, Etg0; lia).
    assert (Hsv1: le1 ! sv0 = Some (Vptr b Ptrofs.zero)) by (apply PTree.gss).
    assert (Hsv2: le2 ! sv0 = Some (Vptr b Ptrofs.zero))
      by (unfold le2; rewrite PTree.gso by exact Hsvtg; exact Hsv1).
    assert (Htg2: le2 ! tg0 = Some (tagval t c)) by (apply PTree.gss).
    assert (Hexsv: Clight2.exec_stmt ge empty_env le m (Sset sv0 scrut_e) E0 le1 m Out_normal)
      by (apply exec_Sset; exact Hevscrut).
    assert (Hevtag: eval_expr ge empty_env le1 m (slot sv0 0) (tagval t c)).
    { eapply eval_Elvalue.
      - apply slot_addr; [exact Hsv1 | simpl; lia].
      - eapply deref_loc_value; [reflexivity|].
        unfold Mem.loadv. replace (8 * Z.of_nat 0)%Z with 0%Z by lia.
        rewrite (Ptrofs.unsigned_repr 0) by lia. exact Hldtag. }
    assert (Hextg: Clight2.exec_stmt ge empty_env le1 m (Sset tg0 (slot sv0 0)) E0 le2 m Out_normal)
      by (apply exec_Sset; exact Hevtag).
    pose proof (bind_fields_correct vs xs b sv0 m binds_c 0 le2 Hsv2
                  ltac:(intro Hc; pose proof (Hbndg sv0 Hc) as Hp;
                        rewrite Hsv0 in Hp; exact (Plt_strict _ Hp))
                  Hnd Hvf Hlen ltac:(exact Hlenb))
      as (le3 & Hexbf & Hbf3 & Hfr3).
    assert (Hfrle: forall j, ~ In j (map snd binds_c) -> Plt j (gen_next g) -> le3 ! j = le ! j).
    { intros j Hjn Hjg. rewrite Hfr3 by exact Hjn. unfold le2.
      rewrite PTree.gso by (rewrite Etg0; unfold Plt in Hjg; lia).
      unfold le1. rewrite PTree.gso by (rewrite Hsv0; unfold Plt in Hjg; lia). reflexivity. }
    destruct (Hbranch le3 xs (vfields_val_rel _ _ _ _ _ Hvf) Hbf3 Hfrle)
      as (le_b & m_b & x & Hexbody & Hmonob & Hevb & Hvrb & Hframeb).
    exists (PTree.set res0 x le_b), m_b, x.
    split.
    { eapply exec_Sseq_E0; [exact Hexsv|].
      eapply exec_Sseq_E0; [exact Hextg|].
      eapply cascade_hit.
      - exact Htg2.
      - eapply Forall_impl; [|exact Hpredist].
        intros lb Hne. apply tageq_neq. apply not_eq_sym. exact Hne.
      - unfold branch_arm. eapply exec_Sseq_E0; [exact Hexbf|].
        eapply exec_Sseq_E0; [exact Hexbody|]. apply exec_Sset; exact Hevb. }
    split; [exact Hmonob|].
    split; [apply eval_Etempvar; apply PTree.gss|].
    split; [exact Hvrb|].
    split; [unfold Ple; lia|].
    split.
    { intros j Hjn Hjnb.
      assert (Hjg: Plt j (gen_next g)) by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (rewrite Eres0; unfold Plt in Hjg; lia).
      rewrite Hframeb by exact Hjnb. apply Hfrle; assumption. }
    exists res0. split; [reflexivity|].
    unfold Plt; lia.
  Qed.

  Lemma uei_miss:
    forall t scrut_e lbrs sd def_e g sbody res_e g',
      mon_ok (uei t scrut_e lbrs (sd, def_e) g) (sbody, res_e) g' ->
      forall le m c vs vk v nbody,
        eval_expr ge empty_env le m scrut_e vk ->
        val_rel m tvalp (S.VConstr t c vs) vk ->
        leaf_dec (S.VConstr t c vs) = false ->
        Forall (fun lb => tag reg t (fst (fst lb)) <> tag reg t c) lbrs ->
        Ple nbody (gen_next g) ->
        (forall le0,
            (forall j, Plt j (gen_next g) -> le0 ! j = le ! j) ->
            exists le' m' x,
              Clight2.exec_stmt ge empty_env le0 m sd E0 le' m' Out_normal /\
              mem_incr m m' /\
              eval_expr ge empty_env le' m' def_e x /\
              val_rel m' tvalp v x /\
              (forall j, Plt j nbody -> le' ! j = le0 ! j)) ->
        exists le' m' x,
          Clight2.exec_stmt ge empty_env le m sbody E0 le' m' Out_normal /\
          mem_incr m m' /\
          eval_expr ge empty_env le' m' res_e x /\
          val_rel m' tvalp v x /\
          Ple (gen_next g) (gen_next g') /\
          (forall j, Plt j nbody -> le' ! j = le ! j) /\
          (exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros t scrut_e lbrs sd def_e g sbody res_e g' Hmon
           le m c vs vk v nbody Hevscrut Hvrk Hleaf Halldist Hnb Hdefault.
    assert (HMu: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIs: Int.max_signed = 2147483647%Z) by reflexivity.
    inversion Hvrk as [va xa Hdeca Hlfa | t1 c1 vs1 b xs Hdec1 Hldtag Hvf]; subst;
      [ congruence | ].
    unfold uei in Hmon.
    do 3 (monadInv Hmon; monadInv EQ). monadInv Hmon.
    rewrite ?gen_next_mk.
    set (res0 := Pos.succ (Pos.succ (gen_next g))) in *.
    set (tg0 := Pos.succ (gen_next g)) in *.
    set (sv0 := gen_next g) in *.
    assert (Hsv0: sv0 = gen_next g) by reflexivity.
    assert (Etg0: tg0 = Pos.succ (gen_next g)) by reflexivity.
    assert (Eres0: res0 = Pos.succ (Pos.succ (gen_next g))) by reflexivity.
    set (le1 := PTree.set sv0 (Vptr b Ptrofs.zero) le) in *.
    set (le2 := PTree.set tg0 (tagval t c) le1) in *.
    assert (Hsvtg: sv0 <> tg0) by (rewrite Hsv0, Etg0; lia).
    assert (Hsv1: le1 ! sv0 = Some (Vptr b Ptrofs.zero)) by (apply PTree.gss).
    assert (Htg2: le2 ! tg0 = Some (tagval t c)) by (apply PTree.gss).
    assert (Hexsv: Clight2.exec_stmt ge empty_env le m (Sset sv0 scrut_e) E0 le1 m Out_normal)
      by (apply exec_Sset; exact Hevscrut).
    assert (Hevtag: eval_expr ge empty_env le1 m (slot sv0 0) (tagval t c)).
    { eapply eval_Elvalue.
      - apply slot_addr; [exact Hsv1 | simpl; lia].
      - eapply deref_loc_value; [reflexivity|].
        unfold Mem.loadv. replace (8 * Z.of_nat 0)%Z with 0%Z by lia.
        rewrite (Ptrofs.unsigned_repr 0) by lia. exact Hldtag. }
    assert (Hextg: Clight2.exec_stmt ge empty_env le1 m (Sset tg0 (slot sv0 0)) E0 le2 m Out_normal)
      by (apply exec_Sset; exact Hevtag).
    assert (Hfrle2: forall j, Plt j (gen_next g) -> le2 ! j = le ! j).
    { intros j Hjg. unfold le2. rewrite PTree.gso by (rewrite Etg0; unfold Plt in Hjg; lia).
      unfold le1. rewrite PTree.gso by (rewrite Hsv0; unfold Plt in Hjg; lia). reflexivity. }
    destruct (Hdefault le2 Hfrle2) as (le_d & m_d & x & Hexd & Hmonod & Hevd & Hvrd & Hframed).
    exists (PTree.set res0 x le_d), m_d, x.
    split.
    { eapply exec_Sseq_E0; [exact Hexsv|].
      eapply exec_Sseq_E0; [exact Hextg|].
      eapply cascade_miss.
      - exact Htg2.
      - eapply Forall_impl; [|exact Halldist].
        intros lb Hne. apply tageq_neq. apply not_eq_sym. exact Hne.
      - unfold branch_arm.
        eapply exec_Sseq_E0; [apply exec_Sskip|].
        eapply exec_Sseq_E0; [exact Hexd|]. apply exec_Sset; exact Hevd. }
    split; [exact Hmonod|].
    split; [apply eval_Etempvar; apply PTree.gss|].
    split; [exact Hvrd|].
    split; [unfold Ple; lia|].
    split.
    { intros j Hjnb.
      assert (Hjg: Plt j (gen_next g)) by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (rewrite Eres0; unfold Plt in Hjg; lia).
      rewrite Hframed by exact Hjnb. apply Hfrle2; assumption. }
    exists res0. split; [reflexivity|].
    unfold Plt; lia.
  Qed.

  Hypothesis constrs_small:
    forall t c ats, S.has_constructor reg t c ats ->
      (Z.of_nat (Datatypes.length ats) <= Int.max_signed)%Z.

  Variable custom_funs: list (S.var * custom_impl).

  Hypothesis fun_compiled:
    forall f fid xs body tlab,
      fenv f = Some fid ->
      find (fun '(id, _) => String.eqb id f) custom_funs = None ->
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      exists bfid fn params rho s e g0 g1 g2,
        Genv.find_symbol ge fid = Some bfid /\
          Genv.find_funct ge (Vptr bfid Ptrofs.zero) =
            Some (Ctypes.Internal fn) /\
        fn_params fn = params /\
        fn_vars fn = [] /\
        fn_return fn = tvalp /\
        type_of_function fn = ty_fn_n (Datatypes.length xs) /\
        list_norepet (var_names (fn_params fn)) /\
        list_disjoint (var_names (fn_params fn)) (var_names (fn_temps fn)) /\
        fn_body fn = Ssequence s (Sreturn (Some e)) /\
        mon_ok (bind_params xs g0) (params, rho) g1 /\
        mon_ok (lower_exp fenv uci uei rho body g1) (s, e) g2 /\
        typeof e = tvalp.

  Hypothesis Phi_wf:
    forall f xs body tlab,
      S.lookup_fun Phi f = Some (xs, body, tlab) -> exp_wf reg body.

  Hypothesis default_no_leaf:
    forall t c vs, leaf_dec (S.VConstr t c vs) = false.

  Definition uci_correct' t c exs g s re g' Hmon Hsmall le m vs xs Hflds Hvr
                          (argtypes: list S.typename)
                          (_: S.has_constructor reg t c argtypes)
                          (_: Forall2 S.value_has_type vs argtypes)
                          (_: True) :=
    uci_correct t c exs g s re g' Hmon Hsmall le m vs xs Hflds Hvr (default_no_leaf t c vs).

  Definition uei_hit' t scrut_e lbrs sd def_e g sbody res_e g' Hmon le m c vs vk v
                      binds_c sb_c eb_c nbody pre post
                      Hevscrut Hvrk Hlbrs Hpredist Hlen Hlenb Hnd Hbndg Hnb Hbranch :=
    uei_hit t scrut_e lbrs sd def_e g sbody res_e g' Hmon le m c vs vk v
            binds_c sb_c eb_c nbody pre post
            Hevscrut Hvrk (default_no_leaf t c vs) Hlbrs Hpredist Hlen Hlenb Hnd Hbndg Hnb Hbranch.

  Definition uei_miss' t scrut_e lbrs sd def_e g sbody res_e g' Hmon le m c vs vk v nbody
                       Hevscrut Hvrk Halldist Hnb Hdefault :=
    uei_miss t scrut_e lbrs sd def_e g sbody res_e g' Hmon le m c vs vk v nbody
             Hevscrut Hvrk (default_no_leaf t c vs) Halldist Hnb Hdefault.

  Hypothesis forward_sim_funcall_custom:
    forall f fid fd xs body tlab vs v m vals,
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      find (fun '(id, _) => String.eqb id f) custom_funs = Some (f, fd) ->
      fenv f = Some fid ->
      Datatypes.length xs = Datatypes.length vs ->
      S.eval reg (fun _ _ _ => True) Phi (S.extend_env_list S.ENil (map fst xs) vs) body v ->
      Forall2 (val_rel m tvalp) vs vals ->
      exists m' vres,
        has_call ge fid (ty_fn_n (Datatypes.length xs)) vals m m' vres /\
          mem_incr m m' /\ val_rel m' tvalp v vres.
  
  Definition forward_sim_default :=
    LowerClightCorrect.forward_sim reg fenv Phi ge (fun _ _ _ => True) uci uei
      custom_funs val_rel val_rel_incr val_rel_casted constrs_small
      uci_correct' uei_hit' uei_miss' fun_compiled forward_sim_funcall_custom Phi_wf.

End Default.
