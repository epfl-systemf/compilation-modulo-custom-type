From Stdlib Require Import String ZArith List Lia.
Import ListNotations.

From Source Require Import Calculus.
From compcert Require Import Coqlib Maps Integers Values Memory AST Ctypes Cop.
From compcert Require Import Clight ClightBigstep Events Globalenvs Errors.
From Compiler Require Import LowerClight LowerClightCorrect LowerClightWF LowerClightDefault.

Module S := Calculus.

Open Scope Z_scope.
Open Scope string_scope.

Section AllocBackend.
  Variable reg: S.type_registry.
  Variable fenv: S.var -> option (ident * nat).
  Variable Phi: S.fundefs.
  Variable ge: genv.
  Hypothesis Hptr64: Archi.ptr64 = true.
  Hypothesis tags_lt: forall t c, (Z.of_nat (tag reg t c) < Int64.modulus)%Z.

  Variable backend: Type.
  Variable kalloc: backend.
  Variable vbackend: S.value -> backend.
  Hypothesis backend_dec: forall k1 k2: backend, {k1 = k2} + {k1 <> k2}.
  Notation world := (block -> option backend).

  Variable pool_id: ident.
  Variable pg: block.
  Hypothesis pool_sym: Genv.find_symbol ge pool_id = Some pg.
  Hypothesis malloc_link:
    exists b, Genv.find_symbol ge _malloc = Some b /\
      Genv.find_funct ge (Vptr b Ptrofs.zero) =
        Some (External EF_malloc [tulong] tvoidptr cc_default).

  Variable pool_words: Z.
  Hypothesis pool_pos: (1 <= pool_words)%Z.
  Hypothesis pool_fit: (8 * pool_words <= Ptrofs.max_unsigned)%Z.
  Hypothesis pool_small: (pool_words <= Int.max_signed)%Z.

  Variable uei_top: S.typename -> elim_impl.
  Hypothesis uei_top_alloc: forall t, uei_top t = LowerClightDefault.uei reg t.

  Variable uai: apply_impl.
  Variable inv_top: world -> mem -> S.value -> val -> Prop.

  Notation grel := (LowerClightCorrect.val_rel reg fenv ge uei_top uai backend vbackend inv_top).
  Notation wleW := (LowerClightCorrect.wle backend).
  Notation wlekW := (LowerClightCorrect.wlek backend kalloc).

  Lemma ptrofs_max: (Ptrofs.max_unsigned = 18446744073709551615)%Z.
  Proof. reflexivity. Qed.

  Lemma int64_max: (Int64.max_unsigned = 18446744073709551615)%Z.
  Proof. reflexivity. Qed.

  Lemma intmax_small: (Int.max_signed = 2147483647)%Z.
  Proof. reflexivity. Qed.

  Ltac pool_bounds :=
    let a := fresh "HPM" in let b := fresh "HAF" in
    let c := fresh "HAP" in let d := fresh "HAS" in
    let e := fresh "HIU" in let f := fresh "HIS" in
    pose proof ptrofs_max as a;
    pose proof pool_fit as b;
    pose proof pool_pos as c;
    pose proof pool_small as d;
    pose proof int64_max as e;
    pose proof intmax_small as f.

  Definition bump_at (cb: block) (m: mem) (n: Z): Prop :=
    Mem.load Mint64 m cb 0 = Some (Vlong (Int64.repr n)).

  Lemma bump_at_det: forall cb m n1 n2,
      (0 <= n1 <= pool_words)%Z -> (0 <= n2 <= pool_words)%Z ->
      bump_at cb m n1 -> bump_at cb m n2 -> n1 = n2.
  Proof.
    intros cb m n1 n2 H1 H2 Hb1 Hb2.
    assert (Hmu: (Int64.max_unsigned = 18446744073709551615)%Z) by reflexivity.
    assert (HPM: (Ptrofs.max_unsigned = 18446744073709551615)%Z) by reflexivity.
    pose proof pool_fit as Hfit.
    unfold bump_at in Hb1, Hb2. rewrite Hb1 in Hb2.
    assert (Heq: Int64.repr n1 = Int64.repr n2) by congruence.
    apply (f_equal Int64.unsigned) in Heq.
    rewrite !Int64.unsigned_repr in Heq by (split; lia). exact Heq.
  Qed.

  Definition chunk_ok (cb: block) (W: world) (m: mem): Prop :=
    W cb = Some kalloc /\
    Mem.range_perm m cb 0 (8 * pool_words) Cur Writable /\
    exists n, bump_at cb m n /\ (1 <= n <= pool_words)%Z.

  Definition pool_state (W: world) (m: mem): Prop :=
    W pg = Some kalloc /\
    Mem.range_perm m pg 0 8 Cur Writable /\
    exists cb, Mem.load Mptr m pg 0 = Some (Vptr cb Ptrofs.zero) /\
      cb <> pg /\ chunk_ok cb W m.

  Definition wfW (W: block -> option backend) (m: mem): Prop :=
    (forall b, W b <> None -> Plt b (Mem.nextblock m)) /\ pool_state W m.

  Lemma alloc_load: forall W m W' m' cb ch ofs w,
      wlekW W m W' m' -> W cb = Some kalloc ->
      Mem.load ch m cb ofs = Some w -> Mem.load ch m' cb ofs = Some w.
  Proof.
    intros W m W' m' cb ch ofs w [_ Hu] Hown Hl.
    eapply Mem.load_unchanged_on; [exact Hu | | exact Hl].
    intros i _. simpl. exact Hown.
  Qed.

  Lemma alloc_perm: forall W m W' m' cb lo hi,
      wlekW W m W' m' -> W cb = Some kalloc ->
      (lo < hi)%Z ->
      Mem.range_perm m cb lo hi Cur Writable ->
      Mem.range_perm m' cb lo hi Cur Writable.
  Proof.
    intros W m W' m' cb lo hi [_ Hu] Hown Hlt Hp i Hi.
    eapply Mem.perm_unchanged_on; [exact Hu | exact Hown | apply Hp; exact Hi].
  Qed.

  Lemma alloc_mfields: forall W m W' m' cb ofs i xs,
      wlekW W m W' m' -> W cb = Some kalloc ->
      LowerClightDefault.mfields m cb ofs i xs ->
      LowerClightDefault.mfields m' cb ofs i xs.
  Proof.
    intros W m W' m' cb ofs i xs Hw Hown Hmf.
    induction Hmf; [apply LowerClightDefault.mf_nil|].
    eapply LowerClightDefault.mf_cons; [| exact IHHmf].
    eapply alloc_load; [exact Hw | exact Hown | eassumption].
  Qed.

  Lemma chunk_ok_wlek: forall cb W m W' m',
      chunk_ok cb W m -> wlekW W m W' m' -> chunk_ok cb W' m'.
  Proof.
    intros cb W m W' m' (Hown & Hperm & n & Hb & Hn) Hw.
    pose proof Hw as [Hx _].
    split; [apply Hx; exact Hown|].
    split; [eapply alloc_perm; [exact Hw | exact Hown | lia | exact Hperm]|].
    exists n. split; [eapply alloc_load; [exact Hw | exact Hown | exact Hb] | exact Hn].
  Qed.

  Lemma chunk_ok_stable: forall cb W m W' m',
      chunk_ok cb W m -> wleW W m W' m' -> chunk_ok cb W' m'.
  Proof.
    intros cb W m W' m' Hs Hw.
    eapply chunk_ok_wlek; [exact Hs | eapply LowerClightCorrect.wle_wlek; exact Hw].
  Qed.

  Lemma pool_state_wlek: forall W m W' m',
      pool_state W m -> wlekW W m W' m' -> pool_state W' m'.
  Proof.
    intros W m W' m' (Hown & Hperm & cb & Hld & Hne & Hck) Hw.
    pose proof Hw as [Hx _].
    split; [apply Hx; exact Hown|].
    split; [eapply alloc_perm; [exact Hw | exact Hown | lia | exact Hperm]|].
    exists cb. split; [eapply alloc_load; [exact Hw | exact Hown | exact Hld]|].
    split; [exact Hne | eapply chunk_ok_wlek; [exact Hck | exact Hw]].
  Qed.

  Lemma pool_state_stable: forall W m W' m',
      pool_state W m -> wleW W m W' m' -> pool_state W' m'.
  Proof.
    intros W m W' m' Hs Hw.
    eapply pool_state_wlek; [exact Hs | eapply LowerClightCorrect.wle_wlek; exact Hw].
  Qed.

  Definition pool_at (W: world) (m: mem) (v: S.value) (x: val): Prop :=
    match v with
    | S.VConstr t c vs =>
        exists cb off xs n,
          x = Vptr cb (Ptrofs.repr (8 * off)) /\
          W cb = Some kalloc /\
          cb <> pg /\
          (1 <= off)%Z /\
          bump_at cb m n /\
          (off + Z.of_nat (S (Datatypes.length vs)) <= n <= pool_words)%Z /\
          Mem.load Mptr m cb (LowerClightDefault.slot_at (Ptrofs.repr (8 * off)) 0)
            = Some (LowerClightDefault.tagval reg t c) /\
          LowerClightDefault.mfields m cb (Ptrofs.repr (8 * off)) 0 xs /\
          Datatypes.length xs = Datatypes.length vs
    | _ => False
    end.

  Lemma pool_at_wlek: forall W m v x W' m',
      pool_at W m v x -> wlekW W m W' m' -> pool_at W' m' v x.
  Proof.
    intros W m v x W' m' Hin Hw. destruct v as [t c vs | f vs]; [|contradiction].
    destruct Hin as (cb & off & xs & n & -> & Hown & Hag & Hoff & Hb & Hn & Htag & Hmf & Hlen).
    pose proof Hw as [Hx _].
    exists cb, off, xs, n.
    split; [reflexivity|]. split; [apply Hx; exact Hown|].
    split; [exact Hag|]. split; [exact Hoff|].
    split; [eapply alloc_load; [exact Hw | exact Hown | exact Hb]|].
    split; [exact Hn|].
    split; [eapply alloc_load; [exact Hw | exact Hown | exact Htag]|].
    split; [|exact Hlen].
    eapply alloc_mfields; [exact Hw | exact Hown | exact Hmf].
  Qed.

  Lemma add_words_sem: forall (m: mem) b n,
      (0 <= n <= pool_words)%Z ->
      sem_binary_operation ge Oadd (Vptr b Ptrofs.zero) (Tpointer tvalp noattr)
        (Vlong (Int64.repr n)) tulong m
      = Some (Vptr b (Ptrofs.repr (8 * n))).
  Proof.
    intros m b n Hn. pool_bounds.
    assert (HIu: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
    change (Some (Vptr b (Ptrofs.add Ptrofs.zero
              (Ptrofs.mul (Ptrofs.repr (sizeof ge tvalp)) (Ptrofs.of_int64 (Int64.repr n)))))
            = Some (Vptr b (Ptrofs.repr (8 * n)))).
    rewrite (LowerClightCorrect.sizeof_tvalp ge Hptr64).
    rewrite Ptrofs.add_zero_l.
    unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by lia.
    unfold Ptrofs.mul.
    rewrite (Ptrofs.unsigned_repr 8) by lia.
    rewrite (Ptrofs.unsigned_repr n) by lia.
    reflexivity.
  Qed.

  Lemma add_words_eval: forall a o b n le1 (m: mem),
      le1 ! a = Some (Vptr b Ptrofs.zero) ->
      le1 ! o = Some (Vlong (Int64.repr n)) ->
      (0 <= n <= pool_words)%Z ->
      eval_expr ge empty_env le1 m
        (Ebinop Oadd (Etempvar a (Tpointer tvalp noattr)) (Etempvar o tulong)
           (Tpointer tvalp noattr))
        (Vptr b (Ptrofs.repr (8 * n))).
  Proof.
    intros a o b n le1 m Ha Ho Hn.
    eapply eval_Ebinop.
    - apply eval_Etempvar. exact Ha.
    - apply eval_Etempvar. exact Ho.
    - apply add_words_sem. exact Hn.
  Qed.

  Definition uslot (p: ident) (i: nat): expr :=
    Ederef (Ebinop Oadd (Etempvar p (Tpointer tulong noattr))
                        (c_int (Z.of_nat i)) (Tpointer tulong noattr)) tulong.

  Lemma sizeof_tulong: sizeof ge tulong = 8%Z.
  Proof. reflexivity. Qed.

  Lemma uslot_sem: forall (m: mem) b ofs i,
      (Z.of_nat i <= Int.max_signed)%Z ->
      sem_binary_operation ge Oadd (Vptr b ofs) (Tpointer tulong noattr)
        (Vint (Int.repr (Z.of_nat i))) tint m
      = Some (Vptr b (Ptrofs.add ofs (Ptrofs.repr (8 * Z.of_nat i)))).
  Proof.
    intros m b ofs i Hi.
    assert (HMu: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIs: Int.max_signed = 2147483647%Z) by reflexivity.
    change (Some (Vptr b (Ptrofs.add ofs
              (Ptrofs.mul (Ptrofs.repr (sizeof ge tulong)) (Ptrofs.of_ints (Int.repr (Z.of_nat i))))))
            = Some (Vptr b (Ptrofs.add ofs (Ptrofs.repr (8 * Z.of_nat i))))).
    rewrite sizeof_tulong.
    unfold Ptrofs.of_ints. rewrite Int.signed_repr by (pose proof Int.min_signed_neg; lia).
    unfold Ptrofs.mul.
    rewrite (Ptrofs.unsigned_repr 8) by lia.
    rewrite (Ptrofs.unsigned_repr (Z.of_nat i)) by lia.
    reflexivity.
  Qed.

  Lemma uslot_addr: forall p0 b ofs i le1 mm,
      le1 ! p0 = Some (Vptr b ofs) ->
      (Z.of_nat i <= Int.max_signed)%Z ->
      eval_lvalue ge empty_env le1 mm (uslot p0 i) b
        (Ptrofs.add ofs (Ptrofs.repr (8 * Z.of_nat i))) Full.
  Proof.
    intros p0 b ofs i le1 mm Hp0 Hi.
    unfold uslot. apply eval_Ederef. eapply eval_Ebinop.
    - apply eval_Etempvar. exact Hp0.
    - apply eval_Econst_int.
    - apply uslot_sem. exact Hi.
  Qed.

  Lemma uslot_read: forall p0 b ofs le1 m v,
      le1 ! p0 = Some (Vptr b ofs) ->
      Mem.load Mint64 m b (Ptrofs.unsigned ofs) = Some (Vlong v) ->
      eval_expr ge empty_env le1 m (uslot p0 0) (Vlong v).
  Proof.
    intros p0 b ofs le1 m v Hp0 Hld.
    eapply eval_Elvalue.
    - pose proof (uslot_addr p0 b ofs 0 le1 m Hp0 ltac:(simpl; lia)) as Hlv.
      replace (8 * Z.of_nat 0)%Z with 0%Z in Hlv by (simpl; lia).
      rewrite Ptrofs.add_zero in Hlv. exact Hlv.
    - eapply deref_loc_value; [reflexivity|]. unfold Mem.loadv. exact Hld.
  Qed.

  Lemma uslot_write: forall p0 b ofs le1 m e v m',
      le1 ! p0 = Some (Vptr b ofs) ->
      typeof e = tulong ->
      eval_expr ge empty_env le1 m e (Vlong v) ->
      Mem.store Mint64 m b (Ptrofs.unsigned ofs) (Vlong v) = Some m' ->
      Clight2.exec_stmt ge empty_env le1 m (Sassign (uslot p0 0) e) E0 le1 m' Out_normal.
  Proof.
    intros p0 b ofs le1 m e v m' Hp0 Hty Hev Hst.
    eapply exec_Sassign.
    - pose proof (uslot_addr p0 b ofs 0 le1 m Hp0 ltac:(simpl; lia)) as Hlv.
      replace (8 * Z.of_nat 0)%Z with 0%Z in Hlv by (simpl; lia).
      rewrite Ptrofs.add_zero in Hlv. exact Hlv.
    - exact Hev.
    - rewrite Hty. reflexivity.
    - eapply assign_loc_value; [reflexivity|]. unfold Mem.storev. exact Hst.
  Qed.

  Definition aoff (off: Z) (i: nat): Z := (8 * off + 8 * Z.of_nat (S i))%Z.

  Lemma slot_at_pool: forall off i,
      (0 <= off)%Z -> (off + Z.of_nat (S i) <= pool_words)%Z ->
      LowerClightDefault.slot_at (Ptrofs.repr (8 * off)) (S i) = aoff off i.
  Proof.
    intros off i Hoff Hfit. pool_bounds. unfold LowerClightDefault.slot_at, aoff.
    rewrite Ptrofs.add_unsigned.
    rewrite (Ptrofs.unsigned_repr (8 * off)) by lia.
    rewrite (Ptrofs.unsigned_repr (8 * Z.of_nat (S i))) by lia.
    apply Ptrofs.unsigned_repr. lia.
  Qed.

  Lemma slot_at_pool0: forall off,
      (0 <= off)%Z -> (off <= pool_words)%Z ->
      LowerClightDefault.slot_at (Ptrofs.repr (8 * off)) 0 = (8 * off)%Z.
  Proof.
    intros off Hoff Hfit. pool_bounds. unfold LowerClightDefault.slot_at.
    rewrite Ptrofs.add_unsigned.
    rewrite (Ptrofs.unsigned_repr (8 * off)) by lia.
    replace (8 * Z.of_nat 0)%Z with 0%Z by (simpl; lia).
    rewrite (Ptrofs.unsigned_repr 0) by lia.
    rewrite Z.add_0_r. apply Ptrofs.unsigned_repr. lia.
  Qed.

  Lemma store_tag_pool: forall p0 cb off le m t c,
      le ! p0 = Some (Vptr cb (Ptrofs.repr (8 * off))) ->
      (0 <= off)%Z -> (off + 1 <= pool_words)%Z ->
      Mem.range_perm m cb (8 * off) (8 * off + 8) Cur Writable ->
      exists m',
        Clight2.exec_stmt ge empty_env le m
          (Sassign (slot p0 0) (c_long (Z.of_nat (tag reg t c)))) E0 le m' Out_normal /\
        Mem.load Mptr m' cb (LowerClightDefault.slot_at (Ptrofs.repr (8 * off)) 0)
          = Some (LowerClightDefault.tagval reg t c) /\
        Mem.unchanged_on
          (fun b o => b <> cb \/ (o < 8 * off)%Z \/ (8 * off + 8 <= o)%Z) m m' /\
        (forall b0 i k0 q0, Mem.perm m b0 i k0 q0 -> Mem.perm m' b0 i k0 q0).
  Proof.
    intros p0 cb off le m t c Hp0 Hoff Hfit Hperm.
    pool_bounds.
    assert (Hsz: size_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    assert (Hal: align_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    assert (Hslot: LowerClightDefault.slot_at (Ptrofs.repr (8 * off)) 0 = (8 * off)%Z)
      by (apply slot_at_pool0; lia).
    assert (Hva: Mem.valid_access m Mptr cb (8 * off) Writable).
    { split.
      - intros o Ho. apply Hperm. rewrite Hsz in Ho. lia.
      - rewrite Hal. exists off. lia. }
    destruct (Mem.valid_access_store m Mptr cb (8 * off)
                (LowerClightDefault.tagval reg t c) Hva) as [m' Hst].
    exists m'.
    split.
    { eapply exec_Sassign.
      - pose proof (LowerClightCorrect.slot_addr ge Hptr64 p0 cb (Ptrofs.repr (8 * off)) 0
                      le m Hp0 ltac:(simpl; lia)) as Hlv.
        change (Ptrofs.add (Ptrofs.repr (8 * off)) (Ptrofs.repr (8 * Z.of_nat 0)))
          with (Ptrofs.add (Ptrofs.repr (8 * off)) (Ptrofs.repr (8 * Z.of_nat 0))) in Hlv.
        exact Hlv.
      - apply eval_Econst_long.
      - apply (LowerClightCorrect.sem_cast_tulong_tvalp Hptr64).
      - eapply assign_loc_value; [reflexivity|].
        unfold Mem.storev.
        change (Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (8 * off))
                  (Ptrofs.repr (8 * Z.of_nat 0))))
          with (LowerClightDefault.slot_at (Ptrofs.repr (8 * off)) 0).
        rewrite Hslot. exact Hst. }
    split.
    { rewrite Hslot. rewrite (Mem.load_store_same _ _ _ _ _ _ Hst).
      unfold LowerClightDefault.tagval, Mptr. rewrite Hptr64. reflexivity. }
    split.
    { eapply Mem.store_unchanged_on; [exact Hst|].
      intros o Ho Hc. destruct Hc as [Hc|[Hc|Hc]];
        [apply Hc; reflexivity | rewrite Hsz in Ho; lia | rewrite Hsz in Ho; lia]. }
    intros b0 i k0 q0 Hp. eapply Mem.perm_store_1; [exact Hst | exact Hp].
  Qed.

  Lemma store_fields_pool:
    forall exs xs p0 cb off le,
      le ! p0 = Some (Vptr cb (Ptrofs.repr (8 * off))) ->
      (0 <= off)%Z ->
      Forall2 (fun e x => typeof e = tvalp /\
                 forall m2, eval_expr ge empty_env le m2 e x) exs xs ->
      Forall (fun x => val_casted x tvalp) xs ->
      forall i m1,
        (off + Z.of_nat (S i) + Z.of_nat (Datatypes.length exs) <= pool_words)%Z ->
        Mem.range_perm m1 cb (aoff off i) (aoff off (i + Datatypes.length exs)) Cur Writable ->
        exists m',
          Clight2.exec_stmt ge empty_env le m1 (store_fields p0 i exs)
            E0 le m' Out_normal /\
          LowerClightDefault.mfields m' cb (Ptrofs.repr (8 * off)) i xs /\
          Mem.unchanged_on (fun b0 o => b0 <> cb \/ (o < aoff off i)%Z) m1 m' /\
          (forall b0 j k0 q0, Mem.perm m1 b0 j k0 q0 -> Mem.perm m' b0 j k0 q0).
  Proof.
    intros exs xs p0 cb off le Hp0 Hoff HS.
    pool_bounds.
    assert (Hsz: size_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    assert (Hal: align_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    induction HS as [| e x exs' xs' [Htye Hstab] HS' IH]; intros HV i m1 Hbnd Hperm.
    - exists m1. split; [apply exec_Sskip|].
      split; [apply LowerClightDefault.mf_nil|].
      split; [apply Mem.unchanged_on_refl | intros; assumption].
    - inversion HV as [| x0 xs0 Hcast0 HV0]; subst.
      simpl in Hbnd, Hperm.
      assert (HSi_lt: (Z.of_nat (S i) <= Int.max_signed)%Z) by lia.
      assert (Hslot: LowerClightDefault.slot_at (Ptrofs.repr (8 * off)) (S i) = aoff off i)
        by (apply slot_at_pool; lia).
      assert (Haoff_ub: (0 <= aoff off i <= Ptrofs.max_unsigned)%Z) by (unfold aoff in *; lia).
      assert (Hva: Mem.valid_access m1 Mptr cb (aoff off i) Writable).
      { split.
        - intros o Ho. apply Hperm. rewrite Hsz in Ho. unfold aoff in *. lia.
        - rewrite Hal. unfold aoff. exists (off + Z.of_nat (S i))%Z. lia. }
      destruct (Mem.valid_access_store m1 Mptr cb (aoff off i) x Hva) as [m2 Hst].
      pose proof (LowerClightCorrect.slot_addr ge Hptr64 p0 cb (Ptrofs.repr (8 * off)) (S i) le m1
                    Hp0 HSi_lt) as Hlv.
      assert (Hexec1: Clight2.exec_stmt ge empty_env le m1
                         (Sassign (slot p0 (S i)) e) E0 le m2 Out_normal).
      { eapply exec_Sassign.
        - exact Hlv.
        - exact (Hstab m1).
        - rewrite Htye. apply cast_val_casted. exact Hcast0.
        - eapply assign_loc_value; [reflexivity|].
          unfold Mem.storev.
          change (Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (8 * off))
                    (Ptrofs.repr (8 * Z.of_nat (S i)))))
            with (LowerClightDefault.slot_at (Ptrofs.repr (8 * off)) (S i)).
          rewrite Hslot. exact Hst. }
      assert (Hld2: Mem.load Mptr m2 cb (aoff off i) = Some x).
      { rewrite (Mem.load_store_same _ _ _ _ _ _ Hst). f_equal.
        apply (LowerClightCorrect.load_result_tvalp Hptr64); exact Hcast0. }
      assert (Hperm2: Mem.range_perm m2 cb (aoff off (S i))
                        (aoff off (S i + Datatypes.length exs')) Cur Writable).
      { intros o Ho. eapply Mem.perm_store_1; [exact Hst|].
        apply Hperm. unfold aoff in *. lia. }
      destruct (IH HV0 (S i) m2 ltac:(unfold aoff in *; lia) Hperm2)
        as (m' & Hexec' & Hvf' & Hun' & Hpp').
      exists m'. split.
      { simpl. eapply LowerClightCorrect.exec_Sseq_E0; [exact Hexec1 | exact Hexec']. }
      split.
      { eapply LowerClightDefault.mf_cons; [| exact Hvf'].
        rewrite Hslot.
        eapply Mem.load_unchanged_on; [exact Hun' | | exact Hld2].
        intros o Ho. cbv beta. right. rewrite Hsz in Ho. unfold aoff in *. lia. }
      split.
      { eapply Mem.unchanged_on_trans.
        - eapply Mem.store_unchanged_on; [exact Hst|].
          intros o Ho Hc. destruct Hc as [Hc|Hc]; [apply Hc; reflexivity|].
          rewrite Hsz in Ho. lia.
        - eapply Mem.unchanged_on_implies; [exact Hun'|].
          intros b0 o Hb0 _. destruct Hb0 as [Hb0|Hb0]; [left; exact Hb0|].
          right. unfold aoff in *. lia. }
      intros b0 j k0 q0 Hp. apply Hpp'. eapply Mem.perm_store_1; [exact Hst | exact Hp].
  Qed.

  Hypothesis inv_top_alloc: forall W m t c vs x,
      vbackend (S.VConstr t c vs) = kalloc ->
      (inv_top W m (S.VConstr t c vs) x <-> pool_at W m (S.VConstr t c vs) x).

  Hypothesis vbackend_clos: forall f vs, vbackend (S.VClos f vs) <> kalloc.

  Definition alloc_step (ab: block) (m m': mem) (n n': Z): Prop :=
    bump_at ab m n /\ bump_at ab m' n' /\ (1 <= n)%Z /\ (n <= n' <= pool_words)%Z /\
    Mem.unchanged_on (fun b ofs => b <> ab \/ (8 <= ofs < 8 * n)%Z) m m'.

  Lemma alloc_step_load: forall ab m m' n n' ch ofs w,
      alloc_step ab m m' n n' ->
      (8 <= ofs)%Z -> (ofs + size_chunk ch <= 8 * n)%Z ->
      Mem.load ch m ab ofs = Some w -> Mem.load ch m' ab ofs = Some w.
  Proof.
    intros ab m m' n n' ch ofs w Hst Hlo Hhi Hl.
    destruct Hst as (_ & _ & _ & _ & Hu).
    eapply Mem.load_unchanged_on; [exact Hu | | exact Hl].
    intros i Hi. cbv beta. right. lia.
  Qed.

  Lemma alloc_step_mfields: forall ab m m' n n' off xs i,
      alloc_step ab m m' n n' ->
      (1 <= off)%Z ->
      (off + Z.of_nat i + Z.of_nat (Datatypes.length xs) + 1 <= n)%Z ->
      (n <= pool_words)%Z ->
      LowerClightDefault.mfields m ab (Ptrofs.repr (8 * off)) i xs ->
      LowerClightDefault.mfields m' ab (Ptrofs.repr (8 * off)) i xs.
  Proof.
    intros ab m m' n n' off xs. revert off.
    induction xs as [|w xs IH]; intros off i Hst Hoff Hfit Hn Hmf;
      pool_bounds; [apply LowerClightDefault.mf_nil|].
    inversion Hmf as [|i0 w0 xs0 Hld Hmf0]; subst.
    simpl in Hfit.
    assert (Hso: (0 <= 8 * off <= Ptrofs.max_unsigned)%Z) by lia.
    assert (Hsi: (0 <= 8 * Z.of_nat (S i) <= Ptrofs.max_unsigned)%Z).
    { rewrite Nat2Z.inj_succ. lia. }
    assert (Hsum: (0 <= 8 * off + 8 * Z.of_nat (S i) <= Ptrofs.max_unsigned)%Z).
    { rewrite Nat2Z.inj_succ. lia. }
    assert (Hslot: LowerClightDefault.slot_at (Ptrofs.repr (8 * off)) (S i)
                   = (8 * off + 8 * Z.of_nat (S i))%Z).
    { unfold LowerClightDefault.slot_at.
      rewrite Ptrofs.add_unsigned.
      rewrite (Ptrofs.unsigned_repr (8 * off)) by lia.
      rewrite (Ptrofs.unsigned_repr (8 * Z.of_nat (S i))) by lia.
      apply Ptrofs.unsigned_repr. lia. }
    eapply LowerClightDefault.mf_cons.
    - rewrite Hslot. rewrite Hslot in Hld.
      eapply alloc_step_load; [exact Hst | lia | | exact Hld].
      assert (Hsz: size_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
      rewrite Hsz. rewrite Nat2Z.inj_succ in *. lia.
    - eapply IH; [exact Hst | exact Hoff | | exact Hn | exact Hmf0].
      rewrite Nat2Z.inj_succ in *. lia.
  Qed.

  Lemma pool_clauses: forall (W: world) m t c (vs: list S.value) x cb off (xs: list val) n,
      x = Vptr cb (Ptrofs.repr (8 * off)) ->
      W cb = Some kalloc ->
      (1 <= off)%Z ->
      (off + Z.of_nat (S (Datatypes.length vs)) <= n <= pool_words)%Z ->
      Mem.load Mptr m cb (LowerClightDefault.slot_at (Ptrofs.repr (8 * off)) 0)
        = Some (LowerClightDefault.tagval reg t c) ->
      LowerClightDefault.mfields m cb (Ptrofs.repr (8 * off)) 0 xs ->
      Datatypes.length xs = Datatypes.length vs ->
      (forall W2 m2, wlekW W m W2 m2 ->
         LowerClightCorrect.elim_hit reg ge uei_top t c (Datatypes.length vs) m2 x xs) /\
      (forall W2 m2, wlekW W m W2 m2 ->
         LowerClightCorrect.elim_miss reg ge uei_top t c m2 x).
  Proof.
    intros W m t c vs x cb off xs n Hx Hown Hoff Hn Htag Hmf Hlen. subst x.
    assert (Hmfk: forall W2 m2, wlekW W m W2 m2 ->
               LowerClightDefault.mfields m2 cb (Ptrofs.repr (8 * off)) 0 xs).
    { intros W2 m2 Hw. eapply alloc_mfields; [exact Hw | exact Hown | exact Hmf]. }
    split.
    - intros W2 m2 Hw.
      eapply LowerClightDefault.boxed_elim_hit;
        [ exact Hptr64 | exact tags_lt | apply uei_top_alloc
        | eapply alloc_load; [exact Hw | exact Hown | exact Htag]
        | apply (Hmfk _ _ Hw)
        | exact Hlen ].
    - intros W2 m2 Hw.
      eapply LowerClightDefault.boxed_elim_miss;
        [ exact Hptr64 | exact tags_lt | apply uei_top_alloc
        | eapply alloc_load; [exact Hw | exact Hown | exact Htag] ].
  Qed.

  Lemma nth_error_ext: forall A (l1 l2: list A),
      (forall k, nth_error l1 k = nth_error l2 k) -> l1 = l2.
  Proof.
    induction l1 as [|a l1 IH]; intros l2 H.
    - destruct l2 as [|b l2]; [reflexivity|]. specialize (H 0%nat). discriminate H.
    - destruct l2 as [|b l2]; [specialize (H 0%nat); discriminate H|].
      pose proof (H 0%nat) as H0. simpl in H0. injection H0 as ->.
      f_equal. apply IH. intros k. exact (H (S k)).
  Qed.

  Lemma elim_hit_words: forall t c m b ofs (xs ws: list val) n,
      (Z.of_nat n <= Int.max_signed)%Z ->
      LowerClightDefault.mfields m b ofs 0 xs ->
      Datatypes.length xs = n ->
      LowerClightCorrect.elim_hit reg ge uei_top t c n m (Vptr b ofs) ws ->
      ws = xs.
  Proof.
    intros t c m b ofs xs ws n Hb Hmf Hlen HIT.
    assert (Hlw: Datatypes.length ws = n)
      by (eapply LowerClightDefault.elim_hit_length;
          [apply uei_top_alloc | exact Hb | exact HIT]).
    apply nth_error_ext. intros k.
    destruct (nth_error ws k) as [w|] eqn:Ew.
    - assert (Hkn: (k < n)%nat)
        by (rewrite <- Hlw; apply nth_error_Some; rewrite Ew; discriminate).
      assert (Hkx: (k < Datatypes.length xs)%nat) by lia.
      destruct (nth_error xs k) as [u|] eqn:Ex;
        [| apply nth_error_None in Ex; lia].
      f_equal.
      assert (Hw: Mem.load Mptr m b (LowerClightDefault.slot_at ofs (S k)) = Some w).
      { eapply LowerClightDefault.elim_hit_field;
          [exact Hptr64 | apply uei_top_alloc | exact Hb | exact Hlw | exact HIT | exact Ew]. }
      pose proof (LowerClightDefault.mfields_nth m b ofs 0 xs k u Hmf Ex) as Hu.
      rewrite Nat.add_0_l in Hu. rewrite Hw in Hu. injection Hu as Hu. exact Hu.
    - apply nth_error_None in Ew.
      symmetry. apply nth_error_None. lia.
  Qed.

  Lemma bump_write: forall (W: world) cb m n k,
      chunk_ok cb W m ->
      bump_at cb m n ->
      (0 <= k)%Z -> (1 <= n)%Z -> (n + k <= pool_words)%Z ->
      exists m',
        Mem.store Mint64 m cb 0 (Vlong (Int64.repr (n + k))) = Some m' /\
        alloc_step cb m m' n (n + k) /\
        chunk_ok cb W m'.
  Proof.
    intros W cb m n k (Hown & Hperm & _) Hb Hk Hn1 Hnk.
    pool_bounds.
    assert (Hva: Mem.valid_access m Mint64 cb 0 Writable).
    { split.
      - intros o Ho. apply Hperm. simpl in Ho. lia.
      - simpl. apply Z.divide_0_r. }
    destruct (Mem.valid_access_store m Mint64 cb 0 (Vlong (Int64.repr (n + k))) Hva)
      as [m' Hst].
    assert (Hb': bump_at cb m' (n + k)).
    { unfold bump_at. rewrite (Mem.load_store_same _ _ _ _ _ _ Hst). reflexivity. }
    assert (Hun: Mem.unchanged_on (fun b o => b <> cb \/ (8 <= o < 8 * n)%Z) m m').
    { eapply Mem.store_unchanged_on; [exact Hst|].
      intros o Ho Hc. destruct Hc as [Hc|Hc]; [apply Hc; reflexivity|].
      simpl in Ho. lia. }
    assert (Hperm': Mem.range_perm m' cb 0 (8 * pool_words) Cur Writable).
    { intros o Ho. eapply Mem.perm_store_1; [exact Hst | apply Hperm; exact Ho]. }
    exists m'.
    split; [exact Hst|].
    split; [split; [exact Hb|split; [exact Hb'|split; [lia|split; [lia|exact Hun]]]]|].
    split; [exact Hown|]. split; [exact Hperm'|].
    exists (n + k)%Z. split; [exact Hb' | lia].
  Qed.

  Lemma alloc_step_extend: forall cb m m1 m2 n n',
      alloc_step cb m m1 n n' ->
      (1 <= n)%Z ->
      Mem.unchanged_on (fun b o => b <> cb \/ (o < 8 * n)%Z) m1 m2 ->
      alloc_step cb m m2 n n'.
  Proof.
    intros cb m m1 m2 n n' Hst Hn Hun.
    destruct Hst as (Hb & Hb1 & Hn1 & Hle & Hu).
    split; [exact Hb|].
    split.
    { unfold bump_at in *.
      eapply Mem.load_unchanged_on; [exact Hun | | exact Hb1].
      intros i Hi. cbv beta. right. simpl in Hi. lia. }
    split; [exact Hn1|]. split; [exact Hle|].
    eapply Mem.unchanged_on_trans; [exact Hu|].
    eapply Mem.unchanged_on_implies; [exact Hun|].
    intros b o Hb0 _. destruct Hb0 as [Hb0|Hb0]; [left; exact Hb0 | right; lia].
  Qed.

  Lemma add_long_eval: forall o le1 (m: mem) n j,
      le1 ! o = Some (Vlong (Int64.repr n)) ->
      (0 <= n <= Int64.max_unsigned)%Z -> (0 <= j <= Int64.max_unsigned)%Z ->
      eval_expr ge empty_env le1 m
        (Ebinop Oadd (Etempvar o tulong) (c_long j) tulong)
        (Vlong (Int64.repr (n + j))).
  Proof.
    intros o le1 m n j Ho Hn Hj. pool_bounds.
    assert (HIu: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
    eapply eval_Ebinop.
    - apply eval_Etempvar. exact Ho.
    - apply eval_Econst_long.
    - change (Some (Vlong (Int64.add (Int64.repr n) (Int64.repr j)))
              = Some (Vlong (Int64.repr (n + j)))).
      unfold Int64.add.
      rewrite (Int64.unsigned_repr n) by lia.
      rewrite (Int64.unsigned_repr j) by lia.
      reflexivity.
  Qed.

  Lemma alloc_step_other: forall ab m m' n n' cb ch ofs w,
      alloc_step ab m m' n n' -> cb <> ab ->
      Mem.load ch m cb ofs = Some w -> Mem.load ch m' cb ofs = Some w.
  Proof.
    intros ab m m' n n' cb ch ofs w Hst Hne Hl.
    destruct Hst as (_ & _ & _ & _ & Hu).
    eapply Mem.load_unchanged_on; [exact Hu | | exact Hl].
    intros i Hi. cbv beta. left. exact Hne.
  Qed.

  Lemma mfields_transport: forall m m' cb ofs i xs,
      (forall ch o w, Mem.load ch m cb o = Some w -> Mem.load ch m' cb o = Some w) ->
      LowerClightDefault.mfields m cb ofs i xs ->
      LowerClightDefault.mfields m' cb ofs i xs.
  Proof.
    intros m m' cb ofs i xs Hld Hmf.
    induction Hmf; [apply LowerClightDefault.mf_nil|].
    eapply LowerClightDefault.mf_cons; [apply Hld; eassumption | assumption].
  Qed.

  Lemma pool_step_parts: forall ab m m' n n' cb off (xs: list val) n0 t c k,
      alloc_step ab m m' n n' ->
      (1 <= off)%Z ->
      bump_at cb m n0 ->
      (off + Z.of_nat (S k) <= n0 <= pool_words)%Z ->
      Datatypes.length xs = k ->
      Mem.load Mptr m cb (LowerClightDefault.slot_at (Ptrofs.repr (8 * off)) 0)
        = Some (LowerClightDefault.tagval reg t c) ->
      LowerClightDefault.mfields m cb (Ptrofs.repr (8 * off)) 0 xs ->
      exists n1,
        bump_at cb m' n1 /\
        (off + Z.of_nat (S k) <= n1 <= pool_words)%Z /\
        Mem.load Mptr m' cb (LowerClightDefault.slot_at (Ptrofs.repr (8 * off)) 0)
          = Some (LowerClightDefault.tagval reg t c) /\
        LowerClightDefault.mfields m' cb (Ptrofs.repr (8 * off)) 0 xs.
  Proof.
    intros ab m m' n n' cb off xs n0 t c k Hst Hoff Hb0 Hn0 Hlen Htag Hmf.
    pool_bounds.
    assert (Hsz: size_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    assert (Hb8: (0 <= 8 * off <= Ptrofs.max_unsigned)%Z) by lia.
    assert (Hslot0: LowerClightDefault.slot_at (Ptrofs.repr (8 * off)) 0 = (8 * off)%Z).
    { unfold LowerClightDefault.slot_at.
      rewrite Ptrofs.add_unsigned.
      rewrite (Ptrofs.unsigned_repr (8 * off)) by lia.
      replace (8 * Z.of_nat 0)%Z with 0%Z by (simpl; lia).
      rewrite (Ptrofs.unsigned_repr 0) by lia.
      rewrite Z.add_0_r. apply Ptrofs.unsigned_repr. lia. }
    destruct (eq_block cb ab) as [Heq|Hne].
    - subst cb.
      assert (Hn0n: n0 = n).
      { destruct Hst as (Hbm & _ & Hlo1 & Hle & _).
        eapply bump_at_det with (m := m); [lia | lia | exact Hb0 | exact Hbm]. }
      subst n0.
      exists n'.
      split; [apply (proj1 (proj2 Hst))|].
      split; [destruct Hst as (_ & _ & _ & Hle & _); lia|].
      split.
      { rewrite Hslot0. rewrite Hslot0 in Htag.
        eapply alloc_step_load; [exact Hst | lia | rewrite Hsz; lia | exact Htag]. }
      eapply alloc_step_mfields; [exact Hst | exact Hoff | | | exact Hmf]; simpl; lia.
    - exists n0.
      split; [eapply alloc_step_other; [exact Hst | exact Hne | exact Hb0]|].
      split; [exact Hn0|].
      split; [eapply alloc_step_other; [exact Hst | exact Hne | exact Htag]|].
      eapply mfields_transport; [|exact Hmf].
      intros ch o w Hl. eapply alloc_step_other; [exact Hst | exact Hne | exact Hl].
  Qed.

  Lemma room_test: forall o le1 (m: mem) n j,
      le1 ! o = Some (Vlong (Int64.repr n)) ->
      (0 <= n <= pool_words)%Z -> (0 <= j <= pool_words)%Z ->
      eval_expr ge empty_env le1 m
        (Ebinop Ole (Ebinop Oadd (Etempvar o tulong) (c_long j) tulong)
           (c_long pool_words) tint)
        (Val.of_bool (n + j <=? pool_words)%Z).
  Proof.
    intros o le1 m n j Ho Hn Hj. pool_bounds.
    assert (HIu: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
    eapply eval_Ebinop.
    - apply add_long_eval; [exact Ho | lia | lia].
    - apply eval_Econst_long.
    - change (Some (Val.of_bool (Int64.cmpu Cle (Int64.repr (n + j))
                                  (Int64.repr pool_words)))
              = Some (Val.of_bool (n + j <=? pool_words)%Z)).
      unfold Int64.cmpu, Int64.ltu.
      rewrite !Int64.unsigned_repr by lia.
      destruct (n + j <=? pool_words)%Z eqn:E.
      + apply Z.leb_le in E. destruct (zlt pool_words (n + j)); [lia | reflexivity].
      + apply Z.leb_gt in E. destruct (zlt pool_words (n + j)); [reflexivity | lia].
  Qed.

  Definition alloc_body (a o p: ident) (k: nat) (t: S.typename) (c: S.cname)
    (exs: list expr): statement :=
    Ssequence (Sset o (uslot a 0))
      (Ssequence (Sassign (uslot a 0)
                    (Ebinop Oadd (Etempvar o tulong) (c_long (Z.of_nat (S k))) tulong))
         (Ssequence (Sset p (Ebinop Oadd (Etempvar a (Tpointer tvalp noattr))
                               (Etempvar o tulong) (Tpointer tvalp noattr)))
            (Ssequence (Sassign (slot p 0) (c_long (Z.of_nat (tag reg t c))))
                       (store_fields p 0 exs)))).

  Lemma alloc_in_chunk:
    forall (W: world) cb m n exs xs t c le a o p,
      chunk_ok cb W m ->
      bump_at cb m n ->
      (1 <= n)%Z ->
      (n + Z.of_nat (S (Datatypes.length exs)) <= pool_words)%Z ->
      le ! a = Some (Vptr cb Ptrofs.zero) ->
      a <> o -> a <> p -> o <> p ->
      Forall2 (fun e x => typeof e = tvalp /\
                 forall m2, eval_expr ge empty_env
                   (PTree.set p (Vptr cb (Ptrofs.repr (8 * n)))
                      (PTree.set o (Vlong (Int64.repr n)) le)) m2 e x) exs xs ->
      Forall (fun x => val_casted x tvalp) xs ->
      exists m',
        Clight2.exec_stmt ge empty_env le m
          (alloc_body a o p (Datatypes.length exs) t c exs) E0
          (PTree.set p (Vptr cb (Ptrofs.repr (8 * n)))
             (PTree.set o (Vlong (Int64.repr n)) le)) m' Out_normal /\
        alloc_step cb m m' n (n + Z.of_nat (S (Datatypes.length exs))) /\
        chunk_ok cb W m' /\
        Mem.load Mptr m' cb (LowerClightDefault.slot_at (Ptrofs.repr (8 * n)) 0)
          = Some (LowerClightDefault.tagval reg t c) /\
        LowerClightDefault.mfields m' cb (Ptrofs.repr (8 * n)) 0 xs.
  Proof.
    intros W cb m n exs xs t c le a o p Hck Hb Hn1 Hfit Hla Hao Hap Hop Hargs Hcast.
    pool_bounds.
    set (k := Datatypes.length exs) in *.
    set (le1 := PTree.set o (Vlong (Int64.repr n)) le) in *.
    set (le2 := PTree.set p (Vptr cb (Ptrofs.repr (8 * n))) le1) in *.
    assert (Hsz: size_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    assert (Hla1: le1 ! a = Some (Vptr cb Ptrofs.zero))
      by (unfold le1; rewrite PTree.gso by congruence; exact Hla).
    assert (Hlo1: le1 ! o = Some (Vlong (Int64.repr n))) by (unfold le1; apply PTree.gss).
    assert (Hlp2: le2 ! p = Some (Vptr cb (Ptrofs.repr (8 * n)))) by (unfold le2; apply PTree.gss).
    assert (Hz0: Ptrofs.unsigned Ptrofs.zero = 0%Z) by reflexivity.
    assert (Hex1: Clight2.exec_stmt ge empty_env le m (Sset o (uslot a 0)) E0 le1 m Out_normal).
    { apply exec_Sset. eapply uslot_read; [exact Hla | rewrite Hz0; exact Hb]. }
    destruct (bump_write W cb m n (Z.of_nat (S k)) Hck Hb ltac:(lia) Hn1 Hfit)
      as (m1 & Hst1 & Hstep1 & Hck1).
    assert (Hex2: Clight2.exec_stmt ge empty_env le1 m
                    (Sassign (uslot a 0)
                       (Ebinop Oadd (Etempvar o tulong) (c_long (Z.of_nat (S k))) tulong))
                    E0 le1 m1 Out_normal).
    { eapply uslot_write; [exact Hla1 | reflexivity | | rewrite Hz0; exact Hst1].
      apply add_long_eval; [exact Hlo1 | lia | lia]. }
    assert (Hex3: Clight2.exec_stmt ge empty_env le1 m1
                    (Sset p (Ebinop Oadd (Etempvar a (Tpointer tvalp noattr))
                               (Etempvar o tulong) (Tpointer tvalp noattr)))
                    E0 le2 m1 Out_normal).
    { apply exec_Sset. apply add_words_eval; [exact Hla1 | exact Hlo1 | lia]. }
    destruct Hck1 as (Hown1 & Hperm1 & _).
    destruct (store_tag_pool p cb n le2 m1 t c Hlp2 ltac:(lia) ltac:(lia)
                ltac:(intros i Hi; apply Hperm1; lia))
      as (m2 & Hex4 & Htag2 & Hun4 & Hpp4).
    assert (Hperm2: Mem.range_perm m2 cb 0 (8 * pool_words) Cur Writable).
    { intros i Hi. apply Hpp4. apply Hperm1. exact Hi. }
    destruct (store_fields_pool exs xs p cb n le2 Hlp2 ltac:(lia) Hargs Hcast 0 m2
                ltac:(simpl; lia)
                ltac:(intros i Hi; apply Hperm2; unfold aoff in Hi; lia))
      as (m' & Hex5 & Hmf' & Hun5 & Hpp5).
    exists m'.
    assert (Hstep2: alloc_step cb m m2 n (n + Z.of_nat (S k))).
    { eapply alloc_step_extend; [exact Hstep1 | lia |].
      eapply Mem.unchanged_on_implies; [exact Hun4|].
      intros b0 i Hb0 _. destruct Hb0 as [Hb0|Hb0]; [left; exact Hb0 | right; left; lia]. }
    assert (Hstep': alloc_step cb m m' n (n + Z.of_nat (S k))).
    { eapply alloc_step_extend; [exact Hstep2 | lia |].
      eapply Mem.unchanged_on_implies; [exact Hun5|].
      intros b0 i Hb0 _. destruct Hb0 as [Hb0|Hb0]; [left; exact Hb0|].
      right. unfold aoff. lia. }
    split.
    { unfold alloc_body.
      eapply LowerClightCorrect.exec_Sseq_E0; [exact Hex1|].
      eapply LowerClightCorrect.exec_Sseq_E0; [exact Hex2|].
      eapply LowerClightCorrect.exec_Sseq_E0; [exact Hex3|].
      eapply LowerClightCorrect.exec_Sseq_E0; [exact Hex4 | exact Hex5]. }
    split; [exact Hstep'|].
    assert (Hperm': Mem.range_perm m' cb 0 (8 * pool_words) Cur Writable).
    { intros i Hi. apply Hpp5. apply Hperm2. exact Hi. }
    split.
    { split; [exact Hown1|]. split; [exact Hperm'|].
      exists (n + Z.of_nat (S k))%Z.
      split; [apply (proj1 (proj2 Hstep')) | lia]. }
    split; [|exact Hmf'].
    assert (Hslot0: LowerClightDefault.slot_at (Ptrofs.repr (8 * n)) 0 = (8 * n)%Z)
      by (apply slot_at_pool0; lia).
    rewrite Hslot0. rewrite Hslot0 in Htag2.
    eapply Mem.load_unchanged_on; [exact Hun5 | | exact Htag2].
    intros i Hi. cbv beta. right. rewrite Hsz in Hi. unfold aoff. lia.
  Qed.

  Lemma make_chunk: forall (W: world) m le r,
      (forall b, W b <> None -> Plt b (Mem.nextblock m)) ->
      exists cb m1,
        Clight2.exec_stmt ge empty_env le m
          (Scall (Some r) (Evar _malloc ty_malloc)
             [Esizeof (Tarray tvalp pool_words noattr) tulong])
          E0 (PTree.set r (Vptr cb Ptrofs.zero) le) m1 Out_normal /\
        W cb = None /\
        Mem.range_perm m1 cb 0 (8 * pool_words) Cur Writable /\
        Mem.unchanged_on (fun b0 _ => b0 <> cb) m m1 /\
        Plt cb (Mem.nextblock m1).
  Proof.
    intros W m le r Hwf. pool_bounds.
    destruct (LowerClightDefault.exec_malloc ge Hptr64 malloc_link
                le m r (Tarray tvalp pool_words noattr))
      as (cb & m1 & Hexec & Hincr & Hfresh & Hperm & Hun & Hval).
    assert (Hszt: sizeof ge (Tarray tvalp pool_words noattr) = (8 * pool_words)%Z).
    { change (sizeof ge tvalp * Z.max 0 pool_words = 8 * pool_words)%Z.
      rewrite (LowerClightCorrect.sizeof_tvalp ge Hptr64), Z.max_r by lia. reflexivity. }
    rewrite Hszt, (Ptrofs.unsigned_repr (8 * pool_words)) in Hperm by lia.
    exists cb, m1.
    split; [exact Hexec|].
    split.
    { destruct (W cb) eqn:E; [|reflexivity].
      exfalso. pose proof (Hwf cb ltac:(congruence)) as Hlt. unfold Plt, Ple in *. lia. }
    split.
    { intros i Hi. eapply Mem.perm_implies; [apply Hperm; lia | constructor]. }
    split; [exact Hun | exact Hval].
  Qed.

  Definition new_chunk_step (cb: block) (m m': mem): Prop :=
    Mem.unchanged_on (fun b _ => b <> pg /\ b <> cb) m m'.

  Lemma init_chunk: forall cb m1 le a,
      cb <> pg ->
      Mem.range_perm m1 cb 0 (8 * pool_words) Cur Writable ->
      Mem.range_perm m1 pg 0 8 Cur Writable ->
      le ! a = Some (Vptr cb Ptrofs.zero) ->
      exists m3,
        Clight2.exec_stmt ge empty_env le m1
          (Ssequence (Sassign (uslot a 0) (c_long 1))
                     (Sassign (Evar pool_id tvalp) (Etempvar a tvalp)))
          E0 le m3 Out_normal /\
        bump_at cb m3 1 /\
        Mem.range_perm m3 cb 0 (8 * pool_words) Cur Writable /\
        Mem.range_perm m3 pg 0 8 Cur Writable /\
        Mem.load Mptr m3 pg 0 = Some (Vptr cb Ptrofs.zero) /\
        new_chunk_step cb m1 m3.
  Proof.
    intros cb m1 le a Hne Hpc Hpa Hla. pool_bounds.
    assert (Hsz: size_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    assert (Hal: align_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    assert (Hva1: Mem.valid_access m1 Mint64 cb 0 Writable).
    { split; [intros i Hi; apply Hpc; simpl in Hi; lia | simpl; apply Z.divide_0_r]. }
    destruct (Mem.valid_access_store m1 Mint64 cb 0 (Vlong (Int64.repr 1)) Hva1) as [m2 Hst1].
    assert (Hpc2: Mem.range_perm m2 cb 0 (8 * pool_words) Cur Writable)
      by (intros i Hi; eapply Mem.perm_store_1; [exact Hst1 | apply Hpc; exact Hi]).
    assert (Hpa2: Mem.range_perm m2 pg 0 8 Cur Writable)
      by (intros i Hi; eapply Mem.perm_store_1; [exact Hst1 | apply Hpa; exact Hi]).
    assert (Hva2: Mem.valid_access m2 Mptr pg 0 Writable).
    { split; [intros i Hi; apply Hpa2; rewrite Hsz in Hi; lia
             | rewrite Hal; apply Z.divide_0_r]. }
    destruct (Mem.valid_access_store m2 Mptr pg 0 (Vptr cb Ptrofs.zero) Hva2) as [m3 Hst2].
    exists m3.
    assert (Hex1: Clight2.exec_stmt ge empty_env le m1
                    (Sassign (uslot a 0) (c_long 1)) E0 le m2 Out_normal).
    { eapply uslot_write; [exact Hla | reflexivity | apply eval_Econst_long |].
      change (Ptrofs.unsigned Ptrofs.zero) with 0%Z. exact Hst1. }
    assert (Hex2: Clight2.exec_stmt ge empty_env le m2
                    (Sassign (Evar pool_id tvalp) (Etempvar a tvalp)) E0 le m3 Out_normal).
    { eapply exec_Sassign.
      - eapply eval_Evar_global; [apply PTree.gempty | exact pool_sym].
      - apply eval_Etempvar. exact Hla.
      - simpl. apply cast_val_casted. apply val_casted_ptr_ptr.
      - eapply assign_loc_value; [reflexivity|].
        unfold Mem.storev. change (Ptrofs.unsigned Ptrofs.zero) with 0%Z. exact Hst2. }
    split; [eapply LowerClightCorrect.exec_Sseq_E0; [exact Hex1 | exact Hex2]|].
    split.
    { unfold bump_at.
      erewrite (Mem.load_store_other _ _ _ _ _ _ Hst2) by (left; exact Hne).
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1). reflexivity. }
    split.
    { intros i Hi. eapply Mem.perm_store_1; [exact Hst2 | apply Hpc2; exact Hi]. }
    split.
    { intros i Hi. eapply Mem.perm_store_1; [exact Hst2 | apply Hpa2; exact Hi]. }
    split.
    { rewrite (Mem.load_store_same _ _ _ _ _ _ Hst2). reflexivity. }
    unfold new_chunk_step.
    eapply Mem.unchanged_on_trans.
    - eapply Mem.store_unchanged_on; [exact Hst1|].
      intros i Hi [_ Hc]. apply Hc. reflexivity.
    - eapply Mem.store_unchanged_on; [exact Hst2|].
      intros i Hi [Hc _]. apply Hc. reflexivity.
  Qed.

  Lemma new_chunk_load: forall cb m m' cb0 ch ofs w,
      new_chunk_step cb m m' -> cb0 <> pg -> cb0 <> cb ->
      Mem.load ch m cb0 ofs = Some w -> Mem.load ch m' cb0 ofs = Some w.
  Proof.
    intros cb m m' cb0 ch ofs w Hst Hag Hcb Hl.
    eapply Mem.load_unchanged_on; [exact Hst | | exact Hl].
    intros i Hi. cbv beta. split; assumption.
  Qed.

  Lemma new_chunk_wpres: forall (W W': world) cb m m',
      W pg = Some kalloc ->
      W cb = None ->
      wext W W' ->
      new_chunk_step cb m m' ->
      LowerClightCorrect.wpres reg fenv ge uei_top uai backend vbackend inv_top W m W' m'.
  Proof.
    intros W W' cb m m' Hag Hcb Hx Hst.
    eapply LowerClightCorrect.wpres_step with (k := kalloc).
    - exact backend_dec.
    - exact Hx.
    - intros k0 Hk0. split; [exact Hx|].
      eapply Mem.unchanged_on_implies; [exact Hst|].
      intros b ofs Hb _. split.
      + intro Hc. subst b. rewrite Hag in Hb. congruence.
      + intro Hc. subst b. rewrite Hcb in Hb. discriminate.
    - intros t c vs x ws Hvb Hinv0 Hhit0 _.
      assert (Hin: pool_at W m (S.VConstr t c vs) x).
      { apply (inv_top_alloc W m t c vs x Hvb).
        apply Hinv0. apply LowerClightCorrect.wlek_nil. }
      destruct Hin as (cb0 & off & xs & n0 & Hx0 & Hcb0 & Hag0 & Hoff & Hb0 & Hn0 & Htag & Hmf & Hlen).
      pool_bounds.
      assert (Hne: cb0 <> cb) by (intro Hc; subst cb0; rewrite Hcb in Hcb0; discriminate).
      destruct (pool_clauses W m t c vs _ cb0 off xs n0 Hx0 Hcb0 Hoff Hn0 Htag Hmf Hlen)
        as (Hhitm & _).
      assert (Hws: ws = xs).
      { eapply elim_hit_words with (n := Datatypes.length vs);
          [ lia | exact Hmf | exact Hlen
          | rewrite <- Hx0;
            apply (Hhit0 W m (LowerClightCorrect.wlek_nil backend kalloc W m)) ]. }
      subst ws.
      assert (Hb0': bump_at cb0 m' n0)
        by (eapply new_chunk_load; [exact Hst | exact Hag0 | exact Hne | exact Hb0]).
      assert (Htag': Mem.load Mptr m' cb0 (LowerClightDefault.slot_at (Ptrofs.repr (8 * off)) 0)
                     = Some (LowerClightDefault.tagval reg t c))
        by (eapply new_chunk_load; [exact Hst | exact Hag0 | exact Hne | exact Htag]).
      assert (Hmf': LowerClightDefault.mfields m' cb0 (Ptrofs.repr (8 * off)) 0 xs).
      { eapply mfields_transport; [|exact Hmf].
        intros ch j w Hl. eapply new_chunk_load; [exact Hst | exact Hag0 | exact Hne | exact Hl]. }
      assert (Hcb0': W' cb0 = Some kalloc) by (apply Hx; exact Hcb0).
      assert (Hin': pool_at W' m' (S.VConstr t c vs) x).
      { exists cb0, off, xs, n0.
        split; [exact Hx0|]. split; [exact Hcb0'|]. split; [exact Hag0|]. split; [exact Hoff|].
        split; [exact Hb0'|]. split; [exact Hn0|]. split; [exact Htag'|].
        split; [exact Hmf' | exact Hlen]. }
      destruct (pool_clauses W' m' t c vs _ cb0 off xs n0 Hx0 Hcb0' Hoff Hn0 Htag' Hmf' Hlen)
        as (Hhit' & Hmiss').
      split; [| split; [exact Hhit' | exact Hmiss']].
      intros W2 m2 Hw. apply (inv_top_alloc W2 m2 t c vs x Hvb).
      eapply pool_at_wlek; [exact Hin' | exact Hw].
    - intros f vs x ws Hvb. exfalso. exact (vbackend_clos f vs Hvb).
  Qed.

  Fixpoint eval_args (exs: list expr): mon (statement * list expr) :=
    match exs with
    | [] => ret (Sskip, [])
    | e :: rest =>
        q <- gensym tvalp ;;
        '(s, qs) <- eval_args rest ;;
        ret (Ssequence (Sset q e) s, Etempvar q tvalp :: qs)
    end.

  Lemma eval_args_correct: forall exs xs g s qs g' le m,
      mon_ok (eval_args exs g) (s, qs) g' ->
      Forall2 (fun e x => typeof e = tvalp /\
                 forall le2, LowerClightCorrect.le_incr (gen_next g) le le2 ->
                             eval_expr ge empty_env le2 m e x) exs xs ->
      exists le',
        Clight2.exec_stmt ge empty_env le m s E0 le' m Out_normal /\
        LowerClightCorrect.le_incr (gen_next g) le le' /\
        Forall2 (fun e x => typeof e = tvalp /\
                   forall le2 m2, LowerClightCorrect.le_incr (gen_next g') le' le2 ->
                                  eval_expr ge empty_env le2 m2 e x) qs xs.
  Proof.
    induction exs as [|e exs IH]; intros xs g s qs g' le m Hmon HF.
    - apply ret_inv in Hmon as [Hr Hg]. injection Hr as Hs Hqs. subst s qs g'.
      inversion HF; subst.
      exists le. split; [apply exec_Sskip|].
      split; [apply LowerClightCorrect.le_incr_refl | constructor].
    - apply bind_inv in Hmon as (q & g1 & Hgen & Hmon).
      apply gensym_inv in Hgen as [Hq Hg1]. subst q g1.
      apply bind_inv in Hmon as ([s1 qs1] & g2 & Hrec & Hmon).
      apply ret_inv in Hmon as [Hr Hg']. injection Hr as Hs Hqs. subst s qs g'.
      inversion HF as [|e0 x0 exs0 xs0 [Htye Hev] HF0]; subst.
      pose proof (mon_ok_incr _ _ _ Hrec) as Hple. simpl in Hple.
      set (le1 := PTree.set (gen_next g) x0 le) in *.
      assert (Hex1: Clight2.exec_stmt ge empty_env le m
                      (Sset (gen_next g) e) E0 le1 m Out_normal).
      { apply exec_Sset. apply Hev, LowerClightCorrect.le_incr_refl. }
      assert (Hfr1: LowerClightCorrect.le_incr (gen_next g) le le1).
      { intros jj Hjj. unfold le1. rewrite PTree.gso; [reflexivity|].
        intro Hc. subst jj. exact (Plt_strict _ Hjj). }
      assert (HF1: Forall2 (fun e1 x1 => typeof e1 = tvalp /\
                     forall le2,
                       LowerClightCorrect.le_incr (Pos.succ (gen_next g)) le1 le2 ->
                       eval_expr ge empty_env le2 m e1 x1) exs xs0).
      { eapply Forall2_impl; [|exact HF0].
        intros e1 x1 [Hty1 Hev1]. split; [exact Hty1|].
        intros le2 Hle2. apply Hev1.
        intros jj Hjj. rewrite Hle2 by (unfold Plt in *; lia).
        apply Hfr1. exact Hjj. }
      destruct (IH xs0 _ s1 qs1 g2 le1 m Hrec HF1) as (le' & Hex' & Hfr' & HFq).
      simpl in Hfr'.
      exists le'.
      split; [eapply LowerClightCorrect.exec_Sseq_E0; [exact Hex1 | exact Hex']|].
      split.
      { intros jj Hjj. rewrite Hfr' by (unfold Plt in *; lia). apply Hfr1. exact Hjj. }
      constructor.
      + split; [reflexivity|]. intros le2 m2 Hle2.
        apply eval_Etempvar. rewrite Hle2 by (unfold Plt, Ple in *; lia).
        rewrite Hfr' by (unfold Plt in *; lia).
        unfold le1. apply PTree.gss.
      + eapply Forall2_impl; [|exact HFq].
        intros e1 x1 [Hty1 Hev1]. split; [exact Hty1|].
        intros le2 m2 Hle2. apply Hev1. exact Hle2.
  Qed.

  Lemma bool_val_of_bool: forall b (m: mem), bool_val (Val.of_bool b) tint m = Some b.
  Proof. intros [] m; reflexivity. Qed.

  Definition chunk_select (a o: ident) (j: Z): statement :=
    Ssequence (Sset a (Evar pool_id tvalp))
      (Ssequence (Sset o (uslot a 0))
         (Sifthenelse (Ebinop Ole (Ebinop Oadd (Etempvar o tulong) (c_long j) tulong)
                         (c_long pool_words) tint)
            Sskip
            (Ssequence (Scall (Some a) (Evar _malloc ty_malloc)
                          [Esizeof (Tarray tvalp pool_words noattr) tulong])
               (Ssequence (Sassign (uslot a 0) (c_long 1))
                          (Sassign (Evar pool_id tvalp) (Etempvar a tvalp)))))).

  Lemma chunk_select_correct: forall (W: world) m le a o j,
      pool_state W m ->
      (forall b, W b <> None -> Plt b (Mem.nextblock m)) ->
      (0 <= j)%Z -> (j + 1 <= pool_words)%Z ->
      a <> o ->
      exists cb n le' W' m',
        Clight2.exec_stmt ge empty_env le m (chunk_select a o j) E0 le' m' Out_normal /\
        le' ! a = Some (Vptr cb Ptrofs.zero) /\
        (forall q, q <> a -> q <> o -> le' ! q = le ! q) /\
        wext W W' /\
        LowerClightCorrect.wpres reg fenv ge uei_top uai backend vbackend inv_top W m W' m' /\
        pool_state W' m' /\
        (forall b, W' b <> None -> Plt b (Mem.nextblock m')) /\
        chunk_ok cb W' m' /\ cb <> pg /\
        Mem.load Mptr m' pg 0 = Some (Vptr cb Ptrofs.zero) /\
        bump_at cb m' n /\ (1 <= n)%Z /\ (n + j <= pool_words)%Z.
  Proof.
    intros W m le a o j Hst Hwf Hj0 Hj1 Hao. pool_bounds.
    pose proof Hst as (Hagown & Hagperm & cb0 & Hld0 & Hne0 & Hck0).
    pose proof Hck0 as (Hown0 & Hperm0 & n0 & Hb0 & Hn0).
    set (le1 := PTree.set a (Vptr cb0 Ptrofs.zero) le) in *.
    set (le2 := PTree.set o (Vlong (Int64.repr n0)) le1) in *.
    assert (Hla1: le1 ! a = Some (Vptr cb0 Ptrofs.zero)) by (unfold le1; apply PTree.gss).
    assert (Hla2: le2 ! a = Some (Vptr cb0 Ptrofs.zero))
      by (unfold le2; rewrite PTree.gso by congruence; exact Hla1).
    assert (Hlo2: le2 ! o = Some (Vlong (Int64.repr n0))) by (unfold le2; apply PTree.gss).
    assert (Hfr2: forall q, q <> a -> q <> o -> le2 ! q = le ! q).
    { intros q Hqa Hqo. unfold le2. rewrite PTree.gso by congruence.
      unfold le1. rewrite PTree.gso by congruence. reflexivity. }
    assert (Hex1: Clight2.exec_stmt ge empty_env le m (Sset a (Evar pool_id tvalp))
                    E0 le1 m Out_normal).
    { apply exec_Sset. eapply eval_Elvalue.
      - eapply eval_Evar_global; [apply PTree.gempty | exact pool_sym].
      - eapply deref_loc_value; [reflexivity|].
        unfold Mem.loadv. change (Ptrofs.unsigned Ptrofs.zero) with 0%Z. exact Hld0. }
    assert (Hex2: Clight2.exec_stmt ge empty_env le1 m (Sset o (uslot a 0))
                    E0 le2 m Out_normal).
    { apply exec_Sset. eapply uslot_read;
        [exact Hla1 | change (Ptrofs.unsigned Ptrofs.zero) with 0%Z; exact Hb0]. }
    destruct (n0 + j <=? pool_words)%Z eqn:Etest.
    - assert (EtestZ: (n0 + j <= pool_words)%Z) by (apply Z.leb_le; exact Etest).
      exists cb0, n0, le2, W, m.
      split.
      { unfold chunk_select.
        eapply LowerClightCorrect.exec_Sseq_E0; [exact Hex1|].
        eapply LowerClightCorrect.exec_Sseq_E0; [exact Hex2|].
        eapply exec_Sifthenelse.
        - apply room_test; [exact Hlo2 | lia | lia].
        - rewrite Etest. apply bool_val_of_bool.
        - apply exec_Sskip. }
      split; [exact Hla2|]. split; [exact Hfr2|].
      split; [exact (fun b k H => H)|].
      split; [apply LowerClightCorrect.wpres_nil|].
      split; [exact Hst|]. split; [exact Hwf|].
      split; [exact Hck0|]. split; [exact Hne0|]. split; [exact Hld0|].
      split; [exact Hb0|]. split; [lia | lia].
    - assert (EtestZ: (pool_words < n0 + j)%Z) by (apply Z.leb_gt; exact Etest).
      destruct (make_chunk W m le2 a Hwf) as (cb1 & m1 & Hexm & Hfresh & Hpc1 & Hunm & Hval1).
      assert (Hne1: cb1 <> pg) by (intro Hc; subst cb1; rewrite Hagown in Hfresh; discriminate).
      set (le3 := PTree.set a (Vptr cb1 Ptrofs.zero) le2) in *.
      assert (Hla3: le3 ! a = Some (Vptr cb1 Ptrofs.zero)) by (unfold le3; apply PTree.gss).
      assert (Hpa1: Mem.range_perm m1 pg 0 8 Cur Writable).
      { intros i Hi. eapply Mem.perm_unchanged_on;
          [exact Hunm | cbv beta; intro Hc; apply Hne1; exact (eq_sym Hc)
          | apply Hagperm; exact Hi]. }
      destruct (init_chunk cb1 m1 le3 a Hne1 Hpc1 Hpa1 Hla3)
        as (m3 & Hexi & Hb1 & Hpc3 & Hpa3 & Hld3 & Hncs).
      set (W' := fun b => if eq_block b cb1 then Some kalloc else W b) in *.
      assert (Hwext: wext W W').
      { intros b k Hb. unfold W'. destruct (eq_block b cb1); [congruence | exact Hb]. }
      assert (HW'cb1: W' cb1 = Some kalloc)
        by (unfold W'; destruct (eq_block cb1 cb1); congruence).
      assert (Hncs': new_chunk_step cb1 m m3).
      { unfold new_chunk_step. eapply Mem.unchanged_on_trans; [| exact Hncs].
        eapply Mem.unchanged_on_implies; [exact Hunm|].
        intros b i [_ Hb] _. exact Hb. }
      exists cb1, 1%Z, le3, W', m3.
      split.
      { unfold chunk_select.
        eapply LowerClightCorrect.exec_Sseq_E0; [exact Hex1|].
        eapply LowerClightCorrect.exec_Sseq_E0; [exact Hex2|].
        eapply exec_Sifthenelse.
        - apply room_test; [exact Hlo2 | lia | lia].
        - rewrite Etest. apply bool_val_of_bool.
        - eapply LowerClightCorrect.exec_Sseq_E0; [exact Hexm | exact Hexi]. }
      split; [exact Hla3|].
      split.
      { intros q Hqa Hqo. unfold le3. rewrite PTree.gso by congruence. apply Hfr2; assumption. }
      split; [exact Hwext|].
      split.
      { eapply new_chunk_wpres; [exact Hagown | exact Hfresh | exact Hwext | exact Hncs']. }
      assert (Hnb: Ple (Mem.nextblock m) (Mem.nextblock m3)).
      { eapply Ple_trans; [apply (Mem.unchanged_on_nextblock _ _ _ Hunm)
                          | apply (Mem.unchanged_on_nextblock _ _ _ Hncs)]. }
      assert (Hval3: Plt cb1 (Mem.nextblock m3)).
      { eapply Plt_Ple_trans;
          [exact Hval1 | apply (Mem.unchanged_on_nextblock _ _ _ Hncs)]. }
      assert (Hck1: chunk_ok cb1 W' m3).
      { split; [exact HW'cb1|]. split; [exact Hpc3|].
        exists 1%Z. split; [exact Hb1 | lia]. }
      split.
      { split; [apply Hwext; exact Hagown|]. split; [exact Hpa3|].
        exists cb1. split; [exact Hld3|]. split; [exact Hne1 | exact Hck1]. }
      split.
      { intros b Hb. unfold W' in Hb. destruct (eq_block b cb1).
        - subst b. exact Hval3.
        - eapply Plt_Ple_trans; [apply Hwf; exact Hb | exact Hnb]. }
      split; [exact Hck1|]. split; [exact Hne1|]. split; [exact Hld3|].
      split; [exact Hb1|]. split; [lia | lia].
  Qed.

  Lemma alloc_step_wpres: forall (ab: block) W m m' n n',
      W ab = Some kalloc ->
      alloc_step ab m m' n n' ->
      LowerClightCorrect.wpres reg fenv ge uei_top uai backend vbackend inv_top W m W m'.
  Proof.
    intros ab W m m' n n' Hown Hst.
    eapply LowerClightCorrect.wpres_step with (k := kalloc).
    - exact backend_dec.
    - exact (fun b k H => H).
    - intros k0 Hk0. split; [exact (fun b k H => H)|].
      destruct Hst as (_ & _ & _ & _ & Hu).
      eapply Mem.unchanged_on_implies; [exact Hu|].
      intros b ofs Hb _. left. intro Hc. subst b. congruence.
    - intros t c vs x ws Hvb Hinv0 Hhit0 _.
      assert (Hin: pool_at W m (S.VConstr t c vs) x).
      { apply (inv_top_alloc W m t c vs x Hvb).
        apply Hinv0. apply LowerClightCorrect.wlek_nil. }
      destruct Hin as (cb & off & xs & n0 & Hx & Hcb & Hag & Hoff & Hb0 & Hn0 & Htag & Hmf & Hlen).
      pool_bounds.
      destruct (pool_clauses W m t c vs _ cb off xs n0 Hx Hcb Hoff Hn0 Htag Hmf Hlen)
        as (Hhitm & _).
      assert (Hws: ws = xs).
      { eapply elim_hit_words with (n := Datatypes.length vs);
          [ lia | exact Hmf | exact Hlen
          | rewrite <- Hx; apply (Hhit0 W m (LowerClightCorrect.wlek_nil backend kalloc W m)) ]. }
      subst ws.
      destruct (pool_step_parts ab m m' n n' cb off xs n0 t c (Datatypes.length vs)
                  Hst Hoff Hb0 Hn0 Hlen Htag Hmf)
        as (n1 & Hb1 & Hn1 & Htag' & Hmf').
      assert (Hin': pool_at W m' (S.VConstr t c vs) x).
      { exists cb, off, xs, n1.
        split; [exact Hx|]. split; [exact Hcb|]. split; [exact Hag|]. split; [exact Hoff|].
        split; [exact Hb1|]. split; [exact Hn1|]. split; [exact Htag'|].
        split; [exact Hmf' | exact Hlen]. }
      destruct (pool_clauses W m' t c vs _ cb off xs n1 Hx Hcb Hoff Hn1 Htag' Hmf' Hlen)
        as (Hhit' & Hmiss').
      split; [| split; [exact Hhit' | exact Hmiss']].
      intros W2 m2 Hw. apply (inv_top_alloc W2 m2 t c vs x Hvb).
      eapply pool_at_wlek; [exact Hin' | exact Hw].
    - intros f vs x ws Hvb. exfalso. exact (vbackend_clos f vs Hvb).
  Qed.

  Definition alloc_ok (t: S.typename) (c: S.cname) (vs: list S.value): Prop :=
    (Z.of_nat (S (Datatypes.length vs)) + 1 <= pool_words)%Z.

  Definition uci (t: S.typename) (c: S.cname): constr_impl :=
    fun exs =>
      '(sargs, qs) <- eval_args exs ;;
      a <- gensym tvalp ;;
      o <- gensym tulong ;;
      p <- gensym tvalp ;;
      ret (Ssequence sargs
             (Ssequence (chunk_select a o (Z.of_nat (S (Datatypes.length exs))))
                        (alloc_body a o p (Datatypes.length exs) t c qs)),
           Etempvar p tvalp).

  Lemma uci_correct:
    forall t c exs g s re g',
      mon_ok (uci t c exs g) (s, re) g' ->
      (Z.of_nat (Datatypes.length exs) <= Int.max_signed)%Z ->
      forall le (W: world) m vs xs,
        wfW W m ->
        Forall2 (fun e x => typeof e = tvalp /\
                   forall le2, LowerClightCorrect.le_incr (gen_next g) le le2 ->
                               eval_expr ge empty_env le2 m e x) exs xs ->
        Forall2 (grel W m) vs xs ->
        vbackend (S.VConstr t c vs) = kalloc ->
        alloc_ok t c vs ->
        exists le' W' m' x,
          Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
          LowerClightCorrect.wpres reg fenv ge uei_top uai backend vbackend inv_top
            W m W' m' /\
          wfW W' m' /\
          eval_expr ge empty_env le' m' re x /\
          grel W' m' (S.VConstr t c vs) x /\
          Ple (gen_next g) (gen_next g') /\
          LowerClightCorrect.le_incr (gen_next g) le le' /\
          (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros t c exs g s re g' Hmon Hsmall le W m vs xs Hwf Hflds Hvr Hvb Halloc.
    pool_bounds. unfold alloc_ok in Halloc.
    unfold uci in Hmon.
    apply bind_inv in Hmon as ([sargs qs] & ga & Hargs & Hmon).
    apply bind_inv in Hmon as (a & gb & Hga & Hmon). apply gensym_inv in Hga as [Ha Hgb].
    apply bind_inv in Hmon as (o & gc & Hgo & Hmon). apply gensym_inv in Hgo as [Ho Hgc].
    apply bind_inv in Hmon as (p & gd & Hgp & Hmon). apply gensym_inv in Hgp as [Hp Hgd].
    apply ret_inv in Hmon as [Hres Hg']. injection Hres as Hs Hre.
    subst s re a o p gb gc gd g'.
    pose proof (mon_ok_incr _ _ _ Hargs) as Hpga. simpl in *.
    destruct (eval_args_correct exs xs g sargs qs ga le m Hargs Hflds)
      as (le1 & Hexargs & Hfr1 & Hq1).
    assert (Hlenq: Datatypes.length qs = Datatypes.length exs).
    { rewrite (Forall2_length Hq1), (Forall2_length Hflds). reflexivity. }
    assert (Hlenx: Datatypes.length exs = Datatypes.length vs).
    { rewrite (Forall2_length Hflds), <- (Forall2_length Hvr). reflexivity. }
    destruct Hwf as [Hwfb Hstate].
    destruct (chunk_select_correct W m le1 (gen_next ga) (Pos.succ (gen_next ga))
                (Z.of_nat (S (Datatypes.length exs))) Hstate Hwfb
                ltac:(lia) ltac:(lia) ltac:(lia))
      as (cb & n & le2 & W2 & m2 & Hexsel & Hla2 & Hfr2 & Hwext & Hpres2 & Hstate2
          & Hwfb2 & Hck2 & Hne2 & Hagld2 & Hb2 & Hn1 & Hroom).
    assert (Hvr2: Forall2 (grel W2 m2) vs xs).
    { eapply Forall2_impl; [|exact Hvr].
      intros v0 x0 Hr. eapply LowerClightCorrect.wpres_val_rel; [exact Hpres2 | exact Hr]. }
    assert (Hcast: Forall (fun x0 => val_casted x0 tvalp) xs).
    { clear -Hvr2. induction Hvr2; constructor; auto.
      eapply LowerClightCorrect.val_rel_casted; eassumption. }
    assert (Hq2: Forall2 (fun e x0 => typeof e = tvalp /\
                   forall m3, eval_expr ge empty_env
                     (PTree.set (Pos.succ (Pos.succ (gen_next ga)))
                        (Vptr cb (Ptrofs.repr (8 * n)))
                        (PTree.set (Pos.succ (gen_next ga)) (Vlong (Int64.repr n)) le2))
                     m3 e x0) qs xs).
    { eapply Forall2_impl; [|exact Hq1].
      intros e1 x1 [Hty1 Hev1]. split; [exact Hty1|]. intros m3. apply Hev1.
      intros jj Hjj. rewrite PTree.gso by (unfold Plt in Hjj; lia).
      rewrite PTree.gso by (unfold Plt in Hjj; lia).
      apply Hfr2; unfold Plt in Hjj; lia. }
    destruct (alloc_in_chunk W2 cb m2 n qs xs t c le2
                (gen_next ga) (Pos.succ (gen_next ga)) (Pos.succ (Pos.succ (gen_next ga)))
                Hck2 Hb2 Hn1 ltac:(rewrite Hlenq; lia) Hla2
                ltac:(lia) ltac:(lia) ltac:(lia) Hq2 Hcast)
      as (m3 & Hexalloc & Hstep3 & Hck3 & Htag3 & Hmf3).
    set (le3 := PTree.set (Pos.succ (Pos.succ (gen_next ga)))
                  (Vptr cb (Ptrofs.repr (8 * n)))
                  (PTree.set (Pos.succ (gen_next ga)) (Vlong (Int64.repr n)) le2)) in *.
    exists le3, W2, m3, (Vptr cb (Ptrofs.repr (8 * n))).
    assert (Hpres3: LowerClightCorrect.wpres reg fenv ge uei_top uai backend vbackend inv_top
                      W2 m2 W2 m3)
      by (eapply alloc_step_wpres; [apply (proj1 Hck2) | exact Hstep3]).
    split.
    { eapply LowerClightCorrect.exec_Sseq_E0; [exact Hexargs|].
      eapply LowerClightCorrect.exec_Sseq_E0; [exact Hexsel|].
      rewrite <- Hlenq. exact Hexalloc. }
    split; [eapply LowerClightCorrect.wpres_trans; [exact Hpres2 | exact Hpres3]|].
    assert (Hnb3: Ple (Mem.nextblock m2) (Mem.nextblock m3))
      by (apply (Mem.unchanged_on_nextblock _ _ _ (proj2 (proj2 (proj2 (proj2 Hstep3)))))).
    pose proof Hstate2 as (Hagown2 & Hagperm2 & _).
    assert (Hagld: Mem.load Mptr m3 pg 0 = Some (Vptr cb Ptrofs.zero))
      by (eapply alloc_step_other;
          [exact Hstep3 | intro Hc; apply Hne2; exact (eq_sym Hc) | exact Hagld2]).
    assert (Hagperm3: Mem.range_perm m3 pg 0 8 Cur Writable).
    { intros i Hi. eapply Mem.perm_unchanged_on;
        [apply (proj2 (proj2 (proj2 (proj2 Hstep3))))
        | cbv beta; left; intro Hc; apply Hne2; exact (eq_sym Hc)
        | apply Hagperm2; exact Hi]. }
    split.
    { split.
      - intros b0 Hb0. eapply Plt_Ple_trans; [apply Hwfb2; exact Hb0 | exact Hnb3].
      - split; [apply (proj1 Hstate2)|]. split; [exact Hagperm3|].
        exists cb. split; [exact Hagld|]. split; [exact Hne2 | exact Hck3]. }
    split; [apply eval_Etempvar; unfold le3; apply PTree.gss|].
    assert (Hlenvq: Datatypes.length qs = Datatypes.length vs)
      by (rewrite Hlenq; exact Hlenx).
    assert (Hlenxv: Datatypes.length xs = Datatypes.length vs)
      by (symmetry; exact (Forall2_length Hvr2)).
    assert (Hin: pool_at W2 m3 (S.VConstr t c vs) (Vptr cb (Ptrofs.repr (8 * n)))).
    { exists cb, n, xs, (n + Z.of_nat (S (Datatypes.length qs)))%Z.
      split; [reflexivity|]. split; [apply (proj1 Hck2)|]. split; [exact Hne2|].
      split; [exact Hn1|]. split; [apply (proj1 (proj2 Hstep3))|].
      split; [rewrite Hlenvq; lia|].
      split; [exact Htag3 | split; [exact Hmf3 | exact Hlenxv]]. }
    assert (Hvr3: Forall2 (grel W2 m3) vs xs).
    { eapply Forall2_impl; [|exact Hvr2].
      intros v0 x0 Hr. eapply LowerClightCorrect.wpres_val_rel; [exact Hpres3 | exact Hr]. }
    destruct (pool_clauses W2 m3 t c vs _ cb n xs
                (n + Z.of_nat (S (Datatypes.length qs)))%Z
                eq_refl (proj1 Hck2) Hn1 ltac:(rewrite Hlenvq; lia) Htag3 Hmf3 Hlenxv)
      as (Hhit' & Hmiss').
    split.
    { eapply LowerClightCorrect.vr_constr with (ws := xs).
      - apply val_casted_ptr_ptr.
      - rewrite Hvb. intros W4 m4 Hw.
        apply (inv_top_alloc W4 m4 t c vs (Vptr cb (Ptrofs.repr (8 * n))) Hvb).
        exact (pool_at_wlek W2 m3 (S.VConstr t c vs) (Vptr cb (Ptrofs.repr (8 * n)))
                 W4 m4 Hin Hw).
      - exact Hvr3.
      - rewrite Hvb. exact Hhit'.
      - rewrite Hvb. exact Hmiss'. }
    split; [unfold Plt, Ple in *; lia|].
    split.
    { intros jj Hjj. unfold le3.
      unfold Plt, Ple in Hjj, Hpga.
      rewrite PTree.gso by lia.
      rewrite PTree.gso by lia.
      rewrite Hfr2 by lia.
      apply Hfr1. unfold Plt. lia. }
    exists (Pos.succ (Pos.succ (gen_next ga))). split; [reflexivity|].
    unfold Plt. lia.
  Qed.

  Lemma eval_args_fresh: forall exs, trail_fresh (eval_args exs).
  Proof.
    induction exs as [|e exs IH]; simpl.
    - apply trail_fresh_ret.
    - apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros q.
      apply trail_fresh_bind; [apply IH|]. intros [s qs]. apply trail_fresh_ret.
  Qed.

  Lemma uci_fresh: forall t c exs, trail_fresh (uci t c exs).
  Proof.
    intros t c exs. unfold uci.
    apply trail_fresh_bind; [apply eval_args_fresh|]. intros [sargs qs].
    apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros a.
    apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros o.
    apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros p.
    apply trail_fresh_ret.
  Qed.

  Lemma uci_typeof: forall t c exs s re g g',
      mon_ok (uci t c exs g) (s, re) g' -> typeof re = tvalp.
  Proof.
    intros t c exs s re g g' H. unfold uci in H.
    apply bind_inv in H as ([sargs qs] & ga & _ & H).
    apply bind_inv in H as (a & gb & _ & H).
    apply bind_inv in H as (o & gc & _ & H).
    apply bind_inv in H as (p & gd & _ & H).
    apply ret_inv in H as [Hres _]. injection Hres as _ Hre. subst re. reflexivity.
  Qed.

  Lemma pool_state_wle: forall W m W' m',
      pool_state W m ->
      LowerClightCorrect.wle backend W m W' m' ->
      pool_state W' m'.
  Proof.
    intros W m W' m'
      (Hag & Hperm & cb & Hload & Hne & Hcb & Hcperm & n & Hbump & Hn)
      (Hwext & Hun).
    pool_bounds.
    assert (Pag: W pg <> None) by (rewrite Hag; discriminate).
    assert (Pcb: W cb <> None) by (rewrite Hcb; discriminate).
    split; [exact (Hwext _ _ Hag)|].
    split.
    { intros ofs Hofs. eapply Mem.perm_unchanged_on;
        [exact Hun | exact Pag | apply Hperm; lia]. }
    exists cb.
    split.
    { eapply Mem.load_unchanged_on;
        [exact Hun | intros i Hi; exact Pag | exact Hload]. }
    split; [exact Hne|].
    split; [exact (Hwext _ _ Hcb)|].
    split.
    { intros ofs Hofs. eapply Mem.perm_unchanged_on;
        [exact Hun | exact Pcb | apply Hcperm; lia]. }
    exists n. split; [|exact Hn].
    eapply Mem.load_unchanged_on;
      [exact Hun | intros i Hi; exact Pcb | exact Hbump].
  Qed.

  Variable pool_data_id: ident.
  Variable pdb: block.

  Definition pool_data_gv: globvar type :=
    {| gvar_info := Tarray tvalp pool_words noattr;
       gvar_init := Init_int64 (Int64.repr 1) :: Init_space (8 * (pool_words - 1)) :: nil;
       gvar_readonly := false;
       gvar_volatile := false |}.

  Definition pool_ptr_gv: globvar type :=
    {| gvar_info := tvalp;
       gvar_init := Init_addrof pool_data_id Ptrofs.zero :: nil;
       gvar_readonly := false;
       gvar_volatile := false |}.

  Definition pool_globals: list (ident * globdef Clight.fundef type) :=
    (pool_data_id, Gvar pool_data_gv) :: (pool_id, Gvar pool_ptr_gv) :: nil.

  Lemma pool_state_init: forall (prog: Clight.program) m0 (W0: world),
      ge = Clight.globalenv prog ->
      Genv.init_mem (Ctypes.program_of_program prog) = Some m0 ->
      Genv.find_var_info (Clight.genv_genv ge) pg = Some pool_ptr_gv ->
      Genv.find_var_info (Clight.genv_genv ge) pdb = Some pool_data_gv ->
      Genv.find_symbol (Clight.genv_genv ge) pool_data_id = Some pdb ->
      pdb <> pg ->
      W0 pg = Some kalloc ->
      W0 pdb = Some kalloc ->
      pool_state W0 m0.
  Proof.
    intros prog m0 W0 Hge Hinit Hvp Hvd Hsymd Hne Hown Hownd.
    pool_bounds.
    assert (Hszp: init_data_list_size (gvar_init pool_ptr_gv) = 8%Z).
    { simpl. rewrite Hptr64. reflexivity. }
    assert (Hszd: init_data_list_size (gvar_init pool_data_gv)
                  = (8 + (Z.max (8 * (pool_words - 1)) 0 + 0))%Z) by reflexivity.
    rewrite Z.max_l in Hszd by lia.
    replace (8 + (8 * (pool_words - 1) + 0))%Z with (8 * pool_words)%Z in Hszd by lia.
    assert (Hcp: Genv.find_var_info (Genv.globalenv prog) pg = Some pool_ptr_gv)
      by (rewrite Hge in Hvp; exact Hvp).
    assert (Hcd: Genv.find_var_info (Genv.globalenv prog) pdb = Some pool_data_gv)
      by (rewrite Hge in Hvd; exact Hvd).
    exploit Genv.init_mem_characterization;
      [exact Hcp | exact Hinit | intros (Hpermp & _ & Hldp & _)].
    exploit Genv.init_mem_characterization;
      [exact Hcd | exact Hinit | intros (Hpermd & _ & Hldd & _)].
    rewrite Hszp in Hpermp. rewrite Hszd in Hpermd.
    simpl in Hpermp, Hpermd.
    destruct (Hldp eq_refl) as ((b' & Hsym' & Hload') & _).
    destruct (Hldd eq_refl) as (Hbump & _).
    assert (Hsymd': Genv.find_symbol (Genv.globalenv prog) pool_data_id = Some pdb)
      by (rewrite Hge in Hsymd; exact Hsymd).
    assert (Hb': b' = pdb) by congruence.
    subst b'.
    split; [exact Hown|].
    split; [exact Hpermp|].
    exists pdb.
    split; [exact Hload'|].
    split; [exact Hne|].
    split; [exact Hownd|].
    split; [exact Hpermd|].
    exists 1%Z. split; [exact Hbump | lia].
  Qed.

End AllocBackend.
