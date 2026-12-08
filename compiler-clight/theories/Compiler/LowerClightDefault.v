From Stdlib Require Import String ZArith List Lia.
Import ListNotations.

From Source Require Import Calculus.
From compcert Require Import Coqlib Maps Integers Values Memory AST Ctypes Cop.
From compcert Require Import Clight ClightBigstep Events Globalenvs Errors.
From Compiler Require Import LowerClight LowerClightCorrect LowerClightWF.

Module S := Calculus.

Section Default.

  Variable reg: S.type_registry.
  Variable fenv: S.var -> option (ident * nat).
  Variable Phi: S.fundefs.
  Variable ge: genv.
  Hypothesis Hptr64: Archi.ptr64 = true.

  Variable backend: Type.
  Variable kdef: backend.
  Variable vbackend: S.value -> backend.
  Variable world_inv: (block -> option backend) -> mem -> Prop.
  Notation world := (block -> option backend).

  Notation wleW := (LowerClightCorrect.wle backend).
  Notation wlekW := (LowerClightCorrect.wlek backend kdef).
  Definition wfW (W: block -> option backend) (m: mem): Prop :=
    (forall b, W b <> None -> Plt b (Mem.nextblock m)) /\ world_inv W m.

  Hypothesis world_inv_stable: forall W m W' m',
      world_inv W m -> wleW W m W' m' -> world_inv W' m'.

  Lemma wfW_step: forall W m W' m',
      (forall b, W' b <> None -> Plt b (Mem.nextblock m')) ->
      wfW W m -> wleW W m W' m' -> wfW W' m'.
  Proof.
    intros W m W' m' Hnb [_ Hx] Hw.
    split; [exact Hnb | eapply world_inv_stable; eassumption].
  Qed.

  Lemma wfW_blocks: forall W m, wfW W m -> forall b, W b <> None -> Plt b (Mem.nextblock m).
  Proof. intros W m [H _]; exact H. Qed.

  Lemma wlekW_trans: forall W1 m1 W2 m2 W3 m3,
      wlekW W1 m1 W2 m2 -> wlekW W2 m2 W3 m3 -> wlekW W1 m1 W3 m3.
  Proof. intros. eapply LowerClightCorrect.wlek_trans; eassumption. Qed.

  Lemma wlekW_load: forall W m W' m' b ch ofs w,
      wlekW W m W' m' -> W b = Some kdef ->
      Mem.load ch m b ofs = Some w -> Mem.load ch m' b ofs = Some w.
  Proof.
    intros W m W' m' b ch ofs w [_ Hu] Hb Hl.
    eapply Mem.load_unchanged_on; [exact Hu | | exact Hl].
    intros i _. simpl. exact Hb.
  Qed.

  Notation load_result_tvalp := (LowerClightCorrect.load_result_tvalp Hptr64).
  Notation sizeof_tvalp := (LowerClightCorrect.sizeof_tvalp ge Hptr64).
  Notation slot_sem := (LowerClightCorrect.slot_sem ge Hptr64).
  Notation slot_addr := (LowerClightCorrect.slot_addr ge Hptr64).
  Notation sem_cast_tulong_tvalp := (LowerClightCorrect.sem_cast_tulong_tvalp Hptr64).

  Definition foff (i: nat): Z := (8 * (Z.of_nat i + 1))%Z.

  Definition slot_at (ofs: Ptrofs.int) (i: nat): Z :=
    Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr (8 * Z.of_nat i))).

  Lemma slot_at_zero: forall i,
      (8 * Z.of_nat i <= Ptrofs.max_unsigned)%Z ->
      slot_at Ptrofs.zero i = (8 * Z.of_nat i)%Z.
  Proof.
    intros i Hb. unfold slot_at. rewrite Ptrofs.add_zero_l.
    apply Ptrofs.unsigned_repr. split; [lia | exact Hb].
  Qed.

  Lemma slot_at_zero_S: forall i,
      (Z.of_nat i <= Int.max_signed)%Z -> slot_at Ptrofs.zero (S i) = foff i.
  Proof.
    intros i Hb.
    assert (HMu: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIs: Int.max_signed = 2147483647%Z) by reflexivity.
    rewrite slot_at_zero by lia. unfold foff. lia.
  Qed.

  Inductive mfields (m: mem) (b: block) (ofs: Ptrofs.int): nat -> list val -> Prop :=
  | mf_nil: forall i, mfields m b ofs i []
  | mf_cons: forall i x xs,
      Mem.load Mptr m b (slot_at ofs (S i)) = Some x ->
      mfields m b ofs (S i) xs ->
      mfields m b ofs i (x :: xs).

  Lemma mfields_incr: forall m b ofs i xs,
      mfields m b ofs i xs -> forall m', mem_incr m m' -> mfields m' b ofs i xs.
  Proof.
    induction 1; intros m' Hincr; [apply mf_nil|].
    eapply mf_cons; [apply Hincr; eassumption | auto].
  Qed.

  Lemma mfields_nth: forall m b ofs i xs k w,
      mfields m b ofs i xs -> nth_error xs k = Some w ->
      Mem.load Mptr m b (slot_at ofs (S (i + k))) = Some w.
  Proof.
    intros m b ofs i xs k w H. revert k w.
    induction H as [i0 | i0 y ys Hy H IH]; intros k w Hk.
    - destruct k; discriminate Hk.
    - destruct k as [|k']; simpl in Hk.
      + injection Hk as Hk. subst y. rewrite Nat.add_0_r. exact Hy.
      + replace (i0 + S k')%nat with (S i0 + k')%nat by lia.
        exact (IH k' w Hk).
  Qed.

  Lemma store_fields_correct:
    forall exs xs p0 b le1 m,
      le1 ! p0 = Some (Vptr b Ptrofs.zero) ->
      Ple (Mem.nextblock m) b ->
      Forall2 (fun e x => typeof e = tvalp /\
                 eval_expr ge empty_env le1 m e x) exs xs ->
      Forall (fun x => val_casted x tvalp) xs ->
      forall i m1,
        Mem.unchanged_on (fun b0 _ => Mem.valid_block m b0) m m1 ->
        (Z.of_nat (i + length exs) <= Int.max_signed)%Z ->
        Mem.range_perm m1 b (foff i) (foff (i + length exs)) Cur Writable ->
        exists m',
          Clight2.exec_stmt ge empty_env le1 m1 (store_fields p0 i exs) E0 le1 m' Out_normal /\
          mem_incr m m' /\
          mfields m' b Ptrofs.zero i xs /\
          (forall ch ofs w, (ofs + size_chunk ch <= foff i)%Z ->
                            Mem.load ch m1 b ofs = Some w -> Mem.load ch m' b ofs = Some w) /\
          Mem.unchanged_on (fun b0 _ => b0 <> b) m1 m'.
  Proof.
    intros exs xs p0 b le1 m Hp0 Hbfresh HS.
    assert (HMu: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIs: Int.max_signed = 2147483647%Z) by reflexivity.
    assert (Hsz: size_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    assert (Hal: align_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    induction HS as [| e x exs' xs' [Htye Hstab] HS' IH];
      intros HV i m1 Hun1 Hbnd Hperm.
    - simpl.
      exists m1. split; [apply exec_Sskip|].
      split; [exact (LowerClightCorrect.mem_incr_of_unchanged m m1 Hun1)|].
      split; [apply mf_nil|].
      split; [intros; assumption | apply Mem.unchanged_on_refl].
    - inversion HV as [| x0 xs0 Hcast0 HV0]; subst.
      simpl in Hbnd, Hperm.
      assert (Hfeq: (8 * Z.of_nat (S i) = foff i)%Z) by (unfold foff; lia).
      assert (HSi_lt: (Z.of_nat (S i) <= Int.max_signed)%Z) by lia.
      assert (Hfoff_ub: (foff i <= Ptrofs.max_unsigned)%Z) by (unfold foff in *; lia).
      assert (Hxc: val_casted x tvalp) by exact Hcast0.
      assert (Hva: Mem.valid_access m1 Mptr b (foff i) Writable).
      { split.
        - intros ofs Hofs. apply Hperm. rewrite Hsz in Hofs. unfold foff in *. lia.
        - rewrite Hal. unfold foff. apply Z.divide_factor_l. }
      destruct (Mem.valid_access_store m1 Mptr b (foff i) x Hva) as [m2 Hst].
      pose proof (slot_addr p0 b Ptrofs.zero (S i) le1 m1 Hp0 HSi_lt) as Hlv.
      rewrite Ptrofs.add_zero_l, Hfeq in Hlv.
      assert (Hld: Mem.load Mptr m2 b (foff i) = Some x).
      { rewrite (Mem.load_store_same _ _ _ _ _ _ Hst). f_equal. apply load_result_tvalp; exact Hxc. }
      assert (Hexec1: Clight2.exec_stmt ge empty_env le1 m1
                         (Sassign (slot p0 (S i)) e) E0 le1 m2 Out_normal).
      { eapply exec_Sassign.
        - exact Hlv.
        - destruct (proj1 (LowerClightCorrect.eval_unchanged ge m m1 Hun1 le1) e x Hstab)
            as (v' & Hev' & Hldv).
          inv Hldv; [exact Hev' | inv Hcast0].
        - rewrite Htye. apply cast_val_casted. exact Hcast0.
        - eapply assign_loc_value; [reflexivity|].
          unfold Mem.storev. rewrite (Ptrofs.unsigned_repr (foff i)) by lia. exact Hst. }
      assert (Hun2: Mem.unchanged_on (fun b0 _ => Mem.valid_block m b0) m m2).
      { eapply Mem.unchanged_on_trans; [exact Hun1|].
        eapply Mem.store_unchanged_on; [exact Hst|].
        intros j _ Hvb. red in Hvb. unfold Plt, Ple in *. lia. }
      assert (Hperm2: Mem.range_perm m2 b (foff (S i)) (foff (S i + length exs')) Cur Writable).
      { intros ofs Hofs. eapply Mem.perm_store_1; [exact Hst|].
        apply Hperm. unfold foff in *. lia. }
      assert (Hbnd2: (Z.of_nat (S i + length exs') <= Int.max_signed)%Z) by lia.
      destruct (IH HV0 (S i) m2 Hun2 Hbnd2 Hperm2)
        as (m' & Hexec' & Hincr' & Hvf' & Hpres' & Hun').
      exists m'. split.
      { simpl. eapply exec_Sseq_E0; [exact Hexec1 | exact Hexec']. }
      split; [exact Hincr'|].
      split.
      { eapply mf_cons.
        - rewrite slot_at_zero_S by lia.
          apply Hpres'; [ rewrite Hsz; unfold foff; lia | exact Hld ].
        - exact Hvf'. }
      split.
      { intros ch ofs w Hofs Hl.
        assert (Hl2: Mem.load ch m2 b ofs = Some w).
        { erewrite Mem.load_store_other; [exact Hl | exact Hst | right; left; exact Hofs]. }
        apply Hpres'; [ unfold foff in *; lia | exact Hl2 ]. }
      eapply Mem.unchanged_on_trans; [| exact Hun'].
      eapply Mem.store_unchanged_on; [exact Hst|].
      intros j _ Hc. apply Hc. reflexivity.
  Qed.


  Definition tagval (t: S.typename) (c: S.cname): val :=
    Vlong (Int64.repr (Z.of_nat (tag reg t c))).

  Definition boxed_inv (W: world) (m: mem) (v: S.value) (x: val): Prop :=
    match v with
    | S.VConstr t c vs =>
        exists b xs,
          x = Vptr b Ptrofs.zero /\
          W b = Some kdef /\
          Mem.load Mptr m b (slot_at Ptrofs.zero 0) = Some (tagval t c) /\
          mfields m b Ptrofs.zero 0 xs /\
          Datatypes.length xs = Datatypes.length vs
    | _ => False
    end.

  Lemma boxed_inv_incr: forall W m v x,
      boxed_inv W m v x -> forall W' m', wlekW W m W' m' -> boxed_inv W' m' v x.
  Proof.
    intros W m v x Hi W' m' [Hx Hu]. destruct v as [t c vs|]; [|contradiction].
    destruct Hi as (b & xs & -> & Hown & Htag & Hmf & Hlen).
    assert (Hld: forall ch ofs w,
               Mem.load ch m b ofs = Some w -> Mem.load ch m' b ofs = Some w).
    { intros ch ofs w Hl. eapply Mem.load_unchanged_on; [exact Hu | | exact Hl].
      intros i _. simpl. congruence. }
    exists b, xs. split; [reflexivity|].
    split; [apply Hx; exact Hown|].
    split; [apply Hld; exact Htag|].
    split; [| exact Hlen].
    clear -Hmf Hld. induction Hmf; [apply mf_nil|].
    eapply mf_cons; [apply Hld; eassumption | assumption].
  Qed.


  Variable uei_top: S.typename -> elim_impl.
  Variable inv_top: world -> mem -> S.value -> val -> Prop.

  Definition uti: clos_impl :=
    fun f exs =>
      match fenv f with
      | Some (fid, n) =>
          p <- gensym tvalp ;;
          ret (Scall (Some p) (Evar _malloc ty_malloc)
                 [Esizeof (Tarray tvalp (2 + Z.of_nat (length exs)) noattr) tulong] ·
               Sassign (slot p 0) (Evar fid (ty_fn_n n)) ·
               Sassign (slot p 1) (c_int (Z.of_nat (length exs))) ·
               store_fields p 1 exs,
               Etempvar p tvalp)
      | None => fail (msg "uti: unbound function in Clos")
      end.

  Definition uai: apply_impl :=
    fun k exs =>
      kargs <- gensym tvalp ;;
      fp <- gensym tvalp ;;
      cnt <- gensym tulong ;;
      r <- gensym tvalp ;;
      ret (Sset kargs k ·
           Sset fp (slot kargs 0) ·
           Sset cnt (slot kargs 1) ·
           Sswitch (Ebinop Oadd (Etempvar cnt tulong)
                                (c_long (Z.of_nat (length exs))) tulong)
             (apply_cascade
                (fun n => Scall (Some r) (Etempvar fp (ty_fn_n n))
                            (slots kargs 1 (n - length exs) ++ exs) · Sbreak)
                (prog_max_arity Phi)),
           Etempvar r tvalp).

  Lemma uti_fresh: forall f exs, trail_fresh (uti f exs).
  Proof.
    intros f exs. unfold uti.
    destruct (fenv f) as [[fid n]|]; [|apply trail_fresh_fail].
    apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros p. apply trail_fresh_ret.
  Qed.

  Lemma uai_fresh: forall k exs, trail_fresh (uai k exs).
  Proof.
    intros k exs. unfold uai.
    apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros kargs.
    apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros fp.
    apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros cnt.
    apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros r.
    apply trail_fresh_ret.
  Qed.

  Lemma uti_typeof: forall f exs s re g g',
      mon_ok (uti f exs g) (s, re) g' -> typeof re = tvalp.
  Proof.
    intros f exs s re g g' H. unfold uti in H.
    destruct (fenv f) as [[fid n]|]; [|destruct H as [i Hi]; discriminate Hi].
    monadInv H. monadInv H. reflexivity.
  Qed.

  Lemma uai_typeof: forall k exs s re g g',
      mon_ok (uai k exs g) (s, re) g' -> typeof re = tvalp.
  Proof.
    intros k exs s re g g' H. unfold uai in H.
    repeat (apply bind_inv in H; destruct H as [? [? [? H]]]).
    apply ret_inv in H as [Hr _]. inversion Hr. reflexivity.
  Qed.

  Lemma uai_res_shape: forall k exs g sp pe g',
      mon_ok (uai k exs g) (sp, pe) g' ->
      exists ri, pe = Etempvar ri tvalp /\ Plt ri (gen_next g').
  Proof.
    intros k exs g sp pe g' Hmon. unfold uai in Hmon.
    do 4 (monadInv Hmon; monadInv EQ). monadInv Hmon.
    rewrite ?gen_next_mk.
    eexists. split; [reflexivity|]. unfold Plt; lia.
  Qed.

  Lemma fold_max_arity_mono: forall (defs: S.fundefs) a,
      (a <= fold_left (fun a '(_, ys, _, _) => Nat.max a (Datatypes.length ys)) defs a)%nat.
  Proof.
    induction defs as [|[[[g ys] bd] tl] rest IH]; intros a; simpl; [lia|].
    etransitivity; [|apply IH]. lia.
  Qed.

  Lemma lookup_fun_arity_le: forall (defs: S.fundefs) acc f xs body tlab,
      S.lookup_fun defs f = Some (xs, body, tlab) ->
      (Datatypes.length xs <=
         fold_left (fun a '(_, ys, _, _) => Nat.max a (Datatypes.length ys)) defs acc)%nat.
  Proof.
    induction defs as [|[[[g ys] bd] tl] rest IH]; intros acc f xs body tlab H;
      simpl in H; [discriminate|].
    simpl. destruct (String.eqb f g).
    - injection H as -> -> ->.
      etransitivity; [|apply fold_max_arity_mono]. lia.
    - eapply IH; exact H.
  Qed.

  Lemma lookup_fun_max_arity: forall f xs body tlab,
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      (Datatypes.length xs <= prog_max_arity Phi)%nat.
  Proof.
    intros. unfold prog_max_arity. eapply lookup_fun_arity_le; eassumption.
  Qed.

  Lemma slots_snoc: forall p i n,
      slots p i (S n) = slots p i n ++ [slot p (i + S n)].
  Proof. intros p i n. unfold slots. reflexivity. Qed.

  Lemma slots_cons: forall n p i,
      slots p i (S n) = slot p (S i) :: slots p (S i) n.
  Proof.
    induction n as [|n IH]; intros p i.
    - unfold slots. simpl. rewrite Nat.add_1_r. reflexivity.
    - rewrite slots_snoc, IH, slots_snoc.
      rewrite <- app_comm_cons.
      replace (i + S (S n))%nat with (S i + S n)%nat by lia.
      reflexivity.
  Qed.

  Lemma sem_add_ulong: forall mm a c,
      sem_binary_operation ge Oadd (Vlong a) tulong (Vlong c) tulong mm
      = Some (Vlong (Int64.add a c)).
  Proof.
    intros mm a c. simpl. unfold sem_add, sem_binarith. simpl.
    unfold sem_cast. simpl. rewrite Hptr64. reflexivity.
  Qed.

  Lemma slots_typeof: forall k p i,
      Forall (fun e => typeof e = tvalp) (slots p i k).
  Proof.
    induction k as [|k IH]; intros p i; [constructor|].
    rewrite slots_cons. constructor; [reflexivity | apply IH].
  Qed.

  Lemma slot_eval: forall p i b ofs le m w,
      le ! p = Some (Vptr b ofs) ->
      (Z.of_nat i <= Int.max_signed)%Z ->
      Mem.load Mptr m b (slot_at ofs i) = Some w ->
      eval_expr ge empty_env le m (slot p i) w.
  Proof.
    intros p i b ofs le m w Hp Hi Hld.
    eapply eval_Elvalue.
    - apply slot_addr; eassumption.
    - eapply deref_loc_value; [reflexivity|].
      unfold Mem.loadv, slot_at in *. exact Hld.
  Qed.

  Lemma slots_eval: forall ws p i b le m,
      le ! p = Some (Vptr b Ptrofs.zero) ->
      mfields m b Ptrofs.zero i ws ->
      (Z.of_nat (i + Datatypes.length ws) <= Int.max_signed)%Z ->
      Forall2 (eval_expr ge empty_env le m) (slots p i (Datatypes.length ws)) ws.
  Proof.
    induction ws as [|w ws IH]; intros p i b le m Hp Hmf Hb.
    - constructor.
    - simpl Datatypes.length. rewrite slots_cons.
      inversion Hmf as [|i0 x xs Hload Hmf' Hi0 Hxs]; subst.
      constructor.
      + eapply slot_eval; [exact Hp | simpl in Hb; lia | exact Hload].
      + eapply IH; [exact Hp | exact Hmf' | simpl in Hb; lia].
  Qed.

  Lemma select_switch_case_cascade: forall s n k,
      (k <= n)%nat ->
      select_switch_case (Z.of_nat k) (apply_cascade s n)
      = Some (LScons (Some (Z.of_nat k)) (s k)
                (match k with O => LSnil | S k' => apply_cascade s k' end)).
  Proof.
    intros s n. induction n as [|n IH]; intros k Hk.
    - assert (Hk0: k = 0%nat) by lia. subst k. simpl. reflexivity.
    - destruct (Nat.eq_dec k (S n)) as [Hke|Hne].
      + subst k. cbn [apply_cascade select_switch_case].
        rewrite zeq_true. reflexivity.
      + simpl. rewrite zeq_false.
        * apply IH. lia.
        * intro Hc. apply Hne. lia.
  Qed.

  Lemma select_switch_cascade: forall s n k,
      (k <= n)%nat ->
      select_switch (Z.of_nat k) (apply_cascade s n)
      = LScons (Some (Z.of_nat k)) (s k)
          (match k with O => LSnil | S k' => apply_cascade s k' end).
  Proof.
    intros s n k Hk. unfold select_switch.
    rewrite (select_switch_case_cascade s n k Hk). reflexivity.
  Qed.

  Notation grel := (LowerClightCorrect.val_rel reg fenv ge uei_top uai backend vbackend inv_top).
  Notation ahit := (LowerClightCorrect.apply_hit fenv ge uai).
  Notation ehit := (LowerClightCorrect.elim_hit reg ge uei_top).
  Notation emiss := (LowerClightCorrect.elim_miss reg ge uei_top).

  Lemma eval_exprlist_casted:
    forall le m0 es vals,
      Forall2 (eval_expr ge empty_env le m0) es vals ->
      Forall (fun e => typeof e = tvalp) es ->
      Forall (fun x => val_casted x tvalp) vals ->
      eval_exprlist ge empty_env le m0 es (List.repeat tvalp (Datatypes.length es)) vals.
  Proof.
    induction 1; intros Hty Hc; [constructor|].
    inversion Hty as [|? ? Hty1 Hty2]; subst.
    inversion Hc as [|? ? Hc1 Hc2]; subst.
    econstructor; [exact H | rewrite Hty1; apply cast_val_casted; exact Hc1 |].
    apply IHForall2; assumption.
  Qed.

  Lemma clos_apply_hit:
    forall f fid n bf b (vs: list S.value) xs mm,
      fenv f = Some (fid, n) ->
      Genv.find_symbol ge fid = Some bf ->
      (n <= prog_max_arity Phi)%nat ->
      (Z.of_nat n + 1 <= Int.max_signed)%Z ->
      Mem.load Mptr mm b 0 = Some (Vptr bf Ptrofs.zero) ->
      Mem.load Mptr mm b 8 = Some (Vlong (Int64.repr (Z.of_nat (Datatypes.length vs)))) ->
      mfields mm b Ptrofs.zero 1 xs ->
      Datatypes.length xs = Datatypes.length vs ->
      Forall (fun w => val_casted w tvalp) xs ->
      ahit f (Datatypes.length vs) mm (Vptr b Ptrofs.zero) xs.
  Proof.
    intros f fid n bf b vs xs mm Ef Hsym Hmax Hnb Hld0 Hld1 Hmf Hlenx Hcast.
    assert (HIs: Int.max_signed = 2147483647%Z) by reflexivity.
    assert (HLu: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HMu: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    unfold LowerClightCorrect.apply_hit.
    exists fid, n. split; [exact Ef|].
    intros k_e exs' argvals g0 sp pe g0' le0 Huai Hevk Hevargs Hexs' Hcasted Harity.
    unfold uai in Huai.
    apply bind_inv in Huai as (kargs & ga & Ekargs & Huai).
    apply bind_inv in Huai as (fp & gb & Efp & Huai).
    apply bind_inv in Huai as (cnt & gc & Ecnt & Huai).
    apply bind_inv in Huai as (rr & gd & Err & Huai).
    apply ret_inv in Huai as [Hres Hgd].
    apply gensym_inv in Ekargs as [Hkargs Hga].
    apply gensym_inv in Efp as [Hfp Hgb].
    apply gensym_inv in Ecnt as [Hcnt Hgc].
    apply gensym_inv in Err as [Hrr Hgd2].
    subst ga gb gc gd. rewrite ?gen_next_mk in *.
    injection Hres as Hsp Hpe. subst sp pe.
    set (lea := PTree.set kargs (Vptr b Ptrofs.zero) le0) in *.
    set (leb := PTree.set fp (Vptr bf Ptrofs.zero) lea) in *.
    set (lec := PTree.set cnt (Vlong (Int64.repr (Z.of_nat (Datatypes.length vs)))) leb) in *.
    assert (Hlt: forall i, Plt i (gen_next g0) ->
                           i <> kargs /\ i <> fp /\ i <> cnt /\ i <> rr).
    { intros i Hi. subst kargs fp cnt rr. unfold Plt in Hi. repeat split; lia. }
    assert (Hpres: forall i, Plt i (gen_next g0) -> lec ! i = le0 ! i).
    { intros i Hi. destruct (Hlt i Hi) as (H1 & H2 & H3 & _).
      unfold lec, leb, lea. rewrite !PTree.gso by assumption. reflexivity. }
    assert (Hkl: lec ! kargs = Some (Vptr b Ptrofs.zero)).
    { unfold lec, leb, lea. rewrite !PTree.gso by (subst kargs fp cnt; unfold Plt; lia).
      apply PTree.gss. }
    assert (Hfl: lec ! fp = Some (Vptr bf Ptrofs.zero)).
    { unfold lec, leb. rewrite PTree.gso by (subst fp cnt; lia). apply PTree.gss. }
    assert (Hcl: lec ! cnt = Some (Vlong (Int64.repr (Z.of_nat (Datatypes.length vs)))))
      by (unfold lec; apply PTree.gss).
    intros m3 vres Hcall.
    assert (Hexs2: Forall2 (fun e w => eval_expr ge empty_env lec mm e w) exs' argvals).
    { clear -Hevargs Hexs' Hpres.
      induction Hevargs as [|e w es ws He Hes IH]; [constructor|].
      inversion Hexs' as [|? ? He1 He2]; subst.
      destruct He1 as (i & -> & Hi).
      constructor; [|apply IH; exact He2].
      apply eval_Etempvar. rewrite Hpres by exact Hi.
      eapply LowerClightCorrect.eval_Etempvar_inv; exact He. }
    assert (Hslots: Forall2 (eval_expr ge empty_env lec mm)
                      (slots kargs 1 (Datatypes.length vs)) xs).
    { rewrite <- Hlenx. eapply slots_eval; [exact Hkl | exact Hmf | rewrite Hlenx; lia]. }
    assert (Hargs: eval_exprlist ge empty_env lec mm
                     (slots kargs 1 (n - Datatypes.length exs')%nat ++ exs')
                     (List.repeat tvalp n) (xs ++ argvals)).
    { replace (n - Datatypes.length exs')%nat with (Datatypes.length vs) by lia.
      assert (Hln: Datatypes.length (slots kargs 1 (Datatypes.length vs) ++ exs') = n).
      { rewrite length_app, (Forall2_length Hslots), Hlenx. lia. }
      rewrite <- Hln.
      apply eval_exprlist_casted.
      + apply Forall2_app; assumption.
      + apply Forall_app. split.
        * apply slots_typeof.
        * clear -Hexs'. eapply Forall_impl; [|exact Hexs'].
          intros e (i & -> & _). reflexivity.
      + apply Forall_app. split; [exact Hcast | exact Hcasted]. }
    assert (Hpieces: exists bb fd,
               Genv.find_symbol ge fid = Some bb /\
               Genv.find_funct_ptr ge bb = Some fd /\
               type_of_fundef fd = ty_fn_n n /\
               Clight2.eval_funcall ge mm fd (xs ++ argvals) E0 m3 vres).
    { inversion Hcall; subst; eauto 10. }
    destruct Hpieces as (bb & fd & Hsym0 & Hfunct & Htyfd & Hfun).
    rewrite Hsym in Hsym0. injection Hsym0 as Hbb. subst bb.
    exists (PTree.set rr vres lec).
    split.
    { eapply exec_Sseq_E0; [apply exec_Sset; exact Hevk|].
      eapply exec_Sseq_E0.
      { apply exec_Sset. eapply slot_eval;
          [ unfold lea; apply PTree.gss
          | simpl; lia
          | rewrite (slot_at_zero 0) by lia; exact Hld0 ]. }
      eapply exec_Sseq_E0.
      { apply exec_Sset. eapply slot_eval;
          [ unfold leb, lea; rewrite PTree.gso by (subst kargs fp; lia); apply PTree.gss
          | simpl; lia
          | rewrite (slot_at_zero 1) by lia; exact Hld1 ]. }
      eapply exec_Sswitch with (n := Z.of_nat n) (out := Out_break).
      - assert (Hadd: Int64.add (Int64.repr (Z.of_nat (Datatypes.length vs)))
                                (Int64.repr (Z.of_nat (Datatypes.length exs')))
                      = Int64.repr (Z.of_nat n)).
        { unfold Int64.add. rewrite !Int64.unsigned_repr by lia. f_equal. lia. }
        eapply eval_Ebinop; [apply eval_Etempvar; exact Hcl | apply eval_Econst_long |].
        rewrite sem_add_ulong, Hadd. reflexivity.
      - unfold sem_switch_arg. simpl. rewrite Int64.unsigned_repr by lia. reflexivity.
      - rewrite select_switch_cascade by exact Hmax. simpl.
        eapply exec_Sseq_2; [|discriminate].
        eapply exec_Sseq_1 with (t1 := E0) (t2 := E0); [|apply exec_Sbreak].
        eapply exec_Scall with (vres := vres);
          [ reflexivity
          | apply eval_Etempvar; exact Hfl
          | exact Hargs
          | unfold Genv.find_funct; rewrite dec_eq_true; exact Hfunct
          | exact Htyfd
          | exact Hfun ]. }
    split; [apply eval_Etempvar; apply PTree.gss|].
    intros i Hi. destruct (Hlt i Hi) as (H1 & H2 & H3 & H4).
    rewrite PTree.gso by assumption. apply Hpres; exact Hi.
  Qed.


  Definition concrete_rel (W: world) (m: mem) (t: S.typename) (c: S.cname)
    (vs: list S.value) (x: val): Prop :=
    exists b xs,
      x = Vptr b Ptrofs.zero /\
      W b = Some kdef /\
      Mem.load Mptr m b (slot_at Ptrofs.zero 0) = Some (tagval t c) /\
      mfields m b Ptrofs.zero 0 xs /\
      Forall2 (grel W m) vs xs.

  Hypothesis malloc_link:
    exists b, Genv.find_symbol ge _malloc = Some b /\
      Genv.find_funct ge (Vptr b Ptrofs.zero)
        = Some (Ctypes.External EF_malloc [tulong] tvoidptr cc_default).

  Lemma exec_malloc:
    forall le m r ty,
    exists b m',
      Clight2.exec_stmt ge empty_env le m
        (Scall (Some r) (Evar _malloc ty_malloc) [Esizeof ty tulong])
        E0 (PTree.set r (Vptr b Ptrofs.zero) le) m' Out_normal /\
      mem_incr m m' /\ Ple (Mem.nextblock m) b /\
      Mem.range_perm m' b 0 (Ptrofs.unsigned (Ptrofs.repr (sizeof ge ty))) Cur Freeable /\
      Mem.unchanged_on (fun b0 _ => b0 <> b) m m' /\
      Plt b (Mem.nextblock m').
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
    exists b, m2. split; [| split; [| split; [| split; [| split]]]].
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
    - eapply Mem.unchanged_on_trans.
      + eapply Mem.alloc_unchanged_on; exact Halloc.
      + eapply Mem.store_unchanged_on; [exact Hstore|].
        intros i _ Hc. apply Hc. rewrite Hbr. reflexivity.
    - erewrite Mem.nextblock_store by exact Hstore.
      eapply Mem.valid_new_block; exact Halloc.
  Qed.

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


  Lemma uci_correct:
    forall t c exs g s re g',
      mon_ok (uci t c exs g) (s, re) g' ->
      (Z.of_nat (Datatypes.length exs) <= Int.max_signed)%Z ->
      forall le (W: world) m vs xs,
        (forall b0, W b0 <> None -> Plt b0 (Mem.nextblock m)) ->
        Forall2 (fun e x => typeof e = tvalp /\
                   forall le2, (forall j, Plt j (gen_next g) -> le2 ! j = le ! j) ->
                               eval_expr ge empty_env le2 m e x) exs xs ->
        Forall2 (grel W m) vs xs ->
        exists le' W' m' x,
          Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
          wleW W m W' m' /\
          (forall b0, W' b0 <> None -> Plt b0 (Mem.nextblock m')) /\
          eval_expr ge empty_env le' m' re x /\
          concrete_rel W' m' t c vs x /\
          Ple (gen_next g) (gen_next g') /\
          (forall j, Plt j (gen_next g) -> le' ! j = le ! j) /\
          (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros t c exs g s re g' Hmon Hsmall le W m vs xs Hwf Hflds Hvr.
    assert (Hcast: Forall (fun x => val_casted x tvalp) xs).
    { clear -Hvr. induction Hvr; constructor; auto.
      eapply LowerClightCorrect.val_rel_casted; eassumption. }
    assert (HMu: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIs: Int.max_signed = 2147483647%Z) by reflexivity.
    assert (Hsz: size_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    assert (Hal: align_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    unfold uci in Hmon. monadInv Hmon. monadInv EQ. monadInv Hmon.
    set (p0 := gen_next g) in *.
    assert (Hp0eq: p0 = gen_next g) by reflexivity.
    destruct (exec_malloc le m p0 (Tarray tvalp (Z.of_nat (S (length exs))) noattr))
      as (b & m1 & Hexecmal & Hincr1 & Hbfresh & Hperm0 & Hunmal & Hbvalid).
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
      - pose proof (slot_addr p0 b Ptrofs.zero 0 le1 m1 Hp0le1 ltac:(simpl; lia)) as Hlv0.
        rewrite Ptrofs.add_zero_l in Hlv0.
        replace (8 * Z.of_nat 0)%Z with 0%Z in Hlv0 by lia. exact Hlv0.
      - apply eval_Econst_long.
      - apply sem_cast_tulong_tvalp.
      - eapply assign_loc_value; [reflexivity|].
        unfold Mem.storev. rewrite (Ptrofs.unsigned_repr 0) by lia. exact Hsttag. }
    assert (Hflds1: Forall2 (fun e x => typeof e = tvalp /\
                       eval_expr ge empty_env le1 m e x) exs xs).
    { assert (Hle1: LowerClightCorrect.le_incr (gen_next g) le le1).
      { intros j Hj. unfold le1. rewrite PTree.gso.
        - reflexivity.
        - intro Hc. subst j. rewrite Hp0eq in Hj. unfold Plt in Hj. lia. }
      eapply Forall2_impl; [|exact Hflds].
      intros e0 x0 [Hty Hev]. split; [exact Hty | exact (Hev le1 Hle1)]. }
    assert (Hpermsf: Mem.range_perm m2 b (foff 0) (foff (0 + length exs)) Cur Writable).
    { intros ofs Hofs. eapply Mem.perm_store_1; [exact Hsttag|].
      eapply Mem.perm_implies; [apply Hperm0|constructor].
      unfold foff in Hofs. lia. }
    assert (Hun2: Mem.unchanged_on (fun b0 _ => Mem.valid_block m b0) m m2).
    { eapply Mem.unchanged_on_trans.
      - eapply Mem.unchanged_on_implies; [exact Hunmal|].
        intros b0 ofs Hvb _. intro Hc. subst b0.
        red in Hvb. unfold Plt, Ple in *. lia.
      - eapply Mem.store_unchanged_on; [exact Hsttag|].
        intros j _ Hvb. red in Hvb. unfold Plt, Ple in *. lia. }
    destruct (store_fields_correct exs xs p0 b le1 m Hp0le1 Hbfresh Hflds1 Hcast 0 m2 Hun2
                ltac:(simpl; lia) Hpermsf)
      as (m' & Hexecsf & Hincr' & Hvf & Hpres & Hunsf).
    assert (Hldtag: Mem.load Mptr m' b 0 = Some (tagval t c)).
    { apply Hpres; [ unfold foff; rewrite Hsz; lia |].
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hsttag).
      unfold tagval, Mptr. rewrite Hptr64. reflexivity. }
    assert (HWb: W b = None).
    { destruct (W b) eqn:E; [|reflexivity].
      exfalso. pose proof (Hwf b ltac:(congruence)) as Hlt.
      unfold Plt, Ple in *. lia. }
    set (W' := fun b' => if eq_block b' b then Some kdef else W b') in *.
    assert (Hwext: wext W W').
    { intros b0 k0 Hb0. unfold W'. destruct (eq_block b0 b); [congruence|exact Hb0]. }
    assert (Hun: Mem.unchanged_on (fun b0 _ => W b0 <> None) m m').
    { eapply Mem.unchanged_on_implies with (P := fun b0 _ => b0 <> b).
      - eapply Mem.unchanged_on_trans; [exact Hunmal|].
        eapply Mem.unchanged_on_trans; [| exact Hunsf].
        eapply Mem.store_unchanged_on; [exact Hsttag|].
        intros j _ Hc. apply Hc. reflexivity.
      - intros b0 ofs Hb0 _. congruence. }
    assert (Hnb: Ple (Mem.nextblock m) (Mem.nextblock m'))
      by (apply (Mem.unchanged_on_nextblock _ _ _ Hun)).
    assert (Hbv': Plt b (Mem.nextblock m')).
    { rewrite <- (Mem.nextblock_store _ _ _ _ _ _ Hsttag) in Hbvalid.
      eapply Plt_Ple_trans;
        [exact Hbvalid | apply (Mem.unchanged_on_nextblock _ _ _ Hunsf)]. }
    exists le1, W', m', (Vptr b Ptrofs.zero). split.
    { eapply exec_Sseq_E0; [exact Hexecmal|].
      eapply exec_Sseq_E0; [exact Hexectag|]. exact Hexecsf. }
    split; [split; [exact Hwext | exact Hun]|].
    split.
    { intros b0 Hb0. unfold W' in Hb0. destruct (eq_block b0 b).
      - subst b0. exact Hbv'.
      - eapply Plt_Ple_trans; [apply Hwf; exact Hb0 | exact Hnb]. }
    split; [apply eval_Etempvar; exact Hp0le1|].
    split.
    { exists b, xs.
      split; [reflexivity|].
      split; [unfold W'; destruct (eq_block b b); congruence|].
      split; [rewrite slot_at_zero by (simpl; lia); exact Hldtag|]. split; [exact Hvf|].
      eapply Forall2_impl; [|exact Hvr].
      intros ?? Hr. eapply LowerClightCorrect.val_rel_incr;
        [exact Hr | split; [exact Hwext | exact Hun]]. }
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

  Fixpoint cascade (sv tg res: ident) (tagf: S.cname -> Z)
      (lbrs: list (S.cname * list (var * ident) * (statement * expr)))
      (default_arm: statement): statement :=
    match lbrs with
    | [] => default_arm
    | (c, binds, body) :: rest =>
        Sifthenelse
          (Ebinop Oeq (Etempvar tg tulong) (c_long (tagf c)) tint)
          (branch_arm sv res binds body)
          (cascade sv tg res tagf rest default_arm)
    end.

  Definition tagdefault (t: S.typename) (c: S.cname): Z := Z.of_nat (tag reg t c).

  Definition uei (t: S.typename): elim_impl :=
    fun scrut_e lbrs default_body =>
      sv  <- gensym tvalp ;;
      tg  <- gensym tulong ;;
      res <- gensym tvalp ;;
      ret (Ssequence (Sset sv scrut_e)
             (Ssequence (Sset tg (slot sv 0))
               (cascade sv tg res (tagdefault t) lbrs (branch_arm sv res [] default_body))),
           Etempvar res tvalp).

  Lemma uci_fresh: forall t c exs, trail_fresh (uci t c exs).
  Proof.
    intros t c exs. unfold uci.
    apply trail_fresh_bind; [apply trail_fresh_gensym|].
    intros p. apply trail_fresh_ret.
  Qed.

  Lemma uei_fresh: forall t se lbrs def, trail_fresh (uei t se lbrs def).
  Proof.
    intros t se lbrs def. unfold uei.
    apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros sv.
    apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros tg.
    apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros res.
    apply trail_fresh_ret.
  Qed.

  Lemma uci_typeof: forall t c exs s re g g',
      mon_ok (uci t c exs g) (s, re) g' -> typeof re = tvalp.
  Proof. intros. unfold uci in H. monadInv H; monadInv H. reflexivity. Qed.

  Lemma uei_typeof: forall t se lbrs def s re g g',
      mon_ok (uei t se lbrs def g) (s, re) g' -> typeof re = tvalp.
  Proof.
    intros. unfold uei in H.
    do 3 (monadInv H; monadInv EQ). monadInv H. reflexivity.
  Qed.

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
    forall sv tg res tagf le m pre c binds body post default_arm,
      le ! tg = Some (Vlong (Int64.repr (tagf c))) ->
      Forall (fun lb => Int64.eq (Int64.repr (tagf c))
                (Int64.repr (tagf (fst (fst lb)))) = false) pre ->
      forall le' m' o,
        Clight2.exec_stmt ge empty_env le m (branch_arm sv res binds body) E0 le' m' o ->
        Clight2.exec_stmt ge empty_env le m
          (cascade sv tg res tagf (pre ++ (c, binds, body) :: post) default_arm) E0 le' m' o.
  Proof.
    intros sv tg res tagf le m pre.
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
    forall sv tg res tagf le m lbrs c0 default_arm,
      le ! tg = Some (Vlong (Int64.repr (tagf c0))) ->
      Forall (fun lb => Int64.eq (Int64.repr (tagf c0))
                (Int64.repr (tagf (fst (fst lb)))) = false) lbrs ->
      forall le' m' o,
        Clight2.exec_stmt ge empty_env le m default_arm E0 le' m' o ->
        Clight2.exec_stmt ge empty_env le m
          (cascade sv tg res tagf lbrs default_arm) E0 le' m' o.
  Proof.
    intros sv tg res tagf le m lbrs c0 default_arm Htg.
    induction lbrs as [|lb lbrs IH]; intros Hall le' m' o Hdef.
    - exact Hdef.
    - destruct lb as [[c' binds'] body']. simpl.
      inversion Hall as [|lb0 lbrs0 Hlbf Hall']; subst.
      eapply exec_Sifthenelse.
      + apply cond_eval; exact Htg.
      + simpl in Hlbf. rewrite Hlbf. reflexivity.
      + apply IH; [exact Hall' | exact Hdef].
  Qed.

  Lemma mfields_inv_cons: forall m b ofs i x xs,
      mfields m b ofs i (x :: xs) ->
      Mem.load Mptr m b (slot_at ofs (S i)) = Some x /\ mfields m b ofs (S i) xs.
  Proof. intros m b ofs i x xs H. inversion H; subst; auto. Qed.

  Lemma bind_fields_correct:
    forall xs b ofs sv m binds i le,
      le ! sv = Some (Vptr b ofs) ->
      ~ In sv (map snd binds) ->
      NoDup (map snd binds) ->
      mfields m b ofs i xs ->
      Datatypes.length binds = Datatypes.length xs ->
      (Z.of_nat (i + Datatypes.length binds) <= Int.max_signed)%Z ->
      exists le',
        Clight2.exec_stmt ge empty_env le m (bind_fields sv i binds) E0 le' m Out_normal /\
        Forall2 (fun bd w => le' ! (snd bd) = Some w) binds xs /\
        (forall j, ~ In j (map snd binds) -> le' ! j = le ! j).
  Proof.
    intros xs b ofs sv m binds. revert xs.
    induction binds as [|[x0 id0] binds IH];
      intros xs i le Hsv Hsvnin Hnd Hvf Hlen Hbnd.
    - destruct xs; [|simpl in Hlen; lia].
      exists le. split; [apply exec_Sskip|]. split; [constructor|]. intros; reflexivity.
    - destruct xs as [|x1 xs1]; [simpl in Hlen; lia|].
      destruct (mfields_inv_cons _ _ _ _ _ _ Hvf) as [Hld Hvf'].
      simpl in Hsvnin, Hnd, Hlen, Hbnd.
      assert (HSi: (Z.of_nat (S i) <= Int.max_signed)%Z).
      { etransitivity; [| exact Hbnd]. rewrite <- Nat2Z.inj_le. lia. }
      assert (Hlen': Datatypes.length binds = Datatypes.length xs1) by lia.
      assert (Hbnd': (Z.of_nat (S i + Datatypes.length binds) <= Int.max_signed)%Z).
      { etransitivity; [| exact Hbnd]. rewrite <- Nat2Z.inj_le. lia. }
      assert (Heval: eval_expr ge empty_env le m (slot sv (S i)) x1).
      { eapply eval_Elvalue.
        - apply slot_addr; [exact Hsv | exact HSi].
        - eapply deref_loc_value; [reflexivity|].
          unfold Mem.loadv, slot_at in *. exact Hld. }
      inversion Hnd as [|? ? Hid0 Hnd']; subst.
      assert (Hsetsv: (PTree.set id0 x1 le) ! sv = Some (Vptr b ofs)).
      { rewrite PTree.gso; [exact Hsv|]. intro; subst; apply Hsvnin; left; reflexivity. }
      destruct (IH xs1 (S i) (PTree.set id0 x1 le) Hsetsv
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

  Hypothesis tags_lt: forall t c, (Z.of_nat (tag reg t c) < Int64.modulus)%Z.

  Lemma tagf_neq: forall (z1 z2: Z),
    (0 <= z1 <= Int64.max_unsigned)%Z ->
    (0 <= z2 <= Int64.max_unsigned)%Z ->
    z1 <> z2 ->
    Int64.eq (Int64.repr z1) (Int64.repr z2) = false.
  Proof.
    intros z1 z2 H1 H2 Hne. apply Int64.eq_false. intro Heq. apply Hne.
    apply (f_equal Int64.unsigned) in Heq.
    rewrite !Int64.unsigned_repr in Heq by assumption. exact Heq.
  Qed.

  Lemma tageq_neq: forall t c1 c2,
    tag reg t c1 <> tag reg t c2 ->
    Int64.eq (Int64.repr (tagdefault t c1)) (Int64.repr (tagdefault t c2)) = false.
  Proof.
    intros t c1 c2 Hne. unfold tagdefault. apply tagf_neq.
    - pose proof (tags_lt t c1). unfold Int64.max_unsigned. lia.
    - pose proof (tags_lt t c2). unfold Int64.max_unsigned. lia.
    - intro Heq. apply Hne. apply Nat2Z.inj. exact Heq.
  Qed.

  Lemma uei_res_shape: forall t scrut_e lbrs def g sbody res_e g',
      mon_ok (uei t scrut_e lbrs def g) (sbody, res_e) g' ->
      exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g').
  Proof.
    intros t scrut_e lbrs def g sbody res_e g' Hmon.
    unfold uei in Hmon.
    do 3 (monadInv Hmon; monadInv EQ). monadInv Hmon.
    rewrite ?gen_next_mk.
    eexists. split; [reflexivity|]. unfold Plt; lia.
  Qed.

  Lemma concrete_rel_boxed_inv: forall W m t c vs x,
      concrete_rel W m t c vs x -> boxed_inv W m (S.VConstr t c vs) x.
  Proof.
    intros W m t c vs x (b & xs & -> & Hown & Htag & Hmf & Hvs).
    exists b, xs.
    split; [reflexivity|]. split; [exact Hown|].
    split; [exact Htag|]. split; [exact Hmf|].
    symmetry; eapply Forall2_length; exact Hvs.
  Qed.

  Lemma wlekW_mfields: forall W m W' m' b ofs i xs,
      wlekW W m W' m' -> W b = Some kdef -> mfields m b ofs i xs -> mfields m' b ofs i xs.
  Proof.
    intros W m W' m' b ofs i xs Hw Hb Hmf.
    induction Hmf; [apply mf_nil|].
    eapply mf_cons; [eapply wlekW_load; eassumption | assumption].
  Qed.

  Lemma boxed_elim_hit: forall t c m b ofs xs n,
      uei_top t = uei t ->
      Mem.load Mptr m b (slot_at ofs 0) = Some (tagval t c) ->
      mfields m b ofs 0 xs ->
      Datatypes.length xs = n ->
      ehit t c n m (Vptr b ofs) xs.
  Proof.
    intros t c m b ofs xs n Huei Htagm Hmfm Hlen.
    assert (HMu: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIs: Int.max_signed = 2147483647%Z) by reflexivity.
    intros nbody scrut_e lbrs pre post binds sb eb sd def_e g sbody res_e g' le
      Hmon Hev Hsplit Hpre Hlenb Hbnd Hnd Hplt Hnb.
    subst lbrs.
    rewrite Huei in Hmon. unfold uei in Hmon.
    do 3 (monadInv Hmon; monadInv EQ). monadInv Hmon.
    rewrite ?gen_next_mk.
    set (res0 := Pos.succ (Pos.succ (gen_next g))) in *.
    set (tg0 := Pos.succ (gen_next g)) in *.
    set (sv0 := gen_next g) in *.
    assert (Hsv0: sv0 = gen_next g) by reflexivity.
    assert (Etg0: tg0 = Pos.succ (gen_next g)) by reflexivity.
    assert (Eres0: res0 = Pos.succ (Pos.succ (gen_next g))) by reflexivity.
    set (le1 := PTree.set sv0 (Vptr b ofs) le) in *.
    set (le2 := PTree.set tg0 (tagval t c) le1) in *.
    assert (Hsvtg: sv0 <> tg0) by (rewrite Hsv0, Etg0; lia).
    assert (Hsv1: le1 ! sv0 = Some (Vptr b ofs)) by (apply PTree.gss).
    assert (Hsv2: le2 ! sv0 = Some (Vptr b ofs))
      by (unfold le2; rewrite PTree.gso by exact Hsvtg; exact Hsv1).
    assert (Htg2: le2 ! tg0 = Some (tagval t c)) by (apply PTree.gss).
    assert (Hexsv: Clight2.exec_stmt ge empty_env le m (Sset sv0 scrut_e) E0 le1 m Out_normal)
      by (apply exec_Sset; exact Hev).
    assert (Hevtag: eval_expr ge empty_env le1 m (slot sv0 0) (tagval t c)).
    { eapply eval_Elvalue.
      - apply slot_addr; [exact Hsv1 | simpl; lia].
      - eapply deref_loc_value; [reflexivity|].
        unfold Mem.loadv, slot_at in *. exact Htagm. }
    assert (Hextg: Clight2.exec_stmt ge empty_env le1 m (Sset tg0 (slot sv0 0)) E0 le2 m Out_normal)
      by (apply exec_Sset; exact Hevtag).
    assert (Hlbx: Datatypes.length binds = Datatypes.length xs) by congruence.
    assert (Hlbnd: (Z.of_nat (0 + Datatypes.length binds) <= Int.max_signed)%Z).
    { rewrite Nat.add_0_l, Hlenb. exact Hbnd. }
    pose proof (bind_fields_correct xs b ofs sv0 m binds 0 le2 Hsv2
                  ltac:(intro Hc; pose proof (Hplt sv0 Hc) as Hp;
                        rewrite Hsv0 in Hp; exact (Plt_strict _ Hp))
                  Hnd Hmfm Hlbx Hlbnd)
      as (le3 & Hexbf & Hbf3 & Hfr3).
    assert (Hfrle: forall j, ~ In j (map snd binds) -> Plt j (gen_next g) -> le3 ! j = le ! j).
    { intros j Hjn Hjg. rewrite Hfr3 by exact Hjn. unfold le2.
      rewrite PTree.gso by (rewrite Etg0; unfold Plt in Hjg; lia).
      unfold le1. rewrite PTree.gso by (rewrite Hsv0; unfold Plt in Hjg; lia). reflexivity. }
    exists le3.
    split; [exact Hbf3|].
    split; [exact Hfrle|].
    intros le' m' x' Hexec Hev' Hfr.
    unfold le_incr in Hfr.
    exists (PTree.set res0 x' le').
    split.
    { eapply exec_Sseq_E0; [exact Hexsv|].
      eapply exec_Sseq_E0; [exact Hextg|].
      eapply cascade_hit.
      - exact Htg2.
      - eapply Forall_impl; [|exact Hpre].
        intros lb Hne. apply tageq_neq. apply not_eq_sym. exact Hne.
      - unfold branch_arm. eapply exec_Sseq_E0; [exact Hexbf|].
        eapply exec_Sseq_E0; [exact Hexec|]. apply exec_Sset; exact Hev'. }
    split; [apply eval_Etempvar; apply PTree.gss|].
    intros j Hjn Hjnb.
    assert (Hjg: Plt j (gen_next g)) by (unfold Plt, Ple in *; lia).
    rewrite PTree.gso by (rewrite Eres0; unfold Plt in Hjg; lia).
    rewrite Hfr by exact Hjnb. apply Hfrle; assumption.
  Qed.

  Lemma boxed_elim_miss: forall t c m b ofs,
      uei_top t = uei t ->
      Mem.load Mptr m b (slot_at ofs 0) = Some (tagval t c) ->
      emiss t c m (Vptr b ofs).
  Proof.
    intros t c m b ofs Huei Htagm.
    assert (HMu: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIs: Int.max_signed = 2147483647%Z) by reflexivity.
    intros nbody scrut_e lbrs sd def_e g sbody res_e g' le Hmon Hev Halldist Hnb.
    rewrite Huei in Hmon. unfold uei in Hmon.
    do 3 (monadInv Hmon; monadInv EQ). monadInv Hmon.
    rewrite ?gen_next_mk.
    set (res0 := Pos.succ (Pos.succ (gen_next g))) in *.
    set (tg0 := Pos.succ (gen_next g)) in *.
    set (sv0 := gen_next g) in *.
    assert (Hsv0: sv0 = gen_next g) by reflexivity.
    assert (Etg0: tg0 = Pos.succ (gen_next g)) by reflexivity.
    assert (Eres0: res0 = Pos.succ (Pos.succ (gen_next g))) by reflexivity.
    set (le1 := PTree.set sv0 (Vptr b ofs) le) in *.
    set (le2 := PTree.set tg0 (tagval t c) le1) in *.
    assert (Hsvtg: sv0 <> tg0) by (rewrite Hsv0, Etg0; lia).
    assert (Hsv1: le1 ! sv0 = Some (Vptr b ofs)) by (apply PTree.gss).
    assert (Htg2: le2 ! tg0 = Some (tagval t c)) by (apply PTree.gss).
    assert (Hexsv: Clight2.exec_stmt ge empty_env le m (Sset sv0 scrut_e) E0 le1 m Out_normal)
      by (apply exec_Sset; exact Hev).
    assert (Hevtag: eval_expr ge empty_env le1 m (slot sv0 0) (tagval t c)).
    { eapply eval_Elvalue.
      - apply slot_addr; [exact Hsv1 | simpl; lia].
      - eapply deref_loc_value; [reflexivity|].
        unfold Mem.loadv, slot_at in *. exact Htagm. }
    assert (Hextg: Clight2.exec_stmt ge empty_env le1 m (Sset tg0 (slot sv0 0)) E0 le2 m Out_normal)
      by (apply exec_Sset; exact Hevtag).
    assert (Hfrle: forall j, Plt j (gen_next g) -> le2 ! j = le ! j).
    { intros j Hjg. unfold le2. rewrite PTree.gso by (rewrite Etg0; unfold Plt in Hjg; lia).
      unfold le1. rewrite PTree.gso by (rewrite Hsv0; unfold Plt in Hjg; lia). reflexivity. }
    exists le2.
    split; [exact Hfrle|].
    intros le' m' x' Hexec Hev' Hfr.
    unfold le_incr in Hfr.
    exists (PTree.set res0 x' le').
    split.
    { eapply exec_Sseq_E0; [exact Hexsv|].
      eapply exec_Sseq_E0; [exact Hextg|].
      eapply cascade_miss.
      - exact Htg2.
      - eapply Forall_impl; [|exact Halldist].
        intros lb Hne. apply tageq_neq. apply not_eq_sym. exact Hne.
      - unfold branch_arm.
        eapply exec_Sseq_E0; [apply exec_Sskip|].
        eapply exec_Sseq_E0; [exact Hexec|]. apply exec_Sset; exact Hev'. }
    split; [apply eval_Etempvar; apply PTree.gss|].
    intros j Hjnb.
    assert (Hjg: Plt j (gen_next g)) by (unfold Plt, Ple in *; lia).
    rewrite PTree.gso by (rewrite Eres0; unfold Plt in Hjg; lia).
    rewrite Hfr by exact Hjnb. apply Hfrle; assumption.
  Qed.

  Lemma concrete_rel_grel: forall W m t c vs x,
      uei_top t = uei t ->
      vbackend (S.VConstr t c vs) = kdef ->
      (forall W' m', wlekW W m W' m' -> inv_top W' m' (S.VConstr t c vs) x) ->
      concrete_rel W m t c vs x ->
      grel W m (S.VConstr t c vs) x.
  Proof.
    intros W m t c vs x Huei Hvb Hinv (b & xs & -> & Hown & Htag & Hmf & Hvs).
    assert (Hlenx: Datatypes.length xs = Datatypes.length vs)
      by (symmetry; eapply Forall2_length; exact Hvs).
    eapply LowerClightCorrect.vr_constr with (ws := xs);
      [apply val_casted_ptr_ptr| |exact Hvs| |];
      [rewrite Hvb; exact Hinv | rewrite Hvb | rewrite Hvb].
    - intros W2 m2 Hincr.
      eapply boxed_elim_hit;
        [ exact Huei
        | eapply wlekW_load; eassumption
        | eapply wlekW_mfields; eassumption
        | exact Hlenx ].
    - intros W2 m2 Hincr.
      eapply boxed_elim_miss; [exact Huei | eapply wlekW_load; eassumption].
  Qed.

  Lemma deref_tvalp_inv: forall m b ofs bf v,
      deref_loc tvalp m b ofs bf v -> Mem.load Mptr m b (Ptrofs.unsigned ofs) = Some v.
  Proof.
    intros m b ofs bf v H. inversion H; subst; simpl in *; try discriminate.
    all: try (match goal with Hb: load_bitfield _ _ _ _ _ _ _ _ |- _ => inversion Hb end).
    all: match goal with Hm: By_value _ = By_value _ |- _ => injection Hm as Hm end;
         subst; assumption.
  Qed.

  Notation exec_seq_inv := (LowerClightCorrect.exec_seq_inv ge).
  Notation exec_set_inv := (LowerClightCorrect.exec_set_inv ge).
  Notation exec_skip_inv := (LowerClightCorrect.exec_skip_inv ge).
  Notation exec_ite_inv := (LowerClightCorrect.exec_ite_inv ge).

  Lemma eval_slot_inv: forall le m sv b ofs i v,
      le ! sv = Some (Vptr b ofs) ->
      (Z.of_nat i <= Int.max_signed)%Z ->
      eval_expr ge empty_env le m (slot sv i) v ->
      Mem.load Mptr m b (slot_at ofs i) = Some v.
  Proof.
    intros le m sv b ofs i v Hsv Hi Hev.
    unfold slot in Hev.
    inversion Hev; subst;
      match goal with
      | Hlv: eval_lvalue _ _ _ _ (Ederef _ _) _ _ _, Hd: deref_loc _ _ _ _ _ _ |- _ =>
          rename Hlv into HLV; rename Hd into HD
      end.
    inversion HLV; subst;
      match goal with Hea: eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => rename Hea into HEA end.
    destruct (LowerClightCorrect.eval_binop_inv ge _ _ _ _ _ _ _ _ HEA)
      as (u1 & u2 & Hu1 & Hu2 & Hsem).
    apply (LowerClightCorrect.eval_Etempvar_inv ge) in Hu1.
    rewrite Hsv in Hu1. injection Hu1 as Hu1. subst u1.
    inversion Hu2; subst;
      [| match goal with Hl: eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end].
    change (typeof (Etempvar sv (Tpointer tvalp noattr))) with (Tpointer tvalp noattr) in Hsem.
    change (typeof (c_int (Z.of_nat i))) with tint in Hsem.
    rewrite (slot_sem m b ofs i Hi) in Hsem.
    injection Hsem as Hsem1 Hsem2. subst.
    unfold slot_at. exact (deref_tvalp_inv _ _ _ _ _ HD).
  Qed.

  Lemma bind_fields_inv: forall binds sv b ofs i le m le' m',
      le ! sv = Some (Vptr b ofs) ->
      ~ In sv (map snd binds) ->
      NoDup (map snd binds) ->
      (Z.of_nat (i + Datatypes.length binds) <= Int.max_signed)%Z ->
      Clight2.exec_stmt ge empty_env le m (bind_fields sv i binds) E0 le' m' Out_normal ->
      m' = m /\
      (forall k bd, nth_error binds k = Some bd ->
         exists w, Mem.load Mptr m b (slot_at ofs (S (i + k))) = Some w /\
                   le' ! (snd bd) = Some w) /\
      (forall j, ~ In j (map snd binds) -> le' ! j = le ! j).
  Proof.
    assert (HIs: Int.max_signed = 2147483647%Z) by reflexivity.
    induction binds as [|[x id] binds IH];
      intros sv b ofs i le m le' m' Hsv Hnin Hnd Hb Hexec.
    - destruct (exec_skip_inv _ _ _ _ _ Hexec) as [-> ->].
      split; [reflexivity|].
      split; [intros k bd Hk; destruct k; discriminate Hk|].
      intros; reflexivity.
    - destruct (exec_seq_inv _ _ _ _ _ _ _ Hexec) as (le1 & m1 & Hex1 & Hrest).
      destruct (exec_set_inv _ _ _ _ _ _ _ Hex1) as (v & Hev & Hle1 & Hm1).
      subst le1 m1.
      assert (Hload: Mem.load Mptr m b (slot_at ofs (S i)) = Some v).
      { eapply eval_slot_inv; [exact Hsv | | exact Hev].
        simpl in Hb. rewrite Nat2Z.inj_succ. lia. }
      simpl in Hnin. apply Decidable.not_or in Hnin as [Hne Hnin'].
      inversion Hnd as [|? ? Hnid Hnd']; subst.
      assert (Hsv1: (PTree.set id v le) ! sv = Some (Vptr b ofs))
        by (rewrite PTree.gso by (apply not_eq_sym; exact Hne); exact Hsv).
      destruct (IH sv b ofs (S i) (PTree.set id v le) m le' m' Hsv1 Hnin' Hnd'
                  ltac:(simpl in Hb; lia) Hrest)
        as (Hm & Hbinds & Hfr).
      split; [exact Hm|].
      split.
      + intros k bd Hk. destruct k as [|k'].
        * simpl in Hk. injection Hk as Hk. subst bd. simpl.
          exists v. rewrite Nat.add_0_r. split; [exact Hload|].
          rewrite Hfr by exact Hnid. apply PTree.gss.
        * simpl in Hk.
          destruct (Hbinds k' bd Hk) as (w & Hw & Hle).
          exists w. split; [|exact Hle].
          replace (i + S k')%nat with (S i + k')%nat by lia. exact Hw.
      + intros j Hj. simpl in Hj. apply Decidable.not_or in Hj as [Hj1 Hj2].
        rewrite Hfr by exact Hj2. rewrite PTree.gso by (apply not_eq_sym; exact Hj1).
        reflexivity.
  Qed.

  Definition pid (k: nat): ident := Pos.of_succ_nat (S (S k)).

  Lemma pid_to_nat: forall k, Pos.to_nat (pid k) = S (S (S k)).
  Proof. intros k. unfold pid. rewrite SuccNat2Pos.id_succ. reflexivity. Qed.

  Lemma pid_lt: forall a b, (a < b)%nat -> Plt (pid a) (pid b).
  Proof.
    intros a b H. unfold Plt. apply Pos2Nat.inj_lt. rewrite !pid_to_nat. lia.
  Qed.

  Lemma pid_inj: forall a b, pid a = pid b -> a = b.
  Proof.
    intros a b H.
    assert (Hn: Pos.to_nat (pid a) = Pos.to_nat (pid b)) by (rewrite H; reflexivity).
    rewrite !pid_to_nat in Hn. lia.
  Qed.

  Lemma pid_ne_1: forall k, pid k <> 1%positive.
  Proof.
    intros k H. assert (Hn: Pos.to_nat (pid k) = 1%nat) by (rewrite H; reflexivity).
    rewrite pid_to_nat in Hn. lia.
  Qed.

  Lemma pid_ne_2: forall k, pid k <> 2%positive.
  Proof.
    intros k H. assert (Hn: Pos.to_nat (pid k) = 2%nat) by (rewrite H; reflexivity).
    rewrite pid_to_nat in Hn. lia.
  Qed.

  Fixpoint probe_binds_from (base n: nat): list (S.var * ident) :=
    match n with
    | O => []
    | S n' => (""%string, pid base) :: probe_binds_from (S base) n'
    end.

  Definition probe_binds (n: nat): list (S.var * ident) := probe_binds_from 0 n.

  Lemma probe_binds_from_length: forall n base,
      Datatypes.length (probe_binds_from base n) = n.
  Proof. induction n; intros base; simpl; [reflexivity | rewrite IHn; reflexivity]. Qed.

  Lemma probe_binds_length: forall n, Datatypes.length (probe_binds n) = n.
  Proof. intros n. apply probe_binds_from_length. Qed.

  Lemma probe_binds_from_nth: forall n base k, (k < n)%nat ->
      nth_error (probe_binds_from base n) k = Some (""%string, pid (base + k)).
  Proof.
    induction n as [|n' IH]; intros base k Hk; [lia|].
    destruct k as [|k']; simpl.
    - rewrite Nat.add_0_r. reflexivity.
    - rewrite (IH (S base) k' ltac:(lia)). replace (S base + k')%nat with (base + S k')%nat by lia.
      reflexivity.
  Qed.

  Lemma probe_binds_nth: forall n k, (k < n)%nat ->
      nth_error (probe_binds n) k = Some (""%string, pid k).
  Proof.
    intros n k Hk. unfold probe_binds. rewrite (probe_binds_from_nth n 0 k Hk). reflexivity.
  Qed.

  Lemma probe_binds_from_in: forall n base j,
      In j (map snd (probe_binds_from base n)) ->
      exists k, (k < n)%nat /\ j = pid (base + k).
  Proof.
    induction n as [|n' IH]; intros base j Hin; simpl in Hin; [contradiction|].
    destruct Hin as [Hj | Hin].
    - exists 0%nat. rewrite Nat.add_0_r. split; [lia | symmetry; exact Hj].
    - destruct (IH (S base) j Hin) as (k & Hk & Hj).
      exists (S k). split; [lia|]. rewrite Hj. f_equal. lia.
  Qed.

  Lemma probe_binds_in: forall n j,
      In j (map snd (probe_binds n)) -> exists k, (k < n)%nat /\ j = pid k.
  Proof.
    intros n j Hin. destruct (probe_binds_from_in n 0 j Hin) as (k & Hk & Hj).
    exists k. split; [exact Hk | exact Hj].
  Qed.

  Lemma probe_binds_from_nodup: forall n base, NoDup (map snd (probe_binds_from base n)).
  Proof.
    induction n as [|n' IH]; intros base; simpl; [constructor|].
    constructor; [|apply IH].
    intro Hin. destruct (probe_binds_from_in n' (S base) _ Hin) as (k & Hk & Hj).
    apply pid_inj in Hj. lia.
  Qed.

  Lemma probe_binds_nodup: forall n, NoDup (map snd (probe_binds n)).
  Proof. intros n. apply probe_binds_from_nodup. Qed.

  Lemma forall2_nth_error_l: forall A B (P: A -> B -> Prop) l1 l2 k a,
      Forall2 P l1 l2 -> nth_error l1 k = Some a ->
      exists b, nth_error l2 k = Some b /\ P a b.
  Proof.
    intros A B P l1 l2 k a H. revert k.
    induction H as [|x y l1' l2' Hxy H IH]; intros k Hk; [destruct k; discriminate Hk|].
    destruct k as [|k']; simpl in Hk.
    - injection Hk as Hk. subst x. exists y. split; [reflexivity | exact Hxy].
    - apply IH; exact Hk.
  Qed.

  Lemma elim_hit_length: forall t c m b ofs ws n,
      uei_top t = uei t ->
      (Z.of_nat n <= Int.max_signed)%Z ->
      LowerClightCorrect.elim_hit reg ge uei_top t c n m (Vptr b ofs) ws ->
      Datatypes.length ws = n.
  Proof.
    intros t c m b ofs ws n UEI HB HIT.
    set (pb := probe_binds n) in *.
    set (G := pid n) in *.
    set (ple := PTree.set 1%positive (Vptr b ofs) (PTree.empty val)) in *.
    set (pg := mkgenerator G (@nil (ident * type))) in *.
    set (psc := Etempvar 1%positive tvalp) in *.
    set (pbad := Etempvar 2%positive tvalp) in *.
    set (plbrs := [(c, pb, (Sskip, pbad))]) in *.
    set (psbody := Ssequence (Sset G psc)
                     (Ssequence (Sset (Pos.succ G) (slot G 0))
                        (cascade G (Pos.succ G) (Pos.succ (Pos.succ G)) (tagdefault t) plbrs
                           (branch_arm G (Pos.succ (Pos.succ G)) [] (Sskip, pbad))))) in *.
    assert (Hmon: mon_ok (uei_top t psc plbrs (Sskip, pbad) pg)
                    (psbody, Etempvar (Pos.succ (Pos.succ G)) tvalp)
                    (mkgenerator (Pos.succ (Pos.succ (Pos.succ G)))
                       [(Pos.succ (Pos.succ G), tvalp); (Pos.succ G, tulong); (G, tvalp)])).
    { rewrite UEI. unfold uei. eexists. reflexivity. }
    assert (Hev: eval_expr ge empty_env ple m psc (Vptr b ofs))
      by (apply eval_Etempvar; apply PTree.gss).
    destruct (HIT G psc plbrs [] [] pb Sskip pbad Sskip pbad pg psbody
                (Etempvar (Pos.succ (Pos.succ G)) tvalp) _ ple Hmon Hev eq_refl (Forall_nil _)
                ltac:(unfold pb; apply probe_binds_length) HB (probe_binds_nodup n)
                ltac:(intros i Hi; destruct (probe_binds_in n i Hi) as (j & Hj & ->);
                      unfold pg; simpl; apply pid_lt; exact Hj)
                (Ple_refl _))
      as (le0 & Hbind & _ & _).
    rewrite <- (Forall2_length Hbind). unfold pb. apply probe_binds_length.
  Qed.

  Lemma elim_hit_field: forall t c m b ofs ws n k w,
      uei_top t = uei t ->
      (Z.of_nat n <= Int.max_signed)%Z ->
      Datatypes.length ws = n ->
      LowerClightCorrect.elim_hit reg ge uei_top t c n m (Vptr b ofs) ws ->
      nth_error ws k = Some w ->
      Mem.load Mptr m b (slot_at ofs (S k)) = Some w.
  Proof.
    intros t c m b ofs ws n k w UEI HB Hlen HIT Hwk.
    assert (HIs: Int.max_signed = 2147483647%Z) by reflexivity.
    assert (Hkn: (k < n)%nat)
      by (rewrite <- Hlen; apply nth_error_Some; rewrite Hwk; discriminate).
    set (pb := probe_binds n) in *.
    set (G := pid n) in *.
    set (ple := PTree.set 1%positive (Vptr b ofs) (PTree.empty val)) in *.
    set (pg := mkgenerator G (@nil (ident * type))) in *.
    set (psc := Etempvar 1%positive tvalp) in *.
    set (pbad := Etempvar 2%positive tvalp) in *.
    set (peb := Etempvar (pid k) tvalp) in *.
    set (plbrs := [(c, pb, (Sskip, peb))]) in *.
    assert (HG2: (2 < G)%positive).
    { unfold G. apply Pos2Nat.inj_lt. rewrite pid_to_nat. simpl. lia. }
    set (psbody := Ssequence (Sset G psc)
                     (Ssequence (Sset (Pos.succ G) (slot G 0))
                        (cascade G (Pos.succ G) (Pos.succ (Pos.succ G)) (tagdefault t) plbrs
                           (branch_arm G (Pos.succ (Pos.succ G)) [] (Sskip, pbad))))) in *.
    assert (Hmon: mon_ok (uei_top t psc plbrs (Sskip, pbad) pg)
                    (psbody, Etempvar (Pos.succ (Pos.succ G)) tvalp)
                    (mkgenerator (Pos.succ (Pos.succ (Pos.succ G)))
                       [(Pos.succ (Pos.succ G), tvalp); (Pos.succ G, tulong); (G, tvalp)])).
    { rewrite UEI. unfold uei. eexists. reflexivity. }
    assert (Hev: eval_expr ge empty_env ple m psc (Vptr b ofs))
      by (apply eval_Etempvar; apply PTree.gss).
    destruct (HIT G psc plbrs [] [] pb Sskip peb Sskip pbad pg psbody
                (Etempvar (Pos.succ (Pos.succ G)) tvalp) _ ple Hmon Hev eq_refl (Forall_nil _)
                ltac:(unfold pb; apply probe_binds_length) HB (probe_binds_nodup n)
                ltac:(intros i Hi; destruct (probe_binds_in n i Hi) as (j & Hj & ->);
                      unfold pg; simpl; apply pid_lt; exact Hj)
                (Ple_refl _))
      as (le0 & Hbind & Hfr0 & Hsim).
    destruct (forall2_nth_error_l _ _ _ _ _ k (""%string, pid k) Hbind
                (probe_binds_nth n k Hkn)) as (w' & Hw'k & Hlew).
    rewrite Hwk in Hw'k. injection Hw'k as Hw'k. subst w'.
    simpl in Hlew.
    destruct (Hsim le0 m w ltac:(apply exec_Sskip)
                ltac:(apply eval_Etempvar; exact Hlew)
                ltac:(apply LowerClightCorrect.le_incr_refl))
      as (le'' & Hexec & Hevres & _).
    destruct (exec_seq_inv _ _ _ _ _ _ _ Hexec) as (leA & mA & HexA & HrestA).
    destruct (exec_set_inv _ _ _ _ _ _ _ HexA) as (v0 & Hev0 & HleA & HmA).
    subst leA mA.
    apply (LowerClightCorrect.eval_Etempvar_inv ge) in Hev0.
    unfold ple in Hev0. rewrite PTree.gss in Hev0. injection Hev0 as Hev0. subst v0.
    destruct (exec_seq_inv _ _ _ _ _ _ _ HrestA) as (leB & mB & HexB & Hcasc).
    destruct (exec_set_inv _ _ _ _ _ _ _ HexB) as (v1 & Hev1 & HleB & HmB).
    subst leB mB.
    destruct (exec_ite_inv _ _ _ _ _ _ _ _ _ Hcasc) as (vc & bb & Hevc & Hbv & Harm).
    assert (HsvG: (PTree.set (Pos.succ G) v1
                     (PTree.set G (Vptr b ofs) ple)) ! G
                  = Some (Vptr b ofs))
      by (rewrite PTree.gso by lia; apply PTree.gss).
    destruct bb.
    - unfold branch_arm in Harm.
      destruct (exec_seq_inv _ _ _ _ _ _ _ Harm) as (le3 & m3 & Hbf & Hrest3).
      assert (HnsvG: ~ In G (map snd pb)).
      { intro Hin. destruct (probe_binds_in n G Hin) as (j & Hj & HG).
        unfold G in HG. apply pid_inj in HG. lia. }
      destruct (bind_fields_inv pb G b ofs 0 _ m le3 m3 HsvG HnsvG (probe_binds_nodup n)
                  ltac:(unfold pb; rewrite Nat.add_0_l, probe_binds_length; exact HB) Hbf)
        as (Hm3 & Hbinds3 & _).
      subst m3.
      destruct (Hbinds3 k (""%string, pid k) (probe_binds_nth n k Hkn)) as (w2 & Hload2 & Hle3).
      simpl in Hle3.
      destruct (exec_seq_inv _ _ _ _ _ _ _ Hrest3) as (le4 & m4 & Hsk & Hset).
      destruct (exec_skip_inv _ _ _ _ _ Hsk) as [Hle4 Hm4]. subst le4 m4.
      destruct (exec_set_inv _ _ _ _ _ _ _ Hset) as (vr & Hevr & Hler & Hmr).
      subst le''.
      apply (LowerClightCorrect.eval_Etempvar_inv ge) in Hevr.
      rewrite Hle3 in Hevr. injection Hevr as Hevr. subst vr.
      apply (LowerClightCorrect.eval_Etempvar_inv ge) in Hevres.
      rewrite PTree.gss in Hevres. injection Hevres as Hevres. subst w2.
      rewrite Nat.add_0_l in Hload2. exact Hload2.
    - exfalso. unfold branch_arm in Harm.
      destruct (exec_seq_inv _ _ _ _ _ _ _ Harm) as (le3 & m3 & Hsk1 & Hrest3).
      destruct (exec_skip_inv _ _ _ _ _ Hsk1) as [Hle3 Hm3]. subst le3 m3.
      destruct (exec_seq_inv _ _ _ _ _ _ _ Hrest3) as (le4 & m4 & Hsk2 & Hset).
      destruct (exec_skip_inv _ _ _ _ _ Hsk2) as [Hle4 Hm4]. subst le4 m4.
      destruct (exec_set_inv _ _ _ _ _ _ _ Hset) as (vb & Hevb & _ & _).
      apply (LowerClightCorrect.eval_Etempvar_inv ge) in Hevb.
      rewrite PTree.gso in Hevb by lia.
      rewrite PTree.gso in Hevb by lia.
      unfold ple in Hevb. rewrite PTree.gso in Hevb by discriminate.
      rewrite PTree.gempty in Hevb. discriminate Hevb.
  Qed.

  Lemma probe_field: forall W m t c vs x k vk,
      uei_top t = uei t ->
      (Z.of_nat (Datatypes.length vs) <= Int.max_signed)%Z ->
      boxed_inv W m (S.VConstr t c vs) x ->
      grel W m (S.VConstr t c vs) x ->
      nth_error vs k = Some vk ->
      exists b w,
        x = Vptr b Ptrofs.zero /\
        Mem.load Mptr m b (slot_at Ptrofs.zero (S k)) = Some w /\
        grel W m vk w.
  Proof.
    intros W m t c vs x k vk UEI HB BINV GREL Hk.
    destruct BINV as (b & xs0 & Hx & Hown & Htag & Hmf & Hlen0).
    destruct (LowerClightCorrect.val_rel_hit reg fenv ge uei_top uai backend vbackend inv_top
                W m t c vs x GREL) as (ws & Hws & HIT0).
    pose proof (HIT0 W m (LowerClightCorrect.wlek_nil backend _ W m)) as HIT.
    destruct (forall2_nth_error_l _ _ _ _ _ k vk Hws Hk) as (w & Hwk & Hgw).
    assert (Hlw: Datatypes.length ws = Datatypes.length vs)
      by (symmetry; eapply Forall2_length; exact Hws).
    exists b, w. split; [exact Hx|]. split; [|exact Hgw].
    subst x.
    eapply elim_hit_field;
      [exact UEI | exact HB | exact Hlw | exact HIT | exact Hwk].
  Qed.

  Lemma forall2_from_nth: forall A B (P: A -> B -> Prop) l1 l2,
      Datatypes.length l1 = Datatypes.length l2 ->
      (forall k a b, nth_error l1 k = Some a -> nth_error l2 k = Some b -> P a b) ->
      Forall2 P l1 l2.
  Proof.
    induction l1 as [|a l1 IH]; intros l2 Hlen Hnth;
      destruct l2 as [|b l2]; simpl in Hlen; try discriminate.
    - constructor.
    - constructor.
      + exact (Hnth 0%nat a b eq_refl eq_refl).
      + apply IH; [lia|]. intros k a0 b0 Ha Hb.
        exact (Hnth (S k) a0 b0 Ha Hb).
  Qed.

  Lemma grel_concrete_rel: forall W m t c vs x,
      uei_top t = uei t ->
      (Z.of_nat (Datatypes.length vs) <= Int.max_signed)%Z ->
      boxed_inv W m (S.VConstr t c vs) x ->
      grel W m (S.VConstr t c vs) x ->
      concrete_rel W m t c vs x.
  Proof.
    intros W m t c vs x UEI HB BINV GREL.
    pose proof BINV as BINV'.
    destruct BINV' as (b & xs0 & Hx & Hown & Htag & Hmf & Hlen).
    exists b, xs0. split; [exact Hx|]. split; [exact Hown|].
    split; [exact Htag|]. split; [exact Hmf|].
    apply forall2_from_nth; [symmetry; exact Hlen|].
    intros k vk wk Hvk Hwk.
    destruct (probe_field W m t c vs x k vk UEI HB BINV GREL Hvk)
      as (b' & w & Hx' & Hlw & Hgw).
    rewrite Hx in Hx'. injection Hx' as Hx'. subst b'.
    pose proof (mfields_nth m b Ptrofs.zero 0 xs0 k wk Hmf Hwk) as Hlw'.
    rewrite Nat.add_0_l in Hlw'.
    rewrite Hlw in Hlw'. injection Hlw' as Hlw'. subst wk. exact Hgw.
  Qed.

  Hypothesis constrs_small:
    forall t c ats, S.has_constructor reg t c ats ->
      (Z.of_nat (Datatypes.length ats) <= Int.max_signed)%Z.

  Hypothesis funs_small:
    forall f xs body tlab,
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      (Z.of_nat (Datatypes.length xs) + 1 <= Int.max_signed)%Z.

  Variable custom_funs: list (S.var * custom_impl).

  Variable alloc_ok: S.typename -> S.cname -> list S.value -> Prop.
  Variable alloc_ok_clos: S.var -> list S.value -> Prop.

  Hypothesis uei_top_boxed: forall t, uei_top t = uei t.
  Hypothesis vbackend_kdef: forall t c vs, vbackend (S.VConstr t c vs) = kdef.
  Hypothesis vbackend_kdef_clos: forall f vs, vbackend (S.VClos f vs) = kdef.
  Hypothesis inv_top_boxed: forall W m v x, boxed_inv W m v x -> inv_top W m v x.

  Lemma uei_res_shape': forall t scrut_e lbrs def g sbody res_e g',
      mon_ok (uei_top t scrut_e lbrs def g) (sbody, res_e) g' ->
      exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g').
  Proof.
    intros t scrut_e lbrs def g sbody res_e g' Hmon.
    rewrite uei_top_boxed in Hmon. eapply uei_res_shape; exact Hmon.
  Qed.

  Lemma uci_correct':
    forall t c exs g s re g',
      mon_ok (uci t c exs g) (s, re) g' ->
      (Z.of_nat (Datatypes.length exs) <= Int.max_signed)%Z ->
      forall le (W: world) m vs xs,
        wfW W m ->
        Forall2 (fun e x => typeof e = tvalp /\
                   forall le2, le_incr (gen_next g) le le2 ->
                               eval_expr ge empty_env le2 m e x) exs xs ->
        Forall2 (grel W m) vs xs ->
        forall argtypes, S.has_constructor reg t c argtypes ->
        Forall2 S.value_has_type vs argtypes ->
        Forall (S.wf_value reg) vs ->
        alloc_ok t c vs ->
        exists le' W' m' x,
          Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
          LowerClightCorrect.wpres reg fenv ge uei_top uai backend vbackend inv_top W m W' m' /\
          wfW W' m' /\
          eval_expr ge empty_env le' m' re x /\
          grel W' m' (S.VConstr t c vs) x /\
          Ple (gen_next g) (gen_next g') /\
          le_incr (gen_next g) le le' /\
          (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros t c exs g s re g' Hmon Hsmall le W m vs xs Hwf0 Hflds Hvr argtypes Hhc Hwt Hwf _.
    destruct (uci_correct t c exs g s re g' Hmon Hsmall le W m vs xs
                (wfW_blocks W m Hwf0) Hflds Hvr)
      as (le' & W' & m' & x & Hexec & Hincr & Hwfw' & Hev & Hbx & Hple & Hfr & Hri).
    exists le', W', m', x.
    split; [exact Hexec|].
    split; [apply LowerClightCorrect.wle_wpres; exact Hincr|].
    split; [eapply wfW_step; [exact Hwfw' | exact Hwf0 | exact Hincr]|].
    split; [exact Hev|].
    split; [apply concrete_rel_grel;
            [ apply uei_top_boxed
            | apply vbackend_kdef
            | intros W2 m2 Hincr2; apply inv_top_boxed;
              eapply boxed_inv_incr;
              [apply concrete_rel_boxed_inv; exact Hbx | exact Hincr2]
            | exact Hbx ]|].
    split; [exact Hple|].
    split; [exact Hfr|].
    exact Hri.
  Qed.

  Hypothesis fenv_arity:
    forall f fid n xs body tlab,
      fenv f = Some (fid, n) ->
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      n = Datatypes.length xs.

  Hypothesis fenv_symbol:
    forall f fid n xs body tlab,
      fenv f = Some (fid, n) ->
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      exists bf, Genv.find_symbol ge fid = Some bf.

  Hypothesis fun_compiled:
    forall f fid n xs body tlab,
      fenv f = Some (fid, n) ->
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
        mon_ok (lower_exp fenv uci uei_top uti uai rho body g1) (s, e) g2 /\
        typeof e = tvalp.

  Hypothesis forward_sim_funcall_custom:
    forall f fid n fd xs body tlab vs v (W: world) m vals,
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      find (fun '(id, _) => String.eqb id f) custom_funs = Some (f, fd) ->
      fenv f = Some (fid, n) ->
      Datatypes.length xs = Datatypes.length vs ->
      S.eval reg alloc_ok alloc_ok_clos Phi (S.extend_env_list S.ENil (map fst xs) vs) body v ->
      Forall (S.wf_value reg) vs ->
      Forall2 (grel W m) vs vals ->
      wfW W m ->
      exists W' m' vres,
        has_call ge fid (ty_fn_n (Datatypes.length xs)) vals m m' vres /\
          LowerClightCorrect.wpres reg fenv ge uei_top uai backend vbackend inv_top W m W' m' /\
          wfW W' m' /\
          grel W' m' v vres.

  Hypothesis Phi_wf:
    forall f xs body tlab,
      S.lookup_fun Phi f = Some (xs, body, tlab) -> exp_wf reg body.

  Lemma uti_correct':
    forall f exs g s te g',
      mon_ok (uti f exs g) (s, te) g' ->
      (Z.of_nat (Datatypes.length exs) + 1 <= Int.max_signed)%Z ->
      forall le (W: world) m vs xs,
        wfW W m ->
        Forall2 (fun e x => typeof e = tvalp /\
                   forall le2, le_incr (gen_next g) le le2 ->
                               eval_expr ge empty_env le2 m e x) exs xs ->
        Forall2 (grel W m) vs xs ->
        forall params body tlab,
          S.lookup_fun Phi f = Some (params, body, tlab) ->
          (Datatypes.length vs <= Datatypes.length params)%nat ->
          Forall (S.wf_value reg) vs ->
          alloc_ok_clos f vs ->
          exists le' W' m' x,
            Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
            LowerClightCorrect.wpres reg fenv ge uei_top uai backend vbackend inv_top W m W' m' /\
            wfW W' m' /\
            eval_expr ge empty_env le' m' te x /\
            grel W' m' (S.VClos f vs) x /\
            Ple (gen_next g) (gen_next g') /\
            le_incr (gen_next g) le le' /\
            (exists ri, te = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros f exs g s te g' Hmon Hsmall le W m vs xs Hwfw Hflds Hvr params body tlab
      Hlk Hlenvs Hwf _.
    pose proof (wfW_blocks W m Hwfw) as Hwf0.
    assert (Hcast: Forall (fun x => val_casted x tvalp) xs).
    { clear -Hvr. induction Hvr; constructor; auto.
      eapply LowerClightCorrect.val_rel_casted; eassumption. }
    assert (Hlenx: Datatypes.length xs = Datatypes.length vs)
      by (symmetry; eapply Forall2_length; exact Hvr).
    assert (Hlene: Datatypes.length exs = Datatypes.length xs)
      by (eapply Forall2_length; exact Hflds).
    pose proof Int.min_signed_neg as Hmsn.
    assert (HMu: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIs: Int.max_signed = 2147483647%Z) by reflexivity.
    assert (Hsz: size_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    assert (Hal: align_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    unfold uti in Hmon.
    destruct (fenv f) as [[fid n]|] eqn:Ef; [|destruct Hmon as [i Hi]; discriminate Hi].
    destruct (fenv_symbol _ _ _ _ _ _ Ef Hlk) as [bf Hsymf].
    assert (Hnmax: (n <= prog_max_arity Phi)%nat).
    { rewrite (fenv_arity _ _ _ _ _ _ Ef Hlk). eapply lookup_fun_max_arity; exact Hlk. }
    assert (Hnb: (Z.of_nat n + 1 <= Int.max_signed)%Z).
    { rewrite (fenv_arity _ _ _ _ _ _ Ef Hlk). eapply funs_small; exact Hlk. }
    monadInv Hmon. monadInv EQ. monadInv Hmon.
    set (p0 := gen_next g) in *.
    assert (Hp0eq: p0 = gen_next g) by reflexivity.
    destruct (exec_malloc le m p0 (Tarray tvalp (2 + Z.of_nat (Datatypes.length exs)) noattr))
      as (b & m1 & Hexecmal & Hincr1 & Hbfresh & Hperm0 & Hunmal & Hbvalid).
    set (le1 := PTree.set p0 (Vptr b Ptrofs.zero) le) in *.
    assert (Hp0le1: le1 ! p0 = Some (Vptr b Ptrofs.zero)) by (apply PTree.gss).
    assert (Hszt: sizeof ge (Tarray tvalp (2 + Z.of_nat (Datatypes.length exs)) noattr)
                   = (8 * (2 + Z.of_nat (Datatypes.length exs)))%Z).
    { change (sizeof ge tvalp * Z.max 0 (2 + Z.of_nat (Datatypes.length exs))
              = 8 * (2 + Z.of_nat (Datatypes.length exs)))%Z.
      rewrite sizeof_tvalp, Z.max_r by lia. reflexivity. }
    rewrite Hszt, (Ptrofs.unsigned_repr (8 * (2 + Z.of_nat (Datatypes.length exs))))
      in Hperm0 by lia.
    assert (Hva0: Mem.valid_access m1 Mptr b 0 Writable).
    { split.
      - intros ofs Hofs. eapply Mem.perm_implies; [apply Hperm0|constructor].
        rewrite Hsz in Hofs. lia.
      - rewrite Hal. apply Z.divide_0_r. }
    destruct (Mem.valid_access_store m1 Mptr b 0 (Vptr bf Ptrofs.zero) Hva0) as [m2 Hstfp].
    assert (Hincr2: mem_incr m m2)
      by (eapply mem_incr_store_fresh; [exact Hincr1|exact Hbfresh|exact Hstfp]).
    assert (Hexecfp: Clight2.exec_stmt ge empty_env le1 m1
                       (Sassign (slot p0 0) (Evar fid (ty_fn_n n))) E0 le1 m2 Out_normal).
    { eapply exec_Sassign.
      - pose proof (slot_addr p0 b Ptrofs.zero 0 le1 m1 Hp0le1 ltac:(simpl; lia)) as Hlv0.
        rewrite Ptrofs.add_zero_l in Hlv0.
        replace (8 * Z.of_nat 0)%Z with 0%Z in Hlv0 by lia. exact Hlv0.
      - eapply eval_Elvalue;
          [ apply eval_Evar_global; [apply PTree.gempty | exact Hsymf]
          | apply deref_loc_reference; reflexivity ].
      - reflexivity.
      - eapply assign_loc_value; [reflexivity|].
        unfold Mem.storev. rewrite (Ptrofs.unsigned_repr 0) by lia. exact Hstfp. }
    assert (Hva1: Mem.valid_access m2 Mptr b 8 Writable).
    { split.
      - intros ofs Hofs. eapply Mem.perm_store_1; [exact Hstfp|].
        eapply Mem.perm_implies; [apply Hperm0|constructor].
        rewrite Hsz in Hofs. lia.
      - rewrite Hal. exists 1%Z. lia. }
    destruct (Mem.valid_access_store m2 Mptr b 8
                (Vlong (Int64.repr (Z.of_nat (Datatypes.length exs)))) Hva1) as [m3 Hstcnt].
    assert (Hincr3: mem_incr m m3)
      by (eapply mem_incr_store_fresh; [exact Hincr2|exact Hbfresh|exact Hstcnt]).
    assert (Hexeccnt: Clight2.exec_stmt ge empty_env le1 m2
                        (Sassign (slot p0 1) (c_int (Z.of_nat (Datatypes.length exs))))
                        E0 le1 m3 Out_normal).
    { eapply exec_Sassign.
      - pose proof (slot_addr p0 b Ptrofs.zero 1 le1 m2 Hp0le1 ltac:(simpl; lia)) as Hlv1.
        rewrite Ptrofs.add_zero_l in Hlv1.
        replace (8 * Z.of_nat 1)%Z with 8%Z in Hlv1 by lia. exact Hlv1.
      - apply eval_Econst_int.
      - assert (Hsg: Int.signed (Int.repr (Z.of_nat (Datatypes.length exs)))
                     = Z.of_nat (Datatypes.length exs))
          by (apply Int.signed_repr; lia).
        unfold sem_cast. simpl. rewrite Hptr64. simpl.
        unfold cast_int_long. rewrite Hsg. reflexivity.
      - eapply assign_loc_value; [reflexivity|].
        unfold Mem.storev. rewrite (Ptrofs.unsigned_repr 8) by lia. exact Hstcnt. }
    assert (Hflds1: Forall2 (fun e x => typeof e = tvalp /\
                       eval_expr ge empty_env le1 m e x) exs xs).
    { assert (Hle1: LowerClightCorrect.le_incr (gen_next g) le le1).
      { intros j Hj. unfold le1. rewrite PTree.gso.
        - reflexivity.
        - intro Hc. subst j. rewrite Hp0eq in Hj. unfold Plt in Hj. lia. }
      eapply Forall2_impl; [|exact Hflds].
      intros e0 x0 [Hty Hev]. split; [exact Hty | exact (Hev le1 Hle1)]. }
    assert (Hpermsf: Mem.range_perm m3 b (foff 1) (foff (1 + Datatypes.length exs)) Cur Writable).
    { intros ofs Hofs. eapply Mem.perm_store_1; [exact Hstcnt|].
      eapply Mem.perm_store_1; [exact Hstfp|].
      eapply Mem.perm_implies; [apply Hperm0|constructor].
      unfold foff in Hofs. lia. }
    assert (Hun3: Mem.unchanged_on (fun b0 _ => Mem.valid_block m b0) m m3).
    { eapply Mem.unchanged_on_trans.
      - eapply Mem.unchanged_on_implies; [exact Hunmal|].
        intros b0 ofs Hvb _. intro Hc. subst b0.
        red in Hvb. unfold Plt, Ple in *. lia.
      - eapply Mem.unchanged_on_trans.
        + eapply Mem.store_unchanged_on; [exact Hstfp|].
          intros j _ Hvb. red in Hvb. unfold Plt, Ple in *. lia.
        + eapply Mem.store_unchanged_on; [exact Hstcnt|].
          intros j _ Hvb. red in Hvb. unfold Plt, Ple in *. lia. }
    destruct (store_fields_correct exs xs p0 b le1 m Hp0le1 Hbfresh Hflds1 Hcast 1 m3 Hun3
                ltac:(simpl; lia) Hpermsf)
      as (m' & Hexecsf & Hincr' & Hvf & Hpres & Hunsf).
    assert (Hldfp: Mem.load Mptr m' b 0 = Some (Vptr bf Ptrofs.zero)).
    { apply Hpres; [unfold foff; rewrite Hsz; lia|].
      erewrite Mem.load_store_other; [| exact Hstcnt | right; left; rewrite Hsz; lia].
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hstfp).
      unfold Mptr; rewrite Hptr64; simpl; rewrite Hptr64; reflexivity. }
    assert (Hldcnt: Mem.load Mptr m' b 8
                    = Some (Vlong (Int64.repr (Z.of_nat (Datatypes.length vs))))).
    { rewrite <- Hlenx, <- Hlene.
      apply Hpres; [unfold foff; rewrite Hsz; lia|].
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hstcnt).
      unfold Mptr; rewrite Hptr64; reflexivity. }
    assert (HWb: W b = None).
    { destruct (W b) eqn:E; [|reflexivity].
      exfalso. pose proof (Hwf0 b ltac:(congruence)) as Hlt.
      unfold Plt, Ple in *. lia. }
    set (W' := fun b' => if eq_block b' b then Some kdef else W b') in *.
    assert (Hwext: wext W W').
    { intros b0 k0 Hb0. unfold W'. destruct (eq_block b0 b); [congruence|exact Hb0]. }
    assert (Hun: Mem.unchanged_on (fun b0 _ => W b0 <> None) m m').
    { eapply Mem.unchanged_on_implies with (P := fun b0 _ => b0 <> b).
      - eapply Mem.unchanged_on_trans; [exact Hunmal|].
        eapply Mem.unchanged_on_trans;
          [ eapply Mem.store_unchanged_on; [exact Hstfp|]; intros j _ Hc; apply Hc; reflexivity |].
        eapply Mem.unchanged_on_trans; [| exact Hunsf].
        eapply Mem.store_unchanged_on; [exact Hstcnt|].
        intros j _ Hc. apply Hc. reflexivity.
      - intros b0 ofs Hb0 _. congruence. }
    assert (Hstep: wleW W m W' m') by (split; [exact Hwext | exact Hun]).
    assert (Hnbm: Ple (Mem.nextblock m) (Mem.nextblock m'))
      by (apply (Mem.unchanged_on_nextblock _ _ _ Hun)).
    assert (Hbv': Plt b (Mem.nextblock m')).
    { rewrite <- (Mem.nextblock_store _ _ _ _ _ _ Hstfp) in Hbvalid.
      rewrite <- (Mem.nextblock_store _ _ _ _ _ _ Hstcnt) in Hbvalid.
      eapply Plt_Ple_trans;
        [exact Hbvalid | apply (Mem.unchanged_on_nextblock _ _ _ Hunsf)]. }
    exists le1, W', m', (Vptr b Ptrofs.zero).
    split.
    { eapply exec_Sseq_E0; [exact Hexecmal|].
      eapply exec_Sseq_E0; [exact Hexecfp|].
      eapply exec_Sseq_E0; [exact Hexeccnt|]. exact Hexecsf. }
    split; [apply LowerClightCorrect.wle_wpres; exact Hstep|].
    split.
    { eapply wfW_step; [| exact Hwfw | exact Hstep].
      intros b0 Hb0. unfold W' in Hb0. destruct (eq_block b0 b).
      - subst b0. exact Hbv'.
      - eapply Plt_Ple_trans; [apply Hwf0; exact Hb0 | exact Hnbm]. }
    split; [apply eval_Etempvar; exact Hp0le1|].
    split.
    { eapply LowerClightCorrect.vr_clos with (ws := xs);
        [ apply val_casted_ptr_ptr
        | eapply Forall2_impl; [|exact Hvr];
          intros ?? Hr; eapply LowerClightCorrect.val_rel_incr; [exact Hr | exact Hstep]
        | ].
      rewrite vbackend_kdef_clos. intros W'' m'' Hincr''.
      assert (HW'b: W' b = Some kdef) by (unfold W'; destruct (eq_block b b); congruence).
      assert (Hlenxs: Datatypes.length xs = Datatypes.length vs)
        by (symmetry; eapply Forall2_length; exact Hvr).
      assert (Hcastx: Forall (fun w => val_casted w tvalp) xs).
      { clear -Hvr. induction Hvr; constructor; auto.
        eapply LowerClightCorrect.val_rel_casted; eassumption. }
      eapply clos_apply_hit with (fid := fid) (bf := bf);
        [ exact Ef
        | exact Hsymf
        | lia
        | lia
        | eapply wlekW_load; [exact Hincr'' | exact HW'b | exact Hldfp]
        | eapply wlekW_load; [exact Hincr'' | exact HW'b | exact Hldcnt]
        | eapply wlekW_mfields; [exact Hincr'' | exact HW'b | exact Hvf]
        | exact Hlenxs
        | exact Hcastx ]. }
    split; [apply Ple_succ|].
    split.
    { intros j Hj. unfold le1. rewrite PTree.gso; [reflexivity|].
      intro Hc. subst j. rewrite Hp0eq in Hj. unfold Plt in Hj. lia. }
    exists p0. split; [reflexivity | apply Plt_succ].
  Qed.

  Definition forward_sim_default :=
    LowerClightCorrect.forward_sim reg fenv Phi ge alloc_ok alloc_ok_clos uci uei_top uti uai
      backend vbackend wfW inv_top
      custom_funs constrs_small uci_correct' funs_small uti_correct' uei_res_shape' uai_res_shape
      fenv_arity fun_compiled forward_sim_funcall_custom Phi_wf.

  Definition forward_sim_call_default :=
    LowerClightCorrect.forward_sim_call reg fenv Phi ge alloc_ok alloc_ok_clos uci uei_top uti uai
      backend vbackend wfW inv_top
      custom_funs constrs_small uci_correct' funs_small uti_correct' uei_res_shape' uai_res_shape
      fenv_arity fun_compiled forward_sim_funcall_custom Phi_wf.

End Default.
