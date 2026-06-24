From Stdlib Require Import String ZArith List Lia.
Import ListNotations.

From Source Require Import Calculus.
From compcert Require Import Coqlib Maps Integers Values Memory AST Ctypes Cop.
From compcert Require Import Clight ClightBigstep Events Globalenvs Errors.
From Compiler Require Import LowerClight LowerClightCorrect LowerClightDefault.
From Compiler Require Import LowerClightChar ArrayCopy.

Module S := Calculus.

Open Scope Z_scope.
Open Scope string_scope.

Definition cl (z: Z) : expr := Econst_long (Int64.repr z) tulong.
Definition tptr : type := Tpointer tvalp noattr.

Definition ccuci (reg: S.type_registry) (t: S.typename) (c: S.cname) : constr_impl :=
  fun exs =>
    if (String.eqb t "Bool" || String.eqb t "Char")%bool then
      LowerClightChar.cuci reg t c exs
    else if String.eqb t "List" then
      if String.eqb c "Nil" then
        match exs with
        | [] => p <- gensym tvalp ;;
                ret (Ssequence
                       (Scall (Some p) (Evar _malloc ty_malloc) [cl 16])
                       (Ssequence (Sassign (ArrayCopy.aslot p (cl 0)) (cl 0))
                                  (Sassign (ArrayCopy.aslot p (cl 1)) (cl 0))),
                     Etempvar p tvalp)
        | _ => fail (msg "ccuci: Nil takes no arguments")
        end
      else if String.eqb c "Cons" then
        match exs with
        | [he; te] =>
            tp <- gensym tvalp ;; hp <- gensym tvalp ;; lp <- gensym tulong ;;
            wc <- gensym tulong ;;
            np <- gensym tvalp ;; dp <- gensym tvalp ;; sp <- gensym tvalp ;;
            ix <- gensym tulong ;;
            ret (Ssequence (Sset tp te)
                 (Ssequence (Sset hp he)
                 (Ssequence (Sset lp (ArrayCopy.aslot tp (cl 1)))
                 (Ssequence (Sset wc (Ebinop Omul (cl 2)
                                        (Ebinop Oadd (Etempvar lp tulong) (cl 1) tulong) tulong))
                 (Ssequence
                    (Scall (Some np) (Evar _malloc ty_malloc)
                       [Ebinop Omul (cl 16) (Ebinop Oadd (Etempvar lp tulong) (cl 2) tulong) tulong])
                 (Ssequence (Sassign (ArrayCopy.aslot np (cl 0)) (Etempvar hp tvalp))
                 (Ssequence (Sassign (ArrayCopy.aslot np (cl 1))
                              (Ebinop Oadd (Etempvar lp tulong) (cl 1) tulong))
                 (Ssequence (Sset dp (Ebinop Oadd (Etempvar np tptr) (cl 2) tptr))
                 (Ssequence (Sset sp (Etempvar tp tptr))
                 (Ssequence (Sset ix (cl 0))
                            (ArrayCopy.copy_loop dp sp ix wc)))))))))),
                 Etempvar np tvalp)
        | _ => fail (msg "ccuci: Cons expects two arguments")
        end
      else fail (msg "ccuci: unknown List constructor")
    else LowerClightDefault.uci reg t c exs.

Definition ccuei (reg: S.type_registry) (t: S.typename) : elim_impl :=
  fun scrut_e lbrs default_body =>
    if (String.eqb t "Bool" || String.eqb t "Char")%bool then
      LowerClightChar.cuei reg t scrut_e lbrs default_body
    else if String.eqb t "List" then
      sv  <- gensym tvalp ;;
      lv  <- gensym tulong ;;
      res <- gensym tvalp ;;
      let dflt := Ssequence (fst default_body) (Sset res (snd default_body)) in
      let nil_arm :=
        match find_lbr lbrs "Nil" with
        | Some (_, (sn, en)) => Ssequence sn (Sset res en)
        | None => dflt
        end in
      let cons_arm :=
        match find_lbr lbrs "Cons" with
        | Some ((_, hid) :: (_, tid) :: _, (sc, ec)) =>
            Ssequence (Sset hid (ArrayCopy.aslot sv (cl 0)))
              (Ssequence (Sset tid (Ebinop Oadd (Etempvar sv tptr) (cl 2) tptr))
                 (Ssequence sc (Sset res ec)))
        | _ => dflt
        end in
      ret (Ssequence (Sset sv scrut_e)
             (Ssequence (Sset lv (ArrayCopy.aslot sv (cl 1)))
                (Sifthenelse (Ebinop Oeq (Etempvar lv tulong) (cl 0) tint)
                   nil_arm cons_arm)),
           Etempvar res tvalp)
    else LowerClightDefault.uei reg t scrut_e lbrs default_body.

Section ArrayBackend.

  Variable reg: S.type_registry.
  Variable fenv: S.var -> option ident.
  Variable Phi: S.fundefs.
  Variable ge: genv.
  Hypothesis Hptr64: Archi.ptr64 = true.
  Hypothesis malloc_link:
    exists b, Genv.find_symbol ge _malloc = Some b /\
      Genv.find_funct ge (Vptr b Ptrofs.zero)
        = Some (Ctypes.External EF_malloc [tulong] tvoidptr cc_default).
  Hypothesis Bool_reg:
    S.lookup_type reg "Bool" = Some [("False", []); ("True", [])].
  Hypothesis Char_reg:
    S.lookup_type reg "Char" = Some [("MkChar", repeat "Bool" 8%nat)].
  Hypothesis List_reg:
    S.lookup_type reg "List" = Some [("Nil", []); ("Cons", ["Char"; "List"])].
  Hypothesis Hbool_false: tag reg "Bool" "False" = 0%nat.
  Hypothesis Hbool_true:  tag reg "Bool" "True"  = 1%nat.
  Hypothesis tags_lt: forall t c, (Z.of_nat (tag reg t c) < Int64.modulus)%Z.

  Notation is_boolv := LowerClightChar.is_boolv.
  Notation boolval := (LowerClightChar.boolval reg).
  Notation packbits := (LowerClightChar.packbits reg).

  Fixpoint list_elems (v: S.value) : option (list S.value) :=
    match v with
    | S.VConstr t c args =>
        if String.eqb t "List" then
          if String.eqb c "Nil" then match args with [] => Some [] | _ => None end
          else if String.eqb c "Cons" then
            match args with
            | h :: t' :: [] =>
                match list_elems t' with Some es => Some (h :: es) | None => None end
            | _ => None
            end
          else None
        else None
    | _ => None
    end.

  Definition cdec (v: S.value) : bool :=
    match v with
    | S.VConstr t _ _ =>
        (String.eqb t "Bool" || String.eqb t "Char" || String.eqb t "List")%bool
    | _ => false
    end.

  Inductive arel (m: mem): S.value -> val -> Prop :=
  | arel_bool: forall c, (c = "False" \/ c = "True") ->
      arel m (S.VConstr "Bool" c []) (Vlong (Int64.repr (Z.of_nat (tag reg "Bool" c))))
  | arel_char: forall bs, Forall is_boolv bs -> (length bs <= 64)%nat ->
      arel m (S.VConstr "Char" "MkChar" bs) (Vlong (Int64.repr (packbits bs)))
  | arel_cur: forall v b q es xs,
      list_elems v = Some es ->
      (0 <= q)%Z ->
      (q + 16 * (Z.of_nat (length es) + 1) <= Ptrofs.max_unsigned)%Z ->
      caelems m b q es xs ->
      arel m v (Vptr b (Ptrofs.repr q))
  with caelems (m: mem): block -> Z -> list S.value -> list val -> Prop :=
  | cae_nil: forall b q,
      Mem.load Mptr m b q = Some (Vlong (Int64.repr 0)) ->
      Mem.load Mint64 m b (q + 8) = Some (Vlong (Int64.repr 0)) ->
      caelems m b q [] []
  | cae_cons: forall b q e es x xs,
      Mem.load Mptr m b q = Some x ->
      Mem.load Mint64 m b (q + 8) = Some (Vlong (Int64.repr (Z.of_nat (S (length es))))) ->
      arel m e x ->
      caelems m b (q + 16) es xs ->
      caelems m b q (e :: es) (x :: xs).

  Scheme arel_mind := Minimality for arel Sort Prop
    with caelems_mind := Minimality for caelems Sort Prop.
  Combined Scheme arel_mut from arel_mind, caelems_mind.

  Lemma arel_incr_mut: forall m,
    (forall v x, arel m v x -> forall m', mem_incr m m' -> arel m' v x) /\
    (forall b q es xs, caelems m b q es xs -> forall m', mem_incr m m' -> caelems m' b q es xs).
  Proof.
    intros m. apply arel_mut.
    - intros c Hc m' Hincr. apply arel_bool; exact Hc.
    - intros bs Hbs Hlen m' Hincr. apply arel_char; assumption.
    - intros v b q es xs Hle Hq0 Hfit Hae IH m' Hincr.
      eapply arel_cur; [exact Hle | exact Hq0 | exact Hfit | apply IH; exact Hincr].
    - intros b q Hd Hl m' Hincr. apply cae_nil; apply Hincr; assumption.
    - intros b q e es x xs Hld Hln Hare IHa Hae IHae m' Hincr.
      eapply cae_cons; [apply Hincr; exact Hld | apply Hincr; exact Hln
        | apply IHa; exact Hincr | apply IHae; exact Hincr].
  Qed.

  Lemma arel_incr: forall m v x, arel m v x -> forall m', mem_incr m m' -> arel m' v x.
  Proof. intros m. exact (proj1 (arel_incr_mut m)). Qed.

  Lemma arel_casted: forall m v x, arel m v x -> val_casted x tvalp.
  Proof.
    intros m v x H. inversion H; subst.
    - apply val_casted_long_ptr; exact Hptr64.
    - apply val_casted_long_ptr; exact Hptr64.
    - apply val_casted_ptr_ptr.
  Qed.

  Notation cval_rel := (LowerClightDefault.val_rel reg cdec arel).

  Lemma cval_rel_incr: forall m ty v x,
      cval_rel m ty v x -> forall m', mem_incr m m' -> cval_rel m' ty v x.
  Proof. exact (LowerClightDefault.val_rel_incr reg cdec arel arel_incr). Qed.

  Lemma cval_rel_casted: forall m ty v x, cval_rel m ty v x -> val_casted x ty.
  Proof. exact (LowerClightDefault.val_rel_casted reg cdec arel arel_casted). Qed.

  Lemma exec_malloc_n: forall le m r se nbytes,
      eval_expr ge empty_env le m se (Vlong (Int64.repr nbytes)) ->
      typeof se = tulong ->
      (0 <= nbytes <= Ptrofs.max_unsigned)%Z ->
      exists b m',
        Clight2.exec_stmt ge empty_env le m
          (Scall (Some r) (Evar _malloc ty_malloc) [se]) E0
          (PTree.set r (Vptr b Ptrofs.zero) le) m' Out_normal /\
        mem_incr m m' /\ Ple (Mem.nextblock m) b /\
        Mem.range_perm m' b 0 nbytes Cur Freeable /\
        Mem.nextblock m' = Pos.succ (Mem.nextblock m).
  Proof.
    intros le m r se nbytes Hse Hty Hnb.
    destruct malloc_link as [bm [Hsym Hfunct]].
    set (sz := Ptrofs.repr nbytes).
    assert (HVp: Vptrofs sz = Vlong (Int64.repr nbytes)).
    { unfold Vptrofs; rewrite Hptr64. unfold sz, Ptrofs.to_int64.
      rewrite (Ptrofs.unsigned_repr nbytes) by exact Hnb. reflexivity. }
    assert (Hszun: Ptrofs.unsigned sz = nbytes)
      by (unfold sz; apply Ptrofs.unsigned_repr; exact Hnb).
    destruct (Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned sz)) as [m1 b] eqn:Halloc.
    assert (Hva: Mem.valid_access m1 Mptr b (- size_chunk Mptr) Writable).
    { eapply Mem.valid_access_implies;
        [ eapply Mem.valid_access_alloc_same;
            [ exact Halloc | lia
            | pose proof (Ptrofs.unsigned_range sz); lia
            | apply Z.divide_opp_r; apply align_size_chunk_divides ]
        | constructor ]. }
    destruct (Mem.valid_access_store m1 Mptr b (- size_chunk Mptr) (Vptrofs sz) Hva) as [m2 Hstore].
    pose proof (Mem.alloc_result _ _ _ _ _ Halloc) as Hbr.
    exists b, m2. split; [|split;[|split;[|split]]].
    - eapply exec_Scall with (vres := Vptr b Ptrofs.zero).
      + reflexivity.
      + eapply eval_Elvalue;
          [ apply eval_Evar_global; [apply PTree.gempty | exact Hsym]
          | apply deref_loc_reference; reflexivity ].
      + eapply eval_Econs; [ exact Hse | rewrite Hty; simpl; reflexivity | apply eval_Enil ].
      + exact Hfunct.
      + reflexivity.
      + eapply eval_funcall_external. rewrite <- HVp.
        eapply extcall_malloc_sem_intro; [exact Halloc | exact Hstore].
    - apply (LowerClightDefault.mem_incr_store_fresh Mptr m1 b (- size_chunk Mptr) (Vptrofs sz) m2 m).
      + eapply LowerClightDefault.mem_incr_alloc; exact Halloc.
      + rewrite Hbr; apply Ple_refl.
      + exact Hstore.
    - rewrite Hbr; apply Ple_refl.
    - intros ofs Hofs. eapply Mem.perm_store_1; [exact Hstore|].
      eapply Mem.perm_alloc_2; [exact Halloc|]. rewrite Hszun.
      pose proof (size_chunk_pos Mptr). lia.
    - erewrite Mem.nextblock_store by exact Hstore.
      erewrite Mem.nextblock_alloc by exact Halloc. reflexivity.
  Qed.

  Lemma aexec_seq: forall le m s1 le1 m1 s2 le2 m2 out,
      Clight2.exec_stmt ge empty_env le m s1 E0 le1 m1 Out_normal ->
      Clight2.exec_stmt ge empty_env le1 m1 s2 E0 le2 m2 out ->
      Clight2.exec_stmt ge empty_env le m (Ssequence s1 s2) E0 le2 m2 out.
  Proof.
    intros. replace E0 with (E0 ** E0) by reflexivity. eapply exec_Sseq_1; eauto.
  Qed.

  Lemma asem_add: forall (mm: mem) a b,
      sem_binary_operation ge Oadd (Vlong a) tulong (Vlong b) tulong mm
      = Some (Vlong (Int64.add a b)).
  Proof. intros; reflexivity. Qed.

  Lemma asem_mul: forall (mm: mem) a b,
      sem_binary_operation ge Omul (Vlong a) tulong (Vlong b) tulong mm
      = Some (Vlong (Int64.mul a b)).
  Proof. intros; reflexivity. Qed.

  Lemma sem_add_repr: forall (mm: mem) a b,
      sem_binary_operation ge Oadd (Vlong (Int64.repr a)) tulong (Vlong (Int64.repr b)) tulong mm
      = Some (Vlong (Int64.repr (a + b))).
  Proof.
    intros mm a b.
    change (Some (Vlong (Int64.add (Int64.repr a) (Int64.repr b)))
            = Some (Vlong (Int64.repr (a + b)))).
    rewrite LowerClightChar.add_repr64. reflexivity.
  Qed.

  Lemma sem_mul_repr: forall (mm: mem) a b,
      sem_binary_operation ge Omul (Vlong (Int64.repr a)) tulong (Vlong (Int64.repr b)) tulong mm
      = Some (Vlong (Int64.repr (a * b))).
  Proof.
    intros mm a b.
    change (Some (Vlong (Int64.mul (Int64.repr a) (Int64.repr b)))
            = Some (Vlong (Int64.repr (a * b)))).
    rewrite LowerClightChar.mul_repr64. reflexivity.
  Qed.

  Lemma eval_ptr_add: forall le m p b ob n,
      le ! p = Some (Vptr b ob) ->
      (0 <= n <= Int64.max_unsigned)%Z ->
      eval_expr ge empty_env le m (Ebinop Oadd (Etempvar p tptr) (cl n) tptr)
                (Vptr b (Ptrofs.add ob (Ptrofs.repr (8 * n)))).
  Proof.
    intros le m p b ob n Hp Hn.
    eapply eval_Ebinop.
    - apply eval_Etempvar; exact Hp.
    - unfold cl; apply eval_Econst_long.
    - apply (ArrayCopy.sem_add_tvalp_repr ge Hptr64). exact Hn.
  Qed.

  Lemma aload_slot: forall le m p b ob n v,
      le ! p = Some (Vptr b ob) ->
      (0 <= n <= Int64.max_unsigned)%Z ->
      Mem.load Mptr m b (Ptrofs.unsigned (Ptrofs.add ob (Ptrofs.repr (8 * n)))) = Some v ->
      eval_expr ge empty_env le m (ArrayCopy.aslot p (cl n)) v.
  Proof.
    intros le m p b ob n v Hp Hn Hload.
    eapply eval_Elvalue.
    - apply (aslot_addr ge Hptr64 p (cl n) b ob n le m Hp
              ltac:(unfold cl; apply eval_Econst_long) ltac:(reflexivity) Hn).
    - eapply deref_loc_value; [reflexivity|]. unfold Mem.loadv. exact Hload.
  Qed.

  Lemma store_slot: forall le m p b k ve vv,
      le ! p = Some (Vptr b Ptrofs.zero) ->
      eval_expr ge empty_env le m ve vv ->
      sem_cast vv (typeof ve) tvalp m = Some vv ->
      val_casted vv tvalp ->
      (0 <= k)%Z ->
      (8 * k + 8 <= Ptrofs.max_unsigned)%Z ->
      Mem.valid_access m Mptr b (8 * k) Writable ->
      exists m',
        Clight2.exec_stmt ge empty_env le m (Sassign (ArrayCopy.aslot p (cl k)) ve) E0 le m' Out_normal /\
        Mem.load Mptr m' b (8 * k) = Some vv /\
        (forall ch bb o, bb <> b \/ (o + size_chunk ch <= 8 * k)%Z \/ (8 * k + 8 <= o)%Z ->
            Mem.load ch m' bb o = Mem.load ch m bb o) /\
        (forall bb o0 kk pp, Mem.perm m bb o0 kk pp -> Mem.perm m' bb o0 kk pp) /\
        Mem.nextblock m' = Mem.nextblock m.
  Proof.
    intros le m p b k ve vv Hp Hve Hcast Hvc Hk0 Hkb Hva.
    assert (HPM: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIM: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (Hsz: size_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    assert (Hk: (0 <= k <= Int64.max_unsigned)%Z) by lia.
    destruct (Mem.valid_access_store m Mptr b (8*k) vv Hva) as [m' Hstore].
    exists m'. split; [|split;[|split;[|split]]].
    - eapply exec_Sassign.
      + apply (aslot_addr ge Hptr64 p (cl k) b Ptrofs.zero k le m Hp
                ltac:(unfold cl; apply eval_Econst_long) ltac:(reflexivity) Hk).
      + exact Hve.
      + exact Hcast.
      + eapply assign_loc_value; [reflexivity|].
        unfold Mem.storev. rewrite Ptrofs.add_zero_l, (Ptrofs.unsigned_repr (8*k)) by lia.
        exact Hstore.
    - rewrite (Mem.load_store_same _ _ _ _ _ _ Hstore). f_equal.
      exact (ArrayCopy.load_result_tvalp Hptr64 vv Hvc).
    - intros ch bb o Ho. eapply Mem.load_store_other; [exact Hstore|].
      rewrite Hsz. destruct Ho as [Hb|[Hlo|Hhi]];
        [left; exact Hb | right; left; lia | right; right; lia].
    - intros bb o0 kk pp Hperm. eapply Mem.perm_store_1; [exact Hstore | exact Hperm].
    - eapply Mem.nextblock_store; exact Hstore.
  Qed.

  Lemma bool_ctor: forall c at0,
      S.has_constructor reg "Bool" c at0 -> (c = "False" \/ c = "True") /\ at0 = [].
  Proof.
    intros c at0 [cs [Hlk Hin]]. rewrite Bool_reg in Hlk. injection Hlk as Hcs; subst cs.
    simpl in Hin. destruct Hin as [E|[E|F]].
    - injection E as -> ->. split; [left; reflexivity | reflexivity].
    - injection E as -> ->. split; [right; reflexivity | reflexivity].
    - contradiction.
  Qed.

  Lemma char_ctor: forall c at0,
      S.has_constructor reg "Char" c at0 -> c = "MkChar" /\ at0 = repeat "Bool" 8%nat.
  Proof.
    intros c at0 [cs [Hlk Hin]]. rewrite Char_reg in Hlk. injection Hlk as Hcs; subst cs.
    simpl in Hin. destruct Hin as [E|F]; [|contradiction].
    injection E as Et Eat. split; symmetry; assumption.
  Qed.

  Lemma list_ctor: forall c at0,
      S.has_constructor reg "List" c at0 ->
      (c = "Nil" /\ at0 = []) \/ (c = "Cons" /\ at0 = ["Char"; "List"]).
  Proof.
    intros c at0 [cs [Hlk Hin]]. rewrite List_reg in Hlk. injection Hlk as Hcs; subst cs.
    simpl in Hin. destruct Hin as [E|[E|F]]; [| |contradiction].
    - injection E as Et Eat. left; split; symmetry; assumption.
    - injection E as Et Eat. right; split; symmetry; assumption.
  Qed.

  Lemma arel_list_cur: forall m v x,
      S.value_has_type v "List" -> cval_rel m tvalp v x ->
      exists b q es xs, x = Vptr b (Ptrofs.repr q) /\ list_elems v = Some es /\
        (0 <= q)%Z /\ (q + 16 * (Z.of_nat (Datatypes.length es) + 1) <= Ptrofs.max_unsigned)%Z /\
        caelems m b q es xs.
  Proof.
    intros m v x Hvt Hvr. inversion Hvt; subst.
    inversion Hvr; subst.
    - match goal with H: arel _ _ _ |- _ => rename H into Har end.
      inversion Har; subst. eauto 12.
    - match goal with H: cdec _ = false |- _ => simpl in H; discriminate H end.
  Qed.

  Lemma arel_value_arel: forall m ty v x,
      cdec v = true -> cval_rel m ty v x -> arel m v x.
  Proof.
    intros m ty v x Hd Hvr. inversion Hvr; subst; [assumption|].
    match goal with H: cdec _ = false |- _ => rewrite Hd in H; discriminate end.
  Qed.

  Lemma clist_scrut: forall m c vs vk,
      cval_rel m tvalp (S.VConstr "List" c vs) vk ->
      (c = "Nil" /\ vs = []) \/ (exists h t, c = "Cons" /\ vs = [h; t]).
  Proof.
    intros m c vs vk Hvr.
    assert (Har: arel m (S.VConstr "List" c vs) vk)
      by (eapply arel_value_arel; [reflexivity | exact Hvr]).
    inversion Har; subst.
    match goal with H: list_elems _ = Some _ |- _ => rename H into Hle end.
    simpl in Hle.
    destruct (String.eqb c "Nil") eqn:EN.
    - apply String.eqb_eq in EN; subst c.
      destruct vs as [|? [|? ?]]; try discriminate.
      left; split; reflexivity.
    - destruct (String.eqb c "Cons") eqn:EC.
      + apply String.eqb_eq in EC; subst c.
        destruct vs as [|h [|t [|? ?]]]; try discriminate.
        right; exists h, t; split; reflexivity.
      + discriminate.
  Qed.

  Lemma caelems_len: forall m b q es xs,
      caelems m b q es xs ->
      forall i, (i <= Datatypes.length es)%nat ->
      Mem.load Mint64 m b (q + 16 * Z.of_nat i + 8)
        = Some (Vlong (Int64.repr (Z.of_nat (Datatypes.length es - i)))).
  Proof.
    intros m b q es xs Hae.
    induction Hae as [b0 q0 Hd Hl | b0 q0 e es0 x xs0 Hld Hln Har Hae IH]; intros i Hi.
    - simpl in Hi. assert (i = 0)%nat by lia; subst i.
      replace (q0 + 16 * Z.of_nat 0 + 8)%Z with (q0 + 8)%Z by lia.
      exact Hl.
    - destruct i as [|i'].
      + replace (q0 + 16 * Z.of_nat 0 + 8)%Z with (q0 + 8)%Z by lia.
        exact Hln.
      + replace (q0 + 16 * Z.of_nat (S i') + 8)%Z with (q0 + 16 + 16 * Z.of_nat i' + 8)%Z
          by (rewrite Nat2Z.inj_succ; lia).
        simpl in Hi |- *. apply IH. lia.
  Qed.

  Lemma caelems_shift: forall es xs m m' tb nb tq nq,
      caelems m tb tq es xs ->
      mem_incr m m' ->
      (forall i, (i <= Datatypes.length es)%nat ->
          Mem.load Mptr m' nb (nq + 16 * Z.of_nat i) = Mem.load Mptr m tb (tq + 16 * Z.of_nat i)) ->
      (forall i, (i <= Datatypes.length es)%nat ->
          Mem.load Mint64 m' nb (nq + 16 * Z.of_nat i + 8) = Mem.load Mint64 m tb (tq + 16 * Z.of_nat i + 8)) ->
      caelems m' nb nq es xs.
  Proof.
    induction es as [|e es IH]; intros xs m m' tb nb tq nq Hae Hincr Hd Hl.
    - inversion Hae; subst. apply cae_nil.
      + replace nq with (nq + 16 * Z.of_nat 0)%Z by lia.
        rewrite (Hd 0%nat ltac:(simpl; lia)).
        replace (tq + 16 * Z.of_nat 0)%Z with tq by lia.
        match goal with H: Mem.load Mptr m tb tq = _ |- _ => exact H end.
      + replace (nq + 8)%Z with (nq + 16 * Z.of_nat 0 + 8)%Z by lia.
        rewrite (Hl 0%nat ltac:(simpl; lia)).
        replace (tq + 16 * Z.of_nat 0 + 8)%Z with (tq + 8)%Z by lia.
        match goal with H: Mem.load Mint64 m tb (tq + 8) = _ |- _ => exact H end.
    - inversion Hae as [|b0 q0 e0 es0 x0 xs0 Hld Hln Har Hae']; subst.
      eapply cae_cons.
      + replace nq with (nq + 16 * Z.of_nat 0)%Z by lia.
        rewrite (Hd 0%nat ltac:(simpl; lia)).
        replace (tq + 16 * Z.of_nat 0)%Z with tq by lia. exact Hld.
      + replace (nq + 8)%Z with (nq + 16 * Z.of_nat 0 + 8)%Z by lia.
        rewrite (Hl 0%nat ltac:(simpl; lia)).
        replace (tq + 16 * Z.of_nat 0 + 8)%Z with (tq + 8)%Z by lia. exact Hln.
      + eapply arel_incr; [exact Har | exact Hincr].
      + eapply (IH xs0 m m' tb nb (tq + 16)%Z (nq + 16)%Z Hae' Hincr).
        * intros i Hi.
          replace (nq + 16 + 16 * Z.of_nat i)%Z with (nq + 16 * Z.of_nat (S i))%Z
            by (rewrite Nat2Z.inj_succ; lia).
          replace (tq + 16 + 16 * Z.of_nat i)%Z with (tq + 16 * Z.of_nat (S i))%Z
            by (rewrite Nat2Z.inj_succ; lia).
          apply Hd. simpl; lia.
        * intros i Hi.
          replace (nq + 16 + 16 * Z.of_nat i + 8)%Z with (nq + 16 * Z.of_nat (S i) + 8)%Z
            by (rewrite Nat2Z.inj_succ; lia).
          replace (tq + 16 + 16 * Z.of_nat i + 8)%Z with (tq + 16 * Z.of_nat (S i) + 8)%Z
            by (rewrite Nat2Z.inj_succ; lia).
          apply Hl. simpl; lia.
  Qed.

  Lemma caelems_words: forall m b q es xs,
      caelems m b q es xs ->
      forall j, (0 <= j < 2 * (Z.of_nat (Datatypes.length es) + 1))%Z ->
      exists v, Mem.load Mptr m b (q + 8 * j) = Some v /\ val_casted v tvalp.
  Proof.
    assert (HMint: Mptr = Mint64) by (unfold Mptr; rewrite Hptr64; reflexivity).
    intros m b q es xs Hae.
    induction Hae as [b0 q0 Hd Hl | b0 q0 e es0 x xs0 Hd Hln Har Hae IH]; intros j Hj.
    - simpl in Hj.
      assert (Hj01: (j = 0 \/ j = 1)%Z) by lia; destruct Hj01 as [ -> | -> ].
      + exists (Vlong (Int64.repr 0)). replace (q0 + 8 * 0)%Z with q0 by lia.
        split; [exact Hd | apply val_casted_long_ptr; exact Hptr64].
      + exists (Vlong (Int64.repr 0)). replace (q0 + 8 * 1)%Z with (q0 + 8)%Z by lia.
        rewrite HMint. split; [exact Hl | apply val_casted_long_ptr; exact Hptr64].
    - destruct (Z.lt_ge_cases j 2) as [Hj2|Hj2].
      + assert (Hj01: (j = 0 \/ j = 1)%Z) by lia; destruct Hj01 as [ -> | -> ].
        * exists x. replace (q0 + 8 * 0)%Z with q0 by lia.
          split; [exact Hd | eapply arel_casted; exact Har].
        * exists (Vlong (Int64.repr (Z.of_nat (S (Datatypes.length es0))))).
          replace (q0 + 8 * 1)%Z with (q0 + 8)%Z by lia. rewrite HMint.
          split; [exact Hln | apply val_casted_long_ptr; exact Hptr64].
      + destruct (IH (j - 2)%Z
          ltac:(change (Datatypes.length (e :: es0)) with (S (Datatypes.length es0)) in Hj; lia))
          as [v [Hlv Hvc]].
        exists v. replace (q0 + 8 * j)%Z with (q0 + 16 + 8 * (j - 2))%Z by lia.
        split; [exact Hlv | exact Hvc].
  Qed.

  Definition array_alloc_ok (t: S.typename) (c: S.cname) (vs: list S.value) : Prop :=
    forall es, list_elems (S.VConstr t c vs) = Some es ->
      (16 * (Z.of_nat (Datatypes.length es) + 1) + 16 <= Ptrofs.max_unsigned)%Z.

  Lemma uci_nil_correct:
    forall g s re g' le m,
      mon_ok (ccuci reg "List" "Nil" [] g) (s, re) g' ->
      exists le' m' x,
        Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
        mem_incr m m' /\
        eval_expr ge empty_env le' m' re x /\
        cval_rel m' tvalp (S.VConstr "List" "Nil" []) x /\
        Ple (gen_next g) (gen_next g') /\
        (forall j, Plt j (gen_next g) -> le' ! j = le ! j) /\
        (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros g s re g' le m Hmon.
    assert (HPM: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIM: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HMint: Mptr = Mint64) by (unfold Mptr; rewrite Hptr64; reflexivity).
    assert (Hsz: size_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    unfold ccuci in Hmon.
    apply bind_inv in Hmon as [p [g1 [Hgen Hret]]].
    apply gensym_inv in Hgen as [Hp Hg1]; subst p g1.
    apply ret_inv in Hret as [Hsre Hg']. injection Hsre as Hs Hre; subst s re g'.
    destruct (exec_malloc_n le m (gen_next g) (cl 16) 16)
      as [nb [m1 [Hmal [Hincr1 [Hple1 [Hperm1 Hnb1]]]]]];
      [ unfold cl; apply eval_Econst_long | reflexivity | lia |].
    set (le1 := PTree.set (gen_next g) (Vptr nb Ptrofs.zero) le) in *.
    assert (Hp1: le1 ! (gen_next g) = Some (Vptr nb Ptrofs.zero)) by apply PTree.gss.
    assert (Hva0: Mem.valid_access m1 Mptr nb (8 * 0) Writable).
    { split; [|rewrite HMint; simpl; apply Z.divide_0_r].
      intros ofs Hofs. eapply Mem.perm_implies; [apply Hperm1|constructor].
      rewrite HMint in Hofs; simpl in Hofs. lia. }
    destruct (store_slot le1 m1 (gen_next g) nb 0 (cl 0) (Vlong (Int64.repr 0)) Hp1
                ltac:(unfold cl; apply eval_Econst_long)
                ltac:(unfold cl, sem_cast, tvalp, tulong; simpl; rewrite Hptr64; reflexivity)
                ltac:(apply val_casted_long_ptr; exact Hptr64) ltac:(lia) ltac:(lia) Hva0)
      as [m2 [Hst0 [Hld0 [Hpres0 [Hperm0 Hnb2]]]]].
    assert (Hva1: Mem.valid_access m2 Mptr nb (8 * 1) Writable).
    { split; [|rewrite HMint; simpl; exists 1%Z; lia].
      intros ofs Hofs. apply Hperm0. eapply Mem.perm_implies; [apply Hperm1|constructor].
      rewrite HMint in Hofs; simpl in Hofs. lia. }
    destruct (store_slot le1 m2 (gen_next g) nb 1 (cl 0) (Vlong (Int64.repr 0)) Hp1
                ltac:(unfold cl; apply eval_Econst_long)
                ltac:(unfold cl, sem_cast, tvalp, tulong; simpl; rewrite Hptr64; reflexivity)
                ltac:(apply val_casted_long_ptr; exact Hptr64) ltac:(lia) ltac:(lia) Hva1)
      as [m3 [Hst1 [Hld1 [Hpres1 [Hperm1' Hnb3]]]]].
    replace (8 * 0)%Z with 0%Z in Hld0 by lia.
    replace (8 * 1)%Z with 8%Z in Hld1 by lia.
    exists le1, m3, (Vptr nb Ptrofs.zero).
    split; [eapply aexec_seq; [exact Hmal | eapply aexec_seq; [exact Hst0 | exact Hst1]]|].
    split.
    { intros ch bb o v Hl.
      assert (Hbb: bb <> nb).
      { intro; subst bb. apply Mem.load_valid_access in Hl. destruct Hl as [Hr _].
        specialize (Hr o ltac:(pose proof (size_chunk_pos ch); lia)).
        apply Mem.perm_valid_block in Hr. unfold Mem.valid_block, Plt, Ple in *. lia. }
      rewrite (Hpres1 ch bb o (or_introl Hbb)).
      rewrite (Hpres0 ch bb o (or_introl Hbb)). apply Hincr1; exact Hl. }
    split; [apply eval_Etempvar; exact Hp1|].
    split.
    { eapply LowerClightDefault.vr_leaf; [reflexivity|].
      eapply (arel_cur m3 _ nb 0); [reflexivity | lia | simpl; lia |].
      apply cae_nil.
      - erewrite Hpres1; [exact Hld0 | right; left; rewrite Hsz; simpl; lia].
      - rewrite <- HMint. replace (0 + 8)%Z with 8%Z by lia. exact Hld1. }
    split; [apply Ple_succ|].
    split; [intros j Hj; unfold le1; rewrite PTree.gso; [reflexivity | unfold Plt in Hj; lia]|].
    exists (gen_next g). split; [reflexivity | apply Plt_succ].
  Qed.

  Lemma uci_cons_correct:
    forall he te hv tv hx tx g s re g' le m,
      mon_ok (ccuci reg "List" "Cons" [he; te] g) (s, re) g' ->
      typeof he = tvalp ->
      (forall le2 m2, (forall j, Plt j (gen_next g) -> le2 ! j = le ! j) -> mem_incr m m2 ->
          eval_expr ge empty_env le2 m2 he hx) ->
      typeof te = tvalp ->
      (forall le2 m2, (forall j, Plt j (gen_next g) -> le2 ! j = le ! j) -> mem_incr m m2 ->
          eval_expr ge empty_env le2 m2 te tx) ->
      cval_rel m tvalp hv hx ->
      cval_rel m tvalp tv tx ->
      S.value_has_type hv "Char" ->
      S.value_has_type tv "List" ->
      array_alloc_ok "List" "Cons" [hv; tv] ->
      exists le' m' x,
        Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
        mem_incr m m' /\
        eval_expr ge empty_env le' m' re x /\
        cval_rel m' tvalp (S.VConstr "List" "Cons" [hv; tv]) x /\
        Ple (gen_next g) (gen_next g') /\
        (forall j, Plt j (gen_next g) -> le' ! j = le ! j) /\
        (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros he te hv tv hx tx g s re g' le m Hmon Htyhe Hhe Htyte Hte Hhvr Htvr Hhvt Htvt Halloc.
    assert (HPM: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIM: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HMint: Mptr = Mint64) by (unfold Mptr; rewrite Hptr64; reflexivity).
    assert (Hszc: size_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    destruct (arel_list_cur m tv tx Htvt Htvr) as (tb & tq & es_t & xs_t & Htx & Hlit & Htq0 & Htfit & Haetb).
    rewrite Htx in *.
    assert (Hdh: cdec hv = true) by (inversion Hhvt; subst; reflexivity).
    assert (Harhv: arel m hv hx) by (eapply arel_value_arel; [exact Hdh | exact Hhvr]).
    assert (Hhxcast: val_casted hx tvalp) by (eapply arel_casted; exact Harhv).
    set (Lt := Datatypes.length es_t) in *.
    assert (Hes: list_elems (S.VConstr "List" "Cons" [hv; tv]) = Some (hv :: es_t))
      by (simpl; rewrite Hlit; reflexivity).
    pose proof (Halloc (hv :: es_t) Hes) as Hbound.
    change (Datatypes.length (hv :: es_t)) with (S (Datatypes.length es_t)) in Hbound.
    rewrite Nat2Z.inj_succ in Hbound. fold Lt in Hbound.
    set (L := Z.of_nat Lt) in *.
    assert (HL0: (0 <= L)%Z) by (apply Nat2Z.is_nonneg).
    assert (HLb: (16 * L + 48 <= Ptrofs.max_unsigned)%Z) by lia.
    fold Lt in Htfit; fold L in Htfit.
    assert (Hlen0: Mem.load Mptr m tb (tq + 8) = Some (Vlong (Int64.repr L))).
    { rewrite HMint. pose proof (caelems_len m tb tq es_t xs_t Haetb 0%nat ltac:(lia)) as Hl0.
      replace (tq + 16 * Z.of_nat 0 + 8)%Z with (tq + 8)%Z in Hl0 by lia.
      fold Lt in Hl0. rewrite Nat.sub_0_r in Hl0. fold L in Hl0. exact Hl0. }
    unfold ccuci in Hmon.
    apply bind_inv in Hmon as [tp [g1 [Etp Hmon]]].
    apply bind_inv in Hmon as [hp [g2 [Ehp Hmon]]].
    apply bind_inv in Hmon as [lp [g3 [Elp Hmon]]].
    apply bind_inv in Hmon as [wc [g4 [Ewc Hmon]]].
    apply bind_inv in Hmon as [np [g5 [Enp Hmon]]].
    apply bind_inv in Hmon as [dp [g6 [Edp Hmon]]].
    apply bind_inv in Hmon as [sp [g7 [Esp Hmon]]].
    apply bind_inv in Hmon as [ix [g8 [Eix Hmon]]].
    apply ret_inv in Hmon as [Hsre Hg'].
    apply gensym_inv in Etp as [Etpv Eg1].
    apply gensym_inv in Ehp as [Ehpv Eg2].
    apply gensym_inv in Elp as [Elpv Eg3].
    apply gensym_inv in Ewc as [Ewcv Eg4].
    apply gensym_inv in Enp as [Enpv Eg5].
    apply gensym_inv in Edp as [Edpv Eg6].
    apply gensym_inv in Esp as [Espv Eg7].
    apply gensym_inv in Eix as [Eixv Eg8].
    subst g1 g2 g3 g4 g5 g6 g7 g8.
    rewrite ?gen_next_mk in Ehpv, Elpv, Ewcv, Enpv, Edpv, Espv, Eixv, Hg'.
    injection Hsre as Hs Hre. subst s re.
    assert (Hord: Ple (gen_next g) tp /\ Plt tp hp /\ Plt hp lp /\ Plt lp wc /\ Plt wc np /\
                  Plt np dp /\ Plt dp sp /\ Plt sp ix /\ Plt ix (gen_next g')).
    { subst tp hp lp wc np dp sp ix. rewrite Hg'. rewrite ?gen_next_mk.
      unfold Plt, Ple; repeat split; lia. }
    destruct Hord as (Og & Othp & Ohlp & Olwc & Ownp & Ondp & Odsp & Ospix & Oixg').
    assert (Htbnb: forall nb, Ple (Mem.nextblock m) nb -> tb <> nb).
    { intros nb0 Hnb0 Heq; subst nb0.
      pose proof (caelems_len m tb tq es_t xs_t Haetb 0%nat ltac:(lia)) as Hl0.
      apply Mem.load_valid_access in Hl0. destruct Hl0 as [Hr _].
      specialize (Hr (tq + 16 * Z.of_nat 0 + 8)%Z ltac:(simpl; lia)).
      apply Mem.perm_valid_block in Hr. unfold Mem.valid_block, Plt, Ple in *. lia. }
    set (le1 := PTree.set tp (Vptr tb (Ptrofs.repr tq)) le) in *.
    set (le2 := PTree.set hp hx le1) in *.
    set (le3 := PTree.set lp (Vlong (Int64.repr L)) le2) in *.
    set (le4 := PTree.set wc (Vlong (Int64.repr (2 * (L + 1)))) le3) in *.
    assert (Hle1tp: le1 ! tp = Some (Vptr tb (Ptrofs.repr tq))) by apply PTree.gss.
    assert (Hle3lp: le3 ! lp = Some (Vlong (Int64.repr L))) by apply PTree.gss.
    assert (Hle4lp: le4 ! lp = Some (Vlong (Int64.repr L))).
    { unfold le4. rewrite PTree.gso by (unfold Plt, Ple in *; lia). exact Hle3lp. }
    assert (Hmalloc_eval: eval_expr ge empty_env le4 m
              (Ebinop Omul (cl 16) (Ebinop Oadd (Etempvar lp tulong) (cl 2) tulong) tulong)
              (Vlong (Int64.repr (16 * (L + 2))))).
    { eapply eval_Ebinop.
      - unfold cl; apply eval_Econst_long.
      - eapply eval_Ebinop;
          [ apply eval_Etempvar; exact Hle4lp
          | unfold cl; apply eval_Econst_long
          | apply sem_add_repr ].
      - apply sem_mul_repr. }
    destruct (exec_malloc_n le4 m np
                (Ebinop Omul (cl 16) (Ebinop Oadd (Etempvar lp tulong) (cl 2) tulong) tulong)
                (16 * (L + 2)))
      as [nb [m1 [Hmal [Hincr1 [Hplenb [Hperm1 Hnb1]]]]]];
      [ exact Hmalloc_eval | reflexivity | lia |].
    pose proof (Htbnb nb Hplenb) as Hne.
    set (le5 := PTree.set np (Vptr nb Ptrofs.zero) le4) in *.
    assert (Hle5np: le5 ! np = Some (Vptr nb Ptrofs.zero)) by apply PTree.gss.
    assert (Hle5hp: le5 ! hp = Some hx).
    { unfold le5, le4, le3, le2. rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia). apply PTree.gss. }
    assert (Hle5lp: le5 ! lp = Some (Vlong (Int64.repr L))).
    { unfold le5. rewrite PTree.gso by (unfold Plt, Ple in *; lia). exact Hle4lp. }
    assert (Hle5tp: le5 ! tp = Some (Vptr tb (Ptrofs.repr tq))).
    { unfold le5, le4, le3, le2, le1. rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia). apply PTree.gss. }
    assert (Hva0: Mem.valid_access m1 Mptr nb (8 * 0) Writable).
    { split; [|rewrite HMint; simpl; apply Z.divide_0_r].
      intros ofs Hofs. eapply Mem.perm_implies; [apply Hperm1|constructor].
      rewrite HMint in Hofs; simpl in Hofs. lia. }
    destruct (store_slot le5 m1 np nb 0 (Etempvar hp tvalp) hx Hle5np
                ltac:(apply eval_Etempvar; exact Hle5hp)
                ltac:(exact (ArrayCopy.sem_cast_tvalp_self Hptr64 hx m1 Hhxcast))
                Hhxcast ltac:(lia) ltac:(lia) Hva0)
      as [m2 [Hst0 [Hld0 [Hpres0 [Hperm0 Hnb2]]]]].
    assert (Hva1: Mem.valid_access m2 Mptr nb (8 * 1) Writable).
    { split; [|rewrite HMint; simpl; exists 1%Z; lia].
      intros ofs Hofs. apply Hperm0. eapply Mem.perm_implies; [apply Hperm1|constructor].
      rewrite HMint in Hofs; simpl in Hofs. lia. }
    destruct (store_slot le5 m2 np nb 1
                (Ebinop Oadd (Etempvar lp tulong) (cl 1) tulong) (Vlong (Int64.repr (L + 1))) Hle5np
                ltac:(eapply eval_Ebinop;
                       [ apply eval_Etempvar; exact Hle5lp
                       | unfold cl; apply eval_Econst_long
                       | apply sem_add_repr ])
                ltac:(unfold cl, sem_cast, tvalp, tulong; simpl; rewrite Hptr64; reflexivity)
                ltac:(apply val_casted_long_ptr; exact Hptr64) ltac:(lia) ltac:(lia) Hva1)
      as [m3 [Hst1 [Hld1 [Hpres1 [Hperm1' Hnb3]]]]].
    set (le6 := PTree.set dp (Vptr nb (Ptrofs.repr 16)) le5) in *.
    set (le7 := PTree.set sp (Vptr tb (Ptrofs.repr tq)) le6) in *.
    set (le8 := PTree.set ix (Vlong (Int64.repr 0)) le7) in *.
    assert (Hle8ix: le8 ! ix = Some (Vlong (Int64.repr 0))) by apply PTree.gss.
    assert (Hle8wc: le8 ! wc = Some (Vlong (Int64.repr (0 + Z.of_nat (2 * (Lt + 1)))))).
    { replace (0 + Z.of_nat (2 * (Lt + 1)))%Z with (2 * (L + 1))%Z
        by (rewrite Nat2Z.inj_mul, Nat2Z.inj_add; fold L; lia).
      unfold le8, le7, le6, le5. rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia). unfold le4. apply PTree.gss. }
    assert (Hle8dp: le8 ! dp = Some (Vptr nb (Ptrofs.repr 16))).
    { unfold le8, le7, le6. rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia). apply PTree.gss. }
    assert (Hle8sp: le8 ! sp = Some (Vptr tb (Ptrofs.repr tq))).
    { unfold le8, le7. rewrite PTree.gso by (unfold Plt, Ple in *; lia). apply PTree.gss. }
    assert (Hperm3: Mem.range_perm m3 nb (16 + 8 * 0)
              (16 + 8 * (0 + Z.of_nat (2 * (Lt + 1)))) Cur Writable).
    { intros ofs Hofs. apply Hperm1'. apply Hperm0.
      eapply Mem.perm_implies; [apply Hperm1|constructor].
      rewrite Nat2Z.inj_mul, Nat2Z.inj_add in Hofs. fold L in Hofs. lia. }
    assert (Hsrc3: forall j, (0 <= j < 0 + Z.of_nat (2 * (Lt + 1)))%Z ->
        exists v, Mem.load Mptr m3 tb (tq + 8 * j) = Some v /\ val_casted v tvalp).
    { intros j Hj.
      assert (Hjw: (0 <= j < 2 * (Z.of_nat Lt + 1))%Z)
        by (rewrite Nat2Z.inj_mul, Nat2Z.inj_add in Hj; lia).
      destruct (caelems_words m tb tq es_t xs_t Haetb j Hjw) as [v [Hlv Hvc]].
      exists v. split; [|exact Hvc].
      rewrite (Hpres1 Mptr tb (tq + 8 * j) (or_introl Hne)).
      rewrite (Hpres0 Mptr tb (tq + 8 * j) (or_introl Hne)).
      apply Hincr1; exact Hlv. }
    destruct (ArrayCopy.copy_loop_correct ge Hptr64 (2 * (Lt + 1))%nat dp sp ix wc nb tb 16 tq
                (not_eq_sym Hne) ltac:(unfold Plt,Ple in *; lia) ltac:(unfold Plt,Ple in *; lia)
                ltac:(unfold Plt,Ple in *; lia) ltac:(lia) ltac:(lia) ltac:(exists 2%Z; lia)
                0 le8 m3 Hle8ix Hle8wc Hle8dp Hle8sp ltac:(lia)
                ltac:(rewrite Nat2Z.inj_mul, Nat2Z.inj_add; fold L; lia)
                ltac:(rewrite Nat2Z.inj_mul, Nat2Z.inj_add; fold L; lia)
                Hperm3 Hsrc3)
      as (le' & m4 & Hcopy & Hcopyld & Hpresb & Hpresd & Hframe & Hnbm4).
    exists le', m4, (Vptr nb Ptrofs.zero).
    assert (Hincr_m4: mem_incr m m4).
    { intros ch bb o v Hl.
      assert (Hbbnb: bb <> nb).
      { intro; subst bb. apply Mem.load_valid_access in Hl. destruct Hl as [Hr _].
        specialize (Hr o ltac:(pose proof (size_chunk_pos ch); lia)).
        apply Mem.perm_valid_block in Hr. unfold Mem.valid_block, Plt, Ple in *. lia. }
      rewrite (Hpresb bb o ch Hbbnb).
      rewrite (Hpres1 ch bb o (or_introl Hbbnb)).
      rewrite (Hpres0 ch bb o (or_introl Hbbnb)). apply Hincr1; exact Hl. }
    assert (Hword: forall jj, (0 <= jj < 2 * (L + 1))%Z ->
              Mem.load Mptr m4 nb (16 + 8 * jj) = Mem.load Mptr m tb (tq + 8 * jj)).
    { intros jj Hjj.
      destruct (caelems_words m tb tq es_t xs_t Haetb jj ltac:(fold L; lia)) as [v [Hv _]].
      rewrite (Hcopyld jj
        ltac:(rewrite Nat2Z.inj_mul, Nat2Z.inj_add; fold L; lia)).
      rewrite (Hpres1 Mptr tb (tq + 8 * jj) (or_introl Hne)).
      rewrite (Hpres0 Mptr tb (tq + 8 * jj) (or_introl Hne)).
      rewrite Hv. apply Hincr1. exact Hv. }
    assert (HiL: forall i, (i <= Lt)%nat -> (Z.of_nat i <= L)%Z)
      by (intros i Hi; unfold L; apply Nat2Z.inj_le; lia).
    assert (Hcopyld': forall i, (i <= Lt)%nat ->
              Mem.load Mptr m4 nb (16 + 16 * Z.of_nat i) = Mem.load Mptr m tb (tq + 16 * Z.of_nat i)
              /\ Mem.load Mptr m4 nb (16 + 16 * Z.of_nat i + 8) = Mem.load Mptr m tb (tq + 16 * Z.of_nat i + 8)).
    { intros i Hi. pose proof (HiL i Hi) as HiL'. split.
      - replace (16 + 16 * Z.of_nat i)%Z with (16 + 8 * (2 * Z.of_nat i))%Z by lia.
        replace (tq + 16 * Z.of_nat i)%Z with (tq + 8 * (2 * Z.of_nat i))%Z by lia.
        apply Hword; lia.
      - replace (16 + 16 * Z.of_nat i + 8)%Z with (16 + 8 * (2 * Z.of_nat i + 1))%Z by lia.
        replace (tq + 16 * Z.of_nat i + 8)%Z with (tq + 8 * (2 * Z.of_nat i + 1))%Z by lia.
        apply Hword; lia. }
    replace (8 * 0)%Z with 0%Z in Hld0 by lia.
    replace (8 * 1)%Z with 8%Z in Hld1 by lia.
    assert (Hhd: Mem.load Mptr m4 nb 0 = Some hx).
    { erewrite Hpresd.
      - erewrite Hpres1; [exact Hld0 | right; left; rewrite Hszc; simpl; lia].
      - left; rewrite Hszc; simpl; lia. }
    assert (Hln: Mem.load Mint64 m4 nb 8 = Some (Vlong (Int64.repr (Z.of_nat (S Lt))))).
    { replace (Z.of_nat (S Lt)) with (L + 1)%Z by (rewrite Nat2Z.inj_succ; fold L; lia).
      rewrite <- HMint. erewrite Hpresd; [exact Hld1 | left; rewrite Hszc; simpl; lia]. }
    split.
    { eapply aexec_seq; [apply exec_Sset; apply (Hte le m (fun j _ => eq_refl) (mem_incr_refl m))|].
      eapply aexec_seq.
      { apply exec_Sset. apply Hhe.
        - intros j Hj. unfold le1. rewrite PTree.gso by (unfold Plt, Ple in *; lia). reflexivity.
        - apply mem_incr_refl. }
      eapply aexec_seq.
      { apply exec_Sset.
        apply (aload_slot le2 m tp tb (Ptrofs.repr tq) 1 (Vlong (Int64.repr L))).
        - unfold le2. rewrite PTree.gso by (unfold Plt, Ple in *; lia). exact Hle1tp.
        - lia.
        - rewrite ArrayCopy.ptrofs_add_repr.
          rewrite (Ptrofs.unsigned_repr (tq + 8 * 1)) by lia.
          replace (tq + 8 * 1)%Z with (tq + 8)%Z by lia. exact Hlen0. }
      eapply aexec_seq.
      { apply exec_Sset. eapply eval_Ebinop.
        - unfold cl; apply eval_Econst_long.
        - eapply eval_Ebinop;
            [ apply eval_Etempvar; unfold le3; apply PTree.gss
            | unfold cl; apply eval_Econst_long
            | apply sem_add_repr ].
        - apply sem_mul_repr. }
      eapply aexec_seq; [exact Hmal|].
      eapply aexec_seq; [exact Hst0|].
      eapply aexec_seq; [exact Hst1|].
      eapply aexec_seq.
      { apply exec_Sset. apply (eval_ptr_add le5 m3 np nb Ptrofs.zero 2 Hle5np ltac:(lia)). }
      eapply aexec_seq.
      { apply exec_Sset. apply eval_Etempvar.
        unfold le6. rewrite PTree.gso by (unfold Plt, Ple in *; lia). exact Hle5tp. }
      eapply aexec_seq.
      { apply exec_Sset. unfold cl; apply eval_Econst_long. }
      replace (Ptrofs.add Ptrofs.zero (Ptrofs.repr (8 * 2))) with (Ptrofs.repr 16) in *
        by (rewrite Ptrofs.add_zero_l; f_equal; lia).
      exact Hcopy. }
    split; [exact Hincr_m4|].
    split.
    { apply eval_Etempvar. rewrite (Hframe np ltac:(unfold Plt,Ple in *; lia)).
      unfold le8, le7, le6. rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia). exact Hle5np. }
    split.
    { eapply LowerClightDefault.vr_leaf; [reflexivity|].
      eapply (arel_cur m4 _ nb 0);
        [exact Hes | lia
        | change (Datatypes.length (hv :: es_t)) with (S (Datatypes.length es_t)); fold Lt; fold L; lia |].
      eapply cae_cons with (x := hx).
      - exact Hhd.
      - replace (0 + 8)%Z with 8%Z by lia. exact Hln.
      - eapply arel_incr; [exact Harhv | exact Hincr_m4].
      - replace (0 + 16)%Z with 16%Z by lia.
        eapply (caelems_shift es_t xs_t m m4 tb nb tq 16 Haetb Hincr_m4).
        + intros i Hi. fold Lt in Hi. exact (proj1 (Hcopyld' i Hi)).
        + intros i Hi. fold Lt in Hi.
          rewrite <- HMint. exact (proj2 (Hcopyld' i Hi)). }
    split; [unfold Ple, Plt in *; lia|].
    split.
    { intros j Hj. rewrite (Hframe j ltac:(unfold Plt, Ple in *; lia)).
      unfold le8, le7, le6, le5, le4, le3, le2, le1.
      repeat (rewrite PTree.gso by (unfold Plt, Ple in *; lia)). reflexivity. }
    exists np. split; [reflexivity | unfold Plt, Ple in *; lia].
  Qed.

  Lemma ccdec_bool: forall c vs, cdec (S.VConstr "Bool" c vs) = true.
  Proof. reflexivity. Qed.

  Lemma ccdec_char: forall c vs, cdec (S.VConstr "Char" c vs) = true.
  Proof. reflexivity. Qed.

  Lemma carel_bool_complete: forall m v,
      is_boolv v -> arel m v (Vlong (Int64.repr (boolval v))).
  Proof.
    intros m v Hb. destruct Hb.
    - apply arel_bool; left; reflexivity.
    - apply arel_bool; right; reflexivity.
  Qed.

  Lemma carel_char_complete: forall m v,
      LowerClightChar.is_charv v ->
      arel m v (Vlong (Int64.repr (LowerClightChar.charval reg v))).
  Proof.
    intros m v [bs [Heq [Hbs Hlen]]]. subst v.
    apply arel_char; assumption.
  Qed.

  Lemma carel_bool_sound: forall m c vs x,
      arel m (S.VConstr "Bool" c vs) x ->
      is_boolv (S.VConstr "Bool" c vs) /\
      x = Vlong (Int64.repr (boolval (S.VConstr "Bool" c vs))).
  Proof.
    intros m c vs x Har. inversion Har; subst.
    - split.
      + match goal with H: (_ = "False" \/ _ = "True") |- _ => destruct H; subst; constructor end.
      + reflexivity.
    - match goal with H: list_elems _ = Some _ |- _ => simpl in H; discriminate H end.
  Qed.

  Lemma carel_char_sound: forall m c vs x,
      arel m (S.VConstr "Char" c vs) x ->
      LowerClightChar.is_charv (S.VConstr "Char" c vs) /\
      x = Vlong (Int64.repr (LowerClightChar.charval reg (S.VConstr "Char" c vs))).
  Proof.
    intros m c vs x Har. inversion Har; subst.
    - split.
      + match goal with Hb: Forall is_boolv ?b, Hl: (length ?b <= 64)%nat |- _ =>
          exists b; split; [reflexivity | split; [exact Hb | exact Hl]] end.
      + reflexivity.
    - match goal with H: list_elems _ = Some _ |- _ => simpl in H; discriminate H end.
  Qed.

  Lemma uci_correct:
    forall t c exs g s re g',
      mon_ok (ccuci reg t c exs g) (s, re) g' ->
      (Z.of_nat (Datatypes.length exs) <= Int.max_signed)%Z ->
      forall le m vs xs,
        Forall2 (fun e x => typeof e = tvalp /\
                   forall le2 m2, (forall j, Plt j (gen_next g) -> le2 ! j = le ! j) ->
                                  mem_incr m m2 -> eval_expr ge empty_env le2 m2 e x) exs xs ->
        Forall2 (cval_rel m tvalp) vs xs ->
        forall argtypes,
          S.has_constructor reg t c argtypes ->
          Forall2 S.value_has_type vs argtypes ->
          array_alloc_ok t c vs ->
        exists le' m' x,
          Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
          mem_incr m m' /\
          eval_expr ge empty_env le' m' re x /\
          cval_rel m' tvalp (S.VConstr t c vs) x /\
          Ple (gen_next g) (gen_next g') /\
          (forall j, Plt j (gen_next g) -> le' ! j = le ! j) /\
          (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros t c exs g s re g' Hmon Hsmall le m vs xs Hflds Hvr argtypes Hhc Hwt Halloc.
    destruct (String.eqb t "List") eqn:EList.
    - apply String.eqb_eq in EList; subst t.
      destruct (list_ctor c argtypes Hhc) as [[Ec Eat]|[Ec Eat]]; subst c argtypes.
      + inversion Hwt; subst. inversion Hvr; subst. inversion Hflds; subst.
        exact (uci_nil_correct g s re g' le m Hmon).
      + inversion Hwt as [|hv ? vs1 ? Hhvt Hwt2]; subst.
        inversion Hwt2 as [|tv ? vs2 ? Htvt Hwt3]; subst.
        inversion Hwt3; subst.
        inversion Hvr as [|hv3 hx xs1 ? Hhvr Hvr2]; subst.
        inversion Hvr2 as [|tv3 tx xs2 ? Htvr Hvr3]; subst.
        inversion Hvr3; subst.
        inversion Hflds as [|he hx2 es1 ? Hhe_ Hflds2]; subst.
        inversion Hflds2 as [|te tx2 es2 ? Hte_ Hflds3]; subst.
        inversion Hflds3; subst.
        destruct Hhe_ as [Htyhe Hhe]. destruct Hte_ as [Htyte Hte].
        exact (uci_cons_correct he te hv tv hx tx g s re g' le m Hmon
                 Htyhe Hhe Htyte Hte Hhvr Htvr Hhvt Htvt Halloc).
    - destruct (String.eqb t "Bool" || String.eqb t "Char")%bool eqn:EBC.
      + unfold ccuci in Hmon. rewrite EBC in Hmon.
        destruct (String.eqb t "Bool") eqn:EBool.
        * apply String.eqb_eq in EBool; subst t.
          exact (uci_bool reg ge Bool_reg Hbool_false Hbool_true cdec arel
                   ccdec_bool carel_bool_complete c exs g s re g' Hmon Hsmall le m vs xs
                   Hflds Hvr argtypes Hhc Hwt).
        * destruct (String.eqb t "Char") eqn:EChar;
            [|simpl in EBC; discriminate EBC].
          apply String.eqb_eq in EChar; subst t.
          exact (uci_char reg ge Char_reg Hbool_false Hbool_true cdec arel
                   ccdec_bool ccdec_char carel_char_complete carel_bool_sound
                   c exs g s re g' Hmon Hsmall le m vs xs Hflds Hvr argtypes Hhc Hwt).
      + unfold ccuci in Hmon. rewrite EBC, EList in Hmon.
        assert (Hleaf: cdec (S.VConstr t c vs) = false)
          by (simpl; rewrite EBC, EList; reflexivity).
        exact (LowerClightDefault.uci_correct reg ge Hptr64 cdec arel arel_incr arel_casted
                 malloc_link t c exs g s re g' Hmon Hsmall le m vs xs Hflds Hvr Hleaf).
  Qed.

  Lemma int64_eq_repr: forall a b,
      (0 <= a <= Int64.max_unsigned)%Z -> (0 <= b <= Int64.max_unsigned)%Z ->
      Int64.eq (Int64.repr a) (Int64.repr b) = Z.eqb a b.
  Proof.
    intros a b Ha Hb. unfold Int64.eq.
    rewrite !Int64.unsigned_repr by assumption.
    destruct (zeq a b); symmetry; [apply Z.eqb_eq | apply Z.eqb_neq]; lia.
  Qed.

  Lemma sem_eq_repr0: forall (m: mem) N,
      (0 <= N <= Int64.max_unsigned)%Z ->
      sem_binary_operation ge Oeq (Vlong (Int64.repr N)) tulong (Vlong (Int64.repr 0)) tulong m
      = Some (Vint (if Z.eqb N 0 then Int.one else Int.zero)).
  Proof.
    intros m N HN.
    change (Some (Val.of_bool (Int64.eq (Int64.repr N) (Int64.repr 0)))
            = Some (Vint (if Z.eqb N 0 then Int.one else Int.zero))).
    rewrite (int64_eq_repr N 0) by lia.
    unfold Val.of_bool. destruct (Z.eqb N 0); reflexivity.
  Qed.

  Lemma cond_eq: forall le m i N,
      le ! i = Some (Vlong (Int64.repr N)) ->
      (0 <= N <= Int64.max_unsigned)%Z ->
      eval_expr ge empty_env le m (Ebinop Oeq (Etempvar i tulong) (cl 0) tint)
                (Vint (if Z.eqb N 0 then Int.one else Int.zero)) /\
      bool_val (Vint (if Z.eqb N 0 then Int.one else Int.zero)) tint m = Some (Z.eqb N 0).
  Proof.
    intros le m i N Hi HN. split.
    - eapply eval_Ebinop.
      + apply eval_Etempvar; exact Hi.
      + unfold cl; apply eval_Econst_long.
      + apply sem_eq_repr0. exact HN.
    - destruct (Z.eqb N 0); reflexivity.
  Qed.

  Lemma arel_cdec: forall m v x, arel m v x -> cdec v = true.
  Proof.
    intros m v x H. inversion H; subst; try reflexivity.
    match goal with Hl: list_elems ?vv = Some _ |- _ =>
      destruct vv as [vt vc vargs|]; simpl in Hl; [|discriminate Hl];
      destruct (String.eqb vt "List") eqn:E; [|discriminate Hl];
      simpl; rewrite E; apply orb_true_r end.
  Qed.

  Lemma uei_cons_hit:
    forall scrut_e lbrs sd def_e g sbody res_e g' le m hv tv vk v binds_c sb_c eb_c nbody pre post,
      mon_ok (ccuei reg "List" scrut_e lbrs (sd, def_e) g) (sbody, res_e) g' ->
      eval_expr ge empty_env le m scrut_e vk ->
      cval_rel m tvalp (S.VConstr "List" "Cons" [hv; tv]) vk ->
      lbrs = (pre ++ ("Cons", binds_c, (sb_c, eb_c)) :: post)%list ->
      Forall (fun lb => tag reg "List" (fst (fst lb)) <> tag reg "List" "Cons") pre ->
      Datatypes.length binds_c = 2%nat ->
      NoDup (map snd binds_c) ->
      (forall i, In i (map snd binds_c) -> Plt i (gen_next g)) ->
      Ple nbody (gen_next g) ->
      (forall le0 ws,
          Forall2 (cval_rel m tvalp) [hv; tv] ws ->
          Forall2 (fun b w => le0 ! (snd b) = Some w) binds_c ws ->
          (forall j, ~ In j (map snd binds_c) -> Plt j (gen_next g) -> le0 ! j = le ! j) ->
          exists le' m' x,
            Clight2.exec_stmt ge empty_env le0 m sb_c E0 le' m' Out_normal /\
            mem_incr m m' /\
            eval_expr ge empty_env le' m' eb_c x /\
            cval_rel m' tvalp v x /\
            (forall j, Plt j nbody -> le' ! j = le0 ! j)) ->
      exists le' m' x,
        Clight2.exec_stmt ge empty_env le m sbody E0 le' m' Out_normal /\
        mem_incr m m' /\
        eval_expr ge empty_env le' m' res_e x /\
        cval_rel m' tvalp v x /\
        Ple (gen_next g) (gen_next g') /\
        (forall j, ~ In j (map snd binds_c) -> Plt j nbody -> le' ! j = le ! j) /\
        (exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros scrut_e lbrs sd def_e g sbody res_e g' le m hv tv vk v binds_c sb_c eb_c nbody pre post
           Hmon Hevscrut Hvrk Hlbrs Hpredist Hlenb Hnd Hbndg Hnb Hbranch.
    assert (HPM: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIM: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HMint: Mptr = Mint64) by (unfold Mptr; rewrite Hptr64; reflexivity).
    pose proof (LowerClightChar.find_lbr_hit reg "List" lbrs pre post "Cons"
                  binds_c (sb_c, eb_c) Hlbrs Hpredist) as Hfind.
    destruct (arel_list_cur m (S.VConstr "List" "Cons" [hv; tv]) vk
                ltac:(constructor) Hvrk) as (b & q & es & xs & Htx & Hlit & Hq0 & Hfit & Hcae).
    subst vk.
    simpl in Hlit.
    destruct (list_elems tv) as [es_t|] eqn:Het; [|discriminate Hlit].
    injection Hlit as Hes. subst es.
    inversion Hcae as [|b0 q0 e0 es0 x0 xs0 Hhd Hlnq Harhe Hcaet]; subst.
    rename x0 into hx. rename xs0 into xs_t.
    simpl in Hfit.
    assert (HNb: (0 <= Z.of_nat (S (Datatypes.length es_t)) <= Int64.max_unsigned)%Z)
      by (split; [apply Nat2Z.is_nonneg | lia]).
    destruct binds_c as [|[xh hid] [|[xt tid] [|? ?]]]; try (simpl in Hlenb; discriminate).
    simpl in Hnd, Hbndg.
    unfold ccuei in Hmon.
    apply bind_inv in Hmon as [sv [g1 [Esv Hmon]]]. apply gensym_inv in Esv as [Hsv Hg1].
    apply bind_inv in Hmon as [lv [g2 [Elv Hmon]]]. apply gensym_inv in Elv as [Hlv Hg2].
    apply bind_inv in Hmon as [res [g3 [Eres Hmon]]]. apply gensym_inv in Eres as [Hres Hg3].
    apply ret_inv in Hmon as [Hsre Hg']. injection Hsre as Hsb Hre. subst sbody res_e.
    subst sv lv res. subst g1 g2 g3.
    rewrite ?gen_next_mk in Hg' |- *. rewrite Hfind in *.
    assert (Hqub: (q + 8 <= Ptrofs.max_unsigned)%Z) by lia.
    assert (Hq16: (q + 16 <= Ptrofs.max_unsigned)%Z) by (simpl in Hfit; lia).
    set (N := gen_next g) in *.
    set (le1 := PTree.set N (Vptr b (Ptrofs.repr q)) le) in *.
    set (le2 := PTree.set (Pos.succ N) (Vlong (Int64.repr (Z.of_nat (S (Datatypes.length es_t))))) le1) in *.
    assert (Hle1sv: le1 ! N = Some (Vptr b (Ptrofs.repr q))) by apply PTree.gss.
    assert (Hle2sv: le2 ! N = Some (Vptr b (Ptrofs.repr q))).
    { unfold le2. rewrite PTree.gso by lia. exact Hle1sv. }
    assert (Hhid_ne: hid <> N /\ hid <> Pos.succ N /\ tid <> N /\ tid <> Pos.succ N).
    { pose proof (Hbndg hid ltac:(simpl; auto)). pose proof (Hbndg tid ltac:(simpl; auto)).
      unfold N, Plt in *. repeat split; lia. }
    destruct Hhid_ne as (Hh1 & Hh2 & Ht1 & Ht2).
    set (le3 := PTree.set hid hx le2) in *.
    set (le4 := PTree.set tid (Vptr b (Ptrofs.repr (q + 16))) le3) in *.
    assert (Hle4hid: le4 ! hid = Some hx).
    { unfold le4. rewrite PTree.gso.
      - unfold le3. apply PTree.gss.
      - simpl in Hnd. rewrite NoDup_cons_iff in Hnd. intro; subst; apply (proj1 Hnd); left; reflexivity. }
    assert (Hle4tid: le4 ! tid = Some (Vptr b (Ptrofs.repr (q + 16)))) by (unfold le4; apply PTree.gss).
    assert (Hframe04: forall j, ~ In j [hid; tid] -> Plt j N -> le4 ! j = le ! j).
    { intros j Hjn Hjg. unfold le4, le3, le2, le1.
      rewrite PTree.gso by (intro; subst; apply Hjn; right; left; reflexivity).
      rewrite PTree.gso by (intro; subst; apply Hjn; left; reflexivity).
      rewrite PTree.gso by (unfold N, Plt in *; lia).
      rewrite PTree.gso by (unfold N, Plt in *; lia). reflexivity. }
    destruct (Hbranch le4 [hx; Vptr b (Ptrofs.repr (q + 16))])
      as (le_b & m_b & x & Hexb & Hmonb & Hevb & Hvrb & Hframeb).
    { constructor; [|constructor; [|constructor]].
      - eapply LowerClightDefault.vr_leaf; [eapply arel_cdec; exact Harhe | exact Harhe].
      - assert (Hartv: arel m tv (Vptr b (Ptrofs.repr (q + 16)))).
        { eapply arel_cur; [exact Het | lia | simpl in Hfit; lia | exact Hcaet]. }
        eapply LowerClightDefault.vr_leaf; [eapply arel_cdec; exact Hartv | exact Hartv]. }
    { simpl. constructor; [exact Hle4hid | constructor; [exact Hle4tid | constructor]]. }
    { simpl. exact Hframe04. }
    exists (PTree.set (Pos.succ (Pos.succ N)) x le_b), m_b, x.
    split.
    { eapply aexec_seq; [apply exec_Sset; exact Hevscrut|].
      eapply aexec_seq.
      { apply exec_Sset.
        apply (aload_slot le1 m N b (Ptrofs.repr q) 1
                 (Vlong (Int64.repr (Z.of_nat (S (Datatypes.length es_t)))))); [exact Hle1sv | lia |].
        rewrite ArrayCopy.ptrofs_add_repr. rewrite (Ptrofs.unsigned_repr (q + 8 * 1)) by lia.
        replace (q + 8 * 1)%Z with (q + 8)%Z by lia. rewrite HMint. exact Hlnq. }
      eapply exec_Sifthenelse.
      { apply (proj1 (cond_eq le2 m (Pos.succ N)
                 (Z.of_nat (S (Datatypes.length es_t))) ltac:(apply PTree.gss) HNb)). }
      { apply (proj2 (cond_eq le2 m (Pos.succ N)
                 (Z.of_nat (S (Datatypes.length es_t))) ltac:(apply PTree.gss) HNb)). }
      replace (Z.eqb (Z.of_nat (S (Datatypes.length es_t))) 0) with false
        by (symmetry; apply Z.eqb_neq; lia).
      eapply aexec_seq.
      { apply exec_Sset.
        apply (aload_slot le2 m N b (Ptrofs.repr q) 0 hx); [exact Hle2sv | lia |].
        rewrite ArrayCopy.ptrofs_add_repr. rewrite (Ptrofs.unsigned_repr (q + 8 * 0)) by lia.
        replace (q + 8 * 0)%Z with q by lia. exact Hhd. }
      eapply aexec_seq.
      { apply exec_Sset.
        apply (eval_ptr_add le3 m N b (Ptrofs.repr q) 2); [|lia].
        unfold le3. rewrite PTree.gso by (apply not_eq_sym; exact Hh1). exact Hle2sv. }
      replace (Ptrofs.add (Ptrofs.repr q) (Ptrofs.repr (8 * 2))) with (Ptrofs.repr (q + 16)) in *
        by (rewrite ArrayCopy.ptrofs_add_repr; f_equal; lia).
      eapply aexec_seq; [exact Hexb|]. apply exec_Sset; exact Hevb. }
    split; [exact Hmonb|].
    split; [apply eval_Etempvar; apply PTree.gss|].
    split; [exact Hvrb|].
    split; [unfold N in *; rewrite ?gen_next_mk in Hg'; rewrite Hg'; rewrite ?gen_next_mk; unfold Ple; lia|].
    split.
    { intros j Hjn Hjnb.
      assert (Hjg: Plt j N) by (unfold N, Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold N, Plt in *; lia).
      rewrite (Hframeb j Hjnb). apply Hframe04; [exact Hjn | exact Hjg]. }
    exists (Pos.succ (Pos.succ N)). split; [reflexivity | unfold N in *; rewrite ?gen_next_mk in Hg'; rewrite Hg'; rewrite ?gen_next_mk; unfold Plt; lia].
  Qed.

  Lemma uei_nil_hit:
    forall scrut_e lbrs sd def_e g sbody res_e g' le m vk v binds_c sb_c eb_c nbody pre post,
      mon_ok (ccuei reg "List" scrut_e lbrs (sd, def_e) g) (sbody, res_e) g' ->
      eval_expr ge empty_env le m scrut_e vk ->
      cval_rel m tvalp (S.VConstr "List" "Nil" []) vk ->
      lbrs = (pre ++ ("Nil", binds_c, (sb_c, eb_c)) :: post)%list ->
      Forall (fun lb => tag reg "List" (fst (fst lb)) <> tag reg "List" "Nil") pre ->
      Datatypes.length binds_c = 0%nat ->
      NoDup (map snd binds_c) ->
      (forall i, In i (map snd binds_c) -> Plt i (gen_next g)) ->
      Ple nbody (gen_next g) ->
      (forall le0 ws,
          Forall2 (cval_rel m tvalp) [] ws ->
          Forall2 (fun b w => le0 ! (snd b) = Some w) binds_c ws ->
          (forall j, ~ In j (map snd binds_c) -> Plt j (gen_next g) -> le0 ! j = le ! j) ->
          exists le' m' x,
            Clight2.exec_stmt ge empty_env le0 m sb_c E0 le' m' Out_normal /\
            mem_incr m m' /\
            eval_expr ge empty_env le' m' eb_c x /\
            cval_rel m' tvalp v x /\
            (forall j, Plt j nbody -> le' ! j = le0 ! j)) ->
      exists le' m' x,
        Clight2.exec_stmt ge empty_env le m sbody E0 le' m' Out_normal /\
        mem_incr m m' /\
        eval_expr ge empty_env le' m' res_e x /\
        cval_rel m' tvalp v x /\
        Ple (gen_next g) (gen_next g') /\
        (forall j, ~ In j (map snd binds_c) -> Plt j nbody -> le' ! j = le ! j) /\
        (exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros scrut_e lbrs sd def_e g sbody res_e g' le m vk v binds_c sb_c eb_c nbody pre post
           Hmon Hevscrut Hvrk Hlbrs Hpredist Hlenb Hnd Hbndg Hnb Hbranch.
    assert (HPM: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIM: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HMint: Mptr = Mint64) by (unfold Mptr; rewrite Hptr64; reflexivity).
    pose proof (LowerClightChar.find_lbr_hit reg "List" lbrs pre post "Nil"
                  binds_c (sb_c, eb_c) Hlbrs Hpredist) as Hfind.
    apply length_zero_iff_nil in Hlenb. subst binds_c.
    destruct (arel_list_cur m (S.VConstr "List" "Nil" []) vk
                ltac:(constructor) Hvrk) as (b & q & es & xs & Htx & Hlit & Hq0 & Hfit & Hcae).
    subst vk.
    simpl in Hlit. injection Hlit as Hes. subst es.
    inversion Hcae as [b0 q0 Hd0 Hl0 |]; subst.
    simpl in Hfit.
    unfold ccuei in Hmon.
    apply bind_inv in Hmon as [sv [g1 [Esv Hmon]]]. apply gensym_inv in Esv as [Hsv Hg1].
    apply bind_inv in Hmon as [lv [g2 [Elv Hmon]]]. apply gensym_inv in Elv as [Hlv Hg2].
    apply bind_inv in Hmon as [res [g3 [Eres Hmon]]]. apply gensym_inv in Eres as [Hres Hg3].
    apply ret_inv in Hmon as [Hsre Hg']. injection Hsre as Hsb Hre. subst sbody res_e.
    subst sv lv res. subst g1 g2 g3.
    rewrite ?gen_next_mk in Hg' |- *. rewrite Hfind in *.
    assert (Hqub: (q + 8 <= Ptrofs.max_unsigned)%Z) by lia.
    set (N := gen_next g) in *.
    set (le1 := PTree.set N (Vptr b (Ptrofs.repr q)) le) in *.
    set (le2 := PTree.set (Pos.succ N) (Vlong (Int64.repr 0)) le1) in *.
    assert (Hle1sv: le1 ! N = Some (Vptr b (Ptrofs.repr q))) by apply PTree.gss.
    assert (Hframe2: forall j, Plt j N -> le2 ! j = le ! j).
    { intros j Hjg. unfold le2. rewrite PTree.gso by (unfold N, Plt in *; lia).
      unfold le1. rewrite PTree.gso by (unfold N, Plt in *; lia). reflexivity. }
    destruct (Hbranch le2 [] ltac:(constructor) ltac:(constructor)
                ltac:(intros j _ Hjg; apply Hframe2; exact Hjg))
      as (le_b & m_b & x & Hexb & Hmonb & Hevb & Hvrb & Hframeb).
    exists (PTree.set (Pos.succ (Pos.succ N)) x le_b), m_b, x.
    split.
    { eapply aexec_seq; [apply exec_Sset; exact Hevscrut|].
      eapply aexec_seq.
      { apply exec_Sset.
        apply (aload_slot le1 m N b (Ptrofs.repr q) 1 (Vlong (Int64.repr 0)));
          [exact Hle1sv | lia |].
        rewrite ArrayCopy.ptrofs_add_repr. rewrite (Ptrofs.unsigned_repr (q + 8 * 1)) by lia.
        replace (q + 8 * 1)%Z with (q + 8)%Z by lia. rewrite HMint. exact Hl0. }
      eapply exec_Sifthenelse.
      { apply (proj1 (cond_eq le2 m (Pos.succ N) 0 ltac:(apply PTree.gss) ltac:(lia))). }
      { apply (proj2 (cond_eq le2 m (Pos.succ N) 0 ltac:(apply PTree.gss) ltac:(lia))). }
      simpl.
      eapply aexec_seq; [exact Hexb|]. apply exec_Sset; exact Hevb. }
    split; [exact Hmonb|].
    split; [apply eval_Etempvar; apply PTree.gss|].
    split; [exact Hvrb|].
    split; [unfold N in *; rewrite ?gen_next_mk in Hg'; rewrite Hg'; rewrite ?gen_next_mk; unfold Ple; lia|].
    split.
    { intros j _ Hjnb.
      assert (Hjg: Plt j N) by (unfold N, Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold N, Plt in *; lia).
      rewrite (Hframeb j Hjnb). apply Hframe2; exact Hjg. }
    exists (Pos.succ (Pos.succ N)). split; [reflexivity | unfold N in *; rewrite ?gen_next_mk in Hg'; rewrite Hg'; rewrite ?gen_next_mk; unfold Plt; lia].
  Qed.

  Lemma uei_correct_hit:
    forall t scrut_e lbrs sd def_e g sbody res_e g',
      mon_ok (ccuei reg t scrut_e lbrs (sd, def_e) g) (sbody, res_e) g' ->
      forall le m c vs vk v binds_c sb_c eb_c nbody pre post,
        eval_expr ge empty_env le m scrut_e vk ->
        cval_rel m tvalp (S.VConstr t c vs) vk ->
        lbrs = (pre ++ (c, binds_c, (sb_c, eb_c)) :: post)%list ->
        Forall (fun lb => tag reg t (fst (fst lb)) <> tag reg t c) pre ->
        Datatypes.length binds_c = Datatypes.length vs ->
        (Z.of_nat (Datatypes.length binds_c) <= Int.max_signed)%Z ->
        NoDup (map snd binds_c) ->
        (forall i, In i (map snd binds_c) -> Plt i (gen_next g)) ->
        Ple nbody (gen_next g) ->
        (forall le0 ws,
            Forall2 (cval_rel m tvalp) vs ws ->
            Forall2 (fun b w => le0 ! (snd b) = Some w) binds_c ws ->
            (forall j, ~ In j (map snd binds_c) -> Plt j (gen_next g) -> le0 ! j = le ! j) ->
            exists le' m' x,
              Clight2.exec_stmt ge empty_env le0 m sb_c E0 le' m' Out_normal /\
              mem_incr m m' /\
              eval_expr ge empty_env le' m' eb_c x /\
              cval_rel m' tvalp v x /\
              (forall j, Plt j nbody -> le' ! j = le0 ! j)) ->
        exists le' m' x,
          Clight2.exec_stmt ge empty_env le m sbody E0 le' m' Out_normal /\
          mem_incr m m' /\
          eval_expr ge empty_env le' m' res_e x /\
          cval_rel m' tvalp v x /\
          Ple (gen_next g) (gen_next g') /\
          (forall j, ~ In j (map snd binds_c) -> Plt j nbody -> le' ! j = le ! j) /\
          (exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros t scrut_e lbrs sd def_e g sbody res_e g' Hmon
           le m c vs vk v binds_c sb_c eb_c nbody pre post
           Hevscrut Hvrk Hlbrs Hpredist Hlen Hlenb Hnd Hbndg Hnb Hbranch.
    destruct (String.eqb t "List") eqn:EList.
    - apply String.eqb_eq in EList; subst t.
      destruct (clist_scrut m c vs vk Hvrk) as [[Ec Evs] | [hv [tv [Ec Evs]]]]; subst c vs.
      + exact (uei_nil_hit scrut_e lbrs sd def_e g sbody res_e g' le m vk v binds_c sb_c eb_c
                 nbody pre post Hmon Hevscrut Hvrk Hlbrs Hpredist Hlen Hnd Hbndg Hnb Hbranch).
      + exact (uei_cons_hit scrut_e lbrs sd def_e g sbody res_e g' le m hv tv vk v binds_c sb_c eb_c
                 nbody pre post Hmon Hevscrut Hvrk Hlbrs Hpredist Hlen Hnd Hbndg Hnb Hbranch).
    - destruct (String.eqb t "Bool" || String.eqb t "Char")%bool eqn:EBC.
      + unfold ccuei in Hmon. rewrite EBC in Hmon.
        destruct (String.eqb t "Char") eqn:EChar.
        * apply String.eqb_eq in EChar; subst t.
          exact (uei_char_hit reg ge Hbool_false Hbool_true cdec arel
                   ccdec_bool ccdec_char carel_bool_complete carel_char_sound
                   scrut_e lbrs sd def_e g sbody res_e g' Hmon le m c vs vk v binds_c sb_c eb_c
                   nbody pre post Hevscrut Hvrk Hlbrs Hpredist Hlen Hlenb Hnd Hbndg Hnb Hbranch).
        * destruct (String.eqb t "Bool") eqn:EBool.
          { apply String.eqb_eq in EBool; subst t.
            exact (uei_bool_hit reg ge tags_lt Hbool_false Hbool_true cdec arel
                     ccdec_bool carel_bool_sound
                     scrut_e lbrs sd def_e g sbody res_e g' Hmon le m c vs vk v binds_c sb_c eb_c
                     nbody pre post Hevscrut Hvrk Hlbrs Hpredist Hlen Hlenb Hnd Hbndg Hnb Hbranch). }
          { simpl in EBC. discriminate EBC. }
      + unfold ccuei in Hmon. rewrite EBC in Hmon. rewrite EList in Hmon.
        assert (Hleaf: cdec (S.VConstr t c vs) = false)
          by (simpl; rewrite EBC, EList; reflexivity).
        exact (LowerClightDefault.uei_hit reg ge Hptr64 cdec arel tags_lt
                 t scrut_e lbrs sd def_e g sbody res_e g' Hmon le m c vs vk v binds_c sb_c eb_c
                 nbody pre post Hevscrut Hvrk Hleaf Hlbrs Hpredist Hlen Hlenb Hnd Hbndg Hnb Hbranch).
  Qed.

  Lemma uei_list_miss:
    forall scrut_e lbrs sd def_e g sbody res_e g' le m c vs vk v nbody,
      mon_ok (ccuei reg "List" scrut_e lbrs (sd, def_e) g) (sbody, res_e) g' ->
      eval_expr ge empty_env le m scrut_e vk ->
      cval_rel m tvalp (S.VConstr "List" c vs) vk ->
      Forall (fun lb => tag reg "List" (fst (fst lb)) <> tag reg "List" c) lbrs ->
      Ple nbody (gen_next g) ->
      (forall le0,
          (forall j, Plt j (gen_next g) -> le0 ! j = le ! j) ->
          exists le' m' x,
            Clight2.exec_stmt ge empty_env le0 m sd E0 le' m' Out_normal /\
            mem_incr m m' /\
            eval_expr ge empty_env le' m' def_e x /\
            cval_rel m' tvalp v x /\
            (forall j, Plt j nbody -> le' ! j = le0 ! j)) ->
      exists le' m' x,
        Clight2.exec_stmt ge empty_env le m sbody E0 le' m' Out_normal /\
        mem_incr m m' /\
        eval_expr ge empty_env le' m' res_e x /\
        cval_rel m' tvalp v x /\
        Ple (gen_next g) (gen_next g') /\
        (forall j, Plt j nbody -> le' ! j = le ! j) /\
        (exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros scrut_e lbrs sd def_e g sbody res_e g' le m c vs vk v nbody
           Hmon Hevscrut Hvrk Hmiss Hnb Hdefault.
    assert (HPM: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIM: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HMint: Mptr = Mint64) by (unfold Mptr; rewrite Hptr64; reflexivity).
    destruct (arel_list_cur m (S.VConstr "List" c vs) vk
                ltac:(constructor) Hvrk) as (b & q & es & xs & Htx & Hlit & Hq0 & Hfit & Hcae).
    subst vk.
    unfold ccuei in Hmon.
    apply bind_inv in Hmon as [sv [g1 [Esv Hmon]]]. apply gensym_inv in Esv as [Hsv Hg1].
    apply bind_inv in Hmon as [lv [g2 [Elv Hmon]]]. apply gensym_inv in Elv as [Hlv Hg2].
    apply bind_inv in Hmon as [res [g3 [Eres Hmon]]]. apply gensym_inv in Eres as [Hres Hg3].
    apply ret_inv in Hmon as [Hsre Hg']. injection Hsre as Hsb Hre. subst sbody res_e.
    subst sv lv res. subst g1 g2 g3.
    rewrite ?gen_next_mk in Hg' |- *.
    set (N := gen_next g) in *.
    set (le1 := PTree.set N (Vptr b (Ptrofs.repr q)) le) in *.
    assert (Hle1sv: le1 ! N = Some (Vptr b (Ptrofs.repr q))) by apply PTree.gss.
    assert (Egn: gen_next g' = Pos.succ (Pos.succ (Pos.succ N)))
      by (rewrite Hg'; rewrite ?gen_next_mk; reflexivity).
    destruct (clist_scrut m c vs (Vptr b (Ptrofs.repr q)) Hvrk)
      as [[Ec Evs] | [hv [tv [Ec Evs]]]].
    - subst c vs. simpl in Hlit. injection Hlit as Hes. subst es.
      inversion Hcae as [b0 q0 Hd0 Hl0 |]; subst.
      simpl in Hfit.
      assert (Hqub: (q + 8 <= Ptrofs.max_unsigned)%Z) by lia.
      pose proof (LowerClightChar.find_lbr_miss reg "List" lbrs "Nil" Hmiss) as Hfind.
      rewrite Hfind in *.
      set (le2 := PTree.set (Pos.succ N) (Vlong (Int64.repr 0)) le1) in *.
      assert (Hframe2: forall j, Plt j N -> le2 ! j = le ! j).
      { intros j Hjg. unfold le2. rewrite PTree.gso by (unfold N, Plt in *; lia).
        unfold le1. rewrite PTree.gso by (unfold N, Plt in *; lia). reflexivity. }
      destruct (Hdefault le2 ltac:(intros j Hjg; apply Hframe2; exact Hjg))
        as (le_b & m_b & x & Hexsd & Hmonb & Hevdef & Hvrb & Hframeb).
      exists (PTree.set (Pos.succ (Pos.succ N)) x le_b), m_b, x.
      split.
      { eapply aexec_seq; [apply exec_Sset; exact Hevscrut|].
        eapply aexec_seq.
        { apply exec_Sset.
          apply (aload_slot le1 m N b (Ptrofs.repr q) 1 (Vlong (Int64.repr 0)));
            [exact Hle1sv | lia |].
          rewrite ArrayCopy.ptrofs_add_repr. rewrite (Ptrofs.unsigned_repr (q + 8 * 1)) by lia.
          replace (q + 8 * 1)%Z with (q + 8)%Z by lia. rewrite HMint. exact Hl0. }
        eapply exec_Sifthenelse.
        { apply (proj1 (cond_eq le2 m (Pos.succ N) 0 ltac:(apply PTree.gss) ltac:(lia))). }
        { apply (proj2 (cond_eq le2 m (Pos.succ N) 0 ltac:(apply PTree.gss) ltac:(lia))). }
        simpl.
        eapply aexec_seq; [exact Hexsd|]. apply exec_Sset; exact Hevdef. }
      split; [exact Hmonb|].
      split; [apply eval_Etempvar; apply PTree.gss|].
      split; [exact Hvrb|].
      split; [rewrite Egn; unfold N, Ple in *; lia|].
      split.
      { intros j Hjnb.
        assert (Hjg: Plt j N) by (unfold N, Plt, Ple in *; lia).
        rewrite PTree.gso by (unfold N, Plt in *; lia).
        rewrite (Hframeb j Hjnb). apply Hframe2; exact Hjg. }
      exists (Pos.succ (Pos.succ N)). split; [reflexivity | rewrite Egn; unfold N, Plt in *; lia].
    - subst c vs. simpl in Hlit.
      destruct (list_elems tv) as [es_t|] eqn:Het; [|discriminate Hlit].
      injection Hlit as Hes. subst es.
      inversion Hcae as [|b0 q0 e0 es0 x0 xs0 Hhd Hlnq Harhe Hcaet]; subst.
      simpl in Hfit.
      assert (HNb: (0 <= Z.of_nat (S (Datatypes.length es_t)) <= Int64.max_unsigned)%Z)
        by (split; [apply Nat2Z.is_nonneg | lia]).
      assert (Hqub: (q + 8 <= Ptrofs.max_unsigned)%Z) by lia.
      pose proof (LowerClightChar.find_lbr_miss reg "List" lbrs "Cons" Hmiss) as Hfind.
      rewrite Hfind in *.
      set (le2 := PTree.set (Pos.succ N)
                    (Vlong (Int64.repr (Z.of_nat (S (Datatypes.length es_t))))) le1) in *.
      assert (Hframe2: forall j, Plt j N -> le2 ! j = le ! j).
      { intros j Hjg. unfold le2. rewrite PTree.gso by (unfold N, Plt in *; lia).
        unfold le1. rewrite PTree.gso by (unfold N, Plt in *; lia). reflexivity. }
      destruct (Hdefault le2 ltac:(intros j Hjg; apply Hframe2; exact Hjg))
        as (le_b & m_b & x & Hexsd & Hmonb & Hevdef & Hvrb & Hframeb).
      exists (PTree.set (Pos.succ (Pos.succ N)) x le_b), m_b, x.
      split.
      { eapply aexec_seq; [apply exec_Sset; exact Hevscrut|].
        eapply aexec_seq.
        { apply exec_Sset.
          apply (aload_slot le1 m N b (Ptrofs.repr q) 1
                   (Vlong (Int64.repr (Z.of_nat (S (Datatypes.length es_t)))))); [exact Hle1sv | lia |].
          rewrite ArrayCopy.ptrofs_add_repr. rewrite (Ptrofs.unsigned_repr (q + 8 * 1)) by lia.
          replace (q + 8 * 1)%Z with (q + 8)%Z by lia. rewrite HMint. exact Hlnq. }
        eapply exec_Sifthenelse.
        { apply (proj1 (cond_eq le2 m (Pos.succ N) (Z.of_nat (S (Datatypes.length es_t)))
                   ltac:(apply PTree.gss) HNb)). }
        { apply (proj2 (cond_eq le2 m (Pos.succ N) (Z.of_nat (S (Datatypes.length es_t)))
                   ltac:(apply PTree.gss) HNb)). }
        replace (Z.eqb (Z.of_nat (S (Datatypes.length es_t))) 0) with false
          by (symmetry; apply Z.eqb_neq; lia).
        eapply aexec_seq; [exact Hexsd|]. apply exec_Sset; exact Hevdef. }
      split; [exact Hmonb|].
      split; [apply eval_Etempvar; apply PTree.gss|].
      split; [exact Hvrb|].
      split; [rewrite Egn; unfold N, Ple in *; lia|].
      split.
      { intros j Hjnb.
        assert (Hjg: Plt j N) by (unfold N, Plt, Ple in *; lia).
        rewrite PTree.gso by (unfold N, Plt in *; lia).
        rewrite (Hframeb j Hjnb). apply Hframe2; exact Hjg. }
      exists (Pos.succ (Pos.succ N)). split; [reflexivity | rewrite Egn; unfold N, Plt in *; lia].
  Qed.

  Lemma uei_correct_miss:
    forall t scrut_e lbrs sd def_e g sbody res_e g',
      mon_ok (ccuei reg t scrut_e lbrs (sd, def_e) g) (sbody, res_e) g' ->
      forall le m c vs vk v nbody,
        eval_expr ge empty_env le m scrut_e vk ->
        cval_rel m tvalp (S.VConstr t c vs) vk ->
        Forall (fun lb => tag reg t (fst (fst lb)) <> tag reg t c) lbrs ->
        Ple nbody (gen_next g) ->
        (forall le0,
            (forall j, Plt j (gen_next g) -> le0 ! j = le ! j) ->
            exists le' m' x,
              Clight2.exec_stmt ge empty_env le0 m sd E0 le' m' Out_normal /\
              mem_incr m m' /\
              eval_expr ge empty_env le' m' def_e x /\
              cval_rel m' tvalp v x /\
              (forall j, Plt j nbody -> le' ! j = le0 ! j)) ->
        exists le' m' x,
          Clight2.exec_stmt ge empty_env le m sbody E0 le' m' Out_normal /\
          mem_incr m m' /\
          eval_expr ge empty_env le' m' res_e x /\
          cval_rel m' tvalp v x /\
          Ple (gen_next g) (gen_next g') /\
          (forall j, Plt j nbody -> le' ! j = le ! j) /\
          (exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros t scrut_e lbrs sd def_e g sbody res_e g' Hmon
           le m c vs vk v nbody Hevscrut Hvrk Hmiss Hnb Hdefault.
    destruct (String.eqb t "List") eqn:EList.
    - apply String.eqb_eq in EList; subst t.
      exact (uei_list_miss scrut_e lbrs sd def_e g sbody res_e g' le m c vs vk v nbody
               Hmon Hevscrut Hvrk Hmiss Hnb Hdefault).
    - destruct (String.eqb t "Bool" || String.eqb t "Char")%bool eqn:EBC.
      + unfold ccuei in Hmon. rewrite EBC in Hmon.
        destruct (String.eqb t "Char") eqn:EChar.
        * apply String.eqb_eq in EChar; subst t.
          exact (uei_char_miss reg ge Hbool_false Hbool_true cdec arel
                   ccdec_char carel_char_sound
                   scrut_e lbrs sd def_e g sbody res_e g' Hmon le m c vs vk v nbody
                   Hevscrut Hvrk Hmiss Hnb Hdefault).
        * destruct (String.eqb t "Bool") eqn:EBool.
          { apply String.eqb_eq in EBool; subst t.
            exact (uei_bool_miss reg ge tags_lt Hbool_false Hbool_true cdec arel
                     ccdec_bool carel_bool_sound
                     scrut_e lbrs sd def_e g sbody res_e g' Hmon le m c vs vk v nbody
                     Hevscrut Hvrk Hmiss Hnb Hdefault). }
          { simpl in EBC. discriminate EBC. }
      + unfold ccuei in Hmon. rewrite EBC in Hmon. rewrite EList in Hmon.
        assert (Hleaf: cdec (S.VConstr t c vs) = false)
          by (simpl; rewrite EBC, EList; reflexivity).
        exact (LowerClightDefault.uei_miss reg ge Hptr64 cdec arel tags_lt
                 t scrut_e lbrs sd def_e g sbody res_e g' Hmon le m c vs vk v nbody
                 Hevscrut Hvrk Hleaf Hmiss Hnb Hdefault).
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
          Genv.find_funct ge (Vptr bfid Ptrofs.zero) = Some (Ctypes.Internal fn) /\
        fn_params fn = params /\
        fn_vars fn = [] /\
        fn_return fn = tvalp /\
        type_of_function fn = ty_fn_n (Datatypes.length xs) /\
        list_norepet (var_names (fn_params fn)) /\
        list_disjoint (var_names (fn_params fn)) (var_names (fn_temps fn)) /\
        fn_body fn = Ssequence s (Sreturn (Some e)) /\
        mon_ok (bind_params xs g0) (params, rho) g1 /\
        mon_ok (lower_exp fenv (ccuci reg) (ccuei reg) rho body g1) (s, e) g2 /\
        typeof e = tvalp.

  Hypothesis Phi_wf:
    forall f xs body tlab,
      S.lookup_fun Phi f = Some (xs, body, tlab) -> exp_wf reg body.

  Hypothesis forward_sim_funcall_custom:
    forall f fid fd xs body tlab vs v m vals,
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      find (fun '(id, _) => String.eqb id f) custom_funs = Some (f, fd) ->
      fenv f = Some fid ->
      Datatypes.length xs = Datatypes.length vs ->
      S.eval reg array_alloc_ok Phi (S.extend_env_list S.ENil (map fst xs) vs) body v ->
      Forall2 (cval_rel m tvalp) vs vals ->
      exists m' vres,
        has_call ge fid (ty_fn_n (Datatypes.length xs)) vals m m' vres /\
          mem_incr m m' /\ cval_rel m' tvalp v vres.

  Definition forward_sim_array :=
    LowerClightCorrect.forward_sim reg fenv Phi ge array_alloc_ok (ccuci reg) (ccuei reg)
      custom_funs
      cval_rel cval_rel_incr cval_rel_casted constrs_small
      uci_correct uei_correct_hit uei_correct_miss fun_compiled forward_sim_funcall_custom Phi_wf.

End ArrayBackend.
