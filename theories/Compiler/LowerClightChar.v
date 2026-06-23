From Stdlib Require Import String ZArith List Lia.
Import ListNotations.

From Source Require Import Calculus.
From compcert Require Import Coqlib Maps Integers Values Memory AST Ctypes Cop.
From compcert Require Import Clight ClightBigstep Events Globalenvs Errors.
From Compiler Require Import LowerClight LowerClightCorrect LowerClightDefault.

Module S := Calculus.

Open Scope Z_scope.
Open Scope string_scope.

Definition cl (z: Z) : expr := Econst_long (Int64.repr z) tulong.

Fixpoint pack_expr (es: list expr) : expr :=
  match es with
  | [] => cl 0
  | e :: rest =>
      Ebinop Oadd (Ecast e tulong) (Ebinop Omul (cl 2) (pack_expr rest) tulong) tulong
  end.

Lemma pack_expr_typeof: forall es, typeof (pack_expr es) = tulong.
Proof. intros es. destruct es; reflexivity. Qed.

Fixpoint unpack_bits (cur: ident) (binds: list (S.var * ident)) : statement :=
  match binds with
  | [] => Sskip
  | (_, id) :: rest =>
      Ssequence (Sset id (Ebinop Omod (Etempvar cur tulong) (cl 2) tulong))
        (Ssequence (Sset cur (Ebinop Odiv (Etempvar cur tulong) (cl 2) tulong))
           (unpack_bits cur rest))
  end.

Definition cuci (reg: S.type_registry) (t: S.typename) (c: S.cname) : constr_impl :=
  fun exs =>
    if String.eqb t "Bool" then
      match exs with
      | [] => p <- gensym tvalp ;;
              ret (Sset p (cl (Z.of_nat (tag reg "Bool" c))), Etempvar p tvalp)
      | _ => fail (msg "cuci: Bool constructors take no arguments")
      end
    else if String.eqb t "Char" then
      if String.eqb c "MkChar" then
        p <- gensym tvalp ;; ret (Sset p (pack_expr exs), Etempvar p tvalp)
      else fail (msg "cuci: unknown Char constructor")
    else LowerClightDefault.uci reg t c exs.

Definition cuei (reg: S.type_registry) (t: S.typename) : elim_impl :=
  fun scrut_e lbrs default_body =>
    if String.eqb t "Char" then
      sv  <- gensym tvalp ;;
      cur <- gensym tulong ;;
      res <- gensym tvalp ;;
      let dflt := Ssequence (fst default_body) (Sset res (snd default_body)) in
      let arm := match find_lbr lbrs "MkChar" with
                 | Some (binds, (sb, eb)) =>
                     Ssequence (Sset cur (Etempvar sv tulong))
                       (Ssequence (unpack_bits cur binds)
                          (Ssequence sb (Sset res eb)))
                 | None => dflt
                 end in
      ret (Ssequence (Sset sv scrut_e) arm, Etempvar res tvalp)
    else if String.eqb t "Bool" then
      sv  <- gensym tvalp ;;
      tg  <- gensym tulong ;;
      res <- gensym tvalp ;;
      ret (Ssequence (Sset sv scrut_e)
             (Ssequence (Sset tg (Etempvar sv tulong))
                (LowerClightDefault.cascade reg sv tg res "Bool" lbrs
                   (LowerClightDefault.branch_arm sv res [] default_body))),
           Etempvar res tvalp)
    else LowerClightDefault.uei reg t scrut_e lbrs default_body.

Section CharCorrect.

  Variable reg: S.type_registry.
  Variable fenv: S.var -> option ident.
  Variable Phi: S.fundefs.
  Variable ge: genv.
  Hypothesis Hptr64: Archi.ptr64 = true.
  Hypothesis malloc_link:
    exists b, Genv.find_symbol ge _malloc = Some b /\
      Genv.find_funct ge (Vptr b Ptrofs.zero)
        = Some (Ctypes.External EF_malloc [tulong] tvoidptr cc_default).
  Hypothesis tags_lt: forall t c, (Z.of_nat (tag reg t c) < Int64.modulus)%Z.
  Hypothesis Bool_reg:
    S.lookup_type reg "Bool" = Some [("False", []); ("True", [])].
  Hypothesis Char_reg:
    S.lookup_type reg "Char" = Some [("MkChar", repeat "Bool" 8%nat)].
  Hypothesis Hbool_false: tag reg "Bool" "False" = 0%nat.
  Hypothesis Hbool_true:  tag reg "Bool" "True"  = 1%nat.

  Inductive is_boolv : S.value -> Prop :=
  | isb_false : is_boolv (S.VConstr "Bool" "False" [])
  | isb_true  : is_boolv (S.VConstr "Bool" "True" []).

  Definition boolval (v: S.value) : Z :=
    match v with
    | S.VConstr "Bool" c _ => Z.of_nat (tag reg "Bool" c)
    | _ => 0
    end.

  Fixpoint packbits (bs: list S.value) : Z :=
    match bs with
    | [] => 0
    | b :: rest => boolval b + 2 * packbits rest
    end.

  Definition charval (v: S.value) : Z :=
    match v with
    | S.VConstr "Char" "MkChar" bs => packbits bs
    | _ => 0
    end.

  Definition is_charv (v: S.value) : Prop :=
    exists bs, v = S.VConstr "Char" "MkChar" bs /\
               Forall is_boolv bs /\ (length bs <= 64)%nat.

  Definition charleafdec (v: S.value) : bool :=
    match v with
    | S.VConstr t _ _ => (String.eqb t "Bool" || String.eqb t "Char")%bool
    | _ => false
    end.

  Definition charleafrel (m: mem) (v: S.value) (x: val) : Prop :=
    (is_boolv v /\ x = Vlong (Int64.repr (boolval v)))
    \/ (is_charv v /\ x = Vlong (Int64.repr (charval v))).

  Lemma charleaf_incr: forall m v x,
      charleafrel m v x -> forall m', mem_incr m m' -> charleafrel m' v x.
  Proof. intros m v x H m' _. exact H. Qed.

  Lemma charleaf_casted: forall m v x,
      charleafrel m v x -> val_casted x tvalp.
  Proof.
    intros m v x [[_ ->]|[_ ->]]; apply val_casted_long_ptr; exact Hptr64.
  Qed.

  Notation cval_rel := (LowerClightDefault.val_rel reg charleafdec charleafrel).

  Lemma cval_rel_incr: forall m ty v x,
      cval_rel m ty v x -> forall m', mem_incr m m' -> cval_rel m' ty v x.
  Proof. exact (LowerClightDefault.val_rel_incr reg charleafdec charleafrel charleaf_incr). Qed.

  Lemma cval_rel_casted: forall m ty v x,
      cval_rel m ty v x -> val_casted x ty.
  Proof. exact (LowerClightDefault.val_rel_casted reg charleafdec charleafrel charleaf_casted). Qed.

  Lemma sem_add_ulong: forall (m: mem) a b,
      sem_binary_operation ge Oadd (Vlong a) tulong (Vlong b) tulong m
      = Some (Vlong (Int64.add a b)).
  Proof. intros. reflexivity. Qed.

  Lemma sem_mul_ulong: forall (m: mem) a b,
      sem_binary_operation ge Omul (Vlong a) tulong (Vlong b) tulong m
      = Some (Vlong (Int64.mul a b)).
  Proof. intros. reflexivity. Qed.

  Lemma sem_mod_ulong: forall (m: mem) a,
      sem_binary_operation ge Omod (Vlong a) tulong (Vlong (Int64.repr 2)) tulong m
      = Some (Vlong (Int64.modu a (Int64.repr 2))).
  Proof. intros. reflexivity. Qed.

  Lemma sem_div_ulong: forall (m: mem) a,
      sem_binary_operation ge Odiv (Vlong a) tulong (Vlong (Int64.repr 2)) tulong m
      = Some (Vlong (Int64.divu a (Int64.repr 2))).
  Proof. intros. reflexivity. Qed.

  Lemma add_repr64: forall a b,
      Int64.add (Int64.repr a) (Int64.repr b) = Int64.repr (a + b).
  Proof.
    intros a b. unfold Int64.add. apply Int64.eqm_samerepr.
    apply Int64.eqm_add; apply Int64.eqm_sym; apply Int64.eqm_unsigned_repr.
  Qed.

  Lemma mul_repr64: forall a b,
      Int64.mul (Int64.repr a) (Int64.repr b) = Int64.repr (a * b).
  Proof.
    intros a b. unfold Int64.mul. apply Int64.eqm_samerepr.
    apply Int64.eqm_mult; apply Int64.eqm_sym; apply Int64.eqm_unsigned_repr.
  Qed.

  Lemma modu2_repr: forall N,
      (0 <= N < Int64.modulus)%Z ->
      Int64.modu (Int64.repr N) (Int64.repr 2) = Int64.repr (N mod 2).
  Proof.
    intros N HN.
    assert (HM: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (Hmod: Int64.modulus = 18446744073709551616%Z) by reflexivity.
    unfold Int64.modu.
    rewrite (Int64.unsigned_repr N) by lia.
    rewrite (Int64.unsigned_repr 2) by lia. reflexivity.
  Qed.

  Lemma divu2_repr: forall N,
      (0 <= N < Int64.modulus)%Z ->
      Int64.divu (Int64.repr N) (Int64.repr 2) = Int64.repr (N / 2).
  Proof.
    intros N HN.
    assert (HM: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (Hmod: Int64.modulus = 18446744073709551616%Z) by reflexivity.
    unfold Int64.divu.
    rewrite (Int64.unsigned_repr N) by lia.
    rewrite (Int64.unsigned_repr 2) by lia. reflexivity.
  Qed.

  Lemma bit_mod2: forall a M, (0 <= a < 2)%Z -> ((a + 2 * M) mod 2 = a)%Z.
  Proof.
    intros a M Ha. replace (a + 2 * M)%Z with (a + M * 2)%Z by lia.
    rewrite Z.mod_add by lia. apply Z.mod_small; lia.
  Qed.

  Lemma bit_div2: forall a M, (0 <= a < 2)%Z -> ((a + 2 * M) / 2 = M)%Z.
  Proof.
    intros a M Ha. replace (a + 2 * M)%Z with (a + M * 2)%Z by lia.
    rewrite Z.div_add by lia. rewrite Z.div_small by lia. lia.
  Qed.

  Lemma boolval_01: forall b, is_boolv b -> boolval b = 0%Z \/ boolval b = 1%Z.
  Proof.
    intros b Hb. destruct Hb; unfold boolval.
    - rewrite Hbool_false. left; reflexivity.
    - rewrite Hbool_true. right; reflexivity.
  Qed.

  Lemma packbits_cons: forall b bs, packbits (b :: bs) = boolval b + 2 * packbits bs.
  Proof. reflexivity. Qed.

  Lemma packbits_bound: forall bs,
      Forall is_boolv bs ->
      (0 <= packbits bs < 2 ^ Z.of_nat (length bs))%Z.
  Proof.
    induction bs as [|b bs IH]; intros HF.
    - simpl. lia.
    - inversion HF as [|? ? Hb HF']; subst.
      change (length (b :: bs)) with (S (length bs)).
      rewrite packbits_cons, Nat2Z.inj_succ, Z.pow_succ_r by lia.
      destruct (boolval_01 b Hb) as [E|E]; specialize (IH HF'); rewrite E; lia.
  Qed.

  Lemma packbits_modulus: forall bs,
      Forall is_boolv bs -> (length bs <= 64)%nat ->
      (0 <= packbits bs < Int64.modulus)%Z.
  Proof.
    intros bs HF Hlen. pose proof (packbits_bound bs HF) as Hb.
    assert (Hmod: Int64.modulus = (2 ^ 64)%Z) by reflexivity.
    assert (Hle: (2 ^ Z.of_nat (length bs) <= 2 ^ 64)%Z).
    { apply Z.pow_le_mono_r; lia. }
    lia.
  Qed.

  Lemma find_lbr_cons: forall c' binds' se' r c,
      find_lbr ((c', binds', se') :: r) c
      = if String.eqb c c' then Some (binds', se') else find_lbr r c.
  Proof. reflexivity. Qed.

  Lemma find_lbr_hit:
    forall (t0: S.typename)
           (l pre post: list (S.cname * list (S.var * ident) * (statement * expr)))
           (c: S.cname) (binds: list (S.var * ident)) (body: statement * expr),
      l = (pre ++ (c, binds, body) :: post)%list ->
      Forall (fun lb => tag reg t0 (fst (fst lb)) <> tag reg t0 c) pre ->
      find_lbr l c = Some (binds, body).
  Proof.
    intros t0 l pre. revert l. induction pre as [|lb pre IH];
      intros l post c binds body Hl Hpre; subst l.
    - simpl. rewrite String.eqb_refl. reflexivity.
    - destruct lb as [[c' binds'] se']. simpl.
      inversion Hpre as [|? ? Hne Hpre']; subst.
      destruct (String.eqb c c') eqn:E.
      + apply String.eqb_eq in E; subst c'. exfalso; apply Hne; reflexivity.
      + eapply IH; [reflexivity | exact Hpre'].
  Qed.

  Lemma find_lbr_miss:
    forall (t0: S.typename)
           (l: list (S.cname * list (S.var * ident) * (statement * expr)))
           (c: S.cname),
      Forall (fun lb => tag reg t0 (fst (fst lb)) <> tag reg t0 c) l ->
      find_lbr l c = None.
  Proof.
    intros t0 l c. induction l as [|lb l IH]; intros HF.
    - reflexivity.
    - destruct lb as [[c' binds'] se']. rewrite find_lbr_cons.
      inversion HF as [|? ? Hne Hpre']; subst.
      destruct (String.eqb c c') eqn:E.
      + apply String.eqb_eq in E; subst c'. exfalso; apply Hne; reflexivity.
      + apply IH; exact Hpre'.
  Qed.

  Lemma sem_cast_tvalp_tulong: forall (m: mem) n,
      sem_cast (Vlong n) tvalp tulong m = Some (Vlong n).
  Proof. intros m n. reflexivity. Qed.

  Lemma sem_add_pack: forall (m: mem) a M,
      sem_binary_operation ge Oadd (Vlong (Int64.repr a)) tulong
        (Vlong (Int64.mul (Int64.repr 2) (Int64.repr M))) tulong m
      = Some (Vlong (Int64.repr (a + 2 * M))).
  Proof.
    intros m a M.
    change (Some (Vlong (Int64.add (Int64.repr a) (Int64.mul (Int64.repr 2) (Int64.repr M))))
            = Some (Vlong (Int64.repr (a + 2 * M)))).
    rewrite mul_repr64, add_repr64. reflexivity.
  Qed.

  Lemma pack_expr_eval: forall (m: mem) le es bs,
      Forall2 (fun e b => typeof e = tvalp /\
                 eval_expr ge empty_env le m e (Vlong (Int64.repr (boolval b)))) es bs ->
      eval_expr ge empty_env le m (pack_expr es) (Vlong (Int64.repr (packbits bs))).
  Proof.
    intros m le es bs H. induction H as [|e b es' bs' [Hty He] Hrest IH].
    - apply eval_Econst_long.
    - eapply eval_Ebinop.
      + eapply eval_Ecast; [exact He | rewrite Hty; apply sem_cast_tvalp_tulong].
      + eapply eval_Ebinop;
          [apply eval_Econst_long | exact IH | rewrite pack_expr_typeof; apply sem_mul_ulong].
      + apply sem_add_pack.
  Qed.

  Lemma unpack_bits_cons: forall cur x id binds,
      unpack_bits cur ((x, id) :: binds)
      = Ssequence (Sset id (Ebinop Omod (Etempvar cur tulong) (cl 2) tulong))
          (Ssequence (Sset cur (Ebinop Odiv (Etempvar cur tulong) (cl 2) tulong))
             (unpack_bits cur binds)).
  Proof. reflexivity. Qed.

  Lemma unpack_bits_exec:
    forall binds bs cur le m,
      le ! cur = Some (Vlong (Int64.repr (packbits bs))) ->
      Forall is_boolv bs ->
      (length bs <= 64)%nat ->
      length binds = length bs ->
      ~ In cur (map snd binds) ->
      NoDup (map snd binds) ->
      exists le',
        Clight2.exec_stmt ge empty_env le m (unpack_bits cur binds) E0 le' m Out_normal /\
        Forall2 (fun bd b => le' ! (snd bd) = Some (Vlong (Int64.repr (boolval b)))) binds bs /\
        (forall j, ~ In j (map snd binds) -> j <> cur -> le' ! j = le ! j).
  Proof.
    induction binds as [|[x id] binds IH]; intros bs cur le m Hcur Hbool Hlen64 Hlen Hnin Hnd.
    - destruct bs; [|simpl in Hlen; discriminate].
      exists le. split; [apply exec_Sskip|]. split; [constructor|]. intros; reflexivity.
    - destruct bs as [|b bs']; [simpl in Hlen; discriminate|].
      rewrite unpack_bits_cons.
      inversion Hbool as [|b0 bs0 Hb Hbool']; subst.
      rewrite packbits_cons in Hcur. simpl in Hlen64, Hlen.
      simpl in Hnin, Hnd. rewrite NoDup_cons_iff in Hnd. destruct Hnd as [Hidnin Hnd'].
      assert (Hb01: (0 <= boolval b < 2)%Z)
        by (destruct (boolval_01 b Hb) as [E|E]; rewrite E; lia).
      assert (HboundC: (0 <= boolval b + 2 * packbits bs' < Int64.modulus)%Z).
      { change (boolval b + 2 * packbits bs')%Z with (packbits (b :: bs')).
        apply packbits_modulus; [constructor; assumption | simpl; lia]. }
      assert (Hid_ne_cur: id <> cur) by (intro; subst; apply Hnin; left; reflexivity).
      set (le1 := PTree.set id (Vlong (Int64.repr (boolval b))) le) in *.
      set (le2 := PTree.set cur (Vlong (Int64.repr (packbits bs'))) le1) in *.
      assert (Hcur1: le1 ! cur = Some (Vlong (Int64.repr (boolval b + 2 * packbits bs')))).
      { unfold le1. rewrite PTree.gso by (apply not_eq_sym; exact Hid_ne_cur). exact Hcur. }
      assert (Hcur2: le2 ! cur = Some (Vlong (Int64.repr (packbits bs'))))
        by (unfold le2; apply PTree.gss).
      assert (Hnin': ~ In cur (map snd binds)) by (intro Hc; apply Hnin; right; exact Hc).
      assert (Hex1: Clight2.exec_stmt ge empty_env le m
                      (Sset id (Ebinop Omod (Etempvar cur tulong) (cl 2) tulong)) E0 le1 m Out_normal).
      { apply exec_Sset. eapply eval_Ebinop.
        - apply eval_Etempvar; exact Hcur.
        - unfold cl; apply eval_Econst_long.
        - rewrite sem_mod_ulong. do 2 f_equal. rewrite modu2_repr by exact HboundC.
          f_equal. apply bit_mod2; exact Hb01. }
      assert (Hex2: Clight2.exec_stmt ge empty_env le1 m
                      (Sset cur (Ebinop Odiv (Etempvar cur tulong) (cl 2) tulong)) E0 le2 m Out_normal).
      { apply exec_Sset. eapply eval_Ebinop.
        - apply eval_Etempvar; exact Hcur1.
        - unfold cl; apply eval_Econst_long.
        - rewrite sem_div_ulong. do 2 f_equal. rewrite divu2_repr by exact HboundC.
          f_equal. apply bit_div2; exact Hb01. }
      destruct (IH bs' cur le2 m Hcur2 Hbool' ltac:(lia) ltac:(lia) Hnin' Hnd')
        as (le' & Hexec' & Hbf' & Hfr').
      exists le'. split.
      { eapply exec_Sseq_E0; [exact Hex1|].
        eapply exec_Sseq_E0; [exact Hex2 | exact Hexec']. }
      split.
      { constructor.
        - rewrite Hfr' by (try exact Hidnin; exact Hid_ne_cur).
          unfold le2. rewrite PTree.gso by exact Hid_ne_cur. unfold le1. apply PTree.gss.
        - exact Hbf'. }
      intros j Hjnin Hjcur. simpl in Hjnin.
      rewrite Hfr'.
      + unfold le2. rewrite PTree.gso by (intro; subst; apply Hjcur; reflexivity).
        unfold le1. rewrite PTree.gso by (intro; subst; apply Hjnin; left; reflexivity). reflexivity.
      + intro Hc; apply Hjnin; right; exact Hc.
      + exact Hjcur.
  Qed.

  Lemma forall2_zip:
    forall (A B C: Type) (P: A -> C -> Prop) (Q: B -> C -> Prop) (R: A -> B -> Prop)
           (la: list A) (lb: list B) (lc: list C),
      Forall2 P la lc -> Forall2 Q lb lc ->
      (forall a b c, P a c -> Q b c -> R a b) -> Forall2 R la lb.
  Proof.
    intros A B C P Q R la lb lc HP. revert lb.
    induction HP as [|a c la' lc' Hac HP' IH]; intros lb HQ Hcomb.
    - inversion HQ; subst; constructor.
    - inversion HQ as [|b c0 lb' lc0 Hbc HQ']; subst. constructor.
      + eapply Hcomb; eassumption.
      + eapply IH; eauto.
  Qed.

  Lemma vht_bool_shape: forall v,
      S.value_has_type v "Bool" -> exists c args, v = S.VConstr "Bool" c args.
  Proof.
    intros v H. destruct v as [t c args | f args].
    - inversion H; subst. eauto.
    - inversion H.
  Qed.

  Section CharLeaf.

  Variable leaf_dec : S.value -> bool.
  Variable leaf_rel : mem -> S.value -> val -> Prop.
  Hypothesis leaf_incr : forall m v x,
      leaf_rel m v x -> forall m', mem_incr m m' -> leaf_rel m' v x.
  Hypothesis leaf_casted : forall m v x,
      leaf_rel m v x -> val_casted x tvalp.
  Hypothesis leaf_dec_bool : forall c vs, leaf_dec (S.VConstr "Bool" c vs) = true.
  Hypothesis leaf_dec_char : forall c vs, leaf_dec (S.VConstr "Char" c vs) = true.
  Hypothesis leaf_dec_default : forall t c vs,
      t <> "Bool" -> t <> "Char" -> leaf_dec (S.VConstr t c vs) = false.
  Hypothesis leaf_bool_complete : forall m v,
      is_boolv v -> leaf_rel m v (Vlong (Int64.repr (boolval v))).
  Hypothesis leaf_char_complete : forall m v,
      is_charv v -> leaf_rel m v (Vlong (Int64.repr (charval v))).
  Hypothesis leaf_bool_sound : forall m c vs x,
      leaf_rel m (S.VConstr "Bool" c vs) x ->
      is_boolv (S.VConstr "Bool" c vs) /\
      x = Vlong (Int64.repr (boolval (S.VConstr "Bool" c vs))).
  Hypothesis leaf_char_sound : forall m c vs x,
      leaf_rel m (S.VConstr "Char" c vs) x ->
      is_charv (S.VConstr "Char" c vs) /\
      x = Vlong (Int64.repr (charval (S.VConstr "Char" c vs))).

  Notation cval_rel := (LowerClightDefault.val_rel reg leaf_dec leaf_rel).

  Lemma bool_field_repr: forall m v x,
      S.value_has_type v "Bool" ->
      LowerClightDefault.val_rel reg leaf_dec leaf_rel m tvalp v x ->
      is_boolv v /\ x = Vlong (Int64.repr (boolval v)).
  Proof.
    intros m v x Hvt Hvr.
    destruct (vht_bool_shape v Hvt) as [c [args ->]].
    inversion Hvr; subst.
    - match goal with H: leaf_rel _ _ _ |- _ => rename H into Hlf end.
      exact (leaf_bool_sound _ _ _ _ Hlf).
    - match goal with H: leaf_dec _ = false |- _ => rewrite leaf_dec_bool in H; discriminate H end.
  Qed.

  Lemma fields_boolrepr: forall m vs xs argtypes,
      Forall2 (LowerClightDefault.val_rel reg leaf_dec leaf_rel m tvalp) vs xs ->
      Forall2 S.value_has_type vs argtypes ->
      Forall (eq "Bool") argtypes ->
      Forall2 (fun v x => is_boolv v /\ x = Vlong (Int64.repr (boolval v))) vs xs.
  Proof.
    intros m vs xs argtypes Hvr Hwt Hall. revert argtypes Hwt Hall.
    induction Hvr as [|v x vs' xs' Hvx Hvr' IH]; intros argtypes Hwt Hall.
    - constructor.
    - inversion Hwt as [|v0 t0 vs0 ats0 Hvt Hwt']; subst.
      inversion Hall as [|t1 ats1 Ht Hall']; subst.
      constructor.
      + apply (bool_field_repr m v x); [exact Hvt | exact Hvx].
      + eapply IH; eassumption.
  Qed.

  Lemma forall2_boolv: forall vs xs,
      Forall2 (fun v x => is_boolv v /\ x = Vlong (Int64.repr (boolval v))) vs xs ->
      Forall is_boolv vs.
  Proof. intros vs xs H. induction H; constructor; [tauto | assumption]. Qed.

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

  Lemma uci_bool:
    forall c exs g s re g',
      mon_ok (cuci reg "Bool" c exs g) (s, re) g' ->
      (Z.of_nat (Datatypes.length exs) <= Int.max_signed)%Z ->
      forall le m vs xs,
        Forall2 (fun e x => typeof e = tvalp /\
                   forall le2 m2, (forall j, Plt j (gen_next g) -> le2 ! j = le ! j) ->
                                  mem_incr m m2 -> eval_expr ge empty_env le2 m2 e x) exs xs ->
        Forall2 (LowerClightDefault.val_rel reg leaf_dec leaf_rel m tvalp) vs xs ->
        forall argtypes,
          S.has_constructor reg "Bool" c argtypes ->
          Forall2 S.value_has_type vs argtypes ->
        exists le' m' x,
          Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
          mem_incr m m' /\
          eval_expr ge empty_env le' m' re x /\
          LowerClightDefault.val_rel reg leaf_dec leaf_rel m' tvalp (S.VConstr "Bool" c vs) x /\
          Ple (gen_next g) (gen_next g') /\
          (forall j, Plt j (gen_next g) -> le' ! j = le ! j) /\
          (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros c exs g s re g' Hmon Hsmall le m vs xs Hflds Hvr argtypes Hhc Hwt.
    unfold cuci in Hmon.
    replace (String.eqb "Bool" "Bool") with true in Hmon by reflexivity.
    destruct (bool_ctor c argtypes Hhc) as [Hc0 Hat0]. subst argtypes.
    inversion Hwt; subst. inversion Hvr; subst. inversion Hflds; subst.
    monadInv Hmon. monadInv EQ. monadInv Hmon.
    exists (PTree.set (gen_next g) (Vlong (Int64.repr (Z.of_nat (tag reg "Bool" c)))) le), m,
           (Vlong (Int64.repr (Z.of_nat (tag reg "Bool" c)))).
    split. { apply exec_Sset. unfold cl. apply eval_Econst_long. }
    split. { red; auto. }
    split. { apply eval_Etempvar. apply PTree.gss. }
    split.
    { eapply LowerClightDefault.vr_leaf.
      - apply leaf_dec_bool.
      - apply leaf_bool_complete. destruct Hc0; subst c; constructor. }
    split. { simpl. apply Ple_succ. }
    split. { intros j Hj. rewrite PTree.gso; [reflexivity | unfold Plt in Hj; lia]. }
    exists (gen_next g). split; [reflexivity | simpl; apply Plt_succ].
  Qed.

  Lemma uci_char:
    forall c exs g s re g',
      mon_ok (cuci reg "Char" c exs g) (s, re) g' ->
      (Z.of_nat (Datatypes.length exs) <= Int.max_signed)%Z ->
      forall le m vs xs,
        Forall2 (fun e x => typeof e = tvalp /\
                   forall le2 m2, (forall j, Plt j (gen_next g) -> le2 ! j = le ! j) ->
                                  mem_incr m m2 -> eval_expr ge empty_env le2 m2 e x) exs xs ->
        Forall2 (LowerClightDefault.val_rel reg leaf_dec leaf_rel m tvalp) vs xs ->
        forall argtypes,
          S.has_constructor reg "Char" c argtypes ->
          Forall2 S.value_has_type vs argtypes ->
        exists le' m' x,
          Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
          mem_incr m m' /\
          eval_expr ge empty_env le' m' re x /\
          LowerClightDefault.val_rel reg leaf_dec leaf_rel m' tvalp (S.VConstr "Char" c vs) x /\
          Ple (gen_next g) (gen_next g') /\
          (forall j, Plt j (gen_next g) -> le' ! j = le ! j) /\
          (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros c exs g s re g' Hmon Hsmall le m vs xs Hflds Hvr argtypes Hhc Hwt.
    unfold cuci in Hmon.
    replace (String.eqb "Char" "Bool") with false in Hmon by reflexivity.
    replace (String.eqb "Char" "Char") with true in Hmon by reflexivity.
    destruct (String.eqb c "MkChar") eqn:EMk.
    - apply String.eqb_eq in EMk; subst c.
      destruct (char_ctor "MkChar" argtypes Hhc) as [_ Hat]. subst argtypes.
      monadInv Hmon. monadInv EQ. monadInv Hmon.
      assert (Hall: Forall (eq "Bool") (repeat "Bool" 8%nat))
        by (apply Forall_forall; intros y Hy; symmetry; eapply repeat_spec; exact Hy).
      pose proof (fields_boolrepr m vs xs (repeat "Bool" 8%nat) Hvr Hwt Hall) as Hbr.
      pose proof (forall2_boolv vs xs Hbr) as Hbools.
      assert (Hlen8: (length vs <= 64)%nat).
      { apply Forall2_length in Hwt. rewrite repeat_length in Hwt. lia. }
      assert (Hflds': Forall2 (fun e x => typeof e = tvalp /\
                        eval_expr ge empty_env le m e x) exs xs).
      { eapply Forall2_impl; [|exact Hflds]. intros e0 x0 [Hty Hstab]. split; [exact Hty|].
        apply Hstab; [intros; reflexivity | red; auto]. }
      assert (Hpack: Forall2 (fun e v => typeof e = tvalp /\
                       eval_expr ge empty_env le m e (Vlong (Int64.repr (boolval v)))) exs vs).
      { eapply forall2_zip; [exact Hflds' | exact Hbr |].
        intros e0 v0 x0 [Hty Hev] [Hb Hx]. subst x0. split; assumption. }
      pose proof (pack_expr_eval m le exs vs Hpack) as Hpackeval.
      exists (PTree.set (gen_next g) (Vlong (Int64.repr (packbits vs))) le), m,
             (Vlong (Int64.repr (packbits vs))).
      split. { apply exec_Sset. exact Hpackeval. }
      split. { red; auto. }
      split. { apply eval_Etempvar. apply PTree.gss. }
      split.
      { eapply LowerClightDefault.vr_leaf.
        - apply leaf_dec_char.
        - apply leaf_char_complete. exists vs.
          split; [reflexivity | split; [exact Hbools | exact Hlen8]]. }
      split. { simpl. apply Ple_succ. }
      split. { intros j Hj. rewrite PTree.gso; [reflexivity | unfold Plt in Hj; lia]. }
      exists (gen_next g). split; [reflexivity | simpl; apply Plt_succ].
    - destruct (char_ctor c argtypes Hhc) as [Hcmk _]. subst c.
      rewrite String.eqb_refl in EMk. discriminate.
  Qed.

  Lemma uci_correct:
    forall t c exs g s re g',
      mon_ok (cuci reg t c exs g) (s, re) g' ->
      (Z.of_nat (Datatypes.length exs) <= Int.max_signed)%Z ->
      forall le m vs xs,
        Forall2 (fun e x => typeof e = tvalp /\
                   forall le2 m2, (forall j, Plt j (gen_next g) -> le2 ! j = le ! j) ->
                                  mem_incr m m2 -> eval_expr ge empty_env le2 m2 e x) exs xs ->
        Forall2 (LowerClightDefault.val_rel reg leaf_dec leaf_rel m tvalp) vs xs ->
        forall argtypes,
          S.has_constructor reg t c argtypes ->
          Forall2 S.value_has_type vs argtypes ->
          True ->
        exists le' m' x,
          Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
          mem_incr m m' /\
          eval_expr ge empty_env le' m' re x /\
          LowerClightDefault.val_rel reg leaf_dec leaf_rel m' tvalp (S.VConstr t c vs) x /\
          Ple (gen_next g) (gen_next g') /\
          (forall j, Plt j (gen_next g) -> le' ! j = le ! j) /\
          (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros t c exs g s re g' Hmon Hsmall le m vs xs Hflds Hvr argtypes Hhc Hwt _.
    destruct (String.eqb t "Bool") eqn:EBool.
    - apply String.eqb_eq in EBool; subst t.
      exact (uci_bool c exs g s re g' Hmon Hsmall le m vs xs Hflds Hvr argtypes Hhc Hwt).
    - destruct (String.eqb t "Char") eqn:EChar.
      + apply String.eqb_eq in EChar; subst t.
        exact (uci_char c exs g s re g' Hmon Hsmall le m vs xs Hflds Hvr argtypes Hhc Hwt).
      + unfold cuci in Hmon. rewrite EBool, EChar in Hmon.
        assert (Hleaf: leaf_dec (S.VConstr t c vs) = false)
          by (apply leaf_dec_default; apply String.eqb_neq; assumption).
        exact (LowerClightDefault.uci_correct reg ge Hptr64 leaf_dec leaf_rel
                 leaf_incr leaf_casted malloc_link t c exs g s re g' Hmon Hsmall
                 le m vs xs Hflds Hvr Hleaf).
  Qed.

  Lemma char_scrut: forall m c vs vk,
      LowerClightDefault.val_rel reg leaf_dec leaf_rel m tvalp (S.VConstr "Char" c vs) vk ->
      c = "MkChar" /\ Forall is_boolv vs /\ (length vs <= 64)%nat /\
      vk = Vlong (Int64.repr (packbits vs)).
  Proof.
    intros m c vs vk Hvr. inversion Hvr; subst.
    - match goal with H: leaf_rel _ _ _ |- _ => rename H into Hlf end.
      destruct (leaf_char_sound _ _ _ _ Hlf) as [[bs [Heq [Hbs Hlen]]] Hx].
      injection Heq as E2 E3. subst c. subst bs.
      split; [reflexivity|]. split; [exact Hbs|]. split; [exact Hlen | exact Hx].
    - match goal with H: leaf_dec _ = false |- _ => rewrite leaf_dec_char in H; discriminate H end.
  Qed.

  Lemma bool_scrut: forall m c vs vk,
      LowerClightDefault.val_rel reg leaf_dec leaf_rel m tvalp (S.VConstr "Bool" c vs) vk ->
      vs = [] /\ vk = Vlong (Int64.repr (Z.of_nat (tag reg "Bool" c))).
  Proof.
    intros m c vs vk Hvr. inversion Hvr; subst.
    - match goal with H: leaf_rel _ _ _ |- _ => rename H into Hlf end.
      destruct (leaf_bool_sound _ _ _ _ Hlf) as [Hb Hx].
      split.
      + inversion Hb; subst; reflexivity.
      + exact Hx.
    - match goal with H: leaf_dec _ = false |- _ => rewrite leaf_dec_bool in H; discriminate H end.
  Qed.

  Lemma boolv_repr: forall m v,
      is_boolv v ->
      LowerClightDefault.val_rel reg leaf_dec leaf_rel m tvalp v
        (Vlong (Int64.repr (boolval v))).
  Proof.
    intros m v Hb. eapply LowerClightDefault.vr_leaf.
    - destruct Hb; apply leaf_dec_bool.
    - apply leaf_bool_complete; exact Hb.
  Qed.

  Lemma boolvs_repr: forall m vs0,
      Forall is_boolv vs0 ->
      Forall2 (LowerClightDefault.val_rel reg leaf_dec leaf_rel m tvalp) vs0
              (map (fun b => Vlong (Int64.repr (boolval b))) vs0).
  Proof.
    intros m vs0 H. induction H; constructor; [apply boolv_repr; assumption | assumption].
  Qed.

  Lemma uei_char_hit:
    forall scrut_e lbrs sd def_e g sbody res_e g',
      mon_ok (cuei reg "Char" scrut_e lbrs (sd, def_e) g) (sbody, res_e) g' ->
      forall le m c vs vk v binds_c sb_c eb_c nbody pre post,
        eval_expr ge empty_env le m scrut_e vk ->
        LowerClightDefault.val_rel reg leaf_dec leaf_rel m tvalp (S.VConstr "Char" c vs) vk ->
        lbrs = (pre ++ (c, binds_c, (sb_c, eb_c)) :: post)%list ->
        Forall (fun lb => tag reg "Char" (fst (fst lb)) <> tag reg "Char" c) pre ->
        Datatypes.length binds_c = Datatypes.length vs ->
        (Z.of_nat (Datatypes.length binds_c) <= Int.max_signed)%Z ->
        NoDup (map snd binds_c) ->
        (forall i, In i (map snd binds_c) -> Plt i (gen_next g)) ->
        Ple nbody (gen_next g) ->
        (forall le0 ws,
            Forall2 (LowerClightDefault.val_rel reg leaf_dec leaf_rel m tvalp) vs ws ->
            Forall2 (fun b w => le0 ! (snd b) = Some w) binds_c ws ->
            (forall j, ~ In j (map snd binds_c) -> Plt j (gen_next g) -> le0 ! j = le ! j) ->
            exists le' m' x,
              Clight2.exec_stmt ge empty_env le0 m sb_c E0 le' m' Out_normal /\
              mem_incr m m' /\
              eval_expr ge empty_env le' m' eb_c x /\
              LowerClightDefault.val_rel reg leaf_dec leaf_rel m' tvalp v x /\
              (forall j, Plt j nbody -> le' ! j = le0 ! j)) ->
        exists le' m' x,
          Clight2.exec_stmt ge empty_env le m sbody E0 le' m' Out_normal /\
          mem_incr m m' /\
          eval_expr ge empty_env le' m' res_e x /\
          LowerClightDefault.val_rel reg leaf_dec leaf_rel m' tvalp v x /\
          Ple (gen_next g) (gen_next g') /\
          (forall j, ~ In j (map snd binds_c) -> Plt j nbody -> le' ! j = le ! j) /\
          (exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros scrut_e lbrs sd def_e g sbody res_e g' Hmon
           le m c vs vk v binds_c sb_c eb_c nbody pre post
           Hevscrut Hvrk Hlbrs Hpredist Hlen Hlenb Hnd Hbndg Hnb Hbranch.
    unfold cuei in Hmon.
    replace (String.eqb "Char" "Char") with true in Hmon by reflexivity.
    destruct (char_scrut m c vs vk Hvrk) as (Hc & Hbools & Hlen64 & Hvk). subst c.
    apply bind_inv in Hmon as [sv0 [ga [Esv Hmon]]]. apply gensym_inv in Esv as [Hsv0 Hga].
    apply bind_inv in Hmon as [cur0 [gb [Ecur Hmon]]]. apply gensym_inv in Ecur as [Hcur0 Hgb].
    apply bind_inv in Hmon as [res0 [gc [Eres Hmon]]]. apply gensym_inv in Eres as [Hres0 Hgc].
    pose proof (find_lbr_hit "Char" lbrs pre post "MkChar" binds_c (sb_c, eb_c) Hlbrs Hpredist)
      as Hfind.
    rewrite Hfind in Hmon.
    apply ret_inv in Hmon as [Hsre Hg']. injection Hsre as Hsb Hre. subst sbody res_e.
    assert (Ecur0: cur0 = Pos.succ (gen_next g)) by (rewrite Hcur0, Hga; reflexivity).
    assert (Eres0: res0 = Pos.succ (Pos.succ (gen_next g)))
      by (rewrite Hres0, Hgb, Hga; reflexivity).
    assert (Egn: gen_next g' = Pos.succ (Pos.succ (Pos.succ (gen_next g))))
      by (subst g'; rewrite Hgc, Hgb, Hga; reflexivity).
    subst sv0.
    set (le1 := PTree.set (gen_next g) vk le) in *.
    set (le2 := PTree.set cur0 vk le1) in *.
    assert (Hsvcur: gen_next g <> cur0) by (rewrite Ecur0; lia).
    assert (Hle1sv: le1 ! (gen_next g) = Some vk) by apply PTree.gss.
    assert (Hle2cur: le2 ! cur0 = Some (Vlong (Int64.repr (packbits vs)))).
    { unfold le2. rewrite PTree.gss. f_equal. exact Hvk. }
    assert (Hcurnin: ~ In cur0 (map snd binds_c)).
    { intro Hin. apply Hbndg in Hin. rewrite Ecur0 in Hin. unfold Plt in Hin. lia. }
    destruct (unpack_bits_exec binds_c vs cur0 le2 m Hle2cur Hbools Hlen64
                Hlen Hcurnin Hnd)
      as (le3 & Hexunp & Hbf & Hfr3).
    assert (Hframe23: forall j, ~ In j (map snd binds_c) -> Plt j (gen_next g) -> le3 ! j = le ! j).
    { intros j Hjn Hjg. rewrite Hfr3 by (try exact Hjn; rewrite Ecur0; unfold Plt in Hjg; lia).
      unfold le2. rewrite PTree.gso by (rewrite Ecur0; unfold Plt in Hjg; lia).
      unfold le1. rewrite PTree.gso by (unfold Plt in Hjg; lia). reflexivity. }
    destruct (Hbranch le3 (map (fun b => Vlong (Int64.repr (boolval b))) vs)
                (boolvs_repr m vs Hbools)
                ltac:(clear -Hbf; induction Hbf; constructor; assumption)
                Hframe23)
      as (le_b & m_b & x & Hexbody & Hmonob & Hevb & Hvrb & Hframeb).
    exists (PTree.set res0 x le_b), m_b, x.
    split.
    { eapply exec_Sseq_E0; [apply exec_Sset; exact Hevscrut|].
      eapply exec_Sseq_E0.
      { apply exec_Sset. apply eval_Etempvar. fold le1. exact Hle1sv. }
      eapply exec_Sseq_E0; [fold le1; fold le2; exact Hexunp|].
      eapply exec_Sseq_E0; [exact Hexbody|]. apply exec_Sset; exact Hevb. }
    split; [exact Hmonob|].
    split. { apply eval_Etempvar. apply PTree.gss. }
    split; [exact Hvrb|].
    split. { rewrite Egn. unfold Ple; lia. }
    split.
    { intros j Hjn Hjnb.
      assert (Hjg: Plt j (gen_next g)) by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (rewrite Eres0; unfold Plt in Hjg; lia).
      rewrite Hframeb by exact Hjnb. apply Hframe23; assumption. }
    exists res0. split; [reflexivity | rewrite Egn, Eres0; unfold Plt; lia].
  Qed.

  Lemma uei_bool_hit:
    forall scrut_e lbrs sd def_e g sbody res_e g',
      mon_ok (cuei reg "Bool" scrut_e lbrs (sd, def_e) g) (sbody, res_e) g' ->
      forall le m c vs vk v binds_c sb_c eb_c nbody pre post,
        eval_expr ge empty_env le m scrut_e vk ->
        LowerClightDefault.val_rel reg leaf_dec leaf_rel m tvalp (S.VConstr "Bool" c vs) vk ->
        lbrs = (pre ++ (c, binds_c, (sb_c, eb_c)) :: post)%list ->
        Forall (fun lb => tag reg "Bool" (fst (fst lb)) <> tag reg "Bool" c) pre ->
        Datatypes.length binds_c = Datatypes.length vs ->
        (Z.of_nat (Datatypes.length binds_c) <= Int.max_signed)%Z ->
        NoDup (map snd binds_c) ->
        (forall i, In i (map snd binds_c) -> Plt i (gen_next g)) ->
        Ple nbody (gen_next g) ->
        (forall le0 ws,
            Forall2 (LowerClightDefault.val_rel reg leaf_dec leaf_rel m tvalp) vs ws ->
            Forall2 (fun b w => le0 ! (snd b) = Some w) binds_c ws ->
            (forall j, ~ In j (map snd binds_c) -> Plt j (gen_next g) -> le0 ! j = le ! j) ->
            exists le' m' x,
              Clight2.exec_stmt ge empty_env le0 m sb_c E0 le' m' Out_normal /\
              mem_incr m m' /\
              eval_expr ge empty_env le' m' eb_c x /\
              LowerClightDefault.val_rel reg leaf_dec leaf_rel m' tvalp v x /\
              (forall j, Plt j nbody -> le' ! j = le0 ! j)) ->
        exists le' m' x,
          Clight2.exec_stmt ge empty_env le m sbody E0 le' m' Out_normal /\
          mem_incr m m' /\
          eval_expr ge empty_env le' m' res_e x /\
          LowerClightDefault.val_rel reg leaf_dec leaf_rel m' tvalp v x /\
          Ple (gen_next g) (gen_next g') /\
          (forall j, ~ In j (map snd binds_c) -> Plt j nbody -> le' ! j = le ! j) /\
          (exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros scrut_e lbrs sd def_e g sbody res_e g' Hmon
           le m c vs vk v binds_c sb_c eb_c nbody pre post
           Hevscrut Hvrk Hlbrs Hpredist Hlen Hlenb Hnd Hbndg Hnb Hbranch.
    unfold cuei in Hmon.
    replace (String.eqb "Bool" "Char") with false in Hmon by reflexivity.
    replace (String.eqb "Bool" "Bool") with true in Hmon by reflexivity.
    destruct (bool_scrut m c vs vk Hvrk) as (Hvs & Hvk). subst vs.
    simpl in Hlen. apply length_zero_iff_nil in Hlen. subst binds_c.
    apply bind_inv in Hmon as [sv0 [ga [Esv Hmon]]]. apply gensym_inv in Esv as [Hsv0 Hga].
    apply bind_inv in Hmon as [tg0 [gb [Etg Hmon]]]. apply gensym_inv in Etg as [Htg0 Hgb].
    apply bind_inv in Hmon as [res0 [gc [Eres Hmon]]]. apply gensym_inv in Eres as [Hres0 Hgc].
    apply ret_inv in Hmon as [Hsre Hg']. injection Hsre as Hsb Hre. subst sbody res_e.
    assert (Etg0: tg0 = Pos.succ (gen_next g)) by (rewrite Htg0, Hga; reflexivity).
    assert (Eres0: res0 = Pos.succ (Pos.succ (gen_next g)))
      by (rewrite Hres0, Hgb, Hga; reflexivity).
    assert (Egn: gen_next g' = Pos.succ (Pos.succ (Pos.succ (gen_next g))))
      by (subst g'; rewrite Hgc, Hgb, Hga; reflexivity).
    subst sv0.
    set (le1 := PTree.set (gen_next g) vk le) in *.
    set (le2 := PTree.set tg0 vk le1) in *.
    assert (Hle2tg: le2 ! tg0 = Some (Vlong (Int64.repr (Z.of_nat (tag reg "Bool" c))))).
    { unfold le2. rewrite PTree.gss. f_equal. exact Hvk. }
    assert (Hframe2: forall j, Plt j (gen_next g) -> le2 ! j = le ! j).
    { intros j Hjg. unfold le2. rewrite PTree.gso by (rewrite Etg0; unfold Plt in Hjg; lia).
      unfold le1. rewrite PTree.gso by (unfold Plt in Hjg; lia). reflexivity. }
    destruct (Hbranch le2 [] ltac:(constructor) ltac:(constructor)
                ltac:(intros j _ Hjg; apply Hframe2; exact Hjg))
      as (le_b & m_b & x & Hexbody & Hmonob & Hevb & Hvrb & Hframeb).
    exists (PTree.set res0 x le_b), m_b, x.
    split.
    { eapply exec_Sseq_E0; [apply exec_Sset; exact Hevscrut|].
      eapply exec_Sseq_E0.
      { apply exec_Sset. apply eval_Etempvar. fold le1. apply PTree.gss. }
      fold le1; fold le2. rewrite Hlbrs.
      eapply LowerClightDefault.cascade_hit.
      - exact Hle2tg.
      - eapply Forall_impl; [|exact Hpredist]. intros lb Hne.
        apply (tageq_neq reg tags_lt "Bool" c (fst (fst lb))).
        apply not_eq_sym; exact Hne.
      - unfold LowerClightDefault.branch_arm.
        eapply exec_Sseq_E0; [apply exec_Sskip|].
        eapply exec_Sseq_E0; [exact Hexbody|]. apply exec_Sset; exact Hevb. }
    split; [exact Hmonob|].
    split. { apply eval_Etempvar. apply PTree.gss. }
    split; [exact Hvrb|].
    split. { rewrite Egn. unfold Ple; lia. }
    split.
    { intros j _ Hjnb.
      assert (Hjg: Plt j (gen_next g)) by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (rewrite Eres0; unfold Plt in Hjg; lia).
      rewrite Hframeb by exact Hjnb. apply Hframe2; exact Hjg. }
    exists res0. split; [reflexivity | rewrite Egn, Eres0; unfold Plt; lia].
  Qed.

  Lemma uei_hit:
    forall t scrut_e lbrs sd def_e g sbody res_e g',
      mon_ok (cuei reg t scrut_e lbrs (sd, def_e) g) (sbody, res_e) g' ->
      forall le m c vs vk v binds_c sb_c eb_c nbody pre post,
        eval_expr ge empty_env le m scrut_e vk ->
        LowerClightDefault.val_rel reg leaf_dec leaf_rel m tvalp (S.VConstr t c vs) vk ->
        lbrs = (pre ++ (c, binds_c, (sb_c, eb_c)) :: post)%list ->
        Forall (fun lb => tag reg t (fst (fst lb)) <> tag reg t c) pre ->
        Datatypes.length binds_c = Datatypes.length vs ->
        (Z.of_nat (Datatypes.length binds_c) <= Int.max_signed)%Z ->
        NoDup (map snd binds_c) ->
        (forall i, In i (map snd binds_c) -> Plt i (gen_next g)) ->
        Ple nbody (gen_next g) ->
        (forall le0 ws,
            Forall2 (LowerClightDefault.val_rel reg leaf_dec leaf_rel m tvalp) vs ws ->
            Forall2 (fun b w => le0 ! (snd b) = Some w) binds_c ws ->
            (forall j, ~ In j (map snd binds_c) -> Plt j (gen_next g) -> le0 ! j = le ! j) ->
            exists le' m' x,
              Clight2.exec_stmt ge empty_env le0 m sb_c E0 le' m' Out_normal /\
              mem_incr m m' /\
              eval_expr ge empty_env le' m' eb_c x /\
              LowerClightDefault.val_rel reg leaf_dec leaf_rel m' tvalp v x /\
              (forall j, Plt j nbody -> le' ! j = le0 ! j)) ->
        exists le' m' x,
          Clight2.exec_stmt ge empty_env le m sbody E0 le' m' Out_normal /\
          mem_incr m m' /\
          eval_expr ge empty_env le' m' res_e x /\
          LowerClightDefault.val_rel reg leaf_dec leaf_rel m' tvalp v x /\
          Ple (gen_next g) (gen_next g') /\
          (forall j, ~ In j (map snd binds_c) -> Plt j nbody -> le' ! j = le ! j) /\
          (exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros t scrut_e lbrs sd def_e g sbody res_e g' Hmon
           le m c vs vk v binds_c sb_c eb_c nbody pre post
           Hevscrut Hvrk Hlbrs Hpredist Hlen Hlenb Hnd Hbndg Hnb Hbranch.
    destruct (String.eqb t "Char") eqn:EChar.
    - apply String.eqb_eq in EChar; subst t.
      exact (uei_char_hit scrut_e lbrs sd def_e g sbody res_e g' Hmon
               le m c vs vk v binds_c sb_c eb_c nbody pre post
               Hevscrut Hvrk Hlbrs Hpredist Hlen Hlenb Hnd Hbndg Hnb Hbranch).
    - destruct (String.eqb t "Bool") eqn:EBool.
      + apply String.eqb_eq in EBool; subst t.
        exact (uei_bool_hit scrut_e lbrs sd def_e g sbody res_e g' Hmon
                 le m c vs vk v binds_c sb_c eb_c nbody pre post
                 Hevscrut Hvrk Hlbrs Hpredist Hlen Hlenb Hnd Hbndg Hnb Hbranch).
      + unfold cuei in Hmon. rewrite EChar, EBool in Hmon.
        assert (Hleaf: leaf_dec (S.VConstr t c vs) = false)
          by (apply leaf_dec_default; apply String.eqb_neq; assumption).
        exact (LowerClightDefault.uei_hit reg ge Hptr64 leaf_dec leaf_rel tags_lt
                 t scrut_e lbrs sd def_e g sbody res_e g' Hmon le m c vs vk v binds_c sb_c eb_c
                 nbody pre post Hevscrut Hvrk Hleaf Hlbrs Hpredist Hlen Hlenb Hnd Hbndg Hnb Hbranch).
  Qed.

  Lemma uei_char_miss:
    forall scrut_e lbrs sd def_e g sbody res_e g',
      mon_ok (cuei reg "Char" scrut_e lbrs (sd, def_e) g) (sbody, res_e) g' ->
      forall le m c vs vk v nbody,
        eval_expr ge empty_env le m scrut_e vk ->
        LowerClightDefault.val_rel reg leaf_dec leaf_rel m tvalp (S.VConstr "Char" c vs) vk ->
        Forall (fun lb => tag reg "Char" (fst (fst lb)) <> tag reg "Char" c) lbrs ->
        Ple nbody (gen_next g) ->
        (forall le0,
            (forall j, Plt j (gen_next g) -> le0 ! j = le ! j) ->
            exists le' m' x,
              Clight2.exec_stmt ge empty_env le0 m sd E0 le' m' Out_normal /\
              mem_incr m m' /\
              eval_expr ge empty_env le' m' def_e x /\
              LowerClightDefault.val_rel reg leaf_dec leaf_rel m' tvalp v x /\
              (forall j, Plt j nbody -> le' ! j = le0 ! j)) ->
        exists le' m' x,
          Clight2.exec_stmt ge empty_env le m sbody E0 le' m' Out_normal /\
          mem_incr m m' /\
          eval_expr ge empty_env le' m' res_e x /\
          LowerClightDefault.val_rel reg leaf_dec leaf_rel m' tvalp v x /\
          Ple (gen_next g) (gen_next g') /\
          (forall j, Plt j nbody -> le' ! j = le ! j) /\
          (exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros scrut_e lbrs sd def_e g sbody res_e g' Hmon
           le m c vs vk v nbody Hevscrut Hvrk Hmiss Hnb Hdefault.
    unfold cuei in Hmon.
    replace (String.eqb "Char" "Char") with true in Hmon by reflexivity.
    destruct (char_scrut m c vs vk Hvrk) as (Hc & _ & _ & Hvk). subst c.
    apply bind_inv in Hmon as [sv0 [ga [Esv Hmon]]]. apply gensym_inv in Esv as [Hsv0 Hga].
    apply bind_inv in Hmon as [cur0 [gb [Ecur Hmon]]]. apply gensym_inv in Ecur as [Hcur0 Hgb].
    apply bind_inv in Hmon as [res0 [gc [Eres Hmon]]]. apply gensym_inv in Eres as [Hres0 Hgc].
    pose proof (find_lbr_miss "Char" lbrs "MkChar" Hmiss) as Hfind.
    rewrite Hfind in Hmon.
    apply ret_inv in Hmon as [Hsre Hg']. injection Hsre as Hsb Hre. subst sbody res_e.
    assert (Eres0: res0 = Pos.succ (Pos.succ (gen_next g)))
      by (rewrite Hres0, Hgb, Hga; reflexivity).
    assert (Egn: gen_next g' = Pos.succ (Pos.succ (Pos.succ (gen_next g))))
      by (subst g'; rewrite Hgc, Hgb, Hga; reflexivity).
    subst sv0.
    set (le1 := PTree.set (gen_next g) vk le) in *.
    assert (Hframe1: forall j, Plt j (gen_next g) -> le1 ! j = le ! j).
    { intros j Hjg. unfold le1. rewrite PTree.gso by (unfold Plt in Hjg; lia). reflexivity. }
    destruct (Hdefault le1 Hframe1)
      as (le_b & m_b & x & Hexsd & Hmonob & Hevdef & Hvrb & Hframeb).
    exists (PTree.set res0 x le_b), m_b, x.
    split.
    { eapply exec_Sseq_E0; [apply exec_Sset; exact Hevscrut|].
      fold le1. eapply exec_Sseq_E0; [exact Hexsd|]. apply exec_Sset; exact Hevdef. }
    split; [exact Hmonob|].
    split. { apply eval_Etempvar. apply PTree.gss. }
    split; [exact Hvrb|].
    split. { rewrite Egn. unfold Ple; lia. }
    split.
    { intros j Hjnb.
      assert (Hjg: Plt j (gen_next g)) by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (rewrite Eres0; unfold Plt in Hjg; lia).
      rewrite Hframeb by exact Hjnb. apply Hframe1; exact Hjg. }
    exists res0. split; [reflexivity | rewrite Egn, Eres0; unfold Plt; lia].
  Qed.

  Lemma uei_bool_miss:
    forall scrut_e lbrs sd def_e g sbody res_e g',
      mon_ok (cuei reg "Bool" scrut_e lbrs (sd, def_e) g) (sbody, res_e) g' ->
      forall le m c vs vk v nbody,
        eval_expr ge empty_env le m scrut_e vk ->
        LowerClightDefault.val_rel reg leaf_dec leaf_rel m tvalp (S.VConstr "Bool" c vs) vk ->
        Forall (fun lb => tag reg "Bool" (fst (fst lb)) <> tag reg "Bool" c) lbrs ->
        Ple nbody (gen_next g) ->
        (forall le0,
            (forall j, Plt j (gen_next g) -> le0 ! j = le ! j) ->
            exists le' m' x,
              Clight2.exec_stmt ge empty_env le0 m sd E0 le' m' Out_normal /\
              mem_incr m m' /\
              eval_expr ge empty_env le' m' def_e x /\
              LowerClightDefault.val_rel reg leaf_dec leaf_rel m' tvalp v x /\
              (forall j, Plt j nbody -> le' ! j = le0 ! j)) ->
        exists le' m' x,
          Clight2.exec_stmt ge empty_env le m sbody E0 le' m' Out_normal /\
          mem_incr m m' /\
          eval_expr ge empty_env le' m' res_e x /\
          LowerClightDefault.val_rel reg leaf_dec leaf_rel m' tvalp v x /\
          Ple (gen_next g) (gen_next g') /\
          (forall j, Plt j nbody -> le' ! j = le ! j) /\
          (exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros scrut_e lbrs sd def_e g sbody res_e g' Hmon
           le m c vs vk v nbody Hevscrut Hvrk Hmiss Hnb Hdefault.
    unfold cuei in Hmon.
    replace (String.eqb "Bool" "Char") with false in Hmon by reflexivity.
    replace (String.eqb "Bool" "Bool") with true in Hmon by reflexivity.
    destruct (bool_scrut m c vs vk Hvrk) as (Hvs & Hvk). subst vs.
    apply bind_inv in Hmon as [sv0 [ga [Esv Hmon]]]. apply gensym_inv in Esv as [Hsv0 Hga].
    apply bind_inv in Hmon as [tg0 [gb [Etg Hmon]]]. apply gensym_inv in Etg as [Htg0 Hgb].
    apply bind_inv in Hmon as [res0 [gc [Eres Hmon]]]. apply gensym_inv in Eres as [Hres0 Hgc].
    apply ret_inv in Hmon as [Hsre Hg']. injection Hsre as Hsb Hre. subst sbody res_e.
    assert (Etg0: tg0 = Pos.succ (gen_next g)) by (rewrite Htg0, Hga; reflexivity).
    assert (Eres0: res0 = Pos.succ (Pos.succ (gen_next g)))
      by (rewrite Hres0, Hgb, Hga; reflexivity).
    assert (Egn: gen_next g' = Pos.succ (Pos.succ (Pos.succ (gen_next g))))
      by (subst g'; rewrite Hgc, Hgb, Hga; reflexivity).
    subst sv0.
    set (le1 := PTree.set (gen_next g) vk le) in *.
    set (le2 := PTree.set tg0 vk le1) in *.
    assert (Hle2tg: le2 ! tg0 = Some (Vlong (Int64.repr (Z.of_nat (tag reg "Bool" c))))).
    { unfold le2. rewrite PTree.gss. f_equal. exact Hvk. }
    assert (Hframe2: forall j, Plt j (gen_next g) -> le2 ! j = le ! j).
    { intros j Hjg. unfold le2. rewrite PTree.gso by (rewrite Etg0; unfold Plt in Hjg; lia).
      unfold le1. rewrite PTree.gso by (unfold Plt in Hjg; lia). reflexivity. }
    destruct (Hdefault le2 Hframe2)
      as (le_b & m_b & x & Hexsd & Hmonob & Hevdef & Hvrb & Hframeb).
    exists (PTree.set res0 x le_b), m_b, x.
    split.
    { eapply exec_Sseq_E0; [apply exec_Sset; exact Hevscrut|].
      eapply exec_Sseq_E0.
      { apply exec_Sset. apply eval_Etempvar. fold le1. apply PTree.gss. }
      fold le1; fold le2.
      eapply LowerClightDefault.cascade_miss.
      - exact Hle2tg.
      - eapply Forall_impl; [|exact Hmiss]. intros lb Hne.
        apply (tageq_neq reg tags_lt "Bool" c (fst (fst lb))).
        apply not_eq_sym; exact Hne.
      - unfold LowerClightDefault.branch_arm.
        eapply exec_Sseq_E0; [apply exec_Sskip|].
        eapply exec_Sseq_E0; [exact Hexsd|]. apply exec_Sset; exact Hevdef. }
    split; [exact Hmonob|].
    split. { apply eval_Etempvar. apply PTree.gss. }
    split; [exact Hvrb|].
    split. { rewrite Egn. unfold Ple; lia. }
    split.
    { intros j Hjnb.
      assert (Hjg: Plt j (gen_next g)) by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (rewrite Eres0; unfold Plt in Hjg; lia).
      rewrite Hframeb by exact Hjnb. apply Hframe2; exact Hjg. }
    exists res0. split; [reflexivity | rewrite Egn, Eres0; unfold Plt; lia].
  Qed.

  Lemma uei_miss:
    forall t scrut_e lbrs sd def_e g sbody res_e g',
      mon_ok (cuei reg t scrut_e lbrs (sd, def_e) g) (sbody, res_e) g' ->
      forall le m c vs vk v nbody,
        eval_expr ge empty_env le m scrut_e vk ->
        LowerClightDefault.val_rel reg leaf_dec leaf_rel m tvalp (S.VConstr t c vs) vk ->
        Forall (fun lb => tag reg t (fst (fst lb)) <> tag reg t c) lbrs ->
        Ple nbody (gen_next g) ->
        (forall le0,
            (forall j, Plt j (gen_next g) -> le0 ! j = le ! j) ->
            exists le' m' x,
              Clight2.exec_stmt ge empty_env le0 m sd E0 le' m' Out_normal /\
              mem_incr m m' /\
              eval_expr ge empty_env le' m' def_e x /\
              LowerClightDefault.val_rel reg leaf_dec leaf_rel m' tvalp v x /\
              (forall j, Plt j nbody -> le' ! j = le0 ! j)) ->
        exists le' m' x,
          Clight2.exec_stmt ge empty_env le m sbody E0 le' m' Out_normal /\
          mem_incr m m' /\
          eval_expr ge empty_env le' m' res_e x /\
          LowerClightDefault.val_rel reg leaf_dec leaf_rel m' tvalp v x /\
          Ple (gen_next g) (gen_next g') /\
          (forall j, Plt j nbody -> le' ! j = le ! j) /\
          (exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros t scrut_e lbrs sd def_e g sbody res_e g' Hmon
           le m c vs vk v nbody Hevscrut Hvrk Hmiss Hnb Hdefault.
    destruct (String.eqb t "Char") eqn:EChar.
    - apply String.eqb_eq in EChar; subst t.
      exact (uei_char_miss scrut_e lbrs sd def_e g sbody res_e g' Hmon
               le m c vs vk v nbody Hevscrut Hvrk Hmiss Hnb Hdefault).
    - destruct (String.eqb t "Bool") eqn:EBool.
      + apply String.eqb_eq in EBool; subst t.
        exact (uei_bool_miss scrut_e lbrs sd def_e g sbody res_e g' Hmon
                 le m c vs vk v nbody Hevscrut Hvrk Hmiss Hnb Hdefault).
      + unfold cuei in Hmon. rewrite EChar, EBool in Hmon.
        assert (Hleaf: leaf_dec (S.VConstr t c vs) = false)
          by (apply leaf_dec_default; apply String.eqb_neq; assumption).
        exact (LowerClightDefault.uei_miss reg ge Hptr64 leaf_dec leaf_rel tags_lt
                 t scrut_e lbrs sd def_e g sbody res_e g' Hmon le m c vs vk v nbody
                 Hevscrut Hvrk Hleaf Hmiss Hnb Hdefault).
  Qed.


  End CharLeaf.

  Lemma charleafdec_bool: forall c vs, charleafdec (S.VConstr "Bool" c vs) = true.
  Proof. reflexivity. Qed.

  Lemma charleafdec_char: forall c vs, charleafdec (S.VConstr "Char" c vs) = true.
  Proof. reflexivity. Qed.

  Lemma charleafdec_default: forall t c vs,
      t <> "Bool" -> t <> "Char" -> charleafdec (S.VConstr t c vs) = false.
  Proof.
    intros t c vs Hb Hc. simpl.
    apply String.eqb_neq in Hb. apply String.eqb_neq in Hc.
    rewrite Hb, Hc. reflexivity.
  Qed.

  Lemma charleaf_bool_complete: forall m v,
      is_boolv v -> charleafrel m v (Vlong (Int64.repr (boolval v))).
  Proof. intros m v Hb. left. split; [exact Hb | reflexivity]. Qed.

  Lemma charleaf_char_complete: forall m v,
      is_charv v -> charleafrel m v (Vlong (Int64.repr (charval v))).
  Proof. intros m v Hc. right. split; [exact Hc | reflexivity]. Qed.

  Lemma charleaf_bool_sound: forall m c vs x,
      charleafrel m (S.VConstr "Bool" c vs) x ->
      is_boolv (S.VConstr "Bool" c vs) /\
      x = Vlong (Int64.repr (boolval (S.VConstr "Bool" c vs))).
  Proof.
    intros m c vs x [[Hb Hx]|[Hc Hx]].
    - split; assumption.
    - destruct Hc as [bs [Heq _]]. discriminate Heq.
  Qed.

  Lemma charleaf_char_sound: forall m c vs x,
      charleafrel m (S.VConstr "Char" c vs) x ->
      is_charv (S.VConstr "Char" c vs) /\
      x = Vlong (Int64.repr (charval (S.VConstr "Char" c vs))).
  Proof.
    intros m c vs x [[Hb Hx]|[Hc Hx]].
    - inversion Hb.
    - split; assumption.
  Qed.

  Hypothesis constrs_small:
    forall t c ats, S.has_constructor reg t c ats ->
      (Z.of_nat (Datatypes.length ats) <= Int.max_signed)%Z.

  Variable custom_funs: list (S.var * function).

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
        mon_ok (lower_exp fenv (cuci reg) (cuei reg) rho body g1) (s, e) g2 /\
        typeof e = tvalp.

  Hypothesis Phi_wf:
    forall f xs body tlab,
      S.lookup_fun Phi f = Some (xs, body, tlab) -> exp_wf reg body.

  Hypothesis forward_sim_Call_custom:
    forall sigma f fd args xs body tlab vs v,
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      find (fun '(id, _) => String.eqb id f) custom_funs = Some fd ->
      Datatypes.length xs = Datatypes.length vs ->
      S.eval reg (fun _ _ _ => True) Phi (S.extend_env_list S.ENil (map fst xs) vs) body v ->
      LowerClightCorrect.sim_args fenv ge (cuci reg) (cuei reg)
        (LowerClightDefault.val_rel reg charleafdec charleafrel) sigma args vs ->
      LowerClightCorrect.sim fenv ge (cuci reg) (cuei reg)
        (LowerClightDefault.val_rel reg charleafdec charleafrel) sigma (S.Call f args) v.

  Definition forward_sim_char :=
    LowerClightCorrect.forward_sim reg fenv Phi ge (fun _ _ _ => True) (cuci reg) (cuei reg)
      custom_funs
      (LowerClightDefault.val_rel reg charleafdec charleafrel)
      cval_rel_incr cval_rel_casted constrs_small
      (uci_correct charleafdec charleafrel charleaf_incr charleaf_casted
         charleafdec_bool charleafdec_char charleafdec_default
         charleaf_bool_complete charleaf_char_complete charleaf_bool_sound)
      (uei_hit charleafdec charleafrel charleafdec_bool charleafdec_char charleafdec_default
         charleaf_bool_complete charleaf_bool_sound charleaf_char_sound)
      (uei_miss charleafdec charleafrel charleafdec_bool charleafdec_char charleafdec_default
         charleaf_bool_sound charleaf_char_sound)
      fun_compiled forward_sim_Call_custom Phi_wf.

End CharCorrect.
