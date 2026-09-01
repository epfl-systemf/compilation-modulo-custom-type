From Stdlib Require Import String ZArith List Lia.
Import ListNotations.

From Source Require Import Calculus.
From compcert Require Import Coqlib Maps Integers Values Memory AST Ctypes Cop.
From compcert Require Import Clight ClightBigstep Events Globalenvs Errors.
From Compiler Require Import LowerClight LowerClightCorrect LowerClightWF LowerClightDefault.

Module S := Calculus.

Open Scope Z_scope.
Open Scope string_scope.

Definition cl (z: Z): expr := Econst_long (Int64.repr z) tulong.

Fixpoint pack_expr (es: list expr): expr :=
  match es with
  | [] => cl 0
  | e :: rest =>
      Ebinop Oadd (Ecast e tulong) (Ebinop Omul (cl 2) (pack_expr rest) tulong) tulong
  end.

Lemma pack_expr_typeof: forall es, typeof (pack_expr es) = tulong.
Proof.
  intros es. destruct es; reflexivity.
Qed.

Fixpoint unpack_bits (cur: ident) (binds: list (S.var * ident)): statement :=
  match binds with
  | [] => Sskip
  | (_, id) :: rest =>
      Ssequence (Sset id (Ebinop Omod (Etempvar cur tulong) (cl 2) tulong))
        (Ssequence (Sset cur (Ebinop Odiv (Etempvar cur tulong) (cl 2) tulong))
           (unpack_bits cur rest))
  end.

Definition cboolval (c: S.cname): Z :=
  if String.eqb c "True" then 1 else if String.eqb c "False" then 0 else 2.

Lemma cboolval_bound: forall c, (0 <= cboolval c <= Int64.max_unsigned)%Z.
Proof.
  intros c. assert (HM: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
  unfold cboolval.
  destruct (String.eqb c "True"); [lia|]. destruct (String.eqb c "False"); lia.
Qed.

Definition cuci (reg: S.type_registry) (inner_uci: S.typename -> S.cname -> constr_impl)
  (t: S.typename) (c: S.cname): constr_impl :=
  fun exs =>
    if String.eqb t "Bool" then
      match exs with
      | [] => p <- gensym tvalp ;;
             ret (Sset p (cl (cboolval c)), Etempvar p tvalp)
      | _ => fail (msg "cuci: Bool constructors take no arguments")
      end
    else if String.eqb t "Char" then
           if String.eqb c "MkChar" then
             p <- gensym tvalp ;; ret (Sset p (pack_expr exs), Etempvar p tvalp)
           else fail (msg "cuci: unknown Char constructor")
         else inner_uci t c exs.

Definition cuei (reg: S.type_registry) (inner_uei: S.typename -> elim_impl)
  (t: S.typename): elim_impl :=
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
                     (LowerClightDefault.cascade sv tg res cboolval lbrs
                        (LowerClightDefault.branch_arm sv res [] default_body))),
               Etempvar res tvalp)
         else inner_uei t scrut_e lbrs default_body.

Lemma cuci_fresh: forall reg inner_uci,
    (forall t c exs, trail_fresh (inner_uci t c exs)) ->
    forall t c exs, trail_fresh (cuci reg inner_uci t c exs).
Proof.
  intros reg inner_uci Hinner t c exs. unfold cuci.
  destruct (String.eqb t "Bool").
  - destruct exs; [|apply trail_fresh_fail].
    apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros p. apply trail_fresh_ret.
  - destruct (String.eqb t "Char").
    + destruct (String.eqb c "MkChar"); [|apply trail_fresh_fail].
      apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros p. apply trail_fresh_ret.
    + apply Hinner.
Qed.

Lemma cuei_fresh: forall reg inner_uei,
    (forall t se lbrs def, trail_fresh (inner_uei t se lbrs def)) ->
    forall t se lbrs def, trail_fresh (cuei reg inner_uei t se lbrs def).
Proof.
  intros reg inner_uei Hinner t se lbrs def. unfold cuei.
  destruct (String.eqb t "Char").
  - apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros sv.
    apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros cur.
    apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros res.
    apply trail_fresh_ret.
  - destruct (String.eqb t "Bool").
    + apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros sv.
      apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros tg.
      apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros res.
      apply trail_fresh_ret.
    + apply Hinner.
Qed.

Lemma cuci_typeof: forall reg inner_uci,
    (forall t c exs s re g g', mon_ok (inner_uci t c exs g) (s, re) g' -> typeof re = tvalp) ->
    forall t c exs s re g g', mon_ok (cuci reg inner_uci t c exs g) (s, re) g' -> typeof re = tvalp.
Proof.
  intros reg inner_uci Hinner t c exs s re g g' Hm. unfold cuci in Hm.
  destruct (String.eqb t "Bool").
  - destruct exs; [|monadInv Hm]. monadInv Hm; monadInv Hm. reflexivity.
  - destruct (String.eqb t "Char").
    + destruct (String.eqb c "MkChar"); [|monadInv Hm]. monadInv Hm; monadInv Hm. reflexivity.
    + eapply Hinner; exact Hm.
Qed.

Lemma cuei_typeof: forall reg inner_uei,
    (forall t se lbrs def s re g g',
        mon_ok (inner_uei t se lbrs def g) (s, re) g' -> typeof re = tvalp) ->
    forall t se lbrs def s re g g',
      mon_ok (cuei reg inner_uei t se lbrs def g) (s, re) g' -> typeof re = tvalp.
Proof.
  intros reg inner_uei Hinner t se lbrs def s re g g' Hm. unfold cuei in Hm.
  destruct (String.eqb t "Char").
  - do 3 (monadInv Hm; monadInv EQ). monadInv Hm. reflexivity.
  - destruct (String.eqb t "Bool").
    + do 3 (monadInv Hm; monadInv EQ). monadInv Hm. reflexivity.
    + eapply Hinner; exact Hm.
Qed.

Section CharCorrect.

  Variable reg: S.type_registry.
  Variable fenv: S.var -> option (ident * nat).
  Variable Phi: S.fundefs.
  Variable ge: genv.

  Hypothesis Hptr64: Archi.ptr64 = true.
  Hypothesis malloc_link:
    exists b, Genv.find_symbol ge _malloc = Some b /\
           Genv.find_funct ge (Vptr b Ptrofs.zero)
           = Some (Ctypes.External EF_malloc [tulong] tvoidptr cc_default).
  Hypothesis tags_lt: forall t c, (Z.of_nat (tag reg t c) < Int64.modulus)%Z.
  Hypothesis Bool_reg: S.lookup_type reg "Bool" = Some [("False", []); ("True", [])].
  Hypothesis Char_reg: S.lookup_type reg "Char" = Some [("MkChar", repeat "Bool" 8%nat)].

  Lemma tag_bool_unknown: forall c,
      c <> "False" -> c <> "True" -> tag reg "Bool" c = num_constructors reg.
  Proof.
    intros c H1 H2. unfold tag.
    erewrite fresh_tag_aux_none; [reflexivity | exact Bool_reg |].
    simpl.
    destruct (String.eqb c "False") eqn:E1;
      [apply String.eqb_eq in E1; contradiction|].
    destruct (String.eqb c "True") eqn:E2;
      [apply String.eqb_eq in E2; contradiction|].
    reflexivity.
  Qed.

  Lemma cboolval_tag_eq: forall c1 c2,
      cboolval c1 = cboolval c2 -> tag reg "Bool" c1 = tag reg "Bool" c2.
  Proof.
    intros c1 c2 Heq. unfold cboolval in Heq.
    destruct (String.eqb c1 "True") eqn:T1; destruct (String.eqb c2 "True") eqn:T2.
    - apply String.eqb_eq in T1, T2; subst; reflexivity.
    - destruct (String.eqb c2 "False"); discriminate Heq.
    - destruct (String.eqb c1 "False"); discriminate Heq.
    - destruct (String.eqb c1 "False") eqn:F1; destruct (String.eqb c2 "False") eqn:F2;
        try discriminate Heq.
      + apply String.eqb_eq in F1, F2; subst; reflexivity.
      + apply String.eqb_neq in T1, T2, F1, F2.
        rewrite (tag_bool_unknown c1) by assumption.
        rewrite (tag_bool_unknown c2) by assumption. reflexivity.
  Qed.

  Lemma cboolval_tag_neq: forall c1 c2,
      tag reg "Bool" c1 <> tag reg "Bool" c2 -> cboolval c1 <> cboolval c2.
  Proof. intros c1 c2 Hne Heq. apply Hne. apply cboolval_tag_eq. exact Heq. Qed.

  Inductive is_boolv: S.value -> Prop :=
  | isb_false : is_boolv (S.VConstr "Bool" "False" [])
  | isb_true  : is_boolv (S.VConstr "Bool" "True" []).

  Definition boolval (v: S.value): Z :=
    match v with
    | S.VConstr "Bool" c _ => cboolval c
    | _ => 0
    end.

  Fixpoint packbits (bs: list S.value): Z :=
    match bs with
    | [] => 0
    | b :: rest => boolval b + 2 * packbits rest
    end.

  Definition charval (v: S.value): Z :=
    match v with
    | S.VConstr "Char" "MkChar" bs => packbits bs
    | _ => 0
    end.

  Definition is_charv (v: S.value): Prop :=
    exists bs, v = S.VConstr "Char" "MkChar" bs /\
            Forall is_boolv bs /\ (length bs <= 64)%nat.

  Variable inner_uci: S.typename -> S.cname -> constr_impl.
  Variable inner_uei: S.typename -> elim_impl.

  Variable uei_top: S.typename -> elim_impl.
  Hypothesis uei_top_bool: uei_top "Bool" = cuei reg inner_uei "Bool".
  Hypothesis uei_top_char: uei_top "Char" = cuei reg inner_uei "Char".

  Variable backend: Type.
  Variable vbackend: S.value -> backend.
  Variable wf_extra: (block -> option backend) -> mem -> Prop.
  Notation world := (block -> option backend).

  Variable inv_top: world -> mem -> S.value -> val -> Prop.
  Hypothesis inv_top_bool: forall W m c vs x,
      inv_top W m (S.VConstr "Bool" c vs) x
      <-> x = Vlong (Int64.repr (boolval (S.VConstr "Bool" c vs))).
  Hypothesis inv_top_char: forall W m c vs x,
      inv_top W m (S.VConstr "Char" c vs) x
      <-> x = Vlong (Int64.repr (charval (S.VConstr "Char" c vs))).

  Variable uti: thunk_impl.
  Variable uai: apply_impl.

  Notation grel := (LowerClightCorrect.val_rel reg fenv ge uei_top uai backend vbackend inv_top).
  Notation wleW := (LowerClightCorrect.wle backend).
  Notation wfW := (LowerClightCorrect.wf_world backend wf_extra).
  Notation wpresW := (LowerClightCorrect.wpres reg fenv ge uei_top uai backend vbackend inv_top).

  Lemma casted_long: forall n, val_casted (Vlong n) tvalp.
  Proof.
    intros n. apply val_casted_long_ptr; exact Hptr64.
  Qed.

  Lemma sem_add_ulong: forall (m: mem) a b,
      sem_binary_operation ge Oadd (Vlong a) tulong (Vlong b) tulong m
      = Some (Vlong (Int64.add a b)).
  Proof.
    intros. reflexivity.
  Qed.

  Lemma sem_mul_ulong: forall (m: mem) a b,
      sem_binary_operation ge Omul (Vlong a) tulong (Vlong b) tulong m
      = Some (Vlong (Int64.mul a b)).
  Proof.
    intros. reflexivity.
  Qed.

  Lemma sem_mod_ulong: forall (m: mem) a,
      sem_binary_operation ge Omod (Vlong a) tulong (Vlong (Int64.repr 2)) tulong m
      = Some (Vlong (Int64.modu a (Int64.repr 2))).
  Proof.
    intros. reflexivity.
  Qed.

  Lemma sem_div_ulong: forall (m: mem) a,
      sem_binary_operation ge Odiv (Vlong a) tulong (Vlong (Int64.repr 2)) tulong m
      = Some (Vlong (Int64.divu a (Int64.repr 2))).
  Proof.
    intros. reflexivity.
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
    intros b Hb. destruct Hb; unfold boolval; auto.
  Qed.

  Lemma packbits_cons: forall b bs, packbits (b :: bs) = boolval b + 2 * packbits bs.
  Proof.
    reflexivity.
  Qed.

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




  Lemma sem_cast_tvalp_tulong: forall (m: mem) n,
      sem_cast (Vlong n) tvalp tulong m = Some (Vlong n).
  Proof.
    intros m n. reflexivity.
  Qed.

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

  Lemma wf_bool_is_boolv: forall v,
      S.value_has_type v "Bool" -> S.wf_value reg v -> is_boolv v.
  Proof.
    intros v Hvt Hwf.
    destruct (vht_bool_shape v Hvt) as [c [args ->]].
    inversion Hwf as [t0 c0 args0 ats Hhc Hwt2 Hwfargs | ]; subst.
    destruct (bool_ctor c ats Hhc) as [Hc Hat]. subst ats.
    inversion Hwt2; subst.
    destruct Hc as [Hc0|Hc0]; subst c; constructor.
  Qed.

  Lemma boolv_tag: forall v,
      is_boolv v -> exists c, v = S.VConstr "Bool" c [] /\ boolval v = cboolval c.
  Proof. intros v Hb; inversion Hb; subst; eexists; split; reflexivity. Qed.

  Lemma forall2_map_r: forall (A B C: Type) (f: B -> C) (P: A -> C -> Prop) la lb,
      Forall2 (fun a b => P a (f b)) la lb -> Forall2 P la (map f lb).
  Proof. induction 1; simpl; constructor; assumption. Qed.

  Lemma bool_grel: forall W m c,
      grel W m (S.VConstr "Bool" c []) (Vlong (Int64.repr (boolval (S.VConstr "Bool" c [])))).
  Proof.
    intros W m c.
    assert (Hcast: forall (le: temp_env) (mm: mem) i,
               le ! i = Some (Vlong (Int64.repr (boolval (S.VConstr "Bool" c [])))) ->
               eval_expr ge empty_env le mm (Etempvar i tulong)
                 (Vlong (Int64.repr (boolval (S.VConstr "Bool" c [])))))
      by (intros; apply eval_Etempvar; assumption).
    eapply LowerClightCorrect.vr_constr with (ws := @nil val);
      [apply casted_long| |constructor| |].
    - intros W2 m2 Hincr. apply (proj2 (inv_top_bool W2 m2 c [] _)). reflexivity.
    - intros W2 m2 Hincr.
      intros nbody scrut_e lbrs pre post binds sb eb sd def_e g sbody res_e g' le
        Hmon Hev Hsplit Hpre Hlenb Hbnd Hnd Hplt Hnb.
      subst lbrs. simpl in Hlenb. apply length_zero_iff_nil in Hlenb. subst binds.
      rewrite uei_top_bool in Hmon. unfold cuei in Hmon.
      replace (String.eqb "Bool" "Char") with false in Hmon by reflexivity.
      replace (String.eqb "Bool" "Bool") with true in Hmon by reflexivity.
      do 3 (monadInv Hmon; monadInv EQ). monadInv Hmon.
      rewrite ?gen_next_mk.
      set (sv0 := gen_next g) in *.
      set (tg0 := Pos.succ (gen_next g)) in *.
      set (res0 := Pos.succ (Pos.succ (gen_next g))) in *.
      set (le1 := PTree.set sv0 (Vlong (Int64.repr (boolval (S.VConstr "Bool" c [])))) le) in *.
      set (le2 := PTree.set tg0 (Vlong (Int64.repr (boolval (S.VConstr "Bool" c [])))) le1) in *.
      assert (Hsv1: le1 ! sv0 = Some (Vlong (Int64.repr (boolval (S.VConstr "Bool" c [])))))
        by apply PTree.gss.
      assert (Htg2: le2 ! tg0 = Some (Vlong (Int64.repr (boolval (S.VConstr "Bool" c [])))))
        by apply PTree.gss.
      assert (Hexsv: Clight2.exec_stmt ge empty_env le m2 (Sset sv0 scrut_e) E0 le1 m2 Out_normal)
        by (apply exec_Sset; exact Hev).
      assert (Hextg: Clight2.exec_stmt ge empty_env le1 m2
                       (Sset tg0 (Etempvar sv0 tulong)) E0 le2 m2 Out_normal)
        by (apply exec_Sset; apply Hcast; exact Hsv1).
      assert (Hfrle: forall j, Plt j (gen_next g) -> le2 ! j = le ! j).
      { intros j Hjg. unfold le2. rewrite PTree.gso by (unfold tg0; unfold Plt in Hjg; lia).
        unfold le1. rewrite PTree.gso by (unfold sv0; unfold Plt in Hjg; lia). reflexivity. }
      exists le2.
      split; [constructor|].
      split; [intros j _ Hjg; apply Hfrle; exact Hjg|].
      intros le' m' x' Hexec Hev' Hfr. unfold le_incr in Hfr.
      exists (PTree.set res0 x' le').
      split.
      { eapply exec_Sseq_E0; [exact Hexsv|].
        eapply exec_Sseq_E0; [exact Hextg|].
        eapply LowerClightDefault.cascade_hit.
        - exact Htg2.
        - eapply Forall_impl; [|exact Hpre].
          intros lb Hne. simpl in Hne.
          apply LowerClightDefault.tagf_neq;
            [ apply cboolval_bound | apply cboolval_bound
            | apply cboolval_tag_neq; apply not_eq_sym; exact Hne ].
        - unfold LowerClightDefault.branch_arm.
          eapply exec_Sseq_E0; [apply exec_Sskip|].
          eapply exec_Sseq_E0; [exact Hexec|]. apply exec_Sset; exact Hev'. }
      split; [apply eval_Etempvar; apply PTree.gss|].
      intros j _ Hjnb.
      assert (Hjg: Plt j (gen_next g)) by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold res0; unfold Plt in Hjg; lia).
      rewrite Hfr by exact Hjnb. apply Hfrle; assumption.
    - intros W2 m2 Hincr.
      intros nbody scrut_e lbrs sd def_e g sbody res_e g' le Hmon Hev Halldist Hnb.
      rewrite uei_top_bool in Hmon. unfold cuei in Hmon.
      replace (String.eqb "Bool" "Char") with false in Hmon by reflexivity.
      replace (String.eqb "Bool" "Bool") with true in Hmon by reflexivity.
      do 3 (monadInv Hmon; monadInv EQ). monadInv Hmon.
      rewrite ?gen_next_mk.
      set (sv0 := gen_next g) in *.
      set (tg0 := Pos.succ (gen_next g)) in *.
      set (res0 := Pos.succ (Pos.succ (gen_next g))) in *.
      set (le1 := PTree.set sv0 (Vlong (Int64.repr (cboolval c))) le) in *.
      set (le2 := PTree.set tg0 (Vlong (Int64.repr (cboolval c))) le1) in *.
      assert (Hsv1: le1 ! sv0 = Some (Vlong (Int64.repr (cboolval c))))
        by apply PTree.gss.
      assert (Htg2: le2 ! tg0 = Some (Vlong (Int64.repr (cboolval c))))
        by apply PTree.gss.
      assert (Hexsv: Clight2.exec_stmt ge empty_env le m2 (Sset sv0 scrut_e) E0 le1 m2 Out_normal)
        by (apply exec_Sset; exact Hev).
      assert (Hextg: Clight2.exec_stmt ge empty_env le1 m2
                       (Sset tg0 (Etempvar sv0 tulong)) E0 le2 m2 Out_normal)
        by (apply exec_Sset; apply Hcast; exact Hsv1).
      assert (Hfrle: forall j, Plt j (gen_next g) -> le2 ! j = le ! j).
      { intros j Hjg. unfold le2. rewrite PTree.gso by (unfold tg0; unfold Plt in Hjg; lia).
        unfold le1. rewrite PTree.gso by (unfold sv0; unfold Plt in Hjg; lia). reflexivity. }
      exists le2.
      split; [exact Hfrle|].
      intros le' m' x' Hexec Hev' Hfr. unfold le_incr in Hfr.
      exists (PTree.set res0 x' le').
      split.
      { eapply exec_Sseq_E0; [exact Hexsv|].
        eapply exec_Sseq_E0; [exact Hextg|].
        eapply LowerClightDefault.cascade_miss.
        - exact Htg2.
        - eapply Forall_impl; [|exact Halldist].
          intros lb Hne. apply LowerClightDefault.tagf_neq;
            [ apply cboolval_bound | apply cboolval_bound
            | apply cboolval_tag_neq; apply not_eq_sym; exact Hne ].
        - unfold LowerClightDefault.branch_arm.
          eapply exec_Sseq_E0; [apply exec_Sskip|].
          eapply exec_Sseq_E0; [exact Hexec|]. apply exec_Sset; exact Hev'. }
      split; [apply eval_Etempvar; apply PTree.gss|].
      intros j Hjnb.
      assert (Hjg: Plt j (gen_next g)) by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold res0; unfold Plt in Hjg; lia).
      rewrite Hfr by exact Hjnb. apply Hfrle; assumption.
  Qed.

  Lemma boolv_grel: forall W m v,
      is_boolv v -> grel W m v (Vlong (Int64.repr (boolval v))).
  Proof.
    intros W m v Hb. destruct (boolv_tag v Hb) as [c [-> Hbv]].
    rewrite Hbv. apply bool_grel.
  Qed.


  Lemma boolvs_grel: forall W m vs0,
      Forall is_boolv vs0 ->
      Forall2 (grel W m) vs0 (map (fun b => Vlong (Int64.repr (boolval b))) vs0).
  Proof. induction 1; simpl; constructor; [apply boolv_grel; assumption | assumption]. Qed.

  Lemma char_grel: forall W m bs,
      Forall is_boolv bs -> (length bs <= 64)%nat ->
      grel W m (S.VConstr "Char" "MkChar" bs) (Vlong (Int64.repr (packbits bs))).
  Proof.
    intros W m bs Hbs Hlen.
    eapply LowerClightCorrect.vr_constr
      with (ws := map (fun b => Vlong (Int64.repr (boolval b))) bs);
      [apply casted_long| |apply boolvs_grel; exact Hbs| |].
    - intros W2 m2 Hincr. apply (proj2 (inv_top_char W2 m2 "MkChar" bs _)). reflexivity.
    - intros W2 m2 Hincr.
      intros nbody scrut_e lbrs pre post binds sb eb sd def_e g sbody res_e g' le
        Hmon Hev Hsplit Hpre Hlenb Hbnd Hnd Hplt Hnb.
      subst lbrs.
      rewrite uei_top_char in Hmon. unfold cuei in Hmon.
      replace (String.eqb "Char" "Char") with true in Hmon by reflexivity.
      rewrite (find_lbr_hit reg "Char" _ pre post "MkChar" binds (sb, eb) eq_refl Hpre) in Hmon.
      do 3 (monadInv Hmon; monadInv EQ). monadInv Hmon.
      rewrite ?gen_next_mk.
      set (sv0 := gen_next g) in *.
      set (cur0 := Pos.succ (gen_next g)) in *.
      set (res0 := Pos.succ (Pos.succ (gen_next g))) in *.
      set (le1 := PTree.set sv0 (Vlong (Int64.repr (packbits bs))) le) in *.
      set (le2 := PTree.set cur0 (Vlong (Int64.repr (packbits bs))) le1) in *.
      assert (Hsv1: le1 ! sv0 = Some (Vlong (Int64.repr (packbits bs)))) by apply PTree.gss.
      assert (Hcur2: le2 ! cur0 = Some (Vlong (Int64.repr (packbits bs)))) by apply PTree.gss.
      assert (Hexsv: Clight2.exec_stmt ge empty_env le m2 (Sset sv0 scrut_e) E0 le1 m2 Out_normal)
        by (apply exec_Sset; exact Hev).
      assert (Hexcur: Clight2.exec_stmt ge empty_env le1 m2
                        (Sset cur0 (Etempvar sv0 tulong)) E0 le2 m2 Out_normal)
        by (apply exec_Sset; apply eval_Etempvar; exact Hsv1).
      assert (Hnotcur: ~ In cur0 (map snd binds)).
      { intros Hc. pose proof (Hplt cur0 Hc) as Hp. unfold cur0, Plt in Hp. lia. }
      destruct (unpack_bits_exec binds bs cur0 le2 m2 Hcur2 Hbs Hlen Hlenb Hnotcur Hnd)
        as (le3 & Hexunp & Hbind3 & Hfr3).
      assert (Hfrle: forall j, ~ In j (map snd binds) -> Plt j (gen_next g) -> le3 ! j = le ! j).
      { intros j Hjn Hjg.
        rewrite Hfr3 by (first [exact Hjn | unfold cur0, Plt in Hjg |- *; lia]).
        unfold le2. rewrite PTree.gso by (unfold cur0, Plt in Hjg |- *; lia).
        unfold le1. rewrite PTree.gso by (unfold sv0, Plt in Hjg |- *; lia). reflexivity. }
      exists le3.
      split; [apply forall2_map_r; exact Hbind3|].
      split; [exact Hfrle|].
      intros le' m' x' Hexec Hev' Hfr. unfold le_incr in Hfr.
      exists (PTree.set res0 x' le').
      split.
      { eapply exec_Sseq_E0; [exact Hexsv|].
        eapply exec_Sseq_E0; [exact Hexcur|].
        eapply exec_Sseq_E0; [exact Hexunp|].
        eapply exec_Sseq_E0; [exact Hexec|]. apply exec_Sset; exact Hev'. }
      split; [apply eval_Etempvar; apply PTree.gss|].
      intros j Hjn Hjnb.
      assert (Hjg: Plt j (gen_next g)) by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold res0, Plt in Hjg |- *; lia).
      rewrite Hfr by exact Hjnb. apply Hfrle; assumption.
    - intros W2 m2 Hincr.
      intros nbody scrut_e lbrs sd def_e g sbody res_e g' le Hmon Hev Halldist Hnb.
      rewrite uei_top_char in Hmon. unfold cuei in Hmon.
      replace (String.eqb "Char" "Char") with true in Hmon by reflexivity.
      rewrite (find_lbr_miss reg "Char" lbrs "MkChar" Halldist) in Hmon.
      do 3 (monadInv Hmon; monadInv EQ). monadInv Hmon.
      rewrite ?gen_next_mk.
      set (sv0 := gen_next g) in *.
      set (res0 := Pos.succ (Pos.succ (gen_next g))) in *.
      set (le1 := PTree.set sv0 (Vlong (Int64.repr (packbits bs))) le) in *.
      assert (Hexsv: Clight2.exec_stmt ge empty_env le m2 (Sset sv0 scrut_e) E0 le1 m2 Out_normal)
        by (apply exec_Sset; exact Hev).
      assert (Hfrle: forall j, Plt j (gen_next g) -> le1 ! j = le ! j).
      { intros j Hjg. unfold le1.
        rewrite PTree.gso by (unfold sv0, Plt in Hjg |- *; lia). reflexivity. }
      exists le1.
      split; [exact Hfrle|].
      intros le' m' x' Hexec Hev' Hfr. unfold le_incr in Hfr.
      exists (PTree.set res0 x' le').
      split.
      { eapply exec_Sseq_E0; [exact Hexsv|].
        eapply exec_Sseq_E0; [exact Hexec|]. apply exec_Sset; exact Hev'. }
      split; [apply eval_Etempvar; apply PTree.gss|].
      intros j Hjnb.
      assert (Hjg: Plt j (gen_next g)) by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold res0, Plt in Hjg |- *; lia).
      rewrite Hfr by exact Hjnb. apply Hfrle; assumption.
  Qed.


  Notation exec_seq_inv := (LowerClightCorrect.exec_seq_inv ge).
  Notation exec_set_inv := (LowerClightCorrect.exec_set_inv ge).
  Notation exec_skip_inv := (LowerClightCorrect.exec_skip_inv ge).
  Notation exec_ite_inv := (LowerClightCorrect.exec_ite_inv ge).
  Notation eval_binop_inv := (LowerClightCorrect.eval_binop_inv ge).
  Notation sem_eq_ulong_inv := (LowerClightCorrect.sem_eq_ulong_inv ge).
  Notation bool_val_of_bool_inv := LowerClightCorrect.bool_val_of_bool_inv.

  Lemma grel_bool_inv: forall W m c x,
      grel W m (S.VConstr "Bool" c []) x ->
      x = Vlong (Int64.repr (boolval (S.VConstr "Bool" c []))).
  Proof.
    intros W m c x Hrel.
    exact (proj1 (inv_top_bool W m c [] x)
             (LowerClightCorrect.val_rel_open reg fenv ge uei_top uai backend vbackend inv_top W m _ _ _ x Hrel)).
  Qed.

  Lemma fields_boolrepr: forall W m vs xs,
      Forall2 (grel W m) vs xs -> Forall is_boolv vs ->
      Forall2 (fun v x => x = Vlong (Int64.repr (boolval v))) vs xs.
  Proof.
    intros W m vs xs H. induction H as [|v0 x0 vs' xs' Hvx H' IH]; intros Hb.
    - constructor.
    - inversion Hb as [|? ? Hb0 Hb']; subst.
      constructor; [|apply IH; assumption].
      destruct (boolv_tag v0 Hb0) as [c0 [Ev Hbv]]. rewrite Hbv.
      rewrite Ev in Hvx. exact (grel_bool_inv W m c0 x0 Hvx).
  Qed.

  Lemma wf_fields_boolv: forall vs n,
      Forall2 S.value_has_type vs (repeat "Bool" n) ->
      Forall (S.wf_value reg) vs ->
      Forall is_boolv vs.
  Proof.
    induction vs as [|v vs' IH]; intros n Hwt Hwf; [constructor|].
    destruct n as [|n']; [inversion Hwt|].
    simpl in Hwt. inversion Hwt as [|? ? ? ? Hvt Hwt']; subst.
    inversion Hwf as [|? ? Hwf0 Hwf']; subst.
    constructor; [apply wf_bool_is_boolv; assumption | eapply IH; eassumption].
  Qed.

  Lemma uci_bool:
    forall c exs g s re g',
      mon_ok (cuci reg inner_uci "Bool" c exs g) (s, re) g' ->
      forall le (W: world) m vs xs,
        wfW W m ->
        Forall2 (fun e x => typeof e = tvalp /\
                           forall le2 m2,
                             le_incr (gen_next g) le le2 ->
                             mem_incr m m2 ->
                             eval_expr ge empty_env le2 m2 e x) exs xs ->
        Forall2 (grel W m) vs xs ->
        forall argtypes,
          S.has_constructor reg "Bool" c argtypes ->
          Forall2 S.value_has_type vs argtypes ->
          exists le' W' m' x,
            Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
              wpresW W m W' m' /\
              wfW W' m' /\
              eval_expr ge empty_env le' m' re x /\
              grel W' m' (S.VConstr "Bool" c vs) x /\
              Ple (gen_next g) (gen_next g') /\
              le_incr (gen_next g) le le' /\
              (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros c exs g s re g' Hmon le W m vs xs Hwf0 Hflds Hvr argtypes Hhc Hwt.
    destruct (bool_ctor c argtypes Hhc) as [Hc0 Hat0]. subst argtypes.
    inversion Hwt; subst. inversion Hvr; subst. inversion Hflds; subst.
    unfold cuci in Hmon.
    replace (String.eqb "Bool" "Bool") with true in Hmon by reflexivity.
    monadInv Hmon. monadInv EQ. monadInv Hmon.
    exists (PTree.set (gen_next g) (Vlong (Int64.repr (cboolval c))) le), W, m,
      (Vlong (Int64.repr (cboolval c))).
    split. { apply exec_Sset. unfold cl. apply eval_Econst_long. }
    split. { apply LowerClightCorrect.wpres_nil. }
    split. { exact Hwf0. }
    split. { apply eval_Etempvar. apply PTree.gss. }
    split. { apply bool_grel. }
    split. { rewrite gen_next_mk. apply Ple_succ. }
    split. { intros j Hj. rewrite PTree.gso; [reflexivity | unfold Plt in Hj; lia]. }
    exists (gen_next g). split; [reflexivity | rewrite gen_next_mk; apply Plt_succ].
  Qed.

  Lemma uci_char:
    forall c exs g s re g',
      mon_ok (cuci reg inner_uci "Char" c exs g) (s, re) g' ->
      forall le (W: world) m vs xs,
        wfW W m ->
        Forall2 (fun e x => typeof e = tvalp /\
                           forall le2 m2, le_incr (gen_next g) le le2 ->
                                     mem_incr m m2 -> eval_expr ge empty_env le2 m2 e x) exs xs ->
        Forall2 (grel W m) vs xs ->
        forall argtypes,
          S.has_constructor reg "Char" c argtypes ->
          Forall2 S.value_has_type vs argtypes ->
          Forall (S.wf_value reg) vs ->
          exists le' W' m' x,
            Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
              wpresW W m W' m' /\
              wfW W' m' /\
              eval_expr ge empty_env le' m' re x /\
              grel W' m' (S.VConstr "Char" c vs) x /\
              Ple (gen_next g) (gen_next g') /\
              le_incr (gen_next g) le le' /\
              (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros c exs g s re g' Hmon le W m vs xs Hwf0 Hflds Hvr argtypes Hhc Hwt Hwf.
    destruct (char_ctor c argtypes Hhc) as [Hcmk Hat]. subst c argtypes.
    unfold cuci in Hmon.
    replace (String.eqb "Char" "Bool") with false in Hmon by reflexivity.
    replace (String.eqb "Char" "Char") with true in Hmon by reflexivity.
    replace (String.eqb "MkChar" "MkChar") with true in Hmon by reflexivity.
    monadInv Hmon. monadInv EQ. monadInv Hmon.
    pose proof (wf_fields_boolv vs 8%nat Hwt Hwf) as Hbools.
    assert (Hlen8: (length vs <= 64)%nat).
    { apply Forall2_length in Hwt. rewrite repeat_length in Hwt. lia. }
    pose proof (fields_boolrepr W m vs xs Hvr Hbools) as Hbr.
    assert (Hflds': Forall2 (fun e x => typeof e = tvalp /\
                                       eval_expr ge empty_env le m e x) exs xs).
    { eapply Forall2_impl; [|exact Hflds]. intros e0 x0 [Hty Hstab]. split; [exact Hty|].
      apply Hstab; [apply LowerClightCorrect.le_incr_refl | red; auto]. }
    assert (Hpack: Forall2 (fun e v => typeof e = tvalp /\
                                      eval_expr ge empty_env le m e (Vlong (Int64.repr (boolval v)))) exs vs).
    { eapply forall2_zip; [exact Hflds' | exact Hbr |].
      intros e0 v0 x0 [Hty Hev] Hx. subst x0. split; assumption. }
    pose proof (pack_expr_eval m le exs vs Hpack) as Hpackeval.
    exists (PTree.set (gen_next g) (Vlong (Int64.repr (packbits vs))) le), W, m,
      (Vlong (Int64.repr (packbits vs))).
    split. { apply exec_Sset. exact Hpackeval. }
    split. { apply LowerClightCorrect.wpres_nil. }
    split. { exact Hwf0. }
    split. { apply eval_Etempvar. apply PTree.gss. }
    split. { apply char_grel; assumption. }
    split. { rewrite gen_next_mk. apply Ple_succ. }
    split. { intros j Hj. rewrite PTree.gso; [reflexivity | unfold Plt in Hj; lia]. }
    exists (gen_next g). split; [reflexivity | rewrite gen_next_mk; apply Plt_succ].
  Qed.

  Hypothesis uei_top_default:
    forall t, t <> "Bool" -> t <> "Char" -> uei_top t = inner_uei t.

  Hypothesis inner_res_shape: forall t scrut_e lbrs def g sbody res_e g',
      mon_ok (inner_uei t scrut_e lbrs def g) (sbody, res_e) g' ->
      exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g').

  Variable alloc_ok: S.typename -> S.cname -> list S.value -> Prop.
  Variable alloc_ok_thunk: S.var -> list S.value -> Prop.

  Hypothesis inner_uci_correct:
    forall t c exs g s re g',
      t <> "Bool" -> t <> "Char" ->
      mon_ok (inner_uci t c exs g) (s, re) g' ->
      (Z.of_nat (Datatypes.length exs) <= Int.max_signed)%Z ->
      forall le (W: world) m vs xs,
        wfW W m ->
        Forall2 (fun e x => typeof e = tvalp /\
                           forall le2 m2, le_incr (gen_next g) le le2 ->
                                     mem_incr m m2 -> eval_expr ge empty_env le2 m2 e x) exs xs ->
        Forall2 (grel W m) vs xs ->
        forall argtypes,
          S.has_constructor reg t c argtypes ->
          Forall2 S.value_has_type vs argtypes ->
          Forall (S.wf_value reg) vs ->
          alloc_ok t c vs ->
          exists le' W' m' x,
            Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
              wpresW W m W' m' /\
              wfW W' m' /\
              eval_expr ge empty_env le' m' re x /\
              grel W' m' (S.VConstr t c vs) x /\
              Ple (gen_next g) (gen_next g') /\
              le_incr (gen_next g) le le' /\
              (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).

  Lemma cuei_res_shape: forall t scrut_e lbrs def g sbody res_e g',
      mon_ok (uei_top t scrut_e lbrs def g) (sbody, res_e) g' ->
      exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g').
  Proof.
    intros t scrut_e lbrs def g sbody res_e g' Hmon.
    destruct (String.eqb t "Bool") eqn:EB.
    - apply String.eqb_eq in EB; subst t.
      rewrite uei_top_bool in Hmon. unfold cuei in Hmon.
      replace (String.eqb "Bool" "Char") with false in Hmon by reflexivity.
      replace (String.eqb "Bool" "Bool") with true in Hmon by reflexivity.
      do 3 (monadInv Hmon; monadInv EQ). monadInv Hmon.
      rewrite ?gen_next_mk. eexists; split; [reflexivity|]. unfold Plt; lia.
    - destruct (String.eqb t "Char") eqn:EC.
      + apply String.eqb_eq in EC; subst t.
        rewrite uei_top_char in Hmon. unfold cuei in Hmon.
        replace (String.eqb "Char" "Char") with true in Hmon by reflexivity.
        do 3 (monadInv Hmon; monadInv EQ). monadInv Hmon.
        rewrite ?gen_next_mk. eexists; split; [reflexivity|]. unfold Plt; lia.
      + rewrite uei_top_default in Hmon
            by (apply String.eqb_neq; assumption).
        eapply inner_res_shape; exact Hmon.
  Qed.


  Lemma uci_correct:
    forall t c exs g s re g',
      mon_ok (cuci reg inner_uci t c exs g) (s, re) g' ->
      (Z.of_nat (Datatypes.length exs) <= Int.max_signed)%Z ->
      forall le (W: world) m vs xs,
        wfW W m ->
        Forall2 (fun e x => typeof e = tvalp /\
                           forall le2 m2, le_incr (gen_next g) le le2 ->
                                     mem_incr m m2 -> eval_expr ge empty_env le2 m2 e x) exs xs ->
        Forall2 (grel W m) vs xs ->
        forall argtypes,
          S.has_constructor reg t c argtypes ->
          Forall2 S.value_has_type vs argtypes ->
          Forall (S.wf_value reg) vs ->
          alloc_ok t c vs ->
          exists le' W' m' x,
            Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
              wpresW W m W' m' /\
              wfW W' m' /\
              eval_expr ge empty_env le' m' re x /\
              grel W' m' (S.VConstr t c vs) x /\
              Ple (gen_next g) (gen_next g') /\
              le_incr (gen_next g) le le' /\
              (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros t c exs g s re g' Hmon Hsmall le W m vs xs Hwf0 Hflds Hvr argtypes Hhc Hwt Hwf Halloc.
    destruct (String.eqb t "Bool") eqn:EB.
    - apply String.eqb_eq in EB; subst t. eapply uci_bool; eauto.
    - destruct (String.eqb t "Char") eqn:EC.
      + apply String.eqb_eq in EC; subst t. eapply uci_char; eauto.
      + assert (HtB: t <> "Bool") by (apply String.eqb_neq; exact EB).
        assert (HtC: t <> "Char") by (apply String.eqb_neq; exact EC).
        unfold cuci in Hmon. rewrite EB, EC in Hmon.
        exact (inner_uci_correct t c exs g s re g' HtB HtC Hmon Hsmall le W m vs xs
                 Hwf0 Hflds Hvr argtypes Hhc Hwt Hwf Halloc).
  Qed.

  Hypothesis constrs_small:
    forall t c ats, S.has_constructor reg t c ats ->
               (Z.of_nat (Datatypes.length ats) <= Int.max_signed)%Z.

  Variable custom_funs: list (S.var * custom_impl).

  Hypothesis fenv_arity:
    forall f fid n xs body tlab,
      fenv f = Some (fid, n) ->
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      n = Datatypes.length xs.

  Hypothesis fun_compiled:
    forall f fid n xs body tlab,
      fenv f = Some (fid, n) ->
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
          mon_ok (lower_exp fenv (cuci reg inner_uci) uei_top uti uai rho body g1) (s, e) g2 /\
          typeof e = tvalp.

  Hypothesis forward_sim_funcall_custom:
    forall f fid n fd xs body tlab vs v (W: world) m vals,
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      find (fun '(id, _) => String.eqb id f) custom_funs = Some (f, fd) ->
      fenv f = Some (fid, n) ->
      Datatypes.length xs = Datatypes.length vs ->
      S.eval reg alloc_ok alloc_ok_thunk Phi (S.extend_env_list S.ENil (map fst xs) vs) body v ->
      Forall (S.wf_value reg) vs ->
      Forall2 (grel W m) vs vals ->
      wfW W m ->
      exists W' m' vres,
        has_call ge fid (ty_fn_n (Datatypes.length xs)) vals m m' vres /\
          wpresW W m W' m' /\
          wfW W' m' /\
          grel W' m' v vres.

  Hypothesis Phi_wf:
    forall f xs body tlab,
      S.lookup_fun Phi f = Some (xs, body, tlab) -> exp_wf reg body.

  Hypothesis funs_small:
    forall f xs body tlab,
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      (Z.of_nat (Datatypes.length xs) + 1 <= Int.max_signed)%Z.

  Hypothesis uai_res_shape:
    forall k_e exs g sp pe g',
      mon_ok (uai k_e exs g) (sp, pe) g' ->
      exists ri, pe = Etempvar ri tvalp /\ Plt ri (gen_next g').

  Hypothesis uti_correct:
    forall f exs g s te g',
      mon_ok (uti f exs g) (s, te) g' ->
      (Z.of_nat (Datatypes.length exs) + 1 <= Int.max_signed)%Z ->
      forall le (W: world) m vs xs,
        wfW W m ->
        Forall2 (fun e x => typeof e = tvalp /\
                   forall le2 m2, le_incr (gen_next g) le le2 ->
                                  mem_incr m m2 -> eval_expr ge empty_env le2 m2 e x) exs xs ->
        Forall2 (grel W m) vs xs ->
        forall params body tlab,
          S.lookup_fun Phi f = Some (params, body, tlab) ->
          (Datatypes.length vs <= Datatypes.length params)%nat ->
          Forall (S.wf_value reg) vs ->
          alloc_ok_thunk f vs ->
          exists le' W' m' x,
            Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
            wpresW W m W' m' /\
            wfW W' m' /\
            eval_expr ge empty_env le' m' te x /\
            grel W' m' (S.VThunk f vs) x /\
            Ple (gen_next g) (gen_next g') /\
            le_incr (gen_next g) le le' /\
            (exists ri, te = Etempvar ri tvalp /\ Plt ri (gen_next g')).

  Definition forward_sim_char :=
    LowerClightCorrect.forward_sim reg fenv Phi ge alloc_ok alloc_ok_thunk (cuci reg inner_uci) uei_top uti uai
      backend vbackend wf_extra inv_top
      custom_funs constrs_small uci_correct funs_small uti_correct cuei_res_shape uai_res_shape
      fenv_arity fun_compiled forward_sim_funcall_custom Phi_wf.

  Definition forward_sim_call_char :=
    LowerClightCorrect.forward_sim_call reg fenv Phi ge alloc_ok alloc_ok_thunk (cuci reg inner_uci) uei_top uti uai
      backend vbackend wf_extra inv_top
      custom_funs constrs_small uci_correct funs_small uti_correct cuei_res_shape uai_res_shape
      fenv_arity fun_compiled forward_sim_funcall_custom Phi_wf.

End CharCorrect.
