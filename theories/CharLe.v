From Stdlib Require Import List Lia ZArith Bool.
Export ListNotations.

From MetaRocq.Utils Require Import bytestring All_Forall MRList ReflectEq.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Erasure Require Import EAst.
From MetaRocq Require Import EWcbvEvalNamed.
From Malfunction Require Import utils_array SemanticsSpec Malfunction Compile
     CompileCorrect Mcase HashconsLam CharBackend.

Open Scope bs.
Open Scope list_scope.
From MetaRocq.Utils Require Import MRPrelude.

Arguments SemanticsSpec.eval {_ _}.

Section source.
  Variable bl asc : inductive.

  Definition tru : term := tConstruct bl 0 [].
  Definition fls : term := tConstruct bl 1 [].
  Definition ite (c t e : term) : term := tCase (bl, 0) c [([], t); ([], e)].
  Definition eqb_t (x y : term) : term := ite x y (ite y fls tru).
  Definition negb_t (x : term) : term := ite x fls tru.

  Definition anames : list ident := ["a0"; "a1"; "a2"; "a3"; "a4"; "a5"; "a6"; "a7"].
  Definition bnames : list ident := ["b0"; "b1"; "b2"; "b3"; "b4"; "b5"; "b6"; "b7"].

  Fixpoint le_chain (k : nat) : term :=
    match k with
    | 0 => tru
    | S j =>
        let a := tVar (nth j anames "") in
        let b := tVar (nth j bnames "") in
        ite (eqb_t a b) (le_chain j) (negb_t a)
    end.

  Definition le_body : term :=
    tCase (asc, 0) (tVar "a")
      [ (List.rev (map nNamed anames),
         tCase (asc, 0) (tVar "b")
           [ (List.rev (map nNamed bnames), le_chain 8) ]) ].

  Definition char_le_t : term := tLambda (nNamed "a") (tLambda (nNamed "b") le_body).
End source.

Definition cl_cmp : Malfunction.t :=
  Mnumop2 (embed_binary_comparison Lte, embed_inttype Int, Mvar "$a", Mvar "$b").

Definition cl_native_code : Malfunction.t := Mlambda (["$a"; "$b"], cl_cmp).

Definition cl_native `{Pointer} : SemanticsSpec.value :=
  Func (empty_locals, "$a", Mlambda (["$b"], cl_cmp)).

Inductive cl_rel `{Pointer} (bl asc : inductive)
  : EWcbvEvalNamed.value -> SemanticsSpec.value -> Prop :=
| clr_full :
    cl_rel bl asc (vClos "a" (tLambda (nNamed "b") (le_body bl asc)) []) cl_native
| clr_part va xa :
    ((exists m a', va = vConstruct asc m a') -> ch_rep bl asc va xa) ->
    cl_rel bl asc (vClos "b" (le_body bl asc) (EWcbvEvalNamed.add "a" va []))
                  (Func (Malfunction.Ident.Map.add "$a" xa empty_locals, "$b", cl_cmp)).

Section det.
  Variable Sigma : EAst.global_declarations.
  Variable bl : inductive.

  Definition bval (m : nat) : EWcbvEvalNamed.value := vConstruct bl m [].

  Definition Det (G : environment) (t : term) (w : EWcbvEvalNamed.value) : Prop :=
    forall v, EWcbvEvalNamed.eval Sigma G t v -> v = w.

  Lemma case_inv G ind discr brs res :
    EWcbvEvalNamed.eval Sigma G (tCase (ind, 0) discr brs) res ->
    exists c args br nms,
      inhabited (EWcbvEvalNamed.eval Sigma G discr (vConstruct ind c args))
      /\ nth_error brs c = Some br /\ #|args| = #|fst br|
      /\ Forall2 (fun x y => x = nNamed y) (fst br) nms
      /\ inhabited (EWcbvEvalNamed.eval Sigma (EWcbvEvalNamed.add_multiple (List.rev nms) args G) (snd br) res).
  Proof.
    intros Hv. inversion Hv; subst.
    do 4 eexists. split; [ constructor; eassumption | ].
    split; [ eassumption | split; [ eassumption | split; [ eassumption | constructor; eassumption ] ] ].
  Qed.

  Lemma det_var G x w : EWcbvEvalNamed.lookup G x = Some w -> Det G (tVar x) w.
  Proof. intros Hl v Hv. inversion Hv; subst. congruence. Qed.

  Lemma det_tru G : Det G (tru bl) (bval 0).
  Proof.
    intros v Hv. unfold tru in Hv. inversion Hv; subst; [ | reflexivity ].
    match goal with Ha : EPrimitive.All2_Set _ [] _ |- _ => inversion Ha end. reflexivity.
  Qed.

  Lemma det_fls G : Det G (fls bl) (bval 1).
  Proof.
    intros v Hv. unfold fls in Hv. inversion Hv; subst; [ | reflexivity ].
    match goal with Ha : EPrimitive.All2_Set _ [] _ |- _ => inversion Ha end. reflexivity.
  Qed.

  Lemma det_ite G c t e mc vt ve :
    Det G c (bval mc) -> mc <= 1 -> Det G t vt -> Det G e ve ->
    Det G (ite bl c t e) (if Nat.eqb mc 0 then vt else ve).
  Proof.
    intros Hc Hm Ht He v Hv. unfold ite in Hv.
    destruct (case_inv _ _ _ _ _ Hv) as (cc & args & br & nms & [Hd] & Hnth & Hl & Hnms & [Hbr]).
    apply Hc in Hd. unfold bval in Hd. injection Hd as Hcc Hargs. subst cc args.
    destruct mc as [ | [ | mc ] ]; [ | | lia ]; cbn in Hnth; injection Hnth as Hbr0; subst br;
      cbn in Hnms; inversion Hnms; subst; cbn in Hbr; [ apply Ht | apply He ]; exact Hbr.
  Qed.

  Lemma det_eqb G x y mx my :
    Det G x (bval mx) -> mx <= 1 -> Det G y (bval my) -> my <= 1 ->
    Det G (eqb_t bl x y) (bval (if Nat.eqb mx my then 0 else 1)).
  Proof.
    intros Hx Hmx Hy Hmy. unfold eqb_t.
    replace (bval (if Nat.eqb mx my then 0 else 1))
      with (if Nat.eqb mx 0 then bval my
            else (if Nat.eqb my 0 then bval 1 else bval 0)).
    - apply det_ite; [ exact Hx | exact Hmx | exact Hy | ].
      apply det_ite; [ exact Hy | exact Hmy | apply det_fls | apply det_tru ].
    - destruct mx as [ | [ | ] ], my as [ | [ | ] ]; cbn; try reflexivity; lia.
  Qed.

  Lemma det_negb G x mx :
    Det G x (bval mx) -> mx <= 1 -> Det G (negb_t bl x) (bval (1 - mx)).
  Proof.
    intros Hx Hm. unfold negb_t.
    replace (bval (1 - mx)) with (if Nat.eqb mx 0 then bval 1 else bval 0)
      by (destruct mx as [ | [ | ] ]; cbn; try reflexivity; lia).
    apply det_ite; [ exact Hx | exact Hm | apply det_fls | apply det_tru ].
  Qed.

  Fixpoint lex (ma mb : list nat) (k : nat) : nat :=
    match k with
    | 0 => 0
    | S j => if Nat.eqb (nth j ma 0) (nth j mb 0) then lex ma mb j else 1 - nth j ma 0
    end.

  Lemma det_chain G ma mb k :
    (forall j, j < k -> EWcbvEvalNamed.lookup G (nth j anames "") = Some (bval (nth j ma 0))) ->
    (forall j, j < k -> EWcbvEvalNamed.lookup G (nth j bnames "") = Some (bval (nth j mb 0))) ->
    (forall j, j < k -> nth j ma 0 <= 1) -> (forall j, j < k -> nth j mb 0 <= 1) ->
    Det G (le_chain bl k) (bval (lex ma mb k)).
  Proof.
    intros Ha Hb Hma Hmb. induction k as [ | j IH ].
    - apply det_tru.
    - cbn [le_chain lex].
      assert (Hx := det_var _ _ _ (Ha j ltac:(lia))).
      assert (Hy := det_var _ _ _ (Hb j ltac:(lia))).
      replace (bval (if Nat.eqb (nth j ma 0) (nth j mb 0) then lex ma mb j else 1 - nth j ma 0))
        with (if Nat.eqb (if Nat.eqb (nth j ma 0) (nth j mb 0) then 0 else 1) 0
              then bval (lex ma mb j) else bval (1 - nth j ma 0))
        by (destruct (Nat.eqb (nth j ma 0) (nth j mb 0)); reflexivity).
      apply det_ite.
      + apply det_eqb; [ exact Hx | apply Hma; lia | exact Hy | apply Hmb; lia ].
      + destruct (Nat.eqb _ _); lia.
      + apply IH; intros; [ apply Ha | apply Hb | apply Hma | apply Hmb ]; lia.
      + apply det_negb; [ exact Hx | apply Hma; lia ].
  Qed.
End det.

Lemma ch_code_firstn_S bs j :
  j < List.length bs ->
  ch_code (firstn (S j) bs) = ch_code (firstn j bs) + 2 ^ j * nth j bs 0.
Proof.
  revert bs. induction j as [ | j IH ]; intros [ | b bs ] Hj; cbn in Hj |- *; try lia.
  rewrite IH by lia. lia.
Qed.

Lemma ch_code_firstn_bound bs k :
  Forall (fun b => b <= 1) bs -> ch_code (firstn k bs) < 2 ^ k.
Proof.
  intros Hbs. revert k. induction Hbs as [ | b bs Hb Hbs IH ]; intros k.
  - rewrite firstn_nil. cbn. pose proof (Nat.pow_nonzero 2 k). lia.
  - destruct k as [ | k ]; cbn; [ lia | ]. specialize (IH k). lia.
Qed.

Lemma lex_spec ma mb k :
  List.length ma = 8 -> List.length mb = 8 -> k <= 8 ->
  Forall (fun m => m <= 1) ma -> Forall (fun m => m <= 1) mb ->
  (lex ma mb k = 0 <->
   ch_code (firstn k (ch_bits ma)) <= ch_code (firstn k (ch_bits mb))).
Proof.
  intros La Lb Hk Ha Hb. induction k as [ | j IH ].
  - cbn. lia.
  - assert (Hja : j < List.length (ch_bits ma)) by (unfold ch_bits; rewrite length_map; lia).
    assert (Hjb : j < List.length (ch_bits mb)) by (unfold ch_bits; rewrite length_map; lia).
    rewrite !ch_code_firstn_S by assumption.
    pose proof (ch_code_firstn_bound _ j (ch_bits_le ma)) as HA.
    pose proof (ch_code_firstn_bound _ j (ch_bits_le mb)) as HB.
    unfold ch_bits in *. rewrite !nth_indep with (d := 0) (d' := 1 - 0) by (rewrite length_map; lia).
    rewrite !map_nth.
    assert (Hx : nth j ma 0 <= 1) by (rewrite Forall_forall in Ha; apply Ha, nth_In; lia).
    assert (Hy : nth j mb 0 <= 1) by (rewrite Forall_forall in Hb; apply Hb, nth_In; lia).
    cbn [lex]. specialize (IH ltac:(lia)).
    set (A := ch_code (firstn j (map (fun m => 1 - m) ma))) in *.
    set (B := ch_code (firstn j (map (fun m => 1 - m) mb))) in *.
    set (P := 2 ^ j) in *.
    destruct (nth j ma 0) as [ | [ | ] ], (nth j mb 0) as [ | [ | ] ]; cbn; try lia.
Qed.

Section correct.
  Context `{Heap}.
  Variable bl asc : inductive.
  Variable Sigma : EAst.global_declarations.
  Variable inner_uci : Kernames.inductive -> list nat -> nat -> constr_impl.
  Variable inner_uei : Kernames.inductive -> list nat -> elim_impl.
  Variable inner_upi : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl.
  Variable backend : Type.
  Variable vbackend : EWcbvEvalNamed.value -> backend.
  Variable inv : world backend -> heap -> EWcbvEvalNamed.value ->
                 SemanticsSpec.value -> Prop.
  Variable wf_world : world backend -> heap -> Prop.
  Variable globals_ok : list (Ident.t * SemanticsSpec.value) -> Prop.

  Local Notation UCI := (ch_uci bl asc inner_uci).
  Local Notation UEI := (ch_uei bl asc inner_uei).
  Local Notation UPI := (ch_upi bl asc inner_upi).
  Local Notation CR := (cl_rel bl asc).
  Local Notation VR := (val_rel Sigma UCI UEI UPI backend vbackend inv CR).
  Local Notation WP := (wpres Sigma UCI UEI UPI backend vbackend inv CR).

  Hypothesis Hbl : lookup_constructor_args Sigma bl = Some [0; 0].
  Hypothesis Hasc : lookup_constructor_args Sigma asc = Some [8].
  Hypothesis Hne : bl <> asc.
  Hypothesis Hinv : forall W h i m args x, i = bl \/ i = asc ->
    inv W h (vConstruct i m args) x <-> ch_rep bl asc (vConstruct i m args) x.

  Lemma cl_rep_of_vr W h v x :
    VR W h v x -> (exists m a', v = vConstruct asc m a') -> ch_rep bl asc v x.
  Proof.
    intros Hr (m & a' & ->). inversion Hr; subst.
    apply (Hinv W h asc m a' x (or_intror eq_refl)).
    match goal with
    | Hg : forall W2 h2, wlek _ _ _ _ _ -> inv _ _ _ _ |- _ => apply Hg; apply wlek_refl
    end.
  Qed.

  Lemma cl_apply_func globals locals e1 e2 h0 h1 h2 h3 G x body x2 v :
    ~ (exists t', e1 = Malfunction.Mapply (t', [])) ->
    SemanticsSpec.eval globals locals h0 e1 h1 (Func (G, x, body)) ->
    SemanticsSpec.eval globals locals h1 e2 h2 x2 ->
    SemanticsSpec.eval globals (Malfunction.Ident.Map.add x x2 G) h2 body h3 v ->
    SemanticsSpec.eval globals locals h0 (Mapply_u e1 e2) h3 v.
  Proof.
    intros Hnn He1 He2 Hbody.
    destruct (Mapply_u_spec e1 e2) as [(fn & arg & E & Hu) | (E & Hu) ];
      [ exact Hnn | rewrite Hu | rewrite Hu ].
    - rewrite Mapply_spec; [ | destruct arg; cbn; congruence ].
      eapply Mapply_eval; [ rewrite <- E; exact He1 | exact He2 | exact Hbody ].
    - cbn. econstructor; [ exact He1 | exact He2 | exact Hbody ].
  Qed.

  Lemma cl_env_value W h :
    VR W h (vClos "a" (tLambda (nNamed "b") (le_body bl asc)) []) cl_native.
  Proof. eapply vr_custom; [ reflexivity | constructor ]. Qed.

  Lemma cl_constant_value v :
    EWcbvEvalNamed.eval Sigma [] (char_le_t bl asc) v ->
    v = vClos "a" (tLambda (nNamed "b") (le_body bl asc)) [].
  Proof. intros Hv. inversion Hv; subst. reflexivity. Qed.

  Lemma names_inv (l : list name) nms :
    Forall2 (fun x y => x = nNamed y) l nms -> l = map nNamed nms.
  Proof. induction 1; cbn; congruence. Qed.

  Lemma map_nNamed_inj l l' : map nNamed l = map nNamed l' -> l = l'.
  Proof.
    revert l'. induction l as [ | x l IH ]; intros [ | y l' ]; cbn; try discriminate; [ reflexivity | ].
    intros E. injection E as -> E. f_equal. now apply IH.
  Qed.

  Lemma case_names G ind discr res v nmsl body :
    EWcbvEvalNamed.eval Sigma G (tCase (ind, 0) discr [ (List.rev (map nNamed nmsl), body) ]) res ->
    (forall w, EWcbvEvalNamed.eval Sigma G discr w -> w = v) ->
    exists args, v = vConstruct ind 0 args /\
      inhabited (EWcbvEvalNamed.eval Sigma (EWcbvEvalNamed.add_multiple nmsl args G) body res).
  Proof.
    intros Hev Hdet.
    destruct (case_inv Sigma _ _ _ _ _ Hev) as (cc & args & br & nms & [Hd] & Hnth & Hl & Hnms & [Hbr]).
    apply Hdet in Hd. subst v.
    destruct cc as [ | cc ]; cbn in Hnth; [ | destruct cc; discriminate ].
    injection Hnth as Hbr0. subst br. cbn in Hnms, Hbr.
    apply names_inv in Hnms. rewrite <- map_rev in Hnms. apply map_nNamed_inj in Hnms.
    rewrite <- Hnms, rev_involutive in Hbr.
    exists args. split; [ reflexivity | constructor; exact Hbr ].
  Qed.

  Lemma cl_body_value va vb msa msb res :
    va = vConstruct asc 0 (map (fun m => vConstruct bl m []) msa) ->
    vb = vConstruct asc 0 (map (fun m => vConstruct bl m []) msb) ->
    List.length msa = 8 -> List.length msb = 8 ->
    Forall (fun m => m <= 1) msa -> Forall (fun m => m <= 1) msb ->
    EWcbvEvalNamed.eval Sigma (EWcbvEvalNamed.add "b" vb (EWcbvEvalNamed.add "a" va [])) (le_body bl asc) res ->
    res = vConstruct bl (lex msa msb 8) [].
  Proof.
    intros Hva Hvb La Lb Fa Fb Hev.
    unfold le_body in Hev.
    destruct (case_names _ _ _ _ va anames _ Hev
                (det_var Sigma (EWcbvEvalNamed.add "b" vb (EWcbvEvalNamed.add "a" va [])) "a" va eq_refl)) as (aargs & Ea & [Hev2]).
    rewrite Hva in Ea. injection Ea as <-.
    destruct msa as [ | a0 [ | a1 [ | a2 [ | a3 [ | a4 [ | a5 [ | a6 [ | a7 [ | ] ] ] ] ] ] ] ] ];
      cbn in La; try discriminate.
    destruct (case_names _ _ _ _ vb bnames _ Hev2
                (det_var Sigma (EWcbvEvalNamed.add_multiple anames
                                  (map (fun m => vConstruct bl m []) [a0; a1; a2; a3; a4; a5; a6; a7])
                                  (EWcbvEvalNamed.add "b" vb (EWcbvEvalNamed.add "a" va [])))
                   "b" vb eq_refl)) as (bargs & Eb & [Hev3]).
    rewrite Hvb in Eb. injection Eb as <-.
    destruct msb as [ | b0 [ | b1 [ | b2 [ | b3 [ | b4 [ | b5 [ | b6 [ | b7 [ | ] ] ] ] ] ] ] ] ];
      cbn in Lb; try discriminate.
    eapply (det_chain Sigma bl _ [a0; a1; a2; a3; a4; a5; a6; a7] [b0; b1; b2; b3; b4; b5; b6; b7] 8);
      [ | | | | exact Hev3 ].
    - intros j Hj. do 8 (destruct j as [ | j ]; [ reflexivity | ]). lia.
    - intros j Hj. do 8 (destruct j as [ | j ]; [ reflexivity | ]). lia.
    - intros j Hj. rewrite Forall_forall in Fa. apply Fa, nth_In. cbn. lia.
    - intros j Hj. rewrite Forall_forall in Fb. apply Fb, nth_In. cbn. lia.
  Qed.

  Lemma cl_cmp_eval globals ca cb (h : heap) :
    SemanticsSpec.eval globals
      (Malfunction.Ident.Map.add "$b" (hl_int cb)
         (Malfunction.Ident.Map.add "$a" (hl_int ca) empty_locals)) h cl_cmp h
      (value_Int (Int, if Nat.leb ca cb then 1%Z else 0%Z)).
  Proof.
    eassert (Hev : SemanticsSpec.eval globals
                     (Malfunction.Ident.Map.add "$b" (hl_int cb)
                        (Malfunction.Ident.Map.add "$a" (hl_int ca) empty_locals)) h cl_cmp h _).
    { unfold cl_cmp. eapply eval_numop2.
      - eapply (hl_var_eval globals _ _ _ (hl_int ca)).
        rewrite hl_find_add_other by discriminate. apply hl_find_add_same.
      - eapply (hl_var_eval globals _ _ _ (hl_int cb)). apply hl_find_add_same. }
    revert Hev. unfold hl_int. cbv beta iota delta [as_ty inttype_eqb binary_comparison_eqb comparison_eqb negb].
    destruct (Nat.leb_spec ca cb) as [Hle | Hgt].
    - destruct (Z.compare_spec (Z.of_nat ca) (Z.of_nat cb)); try lia; exact (fun x => x).
    - replace (Z.compare (Z.of_nat ca) (Z.of_nat cb)) with Datatypes.Gt
        by (symmetry; apply Z.compare_gt_iff; lia).
      exact (fun x => x).
  Qed.

  Theorem char_le_custom_apply :
    forall globals locals e1 e2 h0 h1 h2 W2 na b env x v2 x2 res,
      globals_ok globals ->
      CR (vClos na b env) x ->
      ~ (exists t', e1 = Malfunction.Mapply (t', [])) ->
      SemanticsSpec.eval globals locals h0 e1 h1 x ->
      SemanticsSpec.eval globals locals h1 e2 h2 x2 ->
      wf_world W2 h2 ->
      VR W2 h2 v2 x2 ->
      wf_value Sigma v2 ->
      EWcbvEvalNamed.eval Sigma (EWcbvEvalNamed.add na v2 env) b res ->
      exists W3 h3 y,
        SemanticsSpec.eval globals locals h0 (Mapply_u e1 e2) h3 y /\
        WP W2 h2 W3 h3 /\ wf_world W3 h3 /\ VR W3 h3 res y.
  Proof.
    intros globals locals e1 e2 h0 h1 h2 W2 na b env x v2 x2 res
           Hgo Hcr Hnn He1 He2 Hww Hrel Hwf Hres.
    inversion Hcr as [ | va xa Hva ]; subst.
    - inversion Hres; subst.
      exists W2, h2, (Func (Malfunction.Ident.Map.add "$a" x2 empty_locals, "$b", cl_cmp)).
      split; [ | split; [ apply wpres_refl | split; [ exact Hww | ] ] ].
      + eapply cl_apply_func; [ exact Hnn | exact He1 | exact He2 | ].
        eapply eval_lambda_sing.
      + eapply vr_custom; [ reflexivity | ].
        constructor. eapply cl_rep_of_vr. exact Hrel.
    - pose proof Hres as Hres0. unfold le_body in Hres0.
      destruct (case_names _ _ _ _ va anames _ Hres0
                  (det_var Sigma (EWcbvEvalNamed.add "b" v2 (EWcbvEvalNamed.add "a" va [])) "a" va eq_refl))
        as (aargs & Ea & [Hev2]).
      destruct (Hva ltac:(eauto)) as [ | msa La Fa ].
      { exfalso. inversion Ea; subst. congruence. }
      injection Ea as Eargs. subst aargs.
      destruct (case_names _ _ _ _ v2 bnames _ Hev2
                  (det_var Sigma (EWcbvEvalNamed.add_multiple anames
                                    (map (fun m => vConstruct bl m []) msa)
                                    (EWcbvEvalNamed.add "b" v2
                                       (EWcbvEvalNamed.add "a" (vConstruct asc 0 (map (fun m => vConstruct bl m []) msa)) [])))
                     "b" v2 ltac:(clear - La;
                                  destruct msa as [ | ? [ | ? [ | ? [ | ? [ | ? [ | ? [ | ? [ | ? [ | ? ? ] ] ] ] ] ] ] ] ];
                                  cbn in La; try discriminate; reflexivity)))
        as (bargs & Eb & _).
      destruct (cl_rep_of_vr _ _ _ _ Hrel ltac:(eauto)) as [ | msb Lb Fb ].
      { exfalso. injection Eb as E _ _. exact (Hne E). }
      pose proof (cl_body_value _ _ msa msb res eq_refl eq_refl La Lb Fa Fb Hres) as ->.
      assert (Hl : lex msa msb 8 <= 1).
      { clear. generalize 8 as k. induction k; cbn; [ lia | ].
        destruct (Nat.eqb _ _); lia. }
      exists W2, h2, (hl_int (1 - lex msa msb 8)).
      split; [ | split; [ apply wpres_refl | split; [ exact Hww | ] ] ].
      + eapply cl_apply_func; [ exact Hnn | exact He1 | exact He2 | ].
        eassert (Hc := cl_cmp_eval globals (ch_code (ch_bits msa)) (ch_code (ch_bits msb)) h2).
        revert Hc.
        replace (if Nat.leb (ch_code (ch_bits msa)) (ch_code (ch_bits msb)) then 1%Z else 0%Z)
          with (Z.of_nat (1 - lex msa msb 8)).
        * exact (fun x => x).
        * pose proof (lex_spec msa msb 8 La Lb ltac:(lia) Fa Fb) as Hs.
          assert (Hlen : forall ms, List.length ms = 8 -> firstn 8 (ch_bits ms) = ch_bits ms)
            by (intros ms Hm; apply firstn_all2; unfold ch_bits; rewrite length_map; lia).
          rewrite !Hlen in Hs by assumption.
          destruct (Nat.leb_spec (ch_code (ch_bits msa)) (ch_code (ch_bits msb))) as [Hle | Hgt].
          -- rewrite (proj2 Hs Hle). reflexivity.
          -- destruct (lex msa msb 8) as [ | [ | k ] ] eqn:El.
             ++ exfalso. pose proof (proj1 Hs eq_refl). lia.
             ++ reflexivity.
             ++ exfalso. clear - Hl. lia.
      + eapply (ch_bool_vr bl asc Sigma inner_uci inner_uei inner_upi backend vbackend inv);
          [ exact Hbl | exact Hinv | exact Hl ].
  Qed.

End correct.

Section global.
  Context `{Heap}.
  Variable bl asc : inductive.
  Variable Sigma : EAst.global_declarations.
  Variable inner_uci : Kernames.inductive -> list nat -> nat -> constr_impl.
  Variable inner_uei : Kernames.inductive -> list nat -> elim_impl.
  Variable inner_upi : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl.
  Variable backend : Type.
  Variable vbackend : EWcbvEvalNamed.value -> backend.
  Variable inv : world backend -> heap -> EWcbvEvalNamed.value ->
                 SemanticsSpec.value -> Prop.

  Theorem char_le_global W h (kn : kername) decl v :
    EGlobalEnv.declared_constant Sigma kn decl ->
    EAst.cst_body decl = Some (char_le_t bl asc) ->
    EWcbvEvalNamed.eval Sigma [] (char_le_t bl asc) v ->
    val_rel Sigma (ch_uci bl asc inner_uci) (ch_uei bl asc inner_uei) (ch_upi bl asc inner_upi)
      backend vbackend inv (cl_rel bl asc) W h v cl_native.
  Proof.
    intros _ _ Hv. inversion Hv; subst. eapply vr_custom; [ reflexivity | constructor ].
  Qed.
End global.
