From MetaRocq.Utils Require Import utils.
From Stdlib Require Import List String Lia.
Import ListNotations.
Local Open Scope string_scope.
From Malfunction Require Import Mcase.
From MetaRocq.Utils Require Import ReflectEq bytestring MRList.
From MetaRocq Require Import EWcbvEvalNamed.

From Malfunction Require Import Compile SemanticsSpec utils_array.

From Equations Require Import Equations.
From Stdlib Require Import FunctionalExtensionality.
From Malfunction Require Import CompileDefault CompileCorrect.

Opaque Malfunction.Int63.wB PArray.max_length.


Fixpoint compile_value `{Heap} (Σ : EAst.global_declarations) (s : EWcbvEvalNamed.value) : SemanticsSpec.value :=
  match s with
  | vClos na b env => Func ((fun x => match lookup (map (fun '(x,v) => (mangle x, compile_value Σ v)) env) x with Some v => v | None => fail "notfound" end), mangle na, compile Σ uci uei upi b)
  | vConstruct i m [] =>
      match lookup_constructor_args Σ i with
      | Some num_args => let num_args_until_m := firstn m num_args in
                        let index := #| filter (fun x => match x with 0 => true | _ => false end) num_args_until_m| in
                        SemanticsSpec.value_Int (Malfunction.Int, BinInt.Z.of_nat index)
      | None => fail "inductive not found"
      end
  | vConstruct i m args =>
      match lookup_constructor_args Σ i with
      | Some num_args => let num_args_until_m := firstn m num_args in
                        let index := #| filter (fun x => match x with 0 => false | _ => true end) num_args_until_m| in
                        Block (int_of_nat index, map (compile_value Σ) args)
      | None => fail "inductive not found"
      end
  | vRecClos mfix idx env =>
       RClos ((fun x => match lookup (map (fun '(x,v) => (mangle x, compile_value Σ v)) env) x with Some v => v | None => fail "notfound" end),
              (map (fun p => mangle (fst p)) mfix),
              map (fun '(_, b) =>
                match b with
                | EAst.tLambda na bd => RFunc (mangle (BasicAst.string_of_name na), compile Σ uci uei upi bd)
                | _ => Bad_recursive_value
                end
              ) mfix,
              idx)
  | vPrim v => to_primitive v
  | vLazy t l => fail "lazy not supported"
  end.

(* [add_self_lookup] and the legacy [compile_correct] used to live here.
   Both are gone: nothing referenced them any more -- [PipelineCorrect.v] and
   [Firstorder.v] go through [compile_correct_wf] below -- and [compile_correct]
   was the sole user of [unsupported_lazy] and [unsupported_force], which are
   therefore gone too. *)

Axiom unsupported_strings : forall `{Heap} Σ Σ' Γ Γ_ h a p',
  EWcbvEval.eval_primitive (EWcbvEvalNamed.eval Σ Γ) (Primitive.primString; EPrimitive.primStringModel a) p' ->
  eval Σ' Γ_ h (compile Σ uci uei upi (EAst.tPrim (Primitive.primString; EPrimitive.primStringModel a))) h (to_primitive p').

Axiom unsupported_arrays : forall `{Heap} Σ Σ' Γ Γ_ h a p',
  EWcbvEval.eval_primitive (EWcbvEvalNamed.eval Σ Γ) (Primitive.primArray; EPrimitive.primArrayModel a) p' ->
  eval Σ' Γ_ h (compile Σ uci uei upi (EAst.tPrim (Primitive.primArray; EPrimitive.primArrayModel a))) h (to_primitive p').

Definition malfunction_env_prop `{Heap} Σ Σ' :=
  forall c decl body v, EGlobalEnv.declared_constant Σ c decl -> EAst.cst_body decl = Some body -> EWcbvEvalNamed.eval Σ [] body v -> In ((Kernames.string_of_kername c), compile_value Σ v) Σ'.


Lemma force_lambda_id Σ t :
  EAst.isLambda t ->
  force_lambda (compile Σ uci uei upi t) = compile Σ uci uei upi t.
Proof.
  intros H.
  destruct t; cbn in H; try congruence.
  simp compile. reflexivity.
Qed.

Lemma compile_wellformed Γ n s t (Σ : EAst.global_declarations) :
    (forall i args, lookup_constructor_args Σ i = Some args ->
            blocks_until (List.length args) args < 200) ->
  EWellformed.wellformed (efl := extraction_env_flags_mlf) Σ n t ->
  represents Γ [] s t ->
  wellformed (map fst (compile_env uci uei upi Σ)) (map mangle Γ) (compile Σ uci uei upi s).
Proof.
  intros Hglob Hwf Hrep. revert n Hwf.
  remember [] as E. revert HeqE.
  eapply @represents_ind with (e := E) (l := Γ) (t := s) (t0 := t) (P0 := fun _ _ _ => True); intros; simp compile;
    cbn [EWellformed.wellformed] in *;
    subst; try now tauto.
  - cbn. eapply nth_error_In in e. destruct in_dec as [ | Hni ]; [ eauto | ].
    exfalso. apply Hni. now apply in_map.
  - cbn in e. congruence.
  - cbn. rtoProp. repeat split; eauto.
  - unfold Mapply_u. destruct (compile Σ uci uei upi b0); cbn; rtoProp; try split; eauto.
  - unfold Mapply_u. destruct (compile Σ uci uei upi s0); cbn; rtoProp; try split; eauto.
    destruct p; cbn. rtoProp; repeat split; eauto.
    + destruct l; cbn; split; eauto.
    + cbn in H. pose proof (H eq_refl _ H3). rtoProp. eauto.
    + rewrite forallb_app. cbn; rtoProp; repeat split; eauto.
      cbn in H. unshelve epose proof (H eq_refl _ _). 2: eauto.
      rtoProp. eauto.
  - cbn. rtoProp. cbn in *.
    destruct EGlobalEnv.lookup_env as [ [] | ] eqn: Eq; try congruence.
    eapply lookup_env_In with (d := (c, _)) in Eq.
    destruct in_dec; eauto.
    exfalso. eapply n0.
    clear - Eq. induction Σ; cbn in *. 1: eauto.
    destruct Eq.
    + subst. cbn. eauto.
    + destruct a. destruct g. cbn. right. eauto. eauto.
  - destruct args; simp compile.
    + rtoProp. unfold EGlobalEnv.lookup_constructor_pars_args, lookup_constructor_args, EGlobalEnv.lookup_constructor in *.
      cbn -[EGlobalEnv.lookup_inductive] in *.
      destruct EGlobalEnv.lookup_inductive as [ [] | ]; unfold uci; cbn; eauto.
    + rtoProp. unfold EGlobalEnv.lookup_constructor_pars_args, lookup_constructor_args, EGlobalEnv.lookup_constructor in *.
      cbn -[EGlobalEnv.lookup_inductive] in *.
      destruct EGlobalEnv.lookup_inductive as [ [] | ] eqn:EE; rewrite ?MRList.map_InP_spec; unfold uci; cbn; eauto.
      rtoProp. repeat split.
      * eapply Nat.leb_le.
        enough ( blocks_until i (map EAst.cstr_nargs (EAst.ind_ctors o)) <= 199).
        rewrite int_to_of_nat; eauto.
        transitivity  (Z.of_nat 200).
        eapply inj_lt.  lia.
        eapply wB_200.
        epose proof (Hglob _ _) as H3.
        erewrite EE in H3.
        specialize (H3 eq_refl).
        revert H3. len.
        destruct nth_error eqn:EEE; inversion H1.
        eapply nth_error_Some_length in EEE.
        unfold blocks_until.
        intros HF.
        match type of HF with
        | ?l < _ => match goal with
                   | [ |- ?r <= _ ] => enough (r <= l)
                   end
        end. lia.
        eapply filter_first_lt. lia.
      * depelim a. cbn in H2. rtoProp. destruct IH as [IH0 IH]. eapply IH0; eauto.
      * depelim a.  cbn in H2. rtoProp.
        eapply All_forallb.  rewrite ?map_InP_spec in *. clear - a IH H3.
        induction a; cbn. 1: constructor.
        cbn in H3. rtoProp. econstructor. eapply IH; eauto.
        eapply IHa; eauto.  cbn. split; eauto.
        intros. eapply IH; eauto.
        cbn in IH. eapply IH.
  - rtoProp. destruct brs.
    + now simp compile.
    + simp compile.
      unfold EGlobalEnv.lookup_constructor_pars_args, lookup_constructor_args, EGlobalEnv.lookup_constructor in *.
      revert H1. unfold EWellformed.wf_brs. destruct EGlobalEnv.lookup_inductive as [ [] | ]; cbn -[forallb mapi mapi_rec rev_map map map_InP In Mapply_ Mlambda_ uei]; eauto. rewrite uei_eq. unfold Mcase. cbn [wellformed wellformed_binding]. rtoProp.
      set (brs_ := p :: brs) in *. repeat split.
      * cbn [forallb wellformed_binding]. rewrite Bool.andb_true_r. eauto.
      * clearbody brs_. clear p brs. rewrite ?map_InP_spec. eapply H in H3; eauto. clear - a IH H2 H3. unfold mapi. generalize 0 at 1, 0 at 1.
        induction a.
        -- cbn; eauto.
        -- cbn -[Mapply_ Mlambda_]. intros. rtoProp. split.
           2:{ eapply IHa. eapply IH.  cbn in H2. rtoProp. eauto. }
           eapply wellformed_Mapply_.
           ++ cbn in IH.
              destruct r as (nms & Hnms & whatever).
              eapply wellformed_Mlambda_.
              cbn in *.
              assert (nms = map (fun nm : BasicAst.name => BasicAst.string_of_name nm) x.1).
              { clear - Hnms. induction Hnms; cbn; f_equal. subst. cbn. reflexivity. eauto. }
              subst. eapply wellformed_subset.
              2:{ eapply IH; eauto. rtoProp. eapply H. }
              rewrite rev_map_spec, map_app, map_map.
              intros ? [Ha | Ha] % in_app_iff; eapply in_app_iff;
                [ left; now rewrite <- in_rev | right; now right ].
           ++ clear - H3. destruct x. clear - H3.
              revert H3 n1.
              induction l using rev_ind; intros.
              econstructor.
              rewrite rev_map_spec in *. cbn. rewrite map_app, rev_app_distr. cbn.
              rtoProp. split. eauto. eauto.
  - cbn [wellformed].
    rtoProp. repeat split.
    + cbn. rewrite ?map_InP_spec. rewrite map_map. rtoProp; split; auto.
      eapply All_forallb. eapply (@All_impl _ (fun '(_, t1) => (wellformed _ (List.rev (map (fun x : EAst.def EAst.term => (mangle (BasicAst.string_of_name (EAst.dname x)), compile Σ uci uei upi (EAst.dbody x)).1) mfix) ++ map mangle Γ0)%list t1))).
      2:{ intros. destruct x. exact X. }
      eapply All_map. cbn.
      assert (nms = (map (fun x0 : EAst.def EAst.term => BasicAst.string_of_name (EAst.dname x0)) mfix)) as ->.
      { clear - a. induction a; cbn; f_equal; eauto.
        destruct x; cbn in *. subst. reflexivity.
      } clear a.
      revert IH.
      unfold EWellformed.wf_fix_gen in H0. cbn in *. rtoProp. clear H0.
      assert (List.length mfix' = List.length mfix) as Hlen.
      { clear - a0. eapply EPrimitive.All2_Set_All2 in a0.
        eapply All2_length in a0 as Hlen. lia.
      }
      rewrite Hlen in H2. revert H2.
      generalize mfix at 1 5 6. revert H1. clear.
      induction a0; intros.
      -- econstructor.
      -- cbn in *. rtoProp. econstructor.
         ++ rewrite force_lambda_id.
            rewrite <- (map_map (fun d : EAst.def EAst.term =>
                                   BasicAst.string_of_name (EAst.dname d)) mangle),
                    <- map_rev, <- map_app.
            eapply IH; eauto.
            destruct (EAst.dbody y); inversion H1.
            invs r; cbn.
            inversion H4. auto.
         ++ eapply IHa0; eauto. eapply IH.
    + cbn -[in_dec]. unfold EWellformed.wf_fix_gen in H0.
      rtoProp. eapply Nat.ltb_lt in H0.
      rewrite ?map_InP_spec. rewrite map_map.
      rewrite app_nil_r. destruct in_dec; eauto. exfalso. eapply n0. clear n0.
      rewrite in_app_iff. left.
      assert (List.length mfix' = List.length mfix) as Hlen.
      { clear IH. eapply EPrimitive.All2_Set_All2 in a0.
        eapply All2_length in a0 as Hlen. lia.
      }
      rewrite Hlen in H0.
      eapply nth_error_Some in H0.
      destruct nth_error eqn:Eq; try congruence.
      erewrite nth_error_nth.
      2:{ rewrite nth_error_map, Eq. cbn.
          reflexivity. }
      cbn. eapply nth_error_In in Eq.
      eapply in_map_iff; eexists; split; eauto.
  - depelim X; eauto. subst a0.
    now simp compile; cbn in Hwf |- *.
Qed.

Lemma compile_extends Γ n s t (Σ Σ' : EAst.global_declarations) :
  EWellformed.wellformed (efl := extraction_env_flags_mlf) Σ n t ->
  represents Γ [] s t ->
  EGlobalEnv.extends Σ Σ' ->
  compile Σ uci uei upi s = compile Σ' uci uei upi s.
Proof.
  intros Hwf Hrep. revert n Hwf.
  remember [] as E. revert HeqE.
  eapply @represents_ind with (e := E) (l := Γ) (t := s) (t0 := t) (P0 := fun _ _ _ => True); intros; simp compile;
    cbn [EWellformed.wellformed] in *;
    subst; try now tauto; cbn.
  - cbn. eapply andb_and in Hwf as [? ?]. repeat (f_equal; eauto).
  - cbn. eapply andb_and in Hwf as [Hwf ?]. eapply andb_and in Hwf as [? ?].
    repeat (eauto;f_equal).
  - eapply andb_and in Hwf as [Hwf ?]. eapply andb_and in Hwf as [? ?].
    erewrite H0, H; eauto.
  - destruct args; cbn.
    + repeat erewrite compile_equation_9. unfold lookup_constructor_args.
      destruct ind. cbn. specialize (H inductive_mind).
      repeat eapply andb_and in Hwf as [Hwf ?]. cbn in H1.
      destruct (EGlobalEnv.lookup_env Σ inductive_mind); [| inversion H1].
      rewrite (H _ eq_refl). now destruct g.
    + repeat erewrite compile_equation_10. unfold lookup_constructor_args.
      set (t0 :: args) in *. clearbody l.
      destruct ind. cbn. pose proof (Hext := H). specialize (H inductive_mind).
      repeat eapply andb_and in Hwf as [Hwf ?]. cbn in H0, H1.
      destruct (EGlobalEnv.lookup_env Σ inductive_mind); [| inversion H1].
      rewrite (H _ eq_refl). destruct g; eauto. destruct nth_error; eauto.
      eapply andb_and in H0 as [H0 ?].
      f_equal. clear H0. induction a; cbn in *; eauto. destruct IH.
      repeat eapply andb_and in H2 as [H2 ?].
      f_equal; eauto.
  - destruct brs.
    + repeat rewrite compile_equation_11; eauto.
    + repeat rewrite compile_equation_12; eauto.
      unfold lookup_constructor_args.
      set (p :: brs) in *. clearbody l.
      destruct ind, i. cbn. pose proof (Hext := H0). specialize (H0 inductive_mind).
      repeat eapply andb_and in Hwf as [Hwf ?].
      repeat eapply andb_and in H1 as [H1 ?].
      set (ind := {| Kernames.inductive_mind := _ |}) in H1.
      assert (EWellformed.isSome (EGlobalEnv.lookup_inductive Σ ind)). revert H1.
      unfold EWellformed.wf_brs. destruct EGlobalEnv.lookup_inductive; eauto.
      clear H1; rename H4 into H1. cbn in H1.
      destruct (EGlobalEnv.lookup_env Σ inductive_mind); [| inversion H1].
      rewrite (H0 _ eq_refl). destruct g; eauto. destruct nth_error; eauto.
      repeat eapply andb_and in H1 as [H1 ?].
      f_equal. f_equal.
      { do 3 f_equal; eauto. }
      f_equal. f_equal. f_equal.
      rewrite !MRList.map_InP_spec.
      induction a; cbn in *; eauto. destruct IH.
      repeat eapply andb_and in H2 as [H2 ?]. inversion Heq.
      f_equal;
        [ now rewrite (e eq_refl _ ltac:(eassumption) ltac:(eassumption))
        | eapply IHa; eauto ].
  - repeat eapply andb_and in Hwf as [Hwf ?]. unfold EWellformed.wf_fix_gen in H0. clear Hwf.
    repeat eapply andb_and in H0 as [H0 ?]. clear H0.
    clear H1 a Hbodies. do 4 f_equal.
    + revert n H2. induction a0; eauto; intros. cbn.
      destruct IH. inversion H2.
      repeat eapply andb_and in H1 as [H1 ?].
      f_equal; eauto. f_equal. f_equal; eauto. unshelve eapply (IHa0 _ (S n)); eauto.
      replace (#|l'| + S n) with (S (#|l'| + n)) by lia.  eauto.
    + revert idx n H2. induction a0; intros. cbn. eauto.
      destruct IH. inversion H2.
      repeat eapply andb_and in H1 as [H1 ?]. destruct idx; cbn.
      f_equal; eauto. f_equal; eauto. unshelve eapply (IHa0 _ _ (S n)); eauto.
      replace (#|l'| + S n) with (S (#|l'| + n)) by lia. eauto.
  - destruct p as [? []]; simp compile; eauto.
    depelim X. specialize (e eq_refl). now cbn in Hwf.
    (*f_equal. f_equal. rewrite !map_InP_spec; cbn.
    subst a' a1; cbn in *. apply andb_and in Hwf as []. cbn in *. f_equal; eauto.
    f_equal. eapply e; tea.*)
  - f_equal; rtoProp; intuition eauto.
  - f_equal; rtoProp; intuition eauto.
Qed.

Lemma compile_app_not_nil Σ t : ~ (exists t', compile Σ uci uei upi t = Malfunction.Mapply (t', [])).
Proof.
  induction t; intros [t' Ht']; try solve [inversion Ht'].
  - erewrite compile_equation_7 in Ht'. destruct (compile _ uci uei upi t1); cbn in Ht' ; inversion Ht'.
    destruct p; inversion Ht'. destruct l; inversion H2.
  - destruct args.
    + erewrite compile_equation_9 in Ht'. destruct lookup_constructor_args; inversion Ht'.
    + erewrite compile_equation_10 in Ht'. destruct lookup_constructor_args; inversion Ht'.
  - destruct brs.
    + erewrite compile_equation_11 in Ht'. destruct lookup_constructor_args; inversion Ht'.
    + erewrite compile_equation_12 in Ht'. destruct lookup_constructor_args; inversion Ht'.
  - destruct p. erewrite compile_equation_13 in Ht'. unfold compile_unfold_clause_11 in Ht'.
    destruct lookup_record_projs; inversion Ht'.
  - destruct prim as [? []]; simp compile in Ht'; congruence.
Qed.


Local Open Scope bs.

Arguments SemanticsSpec.eval {_ _}.

(* The default representation only ever allocates, so there is a single backend
   and the world carries no information. *)
Definition dbackend : Type := unit.
Definition dvbackend : EWcbvEvalNamed.value -> dbackend := fun _ => tt.

(* First-order values: no closure anywhere inside.  The default backend's
   exact-value claim is conditional on this now.  It has to be: [vr_clos] is
   observational, so a closure's target representation is no longer pinned --
   and it cannot be, because a closure built under the scrutinee binder carries
   [add discr_ident xd G] where one built outside carries [G].  The two behave
   identically on every name the body can mention, but they are different maps,
   and [compile_value] can only name one of them. *)
Inductive no_clos_deep : EWcbvEvalNamed.value -> Prop :=
| ncd_construct i m args :
    Forall no_clos_deep args -> no_clos_deep (vConstruct i m args)
| ncd_prim p : no_clos_deep (vPrim p).

Definition dinv `{Heap} (Sigma : EAst.global_declarations)
  : world dbackend -> heap -> EWcbvEvalNamed.value -> SemanticsSpec.value -> Prop :=
  fun _ _ v x => no_clos_deep v -> x = compile_value Sigma v.

(* The default backend allocates nothing and mutates nothing, so its global
   invariant is trivial.  A backend like hash-consing puts its table
   well-formedness here. *)
Definition dwf_world `{Heap} : world dbackend -> heap -> Prop := fun _ _ => True.

(* The default backend demands nothing of the global environment. *)
Definition dglobals_ok `{Heap} :
  list (Malfunction.Ident.t * SemanticsSpec.value) -> Prop := fun _ => True.

Notation dval_rel Sigma := (val_rel Sigma uci uei upi dbackend dvbackend (dinv Sigma)).

Lemma val_rel_compile_value `{Heap} Sigma :
  forall v, wf_value Sigma v -> no_clos_deep v ->
  forall W h x, dval_rel Sigma W h v x -> x = compile_value Sigma v.
Proof.
  intros v Hwf Hnc W h x Hr.
  destruct v; inversion Hnc; subst.
  - exact (val_rel_open Sigma uci uei upi dbackend dvbackend (dinv Sigma)
             W h _ x Hr _ _ _ eq_refl Hnc).
  - inversion Hr; subst; reflexivity.
Qed.

Lemma val_rel_compile_value_list `{Heap} Sigma W h args xs :
  Forall2 (dval_rel Sigma W h) args xs ->
  Forall (wf_value Sigma) args ->
  Forall no_clos_deep args ->
  xs = map (compile_value Sigma) args.
Proof.
  induction 1; cbn; intros Hw Hnc; [ reflexivity | ].
  inversion Hw; inversion Hnc; subst. f_equal;
    [ eapply val_rel_compile_value; eassumption | now apply IHForall2 ].
Qed.


Lemma uci_wf_default i num_args m es t' :
  uci i num_args m es <> Malfunction.Mapply (t', []).
Proof. unfold uci. destruct es; congruence. Qed.

Lemma uei_wf_default i num_args discr brs t' :
  uei i num_args discr brs <> Malfunction.Mapply (t', []).
Proof. unfold uei, Mcase. congruence. Qed.

Lemma upi_wf_default i args n bod t' :
  upi i args n bod <> Malfunction.Mapply (t', []).
Proof. unfold upi. congruence. Qed.

Lemma Forall2_acc_pure `{Heap} globals locals h es xs :
  Forall2 (fun e x => SemanticsSpec.eval globals locals h e h x) es xs ->
  Forall2_acc (SemanticsSpec.eval globals locals) h es h xs.
Proof. induction 1; econstructor; eauto. Qed.

Lemma wB_nonneg : (BinNums.Z0 <= Malfunction.Int63.wB)%Z.
Proof. lazy. discriminate. Qed.

Lemma lt_wB_of_nat n :
  n < BinInt.Z.to_nat Malfunction.Int63.wB ->
  (BinInt.Z.of_nat n < Malfunction.Int63.wB)%Z.
Proof.
  intros Hn.
  rewrite <- (Z2Nat.id Malfunction.Int63.wB) by apply wB_nonneg.
  now apply inj_lt.
Qed.

Ltac abs_wB :=
  let e := fresh "wBn" in
  set (e := BinInt.Z.to_nat Malfunction.Int63.wB) in *; clearbody e.

Lemma nonblocks_until_le m na : nonblocks_until m na <= List.length na.
Proof.
  unfold nonblocks_until.
  etransitivity; [ eapply filter_length | now rewrite length_firstn; lia ].
Qed.

Lemma blocks_until_le m na : blocks_until m na <= List.length na.
Proof.
  unfold blocks_until.
  etransitivity; [ eapply filter_length | now rewrite length_firstn; lia ].
Qed.

(* [dbackend] is [unit], so every value is owned by the single backend [tt]
   and [wlek tt] already gives back everything [wpres] asks for. *)
Definition dbackend_dec : forall k1 k2 : dbackend, {k1 = k2} + {k1 <> k2}.
Proof. intros [] []. now left. Defined.

Lemma dwpres_of_wlek `{Heap} Sigma W h W' h' :
  wlek tt W h W' h' ->
  wpres Sigma uci uei upi dbackend dvbackend (dinv Sigma) W h W' h'.
Proof.
  intros Hw. eapply wpres_step with (k := tt).
  - exact dbackend_dec.
  - exact (proj1 Hw).
  - intros k0 Hne. destruct k0. congruence.
  - intros i m args x _ Hinv W2 h2 H2. apply Hinv. eapply wlek_trans; eassumption.
  - intros i num_args m args x _ Hhit W2 h2 H2. apply Hhit. eapply wlek_trans; eassumption.
Qed.

Lemma default_val_rel_constr `{Heap} Sigma i num_args m args xs W h :
  lookup_constructor_args Sigma i = Some num_args ->
  List.length num_args < BinInt.Z.to_nat Malfunction.Int63.wB ->
  List.length args < int_to_nat PArray.max_length ->
  Forall2 (dval_rel Sigma W h) args xs ->
  Forall (wf_value Sigma) args ->
  dval_rel Sigma W h (vConstruct i m args)
    (match xs with
     | [] => SemanticsSpec.value_Int (Malfunction.Int, BinInt.Z.of_nat (nonblocks_until m num_args))
     | _ :: _ => SemanticsSpec.Block (int_of_nat (blocks_until m num_args), xs)
     end).
Proof.
  intros Hlk Hwb Hml Hrel Hwfargs.
  pose proof (Forall2_length Hrel) as Hlens.
  destruct args as [ | v0 args' ].
  - destruct xs as [ | ? ? ]; [ | simpl in Hlens; discriminate ].
    econstructor;
      [ eassumption
      | intros W'' h'' Hii Hnc; unfold nonblocks_until; cbn [compile_value];
        rewrite Hlk; reflexivity
      | ].
    intros W' h' Hi globals' locals' discr brs nms br Hdiscr Hbr Hnms Hdup Hna Hwb' Hml'.
    destruct nms as [ | ? ? ]; [ | simpl in Hnms; discriminate ].
    exists []. split; [ econstructor | split; [ reflexivity | ] ].
    intros h'' v Hbody. rewrite uei_eq.
    eapply eval_case_int with (i := m) (br := br);
      [ exact (Hdiscr h') | exact Hwb | exact Hna | exact Hbr | exact Hbody ].
  - destruct xs as [ | x0 xs' ]; [ simpl in Hlens; discriminate | ].
    econstructor;
      [ eassumption
      | intros W'' h'' Hii Hnc; unfold blocks_until; cbn [compile_value];
        rewrite Hlk;
        inversion Hnc as [ ? ? ? Hall | ]; subst;
        rewrite <- (val_rel_compile_value_list Sigma W h _ _ Hrel Hwfargs Hall);
        reflexivity
      | ].
    intros W' h' Hi globals' locals' discr brs nms br Hdiscr Hbr Hnms Hdup Hna Hwb' Hml'.
    exists (x0 :: xs'). split; [ | split ].
    + eapply Forall2_val_rel_wpres; [ apply dwpres_of_wlek; exact Hi | exact Hrel ].
    + now rewrite <- Hlens.
    + intros h'' v Hbody.
      assert (Hne : nms <> []) by (destruct nms; [ simpl in Hnms; discriminate | congruence ]).
      rewrite uei_eq.
      eapply eval_case_block with (nms := nms) (br := br) (args := x0 :: xs');
        [ exact (Hdiscr h') | exact Hne | exact Hwb | | | exact Hbr | exact Hdup | | exact Hbody ].
      * rewrite <- Hlens. exact Hml.
      * rewrite Hnms. exact Hna.
      * rewrite Hnms. now symmetry.
Qed.

Lemma uci_correct_default `{Heap} Sigma :
  forall globals locals i num_args m args es W h Wn hn xs cn,
    dglobals_ok globals ->
    lookup_constructor_args Sigma i = Some num_args ->
    nth_error num_args m = Some cn ->
    (List.length args <= cn)%nat ->
    (* full application; the default representation does not need it *)
    nth_error num_args m = Some (List.length args) ->
    List.length num_args < BinInt.Z.to_nat Malfunction.Int63.wB ->
    List.length args < int_to_nat PArray.max_length ->
    Forall2_acc (SemanticsSpec.eval globals locals) h es hn xs ->
    wpres Sigma uci uei upi dbackend dvbackend (dinv Sigma) W h Wn hn ->
    dwf_world Wn hn ->
    Forall2 (dval_rel Sigma Wn hn) args xs ->
    Forall (wf_value Sigma) args ->
    exists W' h' x,
      SemanticsSpec.eval globals locals h (uci i num_args m es) h' x /\
      wpres Sigma uci uei upi dbackend dvbackend (dinv Sigma) Wn hn W' h' /\
      dwf_world W' h' /\
      dval_rel Sigma W' h' (vConstruct i m args) x.
Proof.
  intros globals locals i num_args m args es W h Wn hn xs cn
    Hgo Hlk Hcn Hcnle Hfull Hwb Hml Hes Hp Hww Hrel Hwfargs.
  pose proof (Forall2_length Hrel) as Hlens.
  pose proof (default_val_rel_constr Sigma i num_args m args xs Wn hn
                Hlk Hwb Hml Hrel Hwfargs) as Hvr.
  destruct args as [ | v0 args' ].
  - destruct xs as [ | ? ? ]; [ | simpl in Hlens; discriminate ].
    inversion Hes; subst.
    do 3 eexists. split; [ | split; [ apply wpres_refl | split; [ exact I | exact Hvr ] ] ].
    rewrite uci_nil. eapply eval_num; [ | | reflexivity ].
    + abs_max_length; abs_wB. lia.
    + apply lt_wB_of_nat. pose proof (nonblocks_until_le m num_args).
      abs_max_length; abs_wB. lia.
  - destruct xs as [ | x0 xs' ]; [ simpl in Hlens; discriminate | ].
    destruct es as [ | e0 es' ]; [ inversion Hes | ].
    do 3 eexists. split; [ | split; [ apply wpres_refl | split; [ exact I | exact Hvr ] ] ].
    rewrite uci_cons. eapply SemanticsSpec.eval_block; [ exact Hes | ].
    rewrite <- Hlens. exact Hml.
Qed.

Definition extr_bounds (Sigma : EAst.global_declarations) : Prop :=
  forall i mb ob, EGlobalEnv.lookup_inductive Sigma i = Some (mb, ob) ->
    List.length ob.(EAst.ind_ctors) < BinInt.Z.to_nat Malfunction.Int63.wB /\
    forall n b, nth_error ob.(EAst.ind_ctors) n = Some b ->
      b.(EAst.cstr_nargs) < int_to_nat PArray.max_length.

Lemma default_val_rel `{Heap} Sigma :
  extr_bounds Sigma ->
  forall v, wf_value Sigma v ->
  forall W h, dval_rel Sigma W h v (compile_value Sigma v).
Proof.
  intros Hextr v. revert v.
  eapply (value_ind_strong
            (fun v => wf_value Sigma v ->
                      forall W h, dval_rel Sigma W h v (compile_value Sigma v))).
  - intros na b env IHenv Hwf W h.
    cbn [compile_value].
    econstructor.
    1: reflexivity.
    2: solve [ apply apply_hit_Func | apply rec_apply_hit_RClos ].
    split.
    + intros y w Hlk.
      unfold Malfunction.Ident.Map.find.
      rewrite lookup_map_mangle, Hlk. cbn [option_map].
      apply lookup_In_snd in Hlk as (q & Hin & <-).
      rewrite Forall_forall in IHenv. apply IHenv; [ exact Hin | ].
      inversion Hwf; subst.
      match goal with Hf : Forall _ env |- _ =>
        rewrite Forall_forall in Hf; now apply Hf end.
    + intros y Hlk.
      unfold Malfunction.Ident.Map.find. now rewrite lookup_map_mangle, Hlk.
  - intros i c args IHargs Hwf W h.
    inversion Hwf as [ | i' m' args' num_args Hlk Hnth Hargs | | ]; subst.
    apply lookup_constructor_args_inv in Hlk as Hinv.
    destruct Hinv as (mb & ob & Hli & Hna).
    destruct (Hextr _ _ _ Hli) as [ Hwb Hml ].
    assert (Hwb' : List.length num_args < BinInt.Z.to_nat Malfunction.Int63.wB).
    { subst num_args. now rewrite length_map. }
    assert (Hml' : List.length args < int_to_nat PArray.max_length).
    { subst num_args. apply nth_error_map_inv in Hnth as (bb & Hbb & Hcs).
      rewrite <- Hcs. now apply (Hml _ _ Hbb). }
    assert (Hrel : Forall2 (dval_rel Sigma W h) args
                     (map (compile_value Sigma) args)).
    { apply Forall2_map_self. rewrite Forall_forall in IHargs, Hargs.
      rewrite Forall_forall. intros a Ha. apply IHargs; auto. }
    pose proof (default_val_rel_constr Sigma i num_args c args
                  (map (compile_value Sigma) args) W h Hlk Hwb' Hml' Hrel Hargs) as Hvr.
    destruct args as [ | a0 args' ]; cbn [compile_value map] in *; rewrite Hlk; exact Hvr.
  - intros mfix idx env IHenv Hwf W h.
    cbn [compile_value].
    econstructor.
    1: reflexivity.
    2: solve [ apply apply_hit_Func | apply rec_apply_hit_RClos ].
    split.
    + intros y w Hlk.
      unfold Malfunction.Ident.Map.find.
      rewrite lookup_map_mangle, Hlk. cbn [option_map].
      apply lookup_In_snd in Hlk as (q & Hin & <-).
      rewrite Forall_forall in IHenv. apply IHenv; [ exact Hin | ].
      inversion Hwf; subst.
      match goal with Hf : Forall _ env |- _ =>
        rewrite Forall_forall in Hf; now apply Hf end.
    + intros y Hlk.
      unfold Malfunction.Ident.Map.find. now rewrite lookup_map_mangle, Hlk.
  - intros p Hwf W h. cbn [compile_value]. econstructor.
  - intros p env IHenv Hwf W h. inversion Hwf.
Qed.

Theorem forward_sim_default `{Heap} Sigma Sigma' s t Gamma Gamma' W h :
  extr_bounds Sigma ->
  env_rel (dval_rel Sigma W h) Gamma Gamma' ->
  malfunction_env_rel Sigma uci uei upi dbackend dvbackend (dinv Sigma) Sigma' W h ->
  nolazy_globals Sigma ->
  nolazy s -> nolazy_env Gamma ->
  wf_globals Sigma ->
  EWellformed.wellformed (efl := mlf_named_flags) Sigma 0 s ->
  wf_env_val Sigma Gamma ->
  EWcbvEvalNamed.eval Sigma Gamma s t ->
  exists v W' h',
    SemanticsSpec.eval Sigma' Gamma' h (compile Sigma uci uei upi s) h' v /\
    wpres Sigma uci uei upi dbackend dvbackend (dinv Sigma) W h W' h' /\
    dwf_world W' h' /\
    dval_rel Sigma W' h' t v.
Proof.
  intros Hextr HG HS Hglob Hs Hnl Hwfg Hwfs Hwfe Heval.
  eapply (forward_sim Sigma uci uei upi dbackend dvbackend (dinv Sigma) dwf_world dglobals_ok);
    try eassumption;
    try exact dbackend_dec; try exact I;
    try exact (uci_correct_default Sigma);
    try exact uci_wf_default; try exact uei_wf_default; try exact upi_wf_default;
    try exact (fun globals locals h a p' Gamma Hp =>
                 unsupported_strings Sigma globals Gamma locals h a p' Hp);
    try exact (fun globals locals h a p' Gamma Hp =>
                 unsupported_arrays Sigma globals Gamma locals h a p' Hp).
Qed.

Theorem compile_correct_sim `{Heap} Sigma Sigma' s t Gamma Gamma' W h :
  extr_bounds Sigma ->
  env_rel (dval_rel Sigma W h) Gamma Gamma' ->
  malfunction_env_rel Sigma uci uei upi dbackend dvbackend (dinv Sigma) Sigma' W h ->
  nolazy_globals Sigma ->
  nolazy s -> nolazy_env Gamma ->
  wf_globals Sigma ->
  EWellformed.wellformed (efl := mlf_named_flags) Sigma 0 s ->
  wf_env_val Sigma Gamma ->
  no_clos_deep t ->
  EWcbvEvalNamed.eval Sigma Gamma s t ->
  exists h', SemanticsSpec.eval Sigma' Gamma' h (compile Sigma uci uei upi s) h'
               (compile_value Sigma t).
Proof.
  intros Hextr HG HS Hglob Hs Hnl Hwfg Hwfs Hwfe Hnc Heval.
  destruct (forward_sim_default Sigma Sigma' s t Gamma Gamma' W h
              Hextr HG HS Hglob Hs Hnl Hwfg Hwfs Hwfe Heval)
    as (v & W' & h' & Hev & Hp & _ & Hrel).
  assert (Hwt : wf_value Sigma t) by (eapply eval_wf; eassumption).
  exists h'. now rewrite <- (val_rel_compile_value Sigma t Hwt Hnc W' h' v Hrel).
Qed.

(* ------------------------------------------------------------------ *)
(* The framework route, packaged with the old [compile_correct]'s      *)
(* interface.  [compile_correct_wf] is a drop-in replacement for       *)
(* [compile_correct] that takes three extra well-formedness            *)
(* hypotheses and in exchange depends on neither [unsupported_lazy]    *)
(* nor [unsupported_force].                                            *)
(* ------------------------------------------------------------------ *)

Lemma default_env_rel `{Heap} Sigma Gamma Gamma' W h :
  extr_bounds Sigma ->
  wf_env_val Sigma Gamma ->
  (forall na, Malfunction.Ident.Map.find (mangle na) Gamma' =
     match lookup Gamma na with
     | Some v => compile_value Sigma v
     | _ => fail "notfound"
     end) ->
  env_rel (dval_rel Sigma W h) Gamma Gamma'.
Proof.
  intros Hextr Hwfe HG. split.
  - intros y v Hlk. rewrite (HG y), Hlk.
    eapply default_val_rel; [ exact Hextr | ].
    eapply wf_env_lookup; eassumption.
  - intros y Hlk. now rewrite (HG y), Hlk.
Qed.

Lemma default_malfunction_env_rel `{Heap} Sigma Sigma' W h :
  extr_bounds Sigma ->
  wf_globals Sigma ->
  malfunction_env_prop Sigma Sigma' ->
  malfunction_env_rel Sigma uci uei upi dbackend dvbackend (dinv Sigma) Sigma' W h.
Proof.
  intros Hextr Hwfg HS c decl body v Hdecl Hbody Heval.
  exists (compile_value Sigma v). split.
  - eapply HS; eassumption.
  - eapply default_val_rel; [ exact Hextr | ].
    eapply eval_wf; [ exact Hwfg | exact Heval | | constructor ].
    eapply wf_globals_body; eassumption.
Qed.

Theorem forward_sim_default_wf `{Heap} Sigma Sigma' s t Gamma Gamma' W h :
  extr_bounds Sigma ->
  env_rel (dval_rel Sigma W h) Gamma Gamma' ->
  malfunction_env_rel Sigma uci uei upi dbackend dvbackend (dinv Sigma) Sigma' W h ->
  wf_globals Sigma ->
  EWellformed.wellformed (efl := mlf_named_flags) Sigma 0 s ->
  wf_env_val Sigma Gamma ->
  EWcbvEvalNamed.eval Sigma Gamma s t ->
  exists v W' h',
    SemanticsSpec.eval Sigma' Gamma' h (compile Sigma uci uei upi s) h' v /\
    wpres Sigma uci uei upi dbackend dvbackend (dinv Sigma) W h W' h' /\
    dwf_world W' h' /\
    dval_rel Sigma W' h' t v.
Proof.
  intros Hextr HG HS Hwfg Hwfs Hwfe Heval.
  eapply (forward_sim_wf Sigma uci uei upi dbackend dvbackend (dinv Sigma) dwf_world dglobals_ok);
    try eassumption;
    try exact dbackend_dec; try exact I;
    try exact (uci_correct_default Sigma);
    try exact uci_wf_default; try exact uei_wf_default; try exact upi_wf_default;
    try exact (fun globals locals h a p' Gamma Hp =>
                 unsupported_strings Sigma globals Gamma locals h a p' Hp);
    try exact (fun globals locals h a p' Gamma Hp =>
                 unsupported_arrays Sigma globals Gamma locals h a p' Hp).
Qed.

(* The first hypothesis is spelled out rather than written [extr_bounds Sigma]
   (to which it is definitionally equal) so that this lemma is a literal drop-in
   for [compile_correct]: [intros] on the first goal behaves identically. *)
(* The relational form: no [no_clos_deep] premise, so it says something for
   every program, closures included.  [compile_correct_wf] is this plus the
   reveal at first-order values; [compile_correct_wf_isFunction] is this plus
   the shape conjunct of [vr_clos]. *)
Lemma compile_correct_wf_rel `{Heap} Sigma Sigma' s t Gamma Gamma' :
  (forall i mb ob, EGlobalEnv.lookup_inductive Sigma i = Some (mb, ob) ->
     #|ob.(EAst.ind_ctors)| < Z.to_nat Malfunction.Int63.wB /\
     forall n b, nth_error ob.(EAst.ind_ctors) n = Some b ->
       b.(EAst.cstr_nargs) < int_to_nat PArray.max_length) ->
  (forall na, Malfunction.Ident.Map.find (mangle na) Gamma' =
     match lookup Gamma na with
     | Some v => compile_value Sigma v
     | _ => fail "notfound"
     end) ->
  malfunction_env_prop Sigma Sigma' ->
  wf_globals Sigma ->
  EWellformed.wellformed (efl := mlf_named_flags) Sigma 0 s ->
  wf_env_val Sigma Gamma ->
  EWcbvEvalNamed.eval Sigma Gamma s t ->
  forall h, exists x h' W',
    SemanticsSpec.eval Sigma' Gamma' h (compile Sigma uci uei upi s) h' x /\
    dval_rel Sigma W' h' t x.
Proof.
  intros Hextr HG HS Hwfg Hwfs Hwfe Heval h.
  pose (W := fun _ : pointer => @None dbackend).
  destruct (forward_sim_default_wf Sigma Sigma' s t Gamma Gamma' W h Hextr
              (default_env_rel Sigma Gamma Gamma' W h Hextr Hwfe HG)
              (default_malfunction_env_rel Sigma Sigma' W h Hextr Hwfg HS)
              Hwfg Hwfs Hwfe Heval) as (v & W' & h' & Hev & Hp & _ & Hrel).
  exists v, h', W'. split; assumption.
Qed.

Definition is_clos (v : EWcbvEvalNamed.value) : Prop :=
  match v with vClos _ _ _ | vRecClos _ _ _ => True | _ => False end.

(* [compile_function] in [Firstorder.v] needs the result to be recognisable as
   a function, not to be a particular one.  That is exactly the shape constraint
   [vr_clos] carries, so it survives the move to an observational closure
   relation while [compile_value] does not. *)
Lemma compile_correct_wf_isFunction `{Heap} Sigma Sigma' s t Gamma Gamma' :
  (forall i mb ob, EGlobalEnv.lookup_inductive Sigma i = Some (mb, ob) ->
     #|ob.(EAst.ind_ctors)| < Z.to_nat Malfunction.Int63.wB /\
     forall n b, nth_error ob.(EAst.ind_ctors) n = Some b ->
       b.(EAst.cstr_nargs) < int_to_nat PArray.max_length) ->
  (forall na, Malfunction.Ident.Map.find (mangle na) Gamma' =
     match lookup Gamma na with
     | Some v => compile_value Sigma v
     | _ => fail "notfound"
     end) ->
  malfunction_env_prop Sigma Sigma' ->
  wf_globals Sigma ->
  EWellformed.wellformed (efl := mlf_named_flags) Sigma 0 s ->
  wf_env_val Sigma Gamma ->
  is_clos t ->
  EWcbvEvalNamed.eval Sigma Gamma s t ->
  forall h, exists v h',
    SemanticsSpec.eval Sigma' Gamma' h (compile Sigma uci uei upi s) h' v /\
    SemanticsSpec.isFunction v = true.
Proof.
  intros Hextr HG HS Hwfg Hwfs Hwfe Hcl Heval h.
  pose (W := fun _ : pointer => @None dbackend).
  destruct (forward_sim_default_wf Sigma Sigma' s t Gamma Gamma' W h Hextr
              (default_env_rel Sigma Gamma Gamma' W h Hextr Hwfe HG)
              (default_malfunction_env_rel Sigma Sigma' W h Hextr Hwfg HS)
              Hwfg Hwfs Hwfe Heval) as (v & W' & h' & Hev & Hp & _ & Hrel).
  exists v, h'. split; [ exact Hev | ].
  pose proof (val_rel_isFunction Sigma uci uei upi dbackend dvbackend (dinv Sigma)
                W' h' t v Hrel) as Hf.
  destruct t; cbn in Hcl; try contradiction; exact Hf.
Qed.

Lemma compile_correct_wf `{Heap} Sigma Sigma' s t Gamma Gamma' :
  (forall i mb ob, EGlobalEnv.lookup_inductive Sigma i = Some (mb, ob) ->
     #|ob.(EAst.ind_ctors)| < Z.to_nat Malfunction.Int63.wB /\
     forall n b, nth_error ob.(EAst.ind_ctors) n = Some b ->
       b.(EAst.cstr_nargs) < int_to_nat PArray.max_length) ->
  (forall na, Malfunction.Ident.Map.find (mangle na) Gamma' =
     match lookup Gamma na with
     | Some v => compile_value Sigma v
     | _ => fail "notfound"
     end) ->
  malfunction_env_prop Sigma Sigma' ->
  wf_globals Sigma ->
  EWellformed.wellformed (efl := mlf_named_flags) Sigma 0 s ->
  wf_env_val Sigma Gamma ->
  no_clos_deep t ->
  EWcbvEvalNamed.eval Sigma Gamma s t ->
  forall h, exists h',
    SemanticsSpec.eval Sigma' Gamma' h (compile Sigma uci uei upi s) h'
      (compile_value Sigma t).
Proof.
  intros Hextr HG HS Hwfg Hwfs Hwfe Hnc Heval h.
  pose (W := fun _ : pointer => @None dbackend).
  destruct (forward_sim_default_wf Sigma Sigma' s t Gamma Gamma' W h Hextr
              (default_env_rel Sigma Gamma Gamma' W h Hextr Hwfe HG)
              (default_malfunction_env_rel Sigma Sigma' W h Hextr Hwfg HS)
              Hwfg Hwfs Hwfe Heval) as (v & W' & h' & Hev & Hp & _ & Hrel).
  assert (Hwt : wf_value Sigma t) by (eapply eval_wf; eassumption).
  exists h'. now rewrite <- (val_rel_compile_value Sigma t Hwt Hnc W' h' v Hrel).
Qed.
