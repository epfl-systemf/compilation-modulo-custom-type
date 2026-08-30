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
  | vClos na b env => Func ((fun x => match lookup (map (fun '(x,v) => (x, compile_value Σ v)) env) x with Some v => v | None => fail "notfound" end), na, compile Σ uci uei upi b)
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
       RClos ((fun x => match lookup (map (fun '(x,v) => (x, compile_value Σ v)) env) x with Some v => v | None => fail "notfound" end),
              (map fst mfix),
              map (fun '(_, b) =>
                match b with
                | EAst.tLambda na bd => RFunc ((BasicAst.string_of_name na), compile Σ uci uei upi bd)
                | _ => Bad_recursive_value
                end
              ) mfix,
              idx)
  | vPrim v => to_primitive v
  | vLazy t l => fail "lazy not supported"
  end.

Lemma add_self_lookup `{Heap} Σ recs (na : Malfunction.Ident.t) locals locals' mfix nms bodies :
  Forall2 (fun '(na1, e1) '(na2, e2) => na2 = na1 /\ e1 = compile Σ uci uei upi e2) recs mfix ->
  (forall na, locals na = match lookup locals' na with Some v => compile_value Σ v | None => fail "notfound" end) ->
  nms = (map fst recs) ->
  bodies = (RFunc_build (map snd recs)) ->
  NoDup nms ->
  forallb (fun b => EAst.isLambda b.2) mfix ->
  Malfunction.Ident.Map.find (na) (add_self nms bodies locals) =
    match lookup (add_multiple (List.rev (map fst mfix)) (fix_env mfix locals') locals') na with
    | Some v => compile_value Σ v
    | None => fail "notfound"
    end.
Proof.
  rename H into HP; rename H0 into HH.
  intros Hall Hlocals -> -> Hdup Hlam.
  rewrite lookup_multiple.
  destruct find eqn:E.
  + destruct p as [na' v]. eapply find_some in E as [H1 H2].
    cbn in *. eapply eqb_eq in H2. subst.
    eapply In_nth_error in H1 as [idx H].
    eapply PCUICReduction.nth_error_map2 in H as (na_ & v_ & [H1 H2] & [= <- <-]).
    assert (idx < #|mfix|). { erewrite <- fix_env_length. eapply nth_error_Some. rewrite H2. congruence. }
    rewrite nth_error_fix_env in H2. 2: eauto.
    inversion H2; subst; clear H2.
    rewrite nth_error_rev_inv in H1. 2: now rewrite length_map.
    rewrite length_map in H1.
    rewrite nth_error_map in H1. destruct (nth_error) eqn:E; cbn in *; inversion H1; subst; clear H1.
    eapply Forall2_nth_error_Some_r in Hall as Hs. destruct Hs as (? & ? & ?). 2: eauto.
    destruct x. destruct p. destruct H1. subst.
    erewrite find_add_self. 3: eauto.
    repeat f_equal.
    - eapply functional_extensionality. intros x.
      specialize (Hlocals (x)).
      rewrite Hlocals. rewrite lookup_map. now destruct lookup.
    - clear - Hall. induction Hall; cbn; f_equal; eauto.
      destruct x, y; cbn in *. destruct H; subst. reflexivity.
    - unfold RFunc_build. clear - Hall Hlam. induction Hall; cbn in *; f_equal; rtoProp; eauto.
      destruct x, y; cbn in *; rtoProp. destruct H. subst.
      destruct t2; cbn in *; eauto. now simp compile.
    - eauto.
  + pose proof (find_none _ _ E). cbn in *.
    rewrite <- Hlocals. clear E.
    unfold add_self, add_recs, List.mapi. generalize 0.
    generalize (RFunc_build (map snd recs)).
    generalize (map fst recs) at 1.
    assert (forall x, In x (map fst mfix) -> na <> x). {
      intros ? ? ->.
      enough (exists y, In (x, y) (map2 pair (List.rev (map fst mfix)) (fix_env mfix locals'))) as [].
      eapply H in H1. change string with Malfunction.Ident.t in *. cbn in *.
      destruct (eqb_spec x x); try congruence. clear - H0.
      unfold fix_env. generalize mfix at 2. induction mfix using rev_ind; cbn in *; eauto; intros.
      rewrite map_app, in_app_iff in H0. cbn in H0.
      rewrite length_app. cbn. rewrite Nat.add_comm. cbn. rewrite map_app. cbn.
      rewrite rev_app_distr. cbn.
      destruct H0 as [ | [ | []]].
      - edestruct IHmfix; eauto.
      - subst. cbn. eauto.
    } clear H.
    induction Hall; intros.
    * cbn. reflexivity.
    * cbn. destruct x. unfold Malfunction.Ident.Map.add, Malfunction.Ident.eqb.
      -- cbn. destruct (eqb_spec na t).
         ++ subst. exfalso. cbn in *. eapply H0. left. reflexivity.
            destruct y; cbn in *. destruct H. congruence.
         ++ eapply IHHall. now inversion Hdup. cbn in *; rtoProp. tauto. intros. eapply H0. cbn. eauto.
  + now rewrite List.length_rev, length_map, fix_env_length.
Qed.

Axiom unsupported_strings : forall `{Heap} Σ Σ' Γ Γ_ h a p',
  EWcbvEval.eval_primitive (EWcbvEvalNamed.eval Σ Γ) (Primitive.primString; EPrimitive.primStringModel a) p' ->
  eval Σ' Γ_ h (compile Σ uci uei upi (EAst.tPrim (Primitive.primString; EPrimitive.primStringModel a))) h (to_primitive p').

Axiom unsupported_arrays : forall `{Heap} Σ Σ' Γ Γ_ h a p',
  EWcbvEval.eval_primitive (EWcbvEvalNamed.eval Σ Γ) (Primitive.primArray; EPrimitive.primArrayModel a) p' ->
  eval Σ' Γ_ h (compile Σ uci uei upi (EAst.tPrim (Primitive.primArray; EPrimitive.primArrayModel a))) h (to_primitive p').

Axiom unsupported_lazy : forall `{Heap} Σ Σ' Γ Γ_ h t ,
  eval Σ' Γ_ h (Malfunction.Mlazy (compile Σ uci uei upi t)) h (compile_value Σ (vLazy t Γ)).

Axiom unsupported_force : forall `{Heap} Σ Σ' Γ_ h t v,
  eval Σ' Γ_ h (Malfunction.Mforce (compile Σ uci uei upi t)) h (compile_value Σ v).

Definition malfunction_env_prop `{Heap} Σ Σ' :=
  forall c decl body v, EGlobalEnv.declared_constant Σ c decl -> EAst.cst_body decl = Some body -> EWcbvEvalNamed.eval Σ [] body v -> In ((Kernames.string_of_kername c), compile_value Σ v) Σ'.

Lemma compile_correct `{Heap} Σ Σ' s t Γ Γ' :
  (forall i mb ob, EGlobalEnv.lookup_inductive Σ i = Some (mb, ob) -> #|ob.(EAst.ind_ctors)| < Z.to_nat Malfunction.Int63.wB /\ forall n b, nth_error ob.(EAst.ind_ctors) n = Some b -> b.(EAst.cstr_nargs) < int_to_nat PArray.max_length) ->
  (forall na, Malfunction.Ident.Map.find na Γ' =  match lookup Γ na with Some v => compile_value Σ v | _ => fail "notfound" end) ->
   malfunction_env_prop Σ Σ' ->
   EWcbvEvalNamed.eval Σ Γ s t ->
   forall h, SemanticsSpec.eval Σ' Γ' h (compile Σ uci uei upi s) h (compile_value Σ t).
Proof.
  rename H into HP; rename H0 into HH.
  intros Hextr HΓ HΣ Heval h.
  revert Γ' HΓ.
  induction Heval; intros Γ_ HΓ; simp compile; try rewrite <- !compile_equation_1.
  - (* variables *)
    specialize (HΓ na).
    unfold EWcbvEvalNamed.lookup, lookup in *.
    rewrite e in HΓ. rewrite <- HΓ.
    econstructor.
  (* - (* box app *) *)
  (*   cbn. *)

  (*   + destruct a; simp compile; intros [? [=]]. *)

  (*     * revert H0. destruct l; simp compile; destruct lookup_constructor_args; cbn. *)
  (*       all: congruence. *)
  (*     * revert H0. destruct l; simp compile; destruct lookup_constructor_args; cbn in *; congruence. *)
  (*     * revert H0. destruct p. simp compile. unfold compile_unfold_clause_11. *)
  (*       destruct lookup_record_projs; congruence. *)
  (*     * revert H0. destruct p; cbn. unfold to_primitive. cbn. destruct p; cbn; congruence. *)
  (*   + rewrite Mapply_spec. 2: destruct arg; cbn; congruence. *)
  (*     eapply Mapply_eval_rec. *)
  (*     2:{ rewrite <- E. eapply IHHeval1; eauto. } *)
  (*     * reflexivity. *)
  (*     * eapply IHHeval2; eauto. *)
  (*     * unfold add_self. cbn. econstructor. *)
  (*   + cbn. eapply eval_app_sing_rec. *)
  (*     * eapply IHHeval1; eauto. *)
  (*     * eapply IHHeval2; eauto. *)
  (*     * reflexivity. *)
  (*     * econstructor. *)
  - (* beta *)
    destruct (Mapply_u_spec (compile Σ uci uei upi f1) (compile Σ uci uei upi a)) as [(fn & arg & E & ->) | (E & ->) ].
    + destruct f1; simp compile; intros [? [=]].
      * destruct (compile Σ uci uei upi f1_1); cbn in H0; try congruence. destruct p, l; cbn in *; congruence.
      * revert H0. destruct args; simp compile; destruct lookup_constructor_args;
          rewrite ?MRList.map_InP_spec; unfold uci; cbn [map].
        all: congruence.
      * revert H0. destruct brs; simp compile; try congruence.
        destruct lookup_constructor_args; unfold uei in *; cbn in *; congruence.
      * revert H0. destruct p. simp compile. unfold compile_unfold_clause_11.
        destruct lookup_record_projs; unfold upi; congruence.
      * revert H0. destruct prim as [? []]; simp compile; cbn; congruence.
    + rewrite Mapply_spec. 2: destruct arg; cbn; congruence.
      eapply Mapply_eval.
      * rewrite <- E. eauto.
      * eauto.
      * erewrite (functional_extensionality ((Malfunction.Ident.Map.add (na)
             (compile_value Σ a')
             (fun x : Malfunction.Ident.t =>
              match
                lookup (map (fun '(x0, v) => (x0, compile_value Σ v)) Γ')
                  (x)
              with
              | Some v => v
              | None => fail "notfound"
              end))) (fun na0 => match lookup (add na a' Γ') (na0) with
              | Some v => compile_value Σ v
              | None => fail "notfound"
              end)). eapply IHHeval3.
        -- intros na0. unfold Malfunction.Ident.Map.find. congruence.
        -- intros x.  unfold Malfunction.Ident.Map.find. rewrite lookup_add.
           unfold Malfunction.Ident.Map.add. unfold Malfunction.Ident.eqb.
           destruct (eqb_spec x na).
           ++ subst. now rewrite eqb_refl.
           ++ change string with Malfunction.Ident.t in *. destruct (eqb_spec x na).
              ** subst. congruence.
              ** rewrite lookup_map. now destruct lookup.
    + econstructor. cbn in *. eauto. eauto.
      erewrite (functional_extensionality ((Malfunction.Ident.Map.add (na)
             (compile_value Σ a')
             (fun x : Malfunction.Ident.t =>
              match
                lookup (map (fun '(x0, v) => (x0, compile_value Σ v)) Γ')
                  (x)
              with
              | Some v => v
              | None => fail "notfound"
              end))) (fun na0 => match lookup (add na a' Γ') (na0) with
              | Some v => compile_value Σ v
              | None => fail "notfound"
              end)). eapply IHHeval3.
        -- intros na0. unfold Malfunction.Ident.Map.find. congruence.
        -- intros x.  unfold Malfunction.Ident.Map.find. rewrite lookup_add.
           unfold Malfunction.Ident.Map.add. unfold Malfunction.Ident.eqb.
           change string with Malfunction.Ident.t in *.
           destruct (eqb_spec x (na)).
           ++ subst. congruence.
           ++ rewrite lookup_map. now destruct lookup.
  - (* lambda *)
    cbn.
    erewrite (functional_extensionality (fun x : Malfunction.Ident.t => match lookup (map (fun '(x0, v) => (x0, compile_value Σ v)) Γ) (x) with
                                       | Some v => v
                                       | None => fail "notfound"
                                       end)).
    econstructor.
    intros x. specialize (HΓ (x)).
    unfold Malfunction.Ident.Map.find in HΓ.
    rewrite HΓ.
    rewrite lookup_map.
    now destruct lookup.
  - (* let *)
    cbn. econstructor.
    + now eapply IHHeval1.
    + econstructor. eapply IHHeval2.
      intros. unfold add, lookup in *. cbn in *.
      change (String.eqb na0 na) with (na0 == na) in *.
      destruct (eqb_spec na0 na).
      * subst. unfold Malfunction.Ident.Map.add, Malfunction.Ident.Map.find, Malfunction.Ident.eqb.
        now rewrite eqb_refl.
      * unfold Malfunction.Ident.Map.add, Malfunction.Ident.Map.find, Malfunction.Ident.eqb.
        destruct (eqb_spec na0 na).
        -- congruence.
        -- rewrite <- HΓ. reflexivity.
  - (* case *)
    destruct brs.
    { destruct c; invs e1. }
    simp compile. set (p :: brs) as brs' in *. clearbody brs'. clear p brs. rename brs' into brs.
    destruct br as [nms' b].
    destruct nms'.
    + Arguments Mcase : simpl never.
      cbn -[EGlobalEnv.lookup_inductive] in *. inversion f4; cbn -[Mcase EGlobalEnv.lookup_inductive] in *; try congruence. subst.
      destruct args; cbn -[EGlobalEnv.lookup_inductive] in *; try congruence.
      unfold EGlobalEnv.constructor_isprop_pars_decl, lookup_constructor_args, EGlobalEnv.lookup_constructor in *;
      destruct (EGlobalEnv.lookup_inductive) as [ [] | ] eqn:Elo; cbn -[EGlobalEnv.lookup_inductive] in *; try congruence.
      specialize (Hextr _ _ _ Elo) as [He1 He2].
      destruct nth_error eqn:Econ; try congruence.
      specialize (He2 _ _ Econ).
      eapply eval_case_int.
      2: { rewrite length_map. cbn. abs_max_length; lia. }
      4:{ eapply IHHeval2; eauto. }
      2:{ rewrite nth_error_map, Econ. cbn. destruct c0; cbn in *; subst. inversion e0; subst. destruct m; cbn in *; subst. reflexivity. }
      eapply IHHeval1. eauto.
      rewrite ?map_InP_spec. rewrite nth_error_map, e1. cbn. reflexivity.
    +  cbn -[lookup EGlobalEnv.lookup_inductive] in *. inversion f4; cbn -[Mcase lookup EGlobalEnv.lookup_inductive] in *; try congruence. subst. clear f4.
       destruct args; cbn -[lookup add_multiple EGlobalEnv.lookup_inductive] in *; try congruence.
       unfold EGlobalEnv.constructor_isprop_pars_decl, lookup_constructor_args, EGlobalEnv.lookup_constructor in *;
       destruct (EGlobalEnv.lookup_inductive) as [ [] | ] eqn:Elo; cbn -[add_multiple EGlobalEnv.lookup_inductive] in *; try congruence.
       specialize (Hextr _ _ _ Elo) as [He1 He2].
       eapply Forall2_length in H3 as Hll.
       destruct nth_error eqn:Econ; try congruence.
       specialize (He2 _ _ Econ).
       eapply eval_case_block.
       7: eapply NoDup_rev; eauto. 2:{ cbn.  destruct (@List.rev Malfunction.Ident.t (l')); cbn; try congruence. }
       eapply IHHeval1. eauto.
       1:{ rewrite length_map. cbn. abs_max_length; lia. }
       1:{ cbn. rewrite length_map. rewrite e2. cbn. invs e0. abs_max_length; lia. }
       rewrite nth_error_map, Econ. cbn. destruct c0; cbn in *; subst. inversion e0; subst. destruct m; cbn in *; subst. repeat f_equal.
       rewrite length_app. rewrite List.length_rev.
       setoid_rewrite <- Hll. cbn. abs_max_length; lia.
       rewrite ?map_InP_spec. rewrite nth_error_map.
       rewrite e1. cbn [option_map].
       rewrite rev_map_spec. cbn. repeat f_equal.
       { clear - H3. induction H3; cbn; f_equal; subst; cbn; eauto. }
       cbn. f_equal. rewrite length_map. rewrite length_app. rewrite List.length_rev.
       setoid_rewrite <- Hll. cbn. abs_max_length; lia.
       eapply IHHeval2. intros.
       cbn [List.rev].
       assert (#|List.rev l' ++ [y]| = List.length ((compile_value Σ v :: map (compile_value Σ) args))).
       { rewrite length_app, List.length_rev. cbn. rewrite length_map. abs_max_length; lia. }
       revert H. unfold Kernames.ident, Malfunction.Ident.t in *. clear - HΓ.
       generalize (List.rev l' ++ [y])%list. intros.
       destruct l; cbn in *; try congruence.
       unfold lookup. cbn. unfold Malfunction.Ident.Map.add. cbn.
       unfold Malfunction.Ident.eqb. change (String.eqb na t) with (na == t).
       unfold Kernames.ident, Malfunction.Ident.t in *.
       destruct (eqb_spec na t); try congruence. invs H. clear H0 H2.
       induction l in args |- *; cbn.
       -- destruct args; cbn. all: eapply HΓ.
       -- destruct args; cbn. eapply HΓ.
          unfold Malfunction.Ident.eqb. change (String.eqb na a) with (na == a).
          unfold Kernames.ident, Malfunction.Ident.t in *.
          destruct (eqb_spec na a); eauto.
   - (* recursion *)
    cbn.
    cbn - [compile_value] in *. subst.
    destruct (Mapply_u_spec (compile Σ uci uei upi f5) (compile Σ uci uei upi a)) as [(fn_ & arg & E & ->) | (E & ->) ].
    + destruct f5; simp compile; intros [? [=]].
      * destruct (compile Σ uci uei upi f5_1); cbn in H0; try congruence. destruct p, l; cbn in *; congruence.
      * revert H0. destruct args; simp compile; destruct lookup_constructor_args;
          rewrite ?MRList.map_InP_spec; unfold uci; cbn [map]. all: congruence.
      * revert H0. destruct brs; simp compile; try congruence.
        destruct lookup_constructor_args; unfold uei; try congruence. unfold Mcase. congruence.
      * revert H0. destruct p; simp compile. unfold compile_unfold_clause_11.
        destruct lookup_record_projs; unfold upi; congruence.
      * revert H0. destruct prim; destruct p; simp compile; cbn; try congruence.
    + rewrite Mapply_spec. 2: destruct arg; cbn; congruence.
      eapply Mapply_eval_rec. 2: rewrite <- E.
      2: cbn in IHHeval1.
      2: eapply IHHeval1. 2: eauto.
      * erewrite nth_error_nth. reflexivity.
        rewrite nth_error_map. rewrite e0. reflexivity.
      * eapply IHHeval3. eauto.
      * eapply IHHeval2. intros na0.
        rewrite lookup_add.
        unfold Malfunction.Ident.Map.find, Malfunction.Ident.Map.add, Malfunction.Ident.eqb. cbn.
        destruct (eqb_spec na0 na).
        -- subst. now rewrite eqb_refl.
        -- change string with Malfunction.Ident.t in *. destruct (eqb_spec na0 na).
           ++ exfalso. congruence.
           ++ eapply add_self_lookup.
              instantiate (1 := map (fun '(x, b) => (x, compile Σ uci uei upi b)) mfix).
              3:{ rewrite !map_map. eapply map_ext. intros []; cbn. reflexivity. }
              2:{ intros. rewrite lookup_map. now destruct lookup. }
              2:{ unfold RFunc_build. rewrite !map_map. eapply map_ext_in. intros [] ?; cbn.
                  eapply forallb_forall in Hbodies; eauto. cbn in *.
                  destruct t; cbn in *; try congruence.
                  now simp compile. }
                  clear.
              ** induction mfix; cbn; econstructor; eauto. destruct a; cbn. tauto.
              ** cbn. clear - n.
                 induction mfix; cbn in *; inversion n; econstructor; eauto.
              ** eauto.
    + rewrite Mapply_spec. 2: congruence.
      eapply eval_app_sing_rec.
      * cbn in IHHeval1. eapply IHHeval1; eauto.
      * eauto.
      * erewrite nth_error_nth. reflexivity. rewrite nth_error_map, e0. cbn. reflexivity.
      * eapply IHHeval2. intros na0.
      rewrite lookup_add.
      unfold Malfunction.Ident.Map.find, Malfunction.Ident.Map.add, Malfunction.Ident.eqb. cbn.
        destruct (eqb_spec na0 na).
        -- subst. now rewrite eqb_refl.
        -- change string with Malfunction.Ident.t in *. destruct (eqb_spec na0 na).
           ++ exfalso. congruence.
           ++ eapply add_self_lookup.
              instantiate (1 := map (fun '(x, b) => (x, compile Σ uci uei upi b)) mfix).
              3:{ rewrite !map_map. eapply map_ext. intros []; cbn. reflexivity. }
              2:{ intros. rewrite lookup_map. now destruct lookup. }
              2:{ unfold RFunc_build. rewrite !map_map. eapply map_ext_in. intros [] ?; cbn.
                  eapply forallb_forall in Hbodies; eauto. cbn in *.
                  destruct t; cbn in *; try congruence.
                  now simp compile. }
                  clear.
              ** induction mfix; cbn; econstructor; eauto. destruct a; cbn. tauto.
              ** cbn. clear - n.
                 induction mfix; cbn in *; inversion n; econstructor; eauto.
              ** eauto.
  - (* fix *)
    destruct ((MRList.nth_error_Some' mfix (idx))) as [_ Hnth].
    forward Hnth.
    assert (Datatypes.length mfix > 0) by lia.  1: lia.
    assert ({ l | Forall2 (fun d '(x, y, b) => d.(EAst.dname) = BasicAst.nNamed x /\ d.(EAst.dbody) = EAst.tLambda y b) mfix l /\
                  NoDup (map (fun x => fst (fst x)) l) }) as [l [Hl Hnodup]].
    {
     unfold is_true in Hbodies.
     rewrite forallb_forall, <- Forall_forall in Hbodies.
     clear - Hbodies n f6. eapply All_Forall.Forall2_All2 in f6. eapply All_Forall.Forall_All in Hbodies.
     induction f6.
     - exists []; repeat econstructor.
     - inversion Hbodies; subst. destruct IHf6 as [l_ Hl]; eauto. now inversion n; subst.
       destruct Hl. destruct x; cbn in *. destruct dbody; cbn in *; try congruence.
       eexists ((_, _, _) :: l_); cbn. repeat econstructor; eauto. cbn.
       intros (? & ? & ?) % in_map_iff. subst. inversion n; subst. eapply H5.
       eapply All_Forall.Forall2_All2 in H.
       eapply In_nth_error in H3 as [n_ Hn].
       eapply All2_nth_error_Some_right in H; eauto.
       destruct H as (? & ? & ?).
       destruct x, p, y; cbn in *; subst.
       eapply All_Forall.All2_nth_error_Some in f6; eauto.
       destruct f6 as (? & ? & ?). cbn in *.
       inversion e1; subst. destruct x0; cbn in *; subst. inversion H4; subst.
       eapply nth_error_In; eauto.
    }
    cbn -[compile_value].
    rewrite ?map_InP_spec.
    econstructor. econstructor. eapply eval_Mvar.
    destruct Hnth as [[na fn] Hnth].
    cbn -[compile_value].
    erewrite nth_error_nth.
    2:{ rewrite nth_error_map. rewrite Hnth. cbn. reflexivity. }
    erewrite find_add_self.
    2:{ rewrite map_map. cbn. clear - n f6. induction f6; inversion n; cbn; econstructor; eauto.
        subst. destruct x; cbn in *; subst. cbn.
        intros (? & ? & ?) % in_map_iff. subst. eapply H2.
        eapply In_nth_error in H0 as [].
        eapply Forall2_nth_error_Some in f6 as (? & ? & ?); eauto.
        eapply nth_error_In in H0.
        destruct x; cbn in *; subst.
        cbn. eauto.
    }
    2:{ rewrite nth_error_map. rewrite Hnth. cbn. reflexivity. }
    cbn. repeat f_equal.
    + eapply functional_extensionality. intros. specialize (HΓ (x)).
      unfold Malfunction.Ident.Map.find in HΓ.
      rewrite HΓ. rewrite lookup_map. now destruct lookup.
    + rewrite !map_map. clear - f6. induction f6; cbn; f_equal; eauto.
      destruct x; cbn in *; subst. reflexivity.
    + clear - f6 Hbodies. induction f6; cbn; f_equal.
      * destruct x; cbn in *. rtoProp. subst.
        destruct dbody; cbn in *; eauto.
        now simp compile.
      * rewrite IHf6. 2: cbn in *; rtoProp; tauto.
        reflexivity.
  - (* global *)
    econstructor. eapply HΣ; eauto.
  - (* constructor application *)
    cbn. destruct args; simp compile;
    unfold lookup_constructor_args, EGlobalEnv.lookup_constructor in *;
      destruct (EGlobalEnv.lookup_inductive) as [ [] | ] eqn:Elo; cbn -[EGlobalEnv.lookup_inductive] in *; try congruence;
     specialize (Hextr _ _ _ Elo) as [He1 He2].
     + depelim a.
      eapply eval_num. lia. 2: reflexivity.
      assert (Z.of_nat #|EAst.ind_ctors o| < Malfunction.Int63.wB)%Z by (cbn; lia).
      pose proof (filter_length (firstn c (map EAst.cstr_nargs (EAst.ind_ctors o))) (fun x : nat => match x with
        | 0%nat => true
        | S _ => false
        end)).
      rewrite length_firstn in H0.
      destruct nth_error eqn:E; try congruence.
      specialize (He2 _ _ E).
      eapply nth_error_Some_length in E. abs_max_length; lia.
    + depelim a. cbn.
      rewrite ?MRList.map_InP_spec.
      depelim IHa.
      cbn. econstructor. econstructor. eapply e1; eauto. clear e1.
      2:{ cbn. rewrite length_map. clear a0. eapply EPrimitive.All2_Set_All2 in a. eapply All2_length in a. rewrite <- a.
          assert (EAst.cstr_nargs cdecl < int_to_nat PArray.max_length). {  destruct nth_error eqn:E; try congruence.
          invs e. specialize (He2 _ _ E). cbn. abs_max_length; lia. }
          cbn in *. abs_max_length; lia. }
      induction a.
      * econstructor.
      * cbn. econstructor.
        -- eapply a0; eauto.
        -- eapply IHa; eauto. cbn in l. lia. eapply a0.
  - cbn. unfold lookup_constructor_args, EGlobalEnv.lookup_constructor in *;
      destruct (EGlobalEnv.lookup_inductive) as [ [] | ] eqn:Elo; cbn -[EGlobalEnv.lookup_inductive] in *; try congruence.
    eapply eval_num. lia. 2:reflexivity.
    assert (Z.of_nat #|EAst.ind_ctors o| < Malfunction.Int63.wB)%Z. { specialize (Hextr _ _ _ Elo) as [He1 He2]. cbn. lia. }
    pose proof (filter_length (firstn c (map EAst.cstr_nargs (EAst.ind_ctors o))) (fun x : nat => match x with
      | 0%nat => true
      | S _ => false
      end)).
    rewrite length_firstn in H0.
    destruct nth_error eqn:E; try congruence.
    eapply nth_error_Some_length in E. lia.
  - destruct p as [? []]. 1-2:inversion ev; subst; simp compile; econstructor.
    cbn. now eapply unsupported_strings. now eapply unsupported_arrays.
  - now eapply unsupported_lazy.
  - now eapply unsupported_force.
Qed.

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
  wellformed (map fst (compile_env uci uei upi Σ)) Γ (compile Σ uci uei upi s).
Proof.
  intros Hglob Hwf Hrep. revert n Hwf.
  remember [] as E. revert HeqE.
  eapply @represents_ind with (e := E) (l := Γ) (t := s) (t0 := t) (P0 := fun _ _ _ => True); intros; simp compile;
    cbn [EWellformed.wellformed] in *;
    subst; try now tauto.
  - cbn. eapply nth_error_In  in e. destruct in_dec; eauto; tauto.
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
      revert H1. unfold EWellformed.wf_brs. destruct EGlobalEnv.lookup_inductive as [ [] | ]; cbn -[forallb mapi mapi_rec rev_map map map_InP In]; eauto. rewrite uei_eq. unfold Mcase. cbn [wellformed]. rtoProp.
      set (brs_ := p :: brs) in *. repeat split.
      * eauto.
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
              rewrite rev_map_spec.
              intros ? ? % in_app_iff. eapply in_app_iff.
              rewrite <- in_rev. eauto.
           ++ clear - H3. destruct x. clear - H3.
              revert H3 n1.
              induction l using rev_ind; intros.
              econstructor.
              rewrite rev_map_spec in *. cbn. rewrite map_app, rev_app_distr. cbn.
              rtoProp. split. eauto. eauto.
  - cbn [wellformed].
    rtoProp. repeat split.
    + cbn. rewrite ?map_InP_spec. rewrite map_map. rtoProp; split; auto.
      eapply All_forallb. eapply (@All_impl _ (fun '(_, t1) => (wellformed _ (List.rev (map (fun x : EAst.def EAst.term => (BasicAst.string_of_name (EAst.dname x), compile Σ uci uei upi (EAst.dbody x)).1) mfix) ++ Γ0)%list t1))).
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
      f_equal; eauto. induction a; cbn in *; eauto. destruct IH.
      repeat eapply andb_and in H2 as [H2 ?]. inversion Heq.
      repeat (eauto; f_equal).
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

Definition dinv `{Heap} (Sigma : EAst.global_declarations)
  : heap -> EWcbvEvalNamed.value -> SemanticsSpec.value -> Prop :=
  fun _ v x => x = compile_value Sigma v.

Lemma val_rel_compile_value `{Heap} Sigma :
  forall v, wf_value Sigma v ->
  forall h x, val_rel Sigma uci uei upi (dinv Sigma) h v x -> x = compile_value Sigma v.
Proof.
  intros v. revert v.
  eapply (value_ind_strong
            (fun v => wf_value Sigma v ->
                      forall h x, val_rel Sigma uci uei upi (dinv Sigma) h v x ->
                                  x = compile_value Sigma v)).
  - intros na b env IHenv Hwf h x Hr.
    apply val_rel_clos_inv in Hr as (G & -> & Henv).
    assert (Hg : G = (fun x => match lookup (map (fun '(x,v) => (x, compile_value Sigma v)) env) x with Some v => v | None => fail "notfound" end)).
    { apply functional_extensionality. intros y.
      destruct (Henv h (heap_incr_refl h)) as [Hsome Hnone].
      rewrite lookup_map.
      destruct (lookup env y) as [ w | ] eqn:Elk; cbn [option_map].
      + specialize (Hsome y w Elk). unfold Malfunction.Ident.Map.find in Hsome.
        apply lookup_In_snd in Elk as (q & Hin & <-).
        rewrite Forall_forall in IHenv. eapply IHenv; [ exact Hin | | exact Hsome ].
        inversion Hwf; subst.
        match goal with Hf : Forall _ env |- _ =>
          rewrite Forall_forall in Hf; now apply Hf end.
      + specialize (Hnone y Elk). unfold Malfunction.Ident.Map.find in Hnone.
        exact Hnone. }
    rewrite Hg. cbn [compile_value]. reflexivity.
  - intros i c args IHargs Hwf h x Hr.
    eapply (val_rel_open Sigma uci uei upi (dinv Sigma) h _ x Hr i c args eq_refl).
  - intros mfix idx env IHenv Hwf h x Hr.
    apply val_rel_recclos_inv in Hr as (G & -> & Henv).
    assert (Hg : G = (fun x => match lookup (map (fun '(x,v) => (x, compile_value Sigma v)) env) x with Some v => v | None => fail "notfound" end)).
    { apply functional_extensionality. intros y.
      destruct (Henv h (heap_incr_refl h)) as [Hsome Hnone].
      rewrite lookup_map.
      destruct (lookup env y) as [ w | ] eqn:Elk; cbn [option_map].
      + specialize (Hsome y w Elk). unfold Malfunction.Ident.Map.find in Hsome.
        apply lookup_In_snd in Elk as (q & Hin & <-).
        rewrite Forall_forall in IHenv. eapply IHenv; [ exact Hin | | exact Hsome ].
        inversion Hwf; subst.
        match goal with Hf : Forall _ env |- _ =>
          rewrite Forall_forall in Hf; now apply Hf end.
      + specialize (Hnone y Elk). unfold Malfunction.Ident.Map.find in Hnone.
        exact Hnone. }
    rewrite Hg. cbn [compile_value]. reflexivity.
  - intros pr Hwf h x Hr. inversion Hr; subst. reflexivity.
  - intros pr env IHenv Hwf h x Hr. inversion Hwf.
Qed.

Lemma val_rel_compile_value_list `{Heap} Sigma h args xs :
  Forall2 (val_rel Sigma uci uei upi (dinv Sigma) h) args xs ->
  Forall (wf_value Sigma) args ->
  xs = map (compile_value Sigma) args.
Proof.
  induction 1; cbn; intros Hw; [ reflexivity | ].
  inversion Hw; subst. f_equal;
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

Lemma default_val_rel_constr `{Heap} Sigma i num_args m args xs h :
  lookup_constructor_args Sigma i = Some num_args ->
  List.length num_args < BinInt.Z.to_nat Malfunction.Int63.wB ->
  List.length args < int_to_nat PArray.max_length ->
  Forall2 (val_rel Sigma uci uei upi (dinv Sigma) h) args xs ->
  Forall (wf_value Sigma) args ->
  val_rel Sigma uci uei upi (dinv Sigma) h (vConstruct i m args)
    (match xs with
     | [] => SemanticsSpec.value_Int (Malfunction.Int, BinInt.Z.of_nat (nonblocks_until m num_args))
     | _ :: _ => SemanticsSpec.Block (int_of_nat (blocks_until m num_args), xs)
     end).
Proof.
  intros Hlk Hwb Hml Hrel Hwfargs.
  pose proof (Forall2_length Hrel) as Hlens.
  pose proof (val_rel_compile_value_list Sigma h args xs Hrel Hwfargs) as Hxseq.
  destruct args as [ | v0 args' ].
  - destruct xs as [ | ? ? ]; [ | simpl in Hlens; discriminate ].
    econstructor;
      [ eassumption
      | intros h'' Hii; unfold dinv, nonblocks_until; cbn [compile_value];
        rewrite Hlk; reflexivity
      | ].
    intros h' Hi globals' locals' discr brs nms br Hdiscr Hbr Hnms Hdup Hna Hwb' Hml'.
    destruct nms as [ | ? ? ]; [ | simpl in Hnms; discriminate ].
    exists []. split; [ econstructor | split; [ reflexivity | ] ].
    intros h'' v Hbody. rewrite uei_eq.
    eapply eval_case_int with (i := m) (br := br);
      [ exact Hdiscr | exact Hwb | exact Hna | exact Hbr | exact Hbody ].
  - destruct xs as [ | x0 xs' ]; [ simpl in Hlens; discriminate | ].
    econstructor;
      [ eassumption
      | intros h'' Hii; unfold dinv, blocks_until; cbn [compile_value];
        rewrite Hlk, <- Hxseq; reflexivity
      | ].
    intros h' Hi globals' locals' discr brs nms br Hdiscr Hbr Hnms Hdup Hna Hwb' Hml'.
    exists (x0 :: xs'). split; [ | split ].
    + eapply Forall2_val_rel_incr; eassumption.
    + now rewrite <- Hlens.
    + intros h'' v Hbody.
      assert (Hne : nms <> []) by (destruct nms; [ simpl in Hnms; discriminate | congruence ]).
      rewrite uei_eq.
      eapply eval_case_block with (nms := nms) (br := br) (args := x0 :: xs');
        [ exact Hdiscr | exact Hne | exact Hwb | | | exact Hbr | exact Hdup | | exact Hbody ].
      * rewrite <- Hlens. exact Hml.
      * rewrite Hnms. exact Hna.
      * rewrite Hnms. now symmetry.
Qed.

Lemma uci_correct_default `{Heap} Sigma :
  forall globals locals i num_args m args es h xs,
    lookup_constructor_args Sigma i = Some num_args ->
    List.length num_args < BinInt.Z.to_nat Malfunction.Int63.wB ->
    List.length args < int_to_nat PArray.max_length ->
    Forall2 (fun e x => SemanticsSpec.eval globals locals h e h x) es xs ->
    Forall2 (val_rel Sigma uci uei upi (dinv Sigma) h) args xs ->
    Forall (wf_value Sigma) args ->
    exists x,
      SemanticsSpec.eval globals locals h (uci i num_args m es) h x /\
      val_rel Sigma uci uei upi (dinv Sigma) h (vConstruct i m args) x.
Proof.
  intros globals locals i num_args m args es h xs Hlk Hwb Hml Hes Hrel Hwfargs.
  pose proof (Forall2_length Hrel) as Hlens.
  pose proof (default_val_rel_constr Sigma i num_args m args xs h Hlk Hwb Hml Hrel Hwfargs) as Hvr.
  destruct args as [ | v0 args' ].
  - destruct xs as [ | ? ? ]; [ | simpl in Hlens; discriminate ].
    inversion Hes; subst.
    eexists. split; [ | exact Hvr ].
    rewrite uci_nil. eapply eval_num; [ | | reflexivity ].
    + abs_max_length; abs_wB. lia.
    + apply lt_wB_of_nat. pose proof (nonblocks_until_le m num_args).
      abs_max_length; abs_wB. lia.
  - destruct xs as [ | x0 xs' ]; [ simpl in Hlens; discriminate | ].
    inversion Hes; subst.
    eexists. split; [ | exact Hvr ].
    rewrite uci_cons. eapply SemanticsSpec.eval_block;
      [ eapply Forall2_acc_pure; eassumption | ].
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
  forall h, val_rel Sigma uci uei upi (dinv Sigma) h v (compile_value Sigma v).
Proof.
  intros Hextr v. revert v.
  eapply (value_ind_strong
            (fun v => wf_value Sigma v ->
                      forall h, val_rel Sigma uci uei upi (dinv Sigma) h v (compile_value Sigma v))).
  - intros na b env IHenv Hwf h.
    cbn [compile_value].
    econstructor. intros h' Hi. split.
    + intros y w Hlk.
      unfold Malfunction.Ident.Map.find.
      rewrite lookup_map, Hlk. cbn [option_map].
      apply lookup_In_snd in Hlk as (q & Hin & <-).
      rewrite Forall_forall in IHenv. apply IHenv; [ exact Hin | ].
      inversion Hwf; subst.
      match goal with Hf : Forall _ env |- _ =>
        rewrite Forall_forall in Hf; now apply Hf end.
    + intros y Hlk.
      unfold Malfunction.Ident.Map.find. now rewrite lookup_map, Hlk.
  - intros i c args IHargs Hwf h.
    inversion Hwf as [ | i' m' args' num_args Hlk Hnth Hargs | | ]; subst.
    apply lookup_constructor_args_inv in Hlk as Hinv.
    destruct Hinv as (mb & ob & Hli & Hna).
    destruct (Hextr _ _ _ Hli) as [ Hwb Hml ].
    assert (Hwb' : List.length num_args < BinInt.Z.to_nat Malfunction.Int63.wB).
    { subst num_args. now rewrite length_map. }
    assert (Hml' : List.length args < int_to_nat PArray.max_length).
    { subst num_args. apply nth_error_map_inv in Hnth as (bb & Hbb & Hcs).
      rewrite <- Hcs. now apply (Hml _ _ Hbb). }
    assert (Hrel : Forall2 (val_rel Sigma uci uei upi (dinv Sigma) h) args
                     (map (compile_value Sigma) args)).
    { apply Forall2_map_self. rewrite Forall_forall in IHargs, Hargs.
      rewrite Forall_forall. intros a Ha. apply IHargs; auto. }
    pose proof (default_val_rel_constr Sigma i num_args c args
                  (map (compile_value Sigma) args) h Hlk Hwb' Hml' Hrel Hargs) as Hvr.
    destruct args as [ | a0 args' ]; cbn [compile_value map] in *; rewrite Hlk; exact Hvr.
  - intros mfix idx env IHenv Hwf h.
    cbn [compile_value].
    econstructor. intros h' Hi. split.
    + intros y w Hlk.
      unfold Malfunction.Ident.Map.find.
      rewrite lookup_map, Hlk. cbn [option_map].
      apply lookup_In_snd in Hlk as (q & Hin & <-).
      rewrite Forall_forall in IHenv. apply IHenv; [ exact Hin | ].
      inversion Hwf; subst.
      match goal with Hf : Forall _ env |- _ =>
        rewrite Forall_forall in Hf; now apply Hf end.
    + intros y Hlk.
      unfold Malfunction.Ident.Map.find. now rewrite lookup_map, Hlk.
  - intros p Hwf h. cbn [compile_value]. econstructor.
  - intros p env IHenv Hwf h. inversion Hwf.
Qed.

Theorem forward_sim_default `{Heap} Sigma Sigma' s t Gamma Gamma' h :
  extr_bounds Sigma ->
  env_rel (val_rel Sigma uci uei upi (dinv Sigma) h) Gamma Gamma' ->
  malfunction_env_rel Sigma uci uei upi (dinv Sigma) Sigma' h ->
  nolazy_globals Sigma ->
  nolazy s -> nolazy_env Gamma ->
  wf_globals Sigma ->
  EWellformed.wellformed (efl := mlf_named_flags) Sigma 0 s ->
  wf_env_val Sigma Gamma ->
  EWcbvEvalNamed.eval Sigma Gamma s t ->
  exists v, SemanticsSpec.eval Sigma' Gamma' h (compile Sigma uci uei upi s) h v /\
            val_rel Sigma uci uei upi (dinv Sigma) h t v.
Proof.
  intros Hextr HG HS Hglob Hs Hnl Hwfg Hwfs Hwfe Heval.
  eapply (forward_sim Sigma uci uei upi (dinv Sigma)
            (uci_correct_default Sigma)
            (fun globals locals h a p' Gamma Hp => unsupported_strings Sigma globals Gamma locals h a p' Hp)
            (fun globals locals h a p' Gamma Hp => unsupported_arrays Sigma globals Gamma locals h a p' Hp)
            uci_wf_default uei_wf_default upi_wf_default);
    eassumption.
Qed.

Theorem compile_correct_sim `{Heap} Sigma Sigma' s t Gamma Gamma' h :
  extr_bounds Sigma ->
  env_rel (val_rel Sigma uci uei upi (dinv Sigma) h) Gamma Gamma' ->
  malfunction_env_rel Sigma uci uei upi (dinv Sigma) Sigma' h ->
  nolazy_globals Sigma ->
  nolazy s -> nolazy_env Gamma ->
  wf_globals Sigma ->
  EWellformed.wellformed (efl := mlf_named_flags) Sigma 0 s ->
  wf_env_val Sigma Gamma ->
  EWcbvEvalNamed.eval Sigma Gamma s t ->
  SemanticsSpec.eval Sigma' Gamma' h (compile Sigma uci uei upi s) h (compile_value Sigma t).
Proof.
  intros Hextr HG HS Hglob Hs Hnl Hwfg Hwfs Hwfe Heval.
  destruct (forward_sim_default Sigma Sigma' s t Gamma Gamma' h
              Hextr HG HS Hglob Hs Hnl Hwfg Hwfs Hwfe Heval) as (v & Hev & Hrel).
  assert (Hwt : wf_value Sigma t) by (eapply eval_wf; eassumption).
  rewrite <- (val_rel_compile_value Sigma t Hwt h v Hrel).
  exact Hev.
Qed.

(* ------------------------------------------------------------------ *)
(* The framework route, packaged with the old [compile_correct]'s      *)
(* interface.  [compile_correct_wf] is a drop-in replacement for       *)
(* [compile_correct] that takes three extra well-formedness            *)
(* hypotheses and in exchange depends on neither [unsupported_lazy]    *)
(* nor [unsupported_force].                                            *)
(* ------------------------------------------------------------------ *)

Lemma default_env_rel `{Heap} Sigma Gamma Gamma' h :
  extr_bounds Sigma ->
  wf_env_val Sigma Gamma ->
  (forall na, Malfunction.Ident.Map.find na Gamma' =
     match lookup Gamma na with
     | Some v => compile_value Sigma v
     | _ => fail "notfound"
     end) ->
  env_rel (val_rel Sigma uci uei upi (dinv Sigma) h) Gamma Gamma'.
Proof.
  intros Hextr Hwfe HG. split.
  - intros y v Hlk. rewrite (HG y), Hlk.
    eapply default_val_rel; [ exact Hextr | ].
    eapply wf_env_lookup; eassumption.
  - intros y Hlk. now rewrite (HG y), Hlk.
Qed.

Lemma default_malfunction_env_rel `{Heap} Sigma Sigma' h :
  extr_bounds Sigma ->
  wf_globals Sigma ->
  malfunction_env_prop Sigma Sigma' ->
  malfunction_env_rel Sigma uci uei upi (dinv Sigma) Sigma' h.
Proof.
  intros Hextr Hwfg HS c decl body v Hdecl Hbody Heval.
  exists (compile_value Sigma v). split.
  - eapply HS; eassumption.
  - eapply default_val_rel; [ exact Hextr | ].
    eapply eval_wf; [ exact Hwfg | exact Heval | | constructor ].
    eapply wf_globals_body; eassumption.
Qed.

Theorem forward_sim_default_wf `{Heap} Sigma Sigma' s t Gamma Gamma' h :
  extr_bounds Sigma ->
  env_rel (val_rel Sigma uci uei upi (dinv Sigma) h) Gamma Gamma' ->
  malfunction_env_rel Sigma uci uei upi (dinv Sigma) Sigma' h ->
  wf_globals Sigma ->
  EWellformed.wellformed (efl := mlf_named_flags) Sigma 0 s ->
  wf_env_val Sigma Gamma ->
  EWcbvEvalNamed.eval Sigma Gamma s t ->
  exists v, SemanticsSpec.eval Sigma' Gamma' h (compile Sigma uci uei upi s) h v /\
            val_rel Sigma uci uei upi (dinv Sigma) h t v.
Proof.
  intros Hextr HG HS Hwfg Hwfs Hwfe Heval.
  eapply (forward_sim_wf Sigma uci uei upi (dinv Sigma)
            (uci_correct_default Sigma)
            (fun globals locals h a p' Gamma Hp => unsupported_strings Sigma globals Gamma locals h a p' Hp)
            (fun globals locals h a p' Gamma Hp => unsupported_arrays Sigma globals Gamma locals h a p' Hp)
            uci_wf_default uei_wf_default upi_wf_default);
    eassumption.
Qed.

(* The first hypothesis is spelled out rather than written [extr_bounds Sigma]
   (to which it is definitionally equal) so that this lemma is a literal drop-in
   for [compile_correct]: [intros] on the first goal behaves identically. *)
Lemma compile_correct_wf `{Heap} Sigma Sigma' s t Gamma Gamma' :
  (forall i mb ob, EGlobalEnv.lookup_inductive Sigma i = Some (mb, ob) ->
     #|ob.(EAst.ind_ctors)| < Z.to_nat Malfunction.Int63.wB /\
     forall n b, nth_error ob.(EAst.ind_ctors) n = Some b ->
       b.(EAst.cstr_nargs) < int_to_nat PArray.max_length) ->
  (forall na, Malfunction.Ident.Map.find na Gamma' =
     match lookup Gamma na with
     | Some v => compile_value Sigma v
     | _ => fail "notfound"
     end) ->
  malfunction_env_prop Sigma Sigma' ->
  wf_globals Sigma ->
  EWellformed.wellformed (efl := mlf_named_flags) Sigma 0 s ->
  wf_env_val Sigma Gamma ->
  EWcbvEvalNamed.eval Sigma Gamma s t ->
  forall h, SemanticsSpec.eval Sigma' Gamma' h (compile Sigma uci uei upi s) h (compile_value Sigma t).
Proof.
  intros Hextr HG HS Hwfg Hwfs Hwfe Heval h.
  destruct (forward_sim_default_wf Sigma Sigma' s t Gamma Gamma' h Hextr
              (default_env_rel Sigma Gamma Gamma' h Hextr Hwfe HG)
              (default_malfunction_env_rel Sigma Sigma' h Hextr Hwfg HS)
              Hwfg Hwfs Hwfe Heval) as (v & Hev & Hrel).
  assert (Hwt : wf_value Sigma t) by (eapply eval_wf; eassumption).
  now rewrite <- (val_rel_compile_value Sigma t Hwt h v Hrel).
Qed.
