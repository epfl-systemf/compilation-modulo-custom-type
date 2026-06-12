From Stdlib Require Import Arith Lia String List.
Import ListNotations.
Require Import Calculus CalculusHelpers Functionalize.
Open Scope list_scope.

Definition fresh_func_names (reg: type_registry) (Φ: fundefs): Prop :=
  (forall t cs,
      lookup_type reg t = Some cs ->
      lookup_fun Φ (elim_name t) = None) /\
  (forall t cs c a,
      lookup_type reg t = Some cs ->
      In (c, a) cs ->
      lookup_fun Φ (constr_name t c) = None) /\
  (forall tag c,
      lookup_fun Φ (arm_name tag c) = None) /\
  (forall tag c,
      lookup_fun Φ (default_arm_name tag c) = None).

Inductive wf_exp (reg: type_registry): exp -> Prop :=
| wf_var: forall x, wf_exp reg (Var x)
| wf_let: forall x e1 e2,
    wf_exp reg e1 -> wf_exp reg e2 -> wf_exp reg (Let x e1 e2)
| wf_call: forall f args,
    Forall (wf_exp reg) args -> wf_exp reg (Call f args)
| wf_constr: forall t c args constrs arg_types,
    lookup_type reg t = Some constrs ->
    In (c, arg_types) constrs ->
    length args = length arg_types ->
    Forall (fun ta => wf_exp reg (snd ta)) args ->
    wf_exp reg (Constr t c args)
| wf_elim: forall t scrut branches default constrs,
    lookup_type reg t = Some constrs ->
    (forall br, In br branches ->
      exists arg_types,
        In (branch_cname br, arg_types) constrs /\
        length (branch_binders br) = length arg_types) /\
    wf_exp reg scrut ->
    Forall (fun br => wf_exp reg (branch_body br)) branches ->
    wf_exp reg default ->
    wf_exp reg (Elim t scrut branches default)
| wf_thunk: forall f args,
    Forall (wf_exp reg) args -> wf_exp reg (Thunk f args)
| wf_apply: forall e args,
    wf_exp reg e -> Forall (wf_exp reg) args -> wf_exp reg (Apply e args).

Definition wf_fundefs (reg: type_registry) (Φ: fundefs): Prop :=
  forall f xs body tlab,
    lookup_fun Φ f = Some (xs, body, tlab) -> wf_exp reg body.

Definition wf_input (reg: type_registry) (Φ: fundefs): Prop :=
  fresh_func_names reg Φ /\ wf_fundefs reg Φ.

Lemma var_mem_In:
  forall x xs, var_mem x xs = true <-> In x xs.
Proof.
  intros x xs. induction xs as [|y ys IH]; simpl; split; intros H.
  - discriminate.
  - contradiction.
  - destruct (String.eqb x y) eqn:E.
    + left. apply String.eqb_eq in E. symmetry. exact E.
    + right. apply IH. exact H.
  - destruct H as [<-|H].
    + rewrite String.eqb_refl. reflexivity.
    + destruct (String.eqb x y); [reflexivity| apply IH; exact H].
Qed.

Lemma var_mem_In_false:
  forall x xs, var_mem x xs = false <-> ~ In x xs.
Proof.
  intros x xs. split; intros H.
  - intros Hin. apply var_mem_In in Hin. congruence.
  - destruct (var_mem x xs) eqn:E; [|reflexivity].
    apply var_mem_In in E. contradiction.
Qed.

Lemma In_remove_var:
  forall x y xs, In y (remove_var x xs) <-> y <> x /\ In y xs.
Proof.
  intros x y xs. induction xs as [|z zs IH]; simpl; split; intros H.
  - contradiction.
  - destruct H as [_ []].
  - destruct (String.eqb x z) eqn:E.
    + apply IH in H. destruct H as [Hne Hin]. split; [exact Hne|right;exact Hin].
    + simpl in H. destruct H as [<-|H].
      * split. { intros ->. rewrite String.eqb_refl in E. discriminate. } left;reflexivity.
      * apply IH in H. destruct H as [Hne Hin]. split; [exact Hne|right;exact Hin].
  - destruct H as [Hne [Heq|Hin]].
    + subst z. assert (E: String.eqb x y = false).
      { destruct (String.eqb x y) eqn:E; [|reflexivity].
        apply String.eqb_eq in E. symmetry in E. contradiction. }
      rewrite E. simpl. left. reflexivity.
    + destruct (String.eqb x z) eqn:E.
      * apply IH. split; assumption.
      * simpl. right. apply IH. split; assumption.
Qed.

Lemma In_remove_vars:
  forall xs y ys, In y (remove_vars xs ys) <-> ~ In y xs /\ In y ys.
Proof.
  induction xs as [|x xs IH]; intros y ys; simpl.
  - split; [intros H; split; [tauto|exact H]| intros [_ H]; exact H].
  - rewrite IH, In_remove_var. split.
    + intros [Hnx [Hne Hin]]. split. { intros [->|Hxin]; [contradiction|contradiction]. } exact Hin.
    + intros [Hnin Hin]. split; [|split].
      * intros Hxin. apply Hnin. right. exact Hxin.
      * intros ->. apply Hnin. left. reflexivity.
      * exact Hin.
Qed.

Lemma In_dedup_vars:
  forall x xs, In x (dedup_vars xs) <-> In x xs.
Proof.
  intros x xs. induction xs as [|y ys IH]; simpl; [reflexivity|].
  destruct (var_mem y ys) eqn:E.
  - rewrite IH. split; [intros H; right; exact H|].
    intros [<-|H]; [apply var_mem_In; exact E|exact H].
  - simpl. rewrite IH. reflexivity.
Qed.

Lemma find_branch_In:
  forall branches c br,
    find_branch branches c = Some br -> In br branches.
Proof.
  induction branches as [|b bs IH]; intros c br H; simpl in H.
  - discriminate.
  - destruct (String.eqb c (branch_cname b)) eqn:E.
    + injection H as <-. left; reflexivity.
    + right. eapply IH; eauto.
Qed.

Lemma lookup_extend_env_list_notin:
  forall σ xs vs y,
    ~ In y xs ->
    lookup (extend_env_list σ xs vs) y = lookup σ y.
Proof.
  intros σ xs. revert σ. induction xs as [|x xs IH]; intros σ [|v vs] y Hni;
    simpl; try reflexivity.
  destruct (String.eqb y x) eqn:E.
  - apply String.eqb_eq in E. subst y. exfalso. apply Hni. left; reflexivity.
  - apply IH. intros Hin. apply Hni. right. exact Hin.
Qed.

Lemma lookup_extend_env_list_in_agree:
  forall σ σ' xs vs y,
    In y xs ->
    length xs = length vs ->
    lookup (extend_env_list σ xs vs) y =
    lookup (extend_env_list σ' xs vs) y.
Proof.
  intros σ σ' xs. revert σ σ'. induction xs as [|x xs IH]; intros σ σ' [|v vs] y Hin Hlen;
    simpl in *; try discriminate.
  - contradiction.
  - destruct (String.eqb y x) eqn:E; [reflexivity|].
    apply IH; [|congruence].
    destruct Hin as [<-|H]; [|exact H].
    rewrite String.eqb_refl in E. discriminate.
Qed.

Lemma eval_env_extension_mut:
  forall reg Φ,
    (forall σ e v, eval reg Φ σ e v ->
       forall σ',
         (forall x, In x (free_vars e) -> lookup σ x = lookup σ' x) ->
         eval reg Φ σ' e v) /\
    (forall σ args vs, eval_args reg Φ σ args vs ->
       forall σ',
         (forall x, In x (flat_map free_vars args) -> lookup σ x = lookup σ' x) ->
         eval_args reg Φ σ' args vs).
Proof.
  intros reg Φ.
  apply (eval_mut reg Φ
    (fun σ e v => forall σ',
       (forall x, In x (free_vars e) -> lookup σ x = lookup σ' x) ->
       eval reg Φ σ' e v)
    (fun σ args vs => forall σ',
       (forall x, In x (flat_map free_vars args) -> lookup σ x = lookup σ' x) ->
       eval_args reg Φ σ' args vs)).
  - intros σ x v Hlk σ' Hagree. apply eval_var.
    rewrite <- Hagree by (simpl; left; reflexivity). exact Hlk.
  - intros σ x e1 e2 v1 v Hev1 IH1 Hev2 IH2 σ' Hagree.
    eapply eval_let.
    + apply IH1. intros y Hin. apply Hagree. simpl. apply in_or_app; left; exact Hin.
    + apply IH2. intros y Hin. simpl.
      destruct (String.eqb y x) eqn:E.
      * reflexivity.
      * apply Hagree. simpl. apply in_or_app; right.
        apply In_remove_var. split; [|exact Hin].
        intros ->. rewrite String.eqb_refl in E. discriminate.
  - intros σ f xs body tlab args vs v Hlk Hlen Hev_args IHargs Htypes Hev_body IHbody σ' Hagree.
    eapply eval_call.
    + exact Hlk.
    + exact Hlen.
    + apply IHargs. intros y Hin. apply Hagree. simpl. exact Hin.
    + exact Htypes.
    + exact Hev_body.
  - intros σ t c targs vs Hhas Hev_targs IHtargs Hht σ' Hagree.
    apply eval_constr; try assumption.
    apply IHtargs. intros y Hin. apply Hagree. simpl.
    apply in_flat_map in Hin as [x [Hin1 Hin2]].
    apply in_flat_map.
    apply in_map_iff in Hin1 as [[x0 x1] [Hx Hin1]]; subst x.
    eexists; eauto.
  - intros σ t scrut branches default c vs br v Hev_s IHs Hfind Hlen Hev_b IHb σ' Hagree.
    eapply eval_elim_hit.
    + apply IHs. intros y Hin. apply Hagree. simpl. apply in_or_app; left; exact Hin.
    + exact Hfind.
    + exact Hlen.
    + apply IHb. intros y Hin.
      destruct (in_dec String.string_dec y (branch_binders br)) as [Hyb|Hyb].
      * apply lookup_extend_env_list_in_agree; [exact Hyb|exact Hlen].
      * rewrite !lookup_extend_env_list_notin by exact Hyb.
        apply Hagree. simpl. apply in_or_app; right. apply in_or_app; left.
        apply in_flat_map. exists br. split.
        { apply (find_branch_In branches c br Hfind). }
        apply In_remove_vars. split; [exact Hyb|exact Hin].
  - intros σ t scrut branches default c vs v Hev_s IHs Hfind Hev_d IHd σ' Hagree.
    eapply eval_elim_miss.
    + apply IHs. intros y Hin. apply Hagree. simpl. apply in_or_app; left; exact Hin.
    + exact Hfind.
    + apply IHd. intros y Hin. apply Hagree. simpl.
      apply in_or_app; right. apply in_or_app; right. exact Hin.
  - intros σ f args vs Hev_args IHargs σ' Hagree.
    apply eval_thunk. apply IHargs. intros y Hin. apply Hagree. simpl. exact Hin.
  - intros σ e_k args f vs_captured vs_args params body tlab v
           Hev_k IHk Hev_args IHargs Hlk Hlen Htypes Hev_body IHbody σ' Hagree.
    eapply eval_apply.
    + apply IHk. intros y Hin. apply Hagree. simpl. apply in_or_app; left; exact Hin.
    + apply IHargs. intros y Hin. apply Hagree. simpl. apply in_or_app; right; exact Hin.
    + exact Hlk.
    + exact Hlen.
    + exact Htypes.
    + exact Hev_body.
  - intros σ σ' Hagree. apply eval_args_nil.
  - intros σ e es v vs Hev IH Hev_args IHargs σ' Hagree.
    apply eval_args_cons.
    + apply IH. intros y Hin. apply Hagree. simpl. apply in_or_app; left; exact Hin.
    + apply IHargs. intros y Hin. apply Hagree. simpl. apply in_or_app; right; exact Hin.
Qed.

Lemma eval_env_extension:
  forall reg Φ σ σ' e v,
    (forall x, In x (free_vars e) -> lookup σ x = lookup σ' x) ->
    eval reg Φ σ e v ->
    eval reg Φ σ' e v.
Proof.
  intros reg Φ σ σ' e v Hagree Hev.
  destruct (eval_env_extension_mut reg Φ) as [H _].
  eapply H; eauto.
Qed.

Lemma lookup_fun_app_None:
  forall Φ1 Φ2 f,
    lookup_fun Φ1 f = None ->
    lookup_fun (Φ1 ++ Φ2) f = lookup_fun Φ2 f.
Proof.
  induction Φ1 as [|[[[g xs] body] tlab] rest IH]; intros Φ2 f H; simpl in *.
  - reflexivity.
  - destruct (String.eqb f g) eqn:E; [discriminate|]. apply IH; exact H.
Qed.

Lemma lookup_fun_app_first:
  forall Φ1 Φ2 f r,
    lookup_fun Φ1 f = Some r ->
    lookup_fun (Φ1 ++ Φ2) f = Some r.
Proof.
  induction Φ1 as [|[[[g xs] body] tlab] rest IH]; intros Φ2 f r H; simpl in *.
  - discriminate.
  - destruct (String.eqb f g) eqn:E.
    + exact H.
    + apply IH; exact H.
Qed.

Lemma lookup_type_in:
  forall reg t cs,
    lookup_type reg t = Some cs ->
    In (t, cs) reg.
Proof.
  induction reg as [|[t' cs'] rest IH]; intros t cs H; simpl in *.
  - discriminate.
  - destruct (String.eqb t t') eqn:E.
    + injection H as <-. apply String.eqb_eq in E. subst t'. left; reflexivity.
    + right. apply IH; exact H.
Qed.

Definition fundef_name (fd: fundef): var :=
  let '(f, _, _, _) := fd in f.

Definition wf_reg_names (reg: type_registry): Prop :=
  NoDup (map fundef_name (gen_type_fundefs reg)).

Lemma lookup_fun_NoDup_In:
  forall Φ f xs body tlab,
    NoDup (map fundef_name Φ) ->
    In (f, xs, body, tlab) Φ ->
    lookup_fun Φ f = Some (xs, body, tlab).
Proof.
  induction Φ as [|[[[g xs'] body'] tlab'] rest IH]; intros f xs body tlab Hnd Hin;
    simpl in *.
  - contradiction.
  - inversion Hnd as [|? ? Hnotin Hnd_rest]; subst.
    destruct Hin as [Heq|Hin].
    + injection Heq as <- <- <- <-. rewrite String.eqb_refl. reflexivity.
    + destruct (String.eqb f g) eqn:E.
      * apply String.eqb_eq in E. subst g. exfalso.
        apply Hnotin. apply in_map_iff. exists (f, xs, body, tlab).
        split; [reflexivity|exact Hin].
      * apply IH; assumption.
Qed.

Lemma In_gen_elim_fundef:
  forall reg t cs,
    lookup_type reg t = Some cs ->
    In (gen_elim_fundef t cs) (gen_type_fundefs reg).
Proof.
  intros reg t cs Hlk.
  apply lookup_type_in in Hlk.
  unfold gen_type_fundefs.
  apply in_flat_map. exists (t, cs). split; [exact Hlk|].
  simpl. left. reflexivity.
Qed.

Lemma In_gen_constr_wrapper:
  forall reg t cs c arg_types,
    lookup_type reg t = Some cs ->
    In (c, arg_types) cs ->
    In (gen_constr_wrapper t (c, arg_types)) (gen_type_fundefs reg).
Proof.
  intros reg t cs c arg_types Hlk Hin.
  apply lookup_type_in in Hlk.
  unfold gen_type_fundefs.
  apply in_flat_map. exists (t, cs). split; [exact Hlk|].
  simpl. right. apply in_map_iff. exists (c, arg_types). split; [reflexivity|exact Hin].
Qed.

Lemma lookup_fun_functionalize_elim:
  forall reg Φ t constrs,
    wf_reg_names reg ->
    lookup_type reg t = Some constrs ->
    lookup_fun (functionalize_fundefs reg Φ) (elim_name t)
      = Some (snd (fst (fst (gen_elim_fundef t constrs))),
              snd (fst (gen_elim_fundef t constrs)),
              snd (gen_elim_fundef t constrs)).
Proof.
  intros reg Φ t constrs Hwf Hlk.
  unfold functionalize_fundefs.
  destruct (functionalize_fundefs_aux reg 0 Φ) as [st_end Φ'] eqn:Eaux.
  pose proof (In_gen_elim_fundef _ _ _ Hlk) as HIn.
  destruct (gen_elim_fundef t constrs) as [[[f_e xs_e] body_e] tlab_e] eqn:Egef.
  simpl.
  assert (Hfe: f_e = elim_name t).
  { unfold gen_elim_fundef in Egef. injection Egef as Hfe _ _ _. symmetry; exact Hfe. }
  subst f_e.
  pose proof (lookup_fun_NoDup_In _ (elim_name t) xs_e body_e tlab_e Hwf HIn) as Hlf.
  apply lookup_fun_app_first with (Φ2 := Φ') in Hlf.
  exact Hlf.
Qed.

Lemma lookup_fun_functionalize_constr:
  forall reg Φ t c arg_types constrs,
    wf_reg_names reg ->
    lookup_type reg t = Some constrs ->
    In (c, arg_types) constrs ->
    lookup_fun (functionalize_fundefs reg Φ) (constr_name t c)
      = Some (snd (fst (fst (gen_constr_wrapper t (c, arg_types)))),
            snd (fst (gen_constr_wrapper t (c, arg_types))),
            snd (gen_constr_wrapper t (c, arg_types))).
Proof.
  intros reg Φ t c arg_types constrs Hwf Hlk Hin.
  unfold functionalize_fundefs.
  destruct (functionalize_fundefs_aux reg 0 Φ) as [st_end Φ'] eqn:Eaux.
  pose proof (In_gen_constr_wrapper _ _ _ _ _ Hlk Hin) as HIn.
  unfold gen_constr_wrapper in *. simpl in *.
  pose proof (lookup_fun_NoDup_In (gen_type_fundefs reg) (constr_name t c)
                _ _ _ Hwf HIn) as Hlk2.
  apply lookup_fun_app_first with (Φ2 := Φ') in Hlk2. rewrite Hlk2.
  reflexivity.
Qed.

Lemma fresh_func_names_differ_arm:
  forall reg Φ f r,
    fresh_func_names reg Φ ->
    lookup_fun Φ f = Some r ->
    forall tag c, f <> arm_name tag c.
Proof.
  intros reg Φ f r [_ [_ [Harm _]]] Hlk tag c Heq.
  rewrite Heq in Hlk. rewrite Harm in Hlk. discriminate.
Qed.

Lemma fresh_func_names_differ_default_arm:
  forall reg Φ f r,
    fresh_func_names reg Φ ->
    lookup_fun Φ f = Some r ->
    forall tag c, f <> default_arm_name tag c.
Proof.
  intros reg Φ f r [_ [_ [_ Hdef]]] Hlk tag c Heq.
  rewrite Heq in Hlk. rewrite Hdef in Hlk. discriminate.
Qed.

Lemma fresh_func_names_differ_elim:
  forall reg Φ f r,
    fresh_func_names reg Φ ->
    lookup_fun Φ f = Some r ->
    forall t cs, lookup_type reg t = Some cs -> f <> elim_name t.
Proof.
  intros reg Φ f r [Helim _] Hlk t cs Hlkt Heq.
  rewrite Heq in Hlk. rewrite (Helim _ _ Hlkt) in Hlk. discriminate.
Qed.

Lemma fresh_func_names_differ_constr:
  forall reg Φ f r,
    fresh_func_names reg Φ ->
    lookup_fun Φ f = Some r ->
    forall t cs c a, lookup_type reg t = Some cs -> In (c, a) cs ->
      f <> constr_name t c.
Proof.
  intros reg Φ f r [_ [Hcon _]] Hlk t cs c a Hlkt Hin Heq.
  rewrite Heq in Hlk. rewrite (Hcon _ _ _ _ Hlkt Hin) in Hlk. discriminate.
Qed.

Lemma lookup_fun_gen_type_fundefs_none:
  forall reg f,
    NoDup (map fst reg) ->
    (forall t cs, lookup_type reg t = Some cs -> f <> elim_name t) ->
    (forall t cs c a, lookup_type reg t = Some cs -> In (c, a) cs ->
       f <> constr_name t c) ->
    lookup_fun (gen_type_fundefs reg) f = None.
Proof.
  intros reg f Hnd Hne_elim Hne_con.
  unfold gen_type_fundefs. induction reg as [|[t' cs'] rest IH]; simpl; [reflexivity|].
  inversion Hnd as [|? ? Hnotin Hnd_rest]; subst.
  destruct (String.eqb f (elim_name t')) eqn:E.
  - apply String.eqb_eq in E. exfalso. apply (Hne_elim t' cs').
    + simpl. rewrite String.eqb_refl. reflexivity.
    + exact E.
  - rewrite lookup_fun_app_None.
    + apply IH; [exact Hnd_rest| |].
      * intros t cs Hlk.
        destruct (String.eqb t t') eqn:Et.
        -- apply String.eqb_eq in Et. subst t'.
           apply (Hne_elim t cs'). simpl. rewrite String.eqb_refl. reflexivity.
        -- apply (Hne_elim t cs). simpl. rewrite Et. exact Hlk.
      * intros t cs c a Hlk Hin.
        apply (Hne_con t cs c a); [|exact Hin].
        simpl. destruct (String.eqb t t') eqn:Et.
        -- apply String.eqb_eq in Et. subst t'.
           exfalso. apply Hnotin.
           assert (Hlk_in: forall reg' t cs, lookup_type reg' t = Some cs -> In t (map fst reg')).
           { intros reg'. induction reg' as [|[ta csa] reg2 IHr]; intros tx csx Hl;
               simpl in *; [discriminate|].
             destruct (String.eqb tx ta) eqn:Etx.
             - apply String.eqb_eq in Etx. left; symmetry; exact Etx.
             - right. eapply IHr; eauto. }
           eapply Hlk_in; eauto.
        -- exact Hlk.
    + clear IH.
      assert (Hcons_fresh: forall c a, In (c, a) cs' -> f <> constr_name t' c).
      { intros c a Hin. apply (Hne_con t' cs' c a); [|exact Hin].
        simpl. rewrite String.eqb_refl. reflexivity. }
      clear Hne_elim Hne_con E. revert Hcons_fresh.
      induction cs' as [|[c' a'] cs'' IHcs]; intros Hcons_fresh; simpl; [reflexivity|].
      destruct (String.eqb f (constr_name t' c')) eqn:E2.
      * apply String.eqb_eq in E2.
        exfalso. eapply Hcons_fresh; [|exact E2]. left. reflexivity.
      * apply IHcs.
        -- simpl. apply NoDup_cons; assumption.
        -- intros c a Hin. apply (Hcons_fresh c a). right. exact Hin.
Qed.

Lemma functionalize_fundef_name_xs:
  forall reg st fd st' fd' new_fds,
    functionalize_fundef reg st fd = (st', fd', new_fds) ->
    fundef_name fd' = fundef_name fd /\
    fst (fst (fst fd')) = fst (fst (fst fd)) /\
    snd (fst (fst fd')) = snd (fst (fst fd)) /\
    snd fd' = snd fd.
Proof.
  intros reg st [[[f xs] body] tlab] st' fd' new_fds Heq.
  unfold functionalize_fundef in Heq.
  destruct (func_exp reg st body) as [[st1 body'] fds1] eqn:E.
  injection Heq as Hst Hfd Hfds. subst fd'. simpl. tauto.
Qed.

Lemma lookup_fun_functionalize_arm:
  forall reg st e tag c binders body tlab fds_extra st' e',
    func_exp reg st e = (st', e', fds_extra) ->
    In (arm_name tag c, binders, body, tlab) fds_extra ->
    True.
Proof. intros. exact I. Qed.

Definition Φ_full_compat (reg: type_registry) (Φ Φ_full: fundefs): Prop :=
  (forall f xs body tlab,
     lookup_fun Φ f = Some (xs, body, tlab) ->
     exists st_before st_after body' fds_extra,
       func_exp reg st_before body = (st_after, body', fds_extra) /\
       lookup_fun Φ_full f = Some (xs, body', tlab) /\
       (forall g xs' body' tlab',
          In (g, xs', body', tlab') fds_extra ->
          lookup_fun Φ_full g = Some (xs', body', tlab'))) /\
  (forall t cs,
     lookup_type reg t = Some cs ->
     lookup_fun Φ_full (elim_name t)
       = Some (snd (fst (fst (gen_elim_fundef t cs))),
               snd (fst (gen_elim_fundef t cs)),
               snd (gen_elim_fundef t cs))) /\
  (forall t cs c arg_types,
     lookup_type reg t = Some cs ->
     In (c, arg_types) cs ->
     lookup_fun Φ_full (constr_name t c)
       = Some (snd (fst (fst (gen_constr_wrapper t (c, arg_types)))),
               snd (fst (gen_constr_wrapper t (c, arg_types))),
               snd (gen_constr_wrapper t (c, arg_types)))).

Fixpoint func_list_top (reg: type_registry) (st: nat) (xs: list exp) {struct xs}:
  nat * list exp * fundefs :=
  match xs with
  | [] => (st, [], [])
  | y :: rest =>
      let '(st1, y', fds1) := func_exp reg st y in
      let '(st2, rest', fds2) := func_list_top reg st1 rest in
      (st2, y' :: rest', fds1 ++ fds2)
  end.

Lemma map_fst_combine:
  forall (A B: Type) (l: list A) (l': list B),
    Datatypes.length l = Datatypes.length l' ->
    map fst (combine l l') = l.
Proof.
  induction l as [|x l IH]; intros [|y l'] Hlen; simpl in *;
    try discriminate; try reflexivity.
  rewrite IH; [reflexivity|congruence].
Qed.

Lemma map_snd_combine:
  forall (A B: Type) (l: list A) (l': list B),
    Datatypes.length l = Datatypes.length l' ->
    map snd (combine l l') = l'.
Proof.
  induction l as [|x l IH]; intros [|y l'] Hlen; simpl in *;
    try discriminate; try reflexivity.
  rewrite IH; [reflexivity|congruence].
Qed.

Lemma arg_param_names_length:
  forall k, Datatypes.length (arg_param_names k) = k.
Proof.
  induction k as [|k IH]; simpl; [reflexivity|].
  rewrite length_app; simpl; lia.
Qed.

Lemma append_length_string:
  forall s1 s2, String.length (s1 ++ s2)%string = String.length s1 + String.length s2.
Proof.
  induction s1; intros s2; simpl; [reflexivity|]. rewrite IHs1; reflexivity.
Qed.

Lemma nat_to_unary_length:
  forall k, String.length (nat_to_unary k) = k.
Proof.
  induction k; simpl; [reflexivity|]. rewrite IHk; reflexivity.
Qed.

Lemma arg_param_name_inj:
  forall n m, arg_param_name n = arg_param_name m -> n = m.
Proof.
  intros n m H. unfold arg_param_name in H.
  apply (f_equal String.length) in H.
  rewrite !append_length_string in H. simpl in H.
  rewrite !nat_to_unary_length in H. lia.
Qed.

Lemma In_arg_param_names:
  forall k x, In x (arg_param_names k) -> exists n, n < k /\ x = arg_param_name n.
Proof.
  induction k as [|k IH]; intros x Hin; simpl in *; [contradiction|].
  apply in_app_iff in Hin. destruct Hin as [Hin|[<-|[]]].
  - apply IH in Hin as [n [Hn ->]]. exists n. split; [lia|reflexivity].
  - exists k. split; [lia|reflexivity].
Qed.

Lemma arg_param_names_NoDup:
  forall k, NoDup (arg_param_names k).
Proof.
  induction k as [|k IH]; simpl; [constructor|].
  apply NoDup_app; [exact IH | constructor; [intros []|constructor] |].
  intros x Hin1 Hin2. simpl in Hin2. destruct Hin2 as [<-|[]].
  apply In_arg_param_names in Hin1 as [n [Hn Heq]].
  apply arg_param_name_inj in Heq. lia.
Qed.

Lemma lookup_extend_env_list_in:
  forall σ xs vs y i,
    NoDup xs ->
    length xs = length vs ->
    nth_error xs i = Some y ->
    lookup (extend_env_list σ xs vs) y = nth_error vs i.
Proof.
  intros σ xs. revert σ. induction xs as [|x xs IH]; intros σ [|v vs] y [|i] Hnd Hlen Hnth;
    simpl in *; try discriminate.
  - injection Hnth as <-. rewrite String.eqb_refl. reflexivity.
  - inversion Hnd as [|? ? Hnotin Hnd_rest]; subst.
    pose proof (nth_error_In _ _ Hnth) as Hin_xs.
    destruct (String.eqb y x) eqn:E.
    + apply String.eqb_eq in E. subst x. contradiction.
    + apply IH; [exact Hnd_rest | congruence | exact Hnth].
Qed.

Definition lookup_or_default (σ: env) (x: var): value :=
  match lookup σ x with
  | Some v => v
  | None => VThunk ""%string []
  end.

Definition elim_thunk_value (tag: nat) (branches': list branch)
                             (default_fvs: list var)
                             (σ: env)
                             (ca: cname * list typename): value :=
  let '(c, _) := ca in
  match find_user_branch branches' c with
  | Some br =>
      let '(_, binders, body) := br in
      let fvs := dedup_vars (remove_vars binders (free_vars body)) in
      VThunk (arm_name tag c) (map (lookup_or_default σ) fvs)
  | None =>
      VThunk (default_arm_name tag c) (map (lookup_or_default σ) default_fvs)
  end.

Fixpoint func_brs_top (reg: type_registry) (st: nat) (brs: list branch)
                       {struct brs}: nat * list branch * fundefs :=
  match brs with
  | [] => (st, [], [])
  | br :: rest =>
      let '(c, bs, body) := br in
      let '(st1, body', fds1) := func_exp reg st body in
      let '(st2, rest', fds2) := func_brs_top reg st1 rest in
      (st2, (c, bs, body') :: rest', fds1 ++ fds2)
  end.

Fixpoint func_typed_list_top (reg: type_registry) (st: nat)
                              (xs: list (typename * exp))
                              {struct xs}: nat * list exp * fundefs :=
  match xs with
  | [] => (st, [], [])
  | (_, y) :: rest =>
      let '(st1, y', fds1) := func_exp reg st y in
      let '(st2, rest', fds2) := func_typed_list_top reg st1 rest in
      (st2, y' :: rest', fds1 ++ fds2)
  end.

Lemma func_typed_list_top_eq:
  forall reg targs st,
    func_typed_list_top reg st targs = func_list_top reg st (map snd targs).
Proof.
  induction targs as [|[ty y] rest IH]; intros st.
  - reflexivity.
  - cbn [func_typed_list_top map func_list_top snd].
    destruct (func_exp reg st y) as [[st1 y'] fds1] eqn:Ey.
    rewrite (IH st1). reflexivity.
Qed.

Lemma func_exp_Call_unfold:
  forall reg st f args,
    func_exp reg st (Call f args)
    = (let '(st', args', fds) := func_list_top reg st args in
       (st', Call f args', fds)).
Proof.
  intros reg st f args. revert st. induction args as [|x rest IH]; intros st.
  - reflexivity.
  - cbn -[func_list_top]. cbn [func_list_top].
    destruct (func_exp reg st x) as [[st1 x'] fds1] eqn:Ex.
    specialize (IH st1). cbn -[func_list_top] in IH.
    destruct (func_list_top reg st1 rest) as [[st2 rest'] fds2] eqn:Erest.
    match type of IH with
    | ?lhs = ?rhs => assert (Hloc: lhs = (st2, Call f rest', fds2)) by exact IH
    end.
    clear IH.
    revert Hloc.
    set (loc := (fix func_list (s: nat) (xs: list exp) {struct xs}:
                  nat * list exp * fundefs :=
                  match xs with
                  | [] => (s, [], [])
                  | y :: r =>
                      let '(sA, y', fA) := func_exp reg s y in
                      let '(sB, r', fB) := func_list sA r in
                      (sB, y' :: r', fA ++ fB)
                  end) st1 rest).
    destruct loc as [[stL argsL] fdsL]. intros Hloc.
    injection Hloc as Hst Hargs Hfds. subst. reflexivity.
Qed.

Lemma func_exp_Thunk_unfold:
  forall reg st f args,
    func_exp reg st (Thunk f args)
    = (let '(st', args', fds) := func_list_top reg st args in
       (st', Thunk f args', fds)).
Proof.
  intros reg st f args. revert st. induction args as [|x rest IH]; intros st.
  - reflexivity.
  - cbn -[func_list_top]. cbn [func_list_top].
    destruct (func_exp reg st x) as [[st1 x'] fds1] eqn:Ex.
    specialize (IH st1). cbn -[func_list_top] in IH.
    destruct (func_list_top reg st1 rest) as [[st2 rest'] fds2] eqn:Erest.
    match type of IH with
    | ?lhs = ?rhs => assert (Hloc: lhs = (st2, Thunk f rest', fds2)) by exact IH
    end.
    clear IH. revert Hloc.
    set (loc := (fix func_list (s: nat) (xs: list exp) {struct xs}:
                  nat * list exp * fundefs :=
                  match xs with
                  | [] => (s, [], [])
                  | y :: r =>
                      let '(sA, y', fA) := func_exp reg s y in
                      let '(sB, r', fB) := func_list sA r in
                      (sB, y' :: r', fA ++ fB)
                  end) st1 rest).
    destruct loc as [[stL argsL] fdsL]. intros Hloc.
    injection Hloc as Hst Hargs Hfds. subst. reflexivity.
Qed.

Lemma func_exp_Elim_unfold_None:
  forall reg st t scrut branches default,
    lookup_type reg t = None ->
    func_exp reg st (Elim t scrut branches default)
    = (let '(st1, scrut', fds_s) := func_exp reg st scrut in
       let '(st2, default', fds_d) := func_exp reg st1 default in
       let st3 := S st2 in
       let '(st4, branches', fds_b) := func_brs_top reg st3 branches in
       (st4, Elim t scrut' branches' default', fds_s ++ fds_d ++ fds_b)).
Proof.
  intros reg st t scrut branches default Hlk.
  assert (Hloc: forall s a, (fix func_brs (s0: nat) (brs: list branch)
                              {struct brs}: nat * list branch * fundefs :=
                              match brs with
                              | [] => (s0, [], [])
                              | br :: r =>
                                  let '(c, bs, body) := br in
                                  let '(sA, body', fA) := func_exp reg s0 body in
                                  let '(sB, r', fB) := func_brs sA r in
                                  (sB, (c, bs, body') :: r', fA ++ fB)
                              end) s a = func_brs_top reg s a).
  { intros s a. revert s. induction a as [|[[c bs] body] rest IH]; intros s.
    - reflexivity.
    - cbn -[func_brs_top]. cbn [func_brs_top].
      destruct (func_exp reg s body) as [[sA body'] fdsA] eqn:Ex.
      rewrite IH. reflexivity. }
  cbn -[func_brs_top]. rewrite Hlk.
  destruct (func_exp reg st scrut) as [[st1 scrut'] fds_s] eqn:Es.
  destruct (func_exp reg st1 default) as [[st2 default'] fds_d] eqn:Ed.
  rewrite Hloc. reflexivity.
Qed.

Lemma func_exp_Elim_unfold_Some:
  forall reg st t scrut branches default constrs,
    lookup_type reg t = Some constrs ->
    func_exp reg st (Elim t scrut branches default)
    = (let '(st1, scrut', fds_s) := func_exp reg st scrut in
       let '(st2, default', fds_d) := func_exp reg st1 default in
       let tag := st2 in
       let st3 := S st2 in
       let '(st4, branches', fds_b) := func_brs_top reg st3 branches in
       let user_arms: fundefs :=
         map (fun br: branch =>
                let '(c, binders, body) := br in
                let fvs := dedup_vars (remove_vars binders (free_vars body)) in
                (arm_name tag c,
                 map (fun x => (x, @None typename)) (fvs ++ binders),
                 body, None))
             branches' in
       let default_fvs := dedup_vars (free_vars default') in
       let default_arms: fundefs :=
         flat_map (fun ca: cname * list typename =>
                    let '(c, arg_types) := ca in
                    match find_user_branch branches' c with
                    | Some _ => []
                    | None =>
                        let dummies := default_dummy_names (length arg_types) in
                        [(default_arm_name tag c,
                          map (fun x => (x, @None typename))
                              (default_fvs ++ dummies),
                          default', None)]
                    end)
                  constrs in
       let thunks: list exp :=
         map (fun ca: cname * list typename =>
                let '(c, _) := ca in
                match find_user_branch branches' c with
                | Some br =>
                    let '(_, binders, body) := br in
                    let fvs := dedup_vars (remove_vars binders (free_vars body)) in
                    Thunk (arm_name tag c) (vars_of fvs)
                | None =>
                    Thunk (default_arm_name tag c) (vars_of default_fvs)
                end)
             constrs in
       (st4, Call (elim_name t) (scrut' :: thunks),
             fds_s ++ fds_d ++ fds_b ++ user_arms ++ default_arms)).
Proof.
  intros reg st t scrut branches default constrs Hlk.
  assert (Hloc: forall s a, (fix func_brs (s0: nat) (brs: list branch)
                              {struct brs}: nat * list branch * fundefs :=
                              match brs with
                              | [] => (s0, [], [])
                              | br :: r =>
                                  let '(c, bs, body) := br in
                                  let '(sA, body', fA) := func_exp reg s0 body in
                                  let '(sB, r', fB) := func_brs sA r in
                                  (sB, (c, bs, body') :: r', fA ++ fB)
                              end) s a = func_brs_top reg s a).
  { intros s a. revert s. induction a as [|[[c bs] body] rest IH]; intros s.
    - reflexivity.
    - cbn -[func_brs_top]. cbn [func_brs_top].
      destruct (func_exp reg s body) as [[sA body'] fdsA] eqn:Ex.
      rewrite IH. reflexivity. }
  cbn -[func_brs_top]. rewrite Hlk.
  destruct (func_exp reg st scrut) as [[st1 scrut'] fds_s] eqn:Es.
  destruct (func_exp reg st1 default) as [[st2 default'] fds_d] eqn:Ed.
  rewrite Hloc. reflexivity.
Qed.

Lemma func_brs_top_branch_cname:
  forall reg st brs st' brs' fds,
    func_brs_top reg st brs = (st', brs', fds) ->
    map branch_cname brs' = map branch_cname brs.
Proof.
  intros reg st brs. revert st. induction brs as [|[[c bs] body] rest IH];
    intros st st' brs' fds Heq; simpl in *.
  - injection Heq as <- <- <-. reflexivity.
  - destruct (func_exp reg st body) as [[st1 body'] fds1] eqn:Ex.
    destruct (func_brs_top reg st1 rest) as [[st2 rest'] fds2] eqn:Erest.
    injection Heq as <- <- <-. simpl. f_equal.
    eapply IH; eauto.
Qed.

Lemma find_branch_func_brs_top:
  forall reg st brs c st' brs' fds br,
    func_brs_top reg st brs = (st', brs', fds) ->
    find_branch brs c = Some br ->
    exists st_b st_b' body' fds_b,
      func_exp reg st_b (branch_body br) = (st_b', body', fds_b) /\
      find_branch brs' c = Some (branch_cname br, branch_binders br, body') /\
      (forall x, In x fds_b -> In x fds).
Proof.
  intros reg st brs c. revert st.
  induction brs as [|[[c0 bs] body] rest IH]; intros st st' brs' fds br Hbrs Hfind;
    simpl in *; [discriminate|].
  destruct (func_exp reg st body) as [[st1 body'] fds1] eqn:Ex.
  destruct (func_brs_top reg st1 rest) as [[st2 rest'] fds2] eqn:Erest.
  injection Hbrs as <- <- <-. unfold branch_cname in *. simpl in *.
  destruct (String.eqb c c0) eqn:E.
  - injection Hfind as <-. simpl.
    exists st, st1, body', fds1. split; [exact Ex|]. split.
    + unfold branch_cname; simpl. rewrite E. reflexivity.
    + intros x Hin. apply in_or_app; left; exact Hin.
  - specialize (IH _ _ _ _ _ Erest Hfind) as [st_b [st_b' [body'' [fds_b' [Hfunc [Hfind' Hsub]]]]]].
    exists st_b, st_b', body'', fds_b'. split; [exact Hfunc|]. split.
    + simpl. unfold branch_cname at 1; simpl. rewrite E. exact Hfind'.
    + intros x Hin. apply in_or_app; right. apply Hsub. exact Hin.
Qed.

Lemma find_branch_func_brs_top_None:
  forall reg st brs c st' brs' fds,
    func_brs_top reg st brs = (st', brs', fds) ->
    find_branch brs c = None ->
    find_branch brs' c = None.
Proof.
  intros reg st brs c. revert st.
  induction brs as [|[[c0 bs] body] rest IH]; intros st st' brs' fds Hbrs Hfind;
    simpl in *.
  - injection Hbrs as <- <- <-. reflexivity.
  - destruct (func_exp reg st body) as [[st1 body'] fds1] eqn:Ex.
    destruct (func_brs_top reg st1 rest) as [[st2 rest'] fds2] eqn:Erest.
    injection Hbrs as <- <- <-. simpl.
    unfold branch_cname. simpl. destruct (String.eqb c c0) eqn:E.
    + simpl in Hfind. unfold branch_cname in Hfind. simpl in Hfind.
      rewrite E in Hfind. discriminate.
    + simpl in Hfind. unfold branch_cname in Hfind. simpl in Hfind.
      rewrite E in Hfind. eapply IH; eauto.
Qed.

Lemma func_exp_Constr_unfold:
  forall reg st t c args,
    func_exp reg st (Constr t c args)
    = (let '(st', args', fds) := func_typed_list_top reg st args in
       (st', Call (constr_name t c) args', fds)).
Proof.
  intros reg st t c args.
  assert (Hloc: forall s a, (fix func_typed_list (s0: nat)
                              (xs: list (typename * exp)) {struct xs}:
                              nat * list exp * fundefs :=
                              match xs with
                              | [] => (s0, [], [])
                              | (_, y) :: r =>
                                  let '(sA, y', fA) := func_exp reg s0 y in
                                  let '(sB, r', fB) := func_typed_list sA r in
                                  (sB, y' :: r', fA ++ fB)
                              end) s a = func_typed_list_top reg s a).
  { intros s a. revert s. induction a as [|[ty x] rest IH]; intros s.
    - reflexivity.
    - cbn -[func_typed_list_top]. cbn [func_typed_list_top].
      destruct (func_exp reg s x) as [[sA x'] fdsA] eqn:Ex.
      rewrite IH. reflexivity. }
  cbn -[func_typed_list_top]. rewrite Hloc. reflexivity.
Qed.

Lemma func_exp_Apply_unfold:
  forall reg st ek args,
    func_exp reg st (Apply ek args)
    = (let '(st1, ek', fds1) := func_exp reg st ek in
       let '(st2, args', fds2) := func_list_top reg st1 args in
       (st2, Apply ek' args', fds1 ++ fds2)).
Proof.
  intros reg st ek args.
  assert (Hloc: forall s a, (fix func_list (s0: nat) (xs: list exp) {struct xs}:
                              nat * list exp * fundefs :=
                              match xs with
                              | [] => (s0, [], [])
                              | y :: r =>
                                  let '(sA, y', fA) := func_exp reg s0 y in
                                  let '(sB, r', fB) := func_list sA r in
                                  (sB, y' :: r', fA ++ fB)
                              end) s a = func_list_top reg s a).
  { intros s a. revert s. induction a as [|x rest IH]; intros s.
    - reflexivity.
    - cbn -[func_list_top]. cbn [func_list_top].
      destruct (func_exp reg s x) as [[sA x'] fdsA] eqn:Ex.
      rewrite IH. reflexivity. }
  cbn -[func_list_top].
  destruct (func_exp reg st ek) as [[st1 ek'] fds_ek] eqn:Eek.
  rewrite Hloc. reflexivity.
Qed.

Lemma eval_args_func_list_top:
  forall reg Φ Φ_full,
    Φ_full_compat reg Φ Φ_full ->
    forall σ args vs,
      eval_args reg Φ σ args vs ->
      (forall e v, eval reg Φ σ e v ->
         In e args ->
         forall st,
           (forall g xs body tlab,
              In (g, xs, body, tlab) (snd (func_exp reg st e)) ->
              lookup_fun Φ_full g = Some (xs, body, tlab)) ->
           eval reg Φ_full σ (snd (fst (func_exp reg st e))) v) ->
      forall st,
        (forall g xs body tlab,
           In (g, xs, body, tlab) (snd (func_list_top reg st args)) ->
           lookup_fun Φ_full g = Some (xs, body, tlab)) ->
        eval_args reg Φ_full σ (snd (fst (func_list_top reg st args))) vs.
Proof.
  intros reg Φ Φ_full Hcompat σ args vs Hev.
  induction Hev as [|σ' e es v vs Hev_e Hev_args IH_rest];
    intros HIH_per_arg st Harms.
  - simpl. constructor.
  - simpl. destruct (func_exp reg st e) as [[st1 e'] fds1] eqn:Efe.
    destruct (func_list_top reg st1 es) as [[st2 es'] fds2] eqn:Eflt.
    simpl. apply eval_args_cons.
    + specialize (HIH_per_arg e v Hev_e (or_introl eq_refl) st).
      rewrite Efe in HIH_per_arg. simpl in HIH_per_arg.
      apply HIH_per_arg.
      intros g xs body tlab Hin.
      apply Harms. simpl. rewrite Efe, Eflt. simpl. apply in_or_app; left; exact Hin.
    + specialize (IH_rest
        ltac:(intros e0 v0 Hev0 Hin0 st0 Harms0;
              apply (HIH_per_arg e0 v0 Hev0 (or_intror Hin0) st0 Harms0))
        st1).
      rewrite Eflt in IH_rest. simpl in IH_rest.
      apply IH_rest. intros g xs body tlab Hin.
      apply Harms. simpl. rewrite Efe, Eflt. simpl. apply in_or_app; right; exact Hin.
Qed.

Lemma flat_map_free_vars_vars_of:
  forall l, flat_map free_vars (vars_of l) = l.
Proof.
  unfold vars_of. induction l as [|a l IH]; simpl; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Lemma free_vars_thunk:
  forall f args, free_vars (Thunk f args) = flat_map free_vars args.
Proof. reflexivity. Qed.

Lemma find_user_branch_In:
  forall brs c br, find_user_branch brs c = Some br -> In br brs.
Proof.
  induction brs as [|b rest IH]; intros c br H; simpl in *; [discriminate|].
  destruct (String.eqb (branch_cname b) c) eqn:E.
  - injection H as <-. left; reflexivity.
  - right; eapply IH; eauto.
Qed.

Lemma free_vars_func_list_top:
  forall reg args,
    Forall (fun e => forall st x,
              In x (free_vars (snd (fst (func_exp reg st e)))) ->
              In x (free_vars e)) args ->
    forall st x,
      In x (flat_map free_vars (snd (fst (func_list_top reg st args)))) ->
      In x (flat_map free_vars args).
Proof.
  intros reg args. induction args as [|a rest IH]; intros HF st x Hin; simpl in *.
  - exact Hin.
  - inversion HF as [|? ? Pa Hrest]; subst.
    cbn [func_list_top] in Hin.
    destruct (func_exp reg st a) as [[st1 a'] fds1] eqn:Ea.
    destruct (func_list_top reg st1 rest) as [[st2 rest'] fds2] eqn:Erest.
    cbn in Hin. apply in_app_iff in Hin. apply in_or_app. destruct Hin as [Hin|Hin].
    + left. apply (Pa st x). rewrite Ea. exact Hin.
    + right. apply (IH Hrest st1 x). rewrite Erest. exact Hin.
Qed.

Lemma free_vars_func_typed_list_top:
  forall reg targs,
    Forall (fun te => forall st x,
              In x (free_vars (snd (fst (func_exp reg st (snd te))))) ->
              In x (free_vars (snd te))) targs ->
    forall st x,
      In x (flat_map free_vars (snd (fst (func_typed_list_top reg st targs)))) ->
      In x (flat_map (fun te => free_vars (snd te)) targs).
Proof.
  intros reg targs. induction targs as [|[ty a] rest IH]; intros HF st x Hin;
    simpl in *.
  - exact Hin.
  - inversion HF as [|? ? Pa Hrest]; subst.
    cbn [func_typed_list_top] in Hin.
    destruct (func_exp reg st a) as [[st1 a'] fds1] eqn:Ea.
    destruct (func_typed_list_top reg st1 rest) as [[st2 rest'] fds2] eqn:Erest.
    cbn in Hin. apply in_app_iff in Hin. apply in_or_app. destruct Hin as [Hin|Hin].
    + left. simpl in Pa. apply (Pa st x). rewrite Ea. exact Hin.
    + right. apply (IH Hrest st1 x). rewrite Erest. exact Hin.
Qed.

Lemma free_vars_func_brs_top:
  forall reg branches,
    Forall (fun br => forall st x,
              In x (free_vars (snd (fst (func_exp reg st (branch_body br))))) ->
              In x (free_vars (branch_body br))) branches ->
    forall st x,
      In x (flat_map (fun br' => remove_vars (branch_binders br')
                                   (free_vars (branch_body br')))
              (snd (fst (func_brs_top reg st branches)))) ->
      In x (flat_map (fun br => remove_vars (branch_binders br)
                                  (free_vars (branch_body br)))
              branches).
Proof.
  intros reg branches. induction branches as [|[[c bs] body] rest IH];
    intros HF st x Hin; simpl in *.
  - exact Hin.
  - inversion HF as [|? ? Pbody Hrest]; subst.
    cbn [func_brs_top] in Hin.
    destruct (func_exp reg st body) as [[st1 body'] fds1] eqn:Ebody.
    destruct (func_brs_top reg st1 rest) as [[st2 rest'] fds2] eqn:Erest.
    cbn in Hin. apply in_app_iff in Hin. apply in_or_app. destruct Hin as [Hin|Hin].
    + left. apply In_remove_vars in Hin. destruct Hin as [Hnb Hbody].
      apply In_remove_vars. split; [exact Hnb|].
      unfold branch_body in Pbody; simpl in Pbody.
      apply (Pbody st x). rewrite Ebody. exact Hbody.
    + right. apply (IH Hrest st1 x). rewrite Erest. exact Hin.
Qed.

Lemma free_vars_func_exp:
  forall reg e st x,
    In x (free_vars (snd (fst (func_exp reg st e)))) -> In x (free_vars e).
Proof.
  intros reg e. induction e using exp_strong_ind.
  -  intros st y Hin. exact Hin.
  - intros st y Hin. cbn [func_exp] in Hin.
    destruct (func_exp reg st e1) as [[st1 e1'] fds1] eqn:E1.
    destruct (func_exp reg st1 e2) as [[st2 e2'] fds2] eqn:E2.
    cbn in Hin. simpl. apply in_app_iff in Hin. apply in_or_app.
    destruct Hin as [Hin|Hin].
    + left. apply (IHe1 st y). rewrite E1. exact Hin.
    + right. apply In_remove_var in Hin. destruct Hin as [Hne Hin].
      apply In_remove_var. split; [exact Hne|].
      apply (IHe2 st1 y). rewrite E2. exact Hin.
  - intros st y Hin. rewrite func_exp_Call_unfold in Hin.
    destruct (func_list_top reg st args) as [[st' args'] fds] eqn:Eflt.
    cbn in Hin. simpl.
    apply (free_vars_func_list_top reg args H st y). rewrite Eflt. exact Hin.
  - intros st y Hin. rewrite func_exp_Constr_unfold in Hin.
    destruct (func_typed_list_top reg st args) as [[st' args'] fds] eqn:Eftl.
    cbn in Hin. simpl.
    apply (free_vars_func_typed_list_top reg args H st y). rewrite Eftl. exact Hin.
  - intros st y Hin.
    destruct (lookup_type reg t) as [constrs|] eqn:Hlk.
    + rewrite (func_exp_Elim_unfold_Some _ _ _ _ _ _ _ Hlk) in Hin.
      destruct (func_exp reg st e1) as [[st1 e1'] fds_s] eqn:Es.
      destruct (func_exp reg st1 e2) as [[st2 e2'] fds_d] eqn:Ed.
      cbn -[func_brs_top] in Hin.
      destruct (func_brs_top reg (S st2) brs) as [[st4 brs'] fds_b] eqn:Eb.
      cbn [free_vars flat_map] in Hin.
      simpl. apply in_app_iff in Hin. apply in_or_app. destruct Hin as [Hin|Hin].
      *  left. apply (IHe1 st y). rewrite Es. exact Hin.
      *  right.
        apply in_flat_map in Hin. destruct Hin as [te [Hte_in Hy]].
        apply in_map_iff in Hte_in. destruct Hte_in as [[c ats] [Hte Hc_in]].
        subst te. cbn beta iota in Hy.
        destruct (find_user_branch brs' c) as [[[c0 bind] bod]|] eqn:Hfub.
        -- assert (Hy': In y (dedup_vars (remove_vars bind (free_vars bod)))).
           { rewrite <- (flat_map_free_vars_vars_of
                          (dedup_vars (remove_vars bind (free_vars bod)))).
             exact Hy. }
           apply (proj1 (In_dedup_vars y _)) in Hy'.
           apply in_or_app. left.
           apply (free_vars_func_brs_top reg brs H (S st2) y). rewrite Eb.
           apply in_flat_map. exists (c0, bind, bod). split.
           ++ eapply find_user_branch_In; eauto.
           ++ unfold branch_binders, branch_body; exact Hy'.
        -- assert (Hy': In y (dedup_vars (free_vars e2'))).
           { rewrite <- (flat_map_free_vars_vars_of (dedup_vars (free_vars e2'))).
             exact Hy. }
           apply (proj1 (In_dedup_vars y _)) in Hy'.
           apply in_or_app. right.
           apply (IHe2 st1 y). rewrite Ed. exact Hy'.
    + rewrite (func_exp_Elim_unfold_None _ _ _ _ _ _ Hlk) in Hin.
      destruct (func_exp reg st e1) as [[st1 e1'] fds_s] eqn:Es.
      destruct (func_exp reg st1 e2) as [[st2 e2'] fds_d] eqn:Ed.
      cbn -[func_brs_top] in Hin.
      destruct (func_brs_top reg (S st2) brs) as [[st4 brs'] fds_b] eqn:Eb.
      cbn [free_vars] in Hin. simpl.
      apply in_app_iff in Hin. apply in_or_app. destruct Hin as [Hin|Hin].
      * left. apply (IHe1 st y). rewrite Es. exact Hin.
      * right. apply in_app_iff in Hin. apply in_or_app. destruct Hin as [Hin|Hin].
        -- left. apply (free_vars_func_brs_top reg brs H (S st2) y).
           rewrite Eb. exact Hin.
        -- right. apply (IHe2 st1 y). rewrite Ed. exact Hin.
  - intros st y Hin. rewrite func_exp_Thunk_unfold in Hin.
    destruct (func_list_top reg st args) as [[st' args'] fds] eqn:Eflt.
    cbn in Hin. simpl.
    apply (free_vars_func_list_top reg args H st y). rewrite Eflt. exact Hin.
  - intros st y Hin. rewrite func_exp_Apply_unfold in Hin.
    destruct (func_exp reg st e) as [[st1 ek'] fds1] eqn:Eek.
    destruct (func_list_top reg st1 args) as [[st2 args'] fds2] eqn:Eflt.
    cbn in Hin. simpl. apply in_app_iff in Hin. apply in_or_app.
    destruct Hin as [Hin|Hin].
    + left. apply (IHe st y). rewrite Eek. exact Hin.
    + right. apply (free_vars_func_list_top reg args H st1 y). rewrite Eflt. exact Hin.
Qed.

Definition is_arm_name (f: var): Prop :=
  (exists tag c, f = arm_name tag c) \/ (exists tag c, f = default_arm_name tag c).

Lemma func_list_top_extras:
  forall reg args,
    Forall (fun e => forall st st' e' fds,
              func_exp reg st e = (st', e', fds) ->
              forall f xs body tlab, In (f, xs, body, tlab) fds -> is_arm_name f) args ->
    forall st st' args' fds,
      func_list_top reg st args = (st', args', fds) ->
      forall f xs body tlab, In (f, xs, body, tlab) fds -> is_arm_name f.
Proof.
  intros reg args. induction args as [|a rest IH];
    intros HF st st' args' fds Heq f xs body tlab Hin; simpl in Heq.
  - injection Heq as _ _ <-. simpl in Hin. contradiction.
  - inversion HF as [|? ? Pa Hrest]; subst.
    destruct (func_exp reg st a) as [[st1 a'] fds1] eqn:Ea.
    destruct (func_list_top reg st1 rest) as [[st2 rest'] fds2] eqn:Erest.
    injection Heq as _ _ <-.
    apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
    + eapply Pa; eauto.
    + eapply IH; eauto.
Qed.

Lemma func_typed_list_top_extras:
  forall reg targs,
    Forall (fun te => forall st st' e' fds,
              func_exp reg st (snd te) = (st', e', fds) ->
              forall f xs body tlab, In (f, xs, body, tlab) fds -> is_arm_name f) targs ->
    forall st st' args' fds,
      func_typed_list_top reg st targs = (st', args', fds) ->
      forall f xs body tlab, In (f, xs, body, tlab) fds -> is_arm_name f.
Proof.
  intros reg targs. induction targs as [|[ty a] rest IH];
    intros HF st st' args' fds Heq f xs body tlab Hin; simpl in Heq.
  - injection Heq as _ _ <-. simpl in Hin. contradiction.
  - inversion HF as [|? ? Pa Hrest]; subst.
    destruct (func_exp reg st a) as [[st1 a'] fds1] eqn:Ea.
    destruct (func_typed_list_top reg st1 rest) as [[st2 rest'] fds2] eqn:Erest.
    injection Heq as _ _ <-.
    apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
    + simpl in Pa. eapply Pa; eauto.
    + eapply IH; eauto.
Qed.

Lemma func_brs_top_extras:
  forall reg branches,
    Forall (fun br => forall st st' e' fds,
              func_exp reg st (branch_body br) = (st', e', fds) ->
              forall f xs body tlab, In (f, xs, body, tlab) fds -> is_arm_name f) branches ->
    forall st st' brs' fds,
      func_brs_top reg st branches = (st', brs', fds) ->
      forall f xs body tlab, In (f, xs, body, tlab) fds -> is_arm_name f.
Proof.
  intros reg branches. induction branches as [|[[c bs] bd] rest IH];
    intros HF st st' brs' fds Heq f xs body tlab Hin; simpl in Heq.
  - injection Heq as _ _ <-. simpl in Hin. contradiction.
  - inversion HF as [|? ? Pa Hrest]; subst.
    destruct (func_exp reg st bd) as [[st1 bd'] fds1] eqn:Ebd.
    destruct (func_brs_top reg st1 rest) as [[st2 rest'] fds2] eqn:Erest.
    injection Heq as _ _ <-.
    apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
    + unfold branch_body in Pa; simpl in Pa. eapply Pa; eauto.
    + eapply IH; eauto.
Qed.

Lemma func_exp_extras_are_arms:
  forall reg e st st' e' fds_extra,
    func_exp reg st e = (st', e', fds_extra) ->
    forall f xs body tlab, In (f, xs, body, tlab) fds_extra -> is_arm_name f.
Proof.
  intros reg e. induction e using exp_strong_ind;
    intros st st' e'' fds Heq g xs body tlab Hin.
  -  simpl in Heq. injection Heq as _ _ <-. simpl in Hin. contradiction.
  -  cbn [func_exp] in Heq.
    destruct (func_exp reg st e1) as [[st1 e1'] fds1] eqn:E1.
    destruct (func_exp reg st1 e2) as [[st2 e2'] fds2] eqn:E2.
    injection Heq as _ _ <-.
    apply in_app_iff in Hin. destruct Hin as [Hin|Hin];
      [eapply IHe1 | eapply IHe2]; eauto.
  -  rewrite func_exp_Call_unfold in Heq.
    destruct (func_list_top reg st args) as [[sta args'] fdsa] eqn:Eflt.
    injection Heq as _ _ <-. eapply func_list_top_extras; eauto.
  -  rewrite func_exp_Constr_unfold in Heq.
    destruct (func_typed_list_top reg st args) as [[sta args'] fdsa] eqn:Eflt.
    injection Heq as _ _ <-. eapply func_typed_list_top_extras; eauto.
  -  destruct (lookup_type reg t) as [constrs|] eqn:Hlk.
    + rewrite (func_exp_Elim_unfold_Some _ _ _ _ _ _ _ Hlk) in Heq.
      destruct (func_exp reg st e1) as [[st1 e1'] fds_s] eqn:Es.
      destruct (func_exp reg st1 e2) as [[st2 e2'] fds_d] eqn:Ed.
      cbn -[func_brs_top] in Heq.
      destruct (func_brs_top reg (S st2) brs) as [[st4 brs'] fds_b] eqn:Eb.
      cbn -[func_brs_top arm_name default_arm_name] in Heq.
      injection Heq as _ _ <-.
      apply in_app_iff in Hin. destruct Hin as [Hin|Hin]; [eapply IHe1; eauto|].
      apply in_app_iff in Hin. destruct Hin as [Hin|Hin]; [eapply IHe2; eauto|].
      apply in_app_iff in Hin. destruct Hin as [Hin|Hin];
        [eapply func_brs_top_extras; eauto|].
      apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
      * apply in_map_iff in Hin. destruct Hin as [[[c0 bs0] bd0] [Heq0 _]].
        injection Heq0 as Hf _ _ _. left. exists st2, c0. symmetry; exact Hf.
      * apply in_flat_map in Hin. destruct Hin as [[c0 ats0] [_ Hin]].
        destruct (find_user_branch brs' c0) eqn:Hfub.
        -- simpl in Hin. contradiction.
        -- simpl in Hin. destruct Hin as [Heq0|[]].
           injection Heq0 as Hf _ _ _. right. exists st2, c0. symmetry; exact Hf.
    + rewrite (func_exp_Elim_unfold_None _ _ _ _ _ _ Hlk) in Heq.
      destruct (func_exp reg st e1) as [[st1 e1'] fds_s] eqn:Es.
      destruct (func_exp reg st1 e2) as [[st2 e2'] fds_d] eqn:Ed.
      cbn -[func_brs_top] in Heq.
      destruct (func_brs_top reg (S st2) brs) as [[st4 brs'] fds_b] eqn:Eb.
      injection Heq as _ _ <-.
      apply in_app_iff in Hin. destruct Hin as [Hin|Hin]; [eapply IHe1; eauto|].
      apply in_app_iff in Hin. destruct Hin as [Hin|Hin];
        [eapply IHe2; eauto| eapply func_brs_top_extras; eauto].
  -  rewrite func_exp_Thunk_unfold in Heq.
    destruct (func_list_top reg st args) as [[sta args'] fdsa] eqn:Eflt.
    injection Heq as _ _ <-. eapply func_list_top_extras; eauto.
  -  rewrite func_exp_Apply_unfold in Heq.
    destruct (func_exp reg st e) as [[st1 ek'] fds1] eqn:Eek.
    destruct (func_list_top reg st1 args) as [[st2 args'] fds2] eqn:Eflt.
    injection Heq as _ _ <-.
    apply in_app_iff in Hin. destruct Hin as [Hin|Hin];
      [eapply IHe; eauto | eapply func_list_top_extras; eauto].
Qed.

Lemma lookup_fun_None_names:
  forall Φ f, (forall fd, In fd Φ -> fundef_name fd <> f) -> lookup_fun Φ f = None.
Proof.
  induction Φ as [|[[[g ys] b] tl] rest IH]; intros f Hne; simpl; [reflexivity|].
  destruct (String.eqb f g) eqn:E.
  - apply String.eqb_eq in E. subst g. exfalso.
    apply (Hne (f, ys, b, tl)); [left; reflexivity| reflexivity].
  - apply IH. intros fd Hfd. apply Hne. right. exact Hfd.
Qed.

Lemma lookup_functionalize_fundefs_aux:
  forall reg Φ f,
    (forall tag c, f <> arm_name tag c) ->
    (forall tag c, f <> default_arm_name tag c) ->
    forall st st_end Φ' xs body tlab,
      functionalize_fundefs_aux reg st Φ = (st_end, Φ') ->
      lookup_fun Φ f = Some (xs, body, tlab) ->
      exists st_before st_after body' fds_extra,
        func_exp reg st_before body = (st_after, body', fds_extra) /\
        lookup_fun Φ' f = Some (xs, body', tlab) /\
        (forall arm, In arm fds_extra -> In arm Φ').
Proof.
  intros reg Φ f Hf_arm Hf_darm.
  induction Φ as [|[[[g ys] bg] tg] rest IH];
    intros st st_end Φ' xs body tlab Eaux Hlk; simpl in *.
  - discriminate.
  - unfold functionalize_fundef in Eaux.
    destruct (func_exp reg st bg) as [[st1 bg'] new] eqn:Ebg.
    destruct (functionalize_fundefs_aux reg st1 rest) as [st2 rest'] eqn:Erest.
    injection Eaux as <- <-.
    assert (Hnone_new: lookup_fun new f = None).
    { apply lookup_fun_None_names. intros fd Hfd.
      destruct fd as [[[h zs] hb] htl].
      pose proof (func_exp_extras_are_arms reg bg st st1 bg' new Ebg
                    h zs hb htl Hfd) as Harm.
      destruct Harm as [[tag [c0 ->]] | [tag [c0 ->]]].
      - intros Hc. apply (Hf_arm tag c0). symmetry; exact Hc.
      - intros Hc. apply (Hf_darm tag c0). symmetry; exact Hc. }
    destruct (String.eqb f g) eqn:E.
    + injection Hlk as <- <- <-.
      exists st, st1, bg', new. split; [exact Ebg|]. split.
      * simpl. rewrite E. reflexivity.
      * intros arm Harm. simpl. right. apply in_or_app; left; exact Harm.
    + destruct (IH st1 st2 rest' xs body tlab Erest Hlk) as
        [st_before [st_after [body' [fds_extra [Hfunc [Hlkrest Harms_rest]]]]]].
      exists st_before, st_after, body', fds_extra. split; [exact Hfunc|]. split.
      * simpl. rewrite E. rewrite lookup_fun_app_None by exact Hnone_new. exact Hlkrest.
      * intros arm Harm. simpl. right. apply in_or_app; right.
        apply Harms_rest; exact Harm.
Qed.

Lemma lookup_fun_functionalize_user:
  forall reg Φ f xs body tlab,
    NoDup (map fst reg) ->
    wf_input reg Φ ->
    lookup_fun Φ f = Some (xs, body, tlab) ->
    exists st_before st_after body' fds_extra,
      func_exp reg st_before body = (st_after, body', fds_extra) /\
      lookup_fun (functionalize_fundefs reg Φ) f = Some (xs, body', tlab) /\
      (forall arm, In arm fds_extra -> In arm (functionalize_fundefs reg Φ)).
Proof.
  intros reg Φ f xs body tlab Hreg_nd [Hfresh Hwf] Hlk.
  assert (Hf_arm: forall tag c, f <> arm_name tag c).
  { intros tag c Heq. destruct Hfresh as [_ [_ [Harm _]]].
    rewrite Heq in Hlk. rewrite (Harm tag c) in Hlk. discriminate. }
  assert (Hf_darm: forall tag c, f <> default_arm_name tag c).
  { intros tag c Heq. destruct Hfresh as [_ [_ [_ Hdarm]]].
    rewrite Heq in Hlk. rewrite (Hdarm tag c) in Hlk. discriminate. }
  unfold functionalize_fundefs.
  destruct (functionalize_fundefs_aux reg 0 Φ) as [st_end Φ'] eqn:Eaux.
  assert (Hnone: lookup_fun (gen_type_fundefs reg) f = None).
  { apply lookup_fun_gen_type_fundefs_none; [exact Hreg_nd | |].
    - intros t cs Hlkt. eapply fresh_func_names_differ_elim; eauto.
    - intros t cs c a Hlkt Hin. eapply fresh_func_names_differ_constr; eauto. }
  destruct (lookup_functionalize_fundefs_aux reg Φ f Hf_arm Hf_darm 0 st_end Φ'
              xs body tlab Eaux Hlk) as
    [st_before [st_after [body' [fds_extra [Hfunc [Hlkrest Harms_rest]]]]]].
  exists st_before, st_after, body', fds_extra. split; [exact Hfunc|]. split.
  - rewrite (lookup_fun_app_None (gen_type_fundefs reg) Φ' f Hnone). exact Hlkrest.
  - intros arm Harm. apply in_or_app; right. apply Harms_rest; exact Harm.
Qed.

Lemma NoDup_app_l:
  forall (A: Type) (l1 l2: list A), NoDup (l1 ++ l2) -> NoDup l1.
Proof.
  induction l1 as [|x l1 IH]; intros l2 H; simpl in *; [constructor|].
  inversion H as [|? ? Hnotin Hnd]; subst. constructor; [|eapply IH; eauto].
  intros Hin. apply Hnotin. apply in_or_app; left; exact Hin.
Qed.

Lemma build_Φ_full_compat:
  forall reg Φ,
    NoDup (map fst reg) ->
    NoDup (map fundef_name (functionalize_fundefs reg Φ)) ->
    wf_input reg Φ ->
    Φ_full_compat reg Φ (functionalize_fundefs reg Φ).
Proof.
  intros reg Φ Hreg_nd Hnd_full Hwf.
  assert (Hwf_reg: wf_reg_names reg).
  { unfold wf_reg_names. unfold functionalize_fundefs in Hnd_full.
    destruct (functionalize_fundefs_aux reg 0 Φ) as [st_end Φ'] eqn:Eaux.
    rewrite map_app in Hnd_full. eapply NoDup_app_l; exact Hnd_full. }
  unfold Φ_full_compat. split; [|split].
  - intros f xs body tlab Hlk.
    destruct (lookup_fun_functionalize_user reg Φ f xs body tlab Hreg_nd Hwf Hlk) as
      [st_before [st_after [body' [fds_extra [Hfunc [Hlk_full Harms_In]]]]]].
    exists st_before, st_after, body', fds_extra.
    split; [exact Hfunc|]. split; [exact Hlk_full|].
    intros g xs' body'' tlab' Hin.
    apply lookup_fun_NoDup_In; [exact Hnd_full | apply Harms_In; exact Hin].
  - intros t cs Hlkt. apply lookup_fun_functionalize_elim; [exact Hwf_reg | exact Hlkt].
  - intros t cs c arg_types Hlkt Hin.
    apply (lookup_fun_functionalize_constr reg Φ t c arg_types cs);
      [exact Hwf_reg | exact Hlkt | exact Hin].
Qed.

Definition env_covers (σ: env) (xs: list var): Prop :=
  forall x, In x xs -> exists v, lookup σ x = Some v.

Definition Φ_bodies_closed (Φ: fundefs): Prop :=
  forall f xs body tlab,
    lookup_fun Φ f = Some (xs, body, tlab) ->
    forall x, In x (free_vars body) -> In x (map fst xs).

Definition source_constr_wf (reg: type_registry) (Φ: fundefs): Prop :=
  forall σ e t c vs,
    eval reg Φ σ e (VConstr t c vs) ->
    exists constrs ats,
      lookup_type reg t = Some constrs /\
      NoDup (map fst constrs) /\
      In (c, ats) constrs /\
      length ats = length vs.

Lemma env_covers_incl:
  forall σ l l', (forall x, In x l' -> In x l) -> env_covers σ l -> env_covers σ l'.
Proof. intros σ l l' Hsub Hc x Hx. apply Hc, Hsub, Hx. Qed.

Lemma lookup_extend_in_exists:
  forall σ xs vs y,
    In y xs -> length xs = length vs ->
    exists v, lookup (extend_env_list σ xs vs) y = Some v.
Proof.
  intros σ xs. revert σ. induction xs as [|x xs IH]; intros σ [|v vs] y Hin Hlen;
    simpl in *; try discriminate; try contradiction.
  destruct (String.eqb y x) eqn:E.
  - exists v. reflexivity.
  - destruct Hin as [<-|Hin]; [rewrite String.eqb_refl in E; discriminate|].
    apply IH; [exact Hin| congruence].
Qed.

Lemma env_covers_extend_all:
  forall σ xs vs l,
    (forall y, In y l -> In y xs) -> length xs = length vs ->
    env_covers (extend_env_list σ xs vs) l.
Proof.
  intros σ xs vs l Hsub Hlen y Hy.
  apply lookup_extend_in_exists; [apply Hsub; exact Hy| exact Hlen].
Qed.

Lemma env_covers_ECons:
  forall σ x v ys,
    env_covers σ (remove_var x ys) -> env_covers (ECons x v σ) ys.
Proof.
  intros σ x v ys Hc y Hy. simpl. destruct (String.eqb y x) eqn:E.
  - exists v. reflexivity.
  - apply Hc. apply In_remove_var. split; [apply String.eqb_neq; exact E| exact Hy].
Qed.

Lemma env_covers_extend_binders:
  forall σ binders vs ys,
    length binders = length vs ->
    env_covers σ (remove_vars binders ys) ->
    env_covers (extend_env_list σ binders vs) ys.
Proof.
  intros σ binders vs ys Hlen Hc y Hy.
  destruct (in_dec String.string_dec y binders) as [Hin|Hnin].
  - apply lookup_extend_in_exists; [exact Hin| exact Hlen].
  - rewrite lookup_extend_env_list_notin by exact Hnin.
    apply Hc. apply In_remove_vars. split; [exact Hnin| exact Hy].
Qed.

Lemma eval_args_env_extension:
  forall reg Φ σ σ' args vs,
    (forall x, In x (flat_map free_vars args) -> lookup σ x = lookup σ' x) ->
    eval_args reg Φ σ args vs -> eval_args reg Φ σ' args vs.
Proof.
  intros; eapply eval_env_extension_mut; eauto.
Qed.

Lemma eval_args_vars_of:
  forall reg Φ σ fvs,
    env_covers σ fvs ->
    eval_args reg Φ σ (vars_of fvs) (map (lookup_or_default σ) fvs).
Proof.
  intros reg Φ σ fvs. unfold vars_of.
  induction fvs as [|x rest IH]; intros Hcov; simpl.
  - constructor.
  - apply eval_args_cons.
    + apply eval_var. unfold lookup_or_default.
      destruct (Hcov x (or_introl eq_refl)) as [v Hv]. rewrite Hv. reflexivity.
    + apply IH. intros y Hy. apply Hcov. right. exact Hy.
Qed.

Lemma eval_args_vars_of_extend:
  forall reg Φ σ xs vs,
    NoDup xs -> length xs = length vs ->
    eval_args reg Φ (extend_env_list σ xs vs) (vars_of xs) vs.
Proof.
  intros reg Φ σ xs vs Hnd Hlen. revert vs Hlen.
  induction xs as [|x xs IH]; intros [|v vs] Hlen; simpl in *; try discriminate.
  - constructor.
  - apply eval_args_cons.
    + apply eval_var. simpl. rewrite String.eqb_refl. reflexivity.
    + inversion Hnd as [|? ? Hnotin Hnd_rest]; subst.
      eapply eval_args_env_extension; [| apply IH; [exact Hnd_rest| congruence]].
      intros y Hy. simpl.
      assert (Hin: In y xs).
      { rewrite flat_map_free_vars_vars_of in Hy. exact Hy. }
      destruct (String.eqb y x) eqn:E; [|reflexivity].
      apply String.eqb_eq in E. subst y. contradiction.
Qed.

Lemma Forall2_arg_type_check_all_none:
  forall (vs: list value) (ks: list (var * option typename)),
    (forall k, In k ks -> snd k = None) ->
    length vs = length ks ->
    Forall2 arg_type_check vs (map snd ks).
Proof.
  induction vs as [|v vs IH]; intros [|k ks] Hnone Hlen; simpl in *;
    try discriminate; try constructor.
  - rewrite (Hnone k (or_introl eq_refl)). exact I.
  - apply IH; [intros k' Hk'; apply Hnone; right; exact Hk' | congruence].
Qed.

Lemma extend_env_list_app:
  forall σ A a B b,
    length A = length a ->
    extend_env_list σ (A ++ B) (a ++ b)
    = extend_env_list (extend_env_list σ B b) A a.
Proof.
  intros σ A. revert σ. induction A as [|x A IH]; intros σ [|v a] B b Hlen;
    simpl in *; try discriminate; try reflexivity.
  rewrite IH; [reflexivity| congruence].
Qed.

Lemma lookup_extend_map:
  forall (g: var -> value) σ xs y,
    NoDup xs -> In y xs ->
    lookup (extend_env_list σ xs (map g xs)) y = Some (g y).
Proof.
  intros g σ xs. induction xs as [|x xs IH]; intros y Hnd Hin; simpl in *.
  - contradiction.
  - inversion Hnd as [|? ? Hnotin Hnd_rest]; subst.
    destruct (String.eqb y x) eqn:E.
    + apply String.eqb_eq in E. subst y. reflexivity.
    + destruct Hin as [<-|Hin]; [rewrite String.eqb_refl in E; discriminate|].
      apply IH; assumption.
Qed.

Lemma find_branch_map_constrs:
  forall (f: cname * list typename -> branch) constrs c idx ats_c,
    (forall ca, branch_cname (f ca) = fst ca) ->
    NoDup (map fst constrs) ->
    nth_error constrs idx = Some (c, ats_c) ->
    find_branch (map f constrs) c = Some (f (c, ats_c)).
Proof.
  intros f constrs c. induction constrs as [|[c0 ats0] rest IH];
    intros idx ats_c Hcn Hnd Hnth; simpl in *.
  - destruct idx; discriminate.
  - inversion Hnd as [|? ? Hnotin Hnd_rest]; subst.
    rewrite (Hcn (c0, ats0)). simpl. destruct (String.eqb c c0) eqn:E.
    + apply String.eqb_eq in E. subst c0. destruct idx; simpl in Hnth.
      * injection Hnth as <-. reflexivity.
      * exfalso. apply Hnotin. apply nth_error_In in Hnth.
        apply (in_map fst) in Hnth. exact Hnth.
    + destruct idx; simpl in Hnth.
      * injection Hnth as <- <-. rewrite String.eqb_refl in E. discriminate.
      * eapply IH; eauto.
Qed.

Lemma append_inj_l:
  forall p s s', (p ++ s)%string = (p ++ s')%string -> s = s'.
Proof.
  induction p as [|a p IH]; intros s s' H; simpl in H; [exact H|].
  injection H as H. apply IH; exact H.
Qed.

Lemma k_param_name_inj:
  forall c c', k_param_name c = k_param_name c' -> c = c'.
Proof. intros c c' H. unfold k_param_name in H. apply append_inj_l in H. exact H. Qed.

Lemma k_param_name_neq_scrut:
  forall c, k_param_name c <> "scrut"%string.
Proof. intros c H. unfold k_param_name in H. cbn in H. discriminate. Qed.

Lemma NoDup_map_k_param_name:
  forall l, NoDup l -> NoDup (map k_param_name l).
Proof.
  induction 1 as [|x l Hnotin Hnd IH]; simpl; constructor; [|exact IH].
  intros Hin. apply in_map_iff in Hin. destruct Hin as [c [Heq Hc]].
  apply k_param_name_inj in Heq. subst c. contradiction.
Qed.

Definition thunk_for (tag: nat) (branches': list branch) (default_fvs: list var)
                     (ca: cname * list typename): exp :=
  let '(c, _) := ca in
  match find_user_branch branches' c with
  | Some br => let '(_, binders, body) := br in
               Thunk (arm_name tag c)
                     (vars_of (dedup_vars (remove_vars binders (free_vars body))))
  | None => Thunk (default_arm_name tag c) (vars_of default_fvs)
  end.

Lemma free_vars_thunk_for:
  forall tag branches' default_fvs c ats,
    free_vars (thunk_for tag branches' default_fvs (c, ats))
    = match find_user_branch branches' c with
      | Some br =>
          dedup_vars (remove_vars (branch_binders br) (free_vars (branch_body br)))
      | None => default_fvs
      end.
Proof.
  intros. unfold thunk_for.
  destruct (find_user_branch branches' c) as [[[c0 binders] body]|];
    rewrite free_vars_thunk, flat_map_free_vars_vars_of; reflexivity.
Qed.

Lemma eval_thunks:
  forall reg Φ σ tag branches' default_fvs constrs,
    env_covers σ (flat_map free_vars
                    (map (thunk_for tag branches' default_fvs) constrs)) ->
    eval_args reg Φ σ
      (map (thunk_for tag branches' default_fvs) constrs)
      (map (elim_thunk_value tag branches' default_fvs σ) constrs).
Proof.
  intros reg Φ σ tag branches' default_fvs constrs.
  induction constrs as [|[c ats] rest IH]; intros Hcov; simpl.
  - constructor.
  - apply eval_args_cons.
    + unfold thunk_for, elim_thunk_value.
      destruct (find_user_branch branches' c) as [[[c0 binders] body]|] eqn:Hfub.
      * apply eval_thunk. apply eval_args_vars_of. intros y Hy. apply Hcov.
        cbn [map flat_map]. apply in_or_app; left.
        rewrite free_vars_thunk_for, Hfub. exact Hy.
      * apply eval_thunk. apply eval_args_vars_of. intros y Hy. apply Hcov.
        cbn [map flat_map]. apply in_or_app; left.
        rewrite free_vars_thunk_for, Hfub. exact Hy.
    + apply IH. intros y Hy. apply Hcov. cbn [map flat_map].
      apply in_or_app; right. exact Hy.
Qed.

Lemma arg_param_name_neq_k_param:
  forall n c, arg_param_name n <> k_param_name c.
Proof.
  intros n c H. unfold arg_param_name, k_param_name in H. cbn in H. discriminate.
Qed.

Lemma k_param_not_in_arg_param_names:
  forall c k, ~ In (k_param_name c) (arg_param_names k).
Proof.
  intros c k Hin. apply In_arg_param_names in Hin. destruct Hin as [n [_ Heq]].
  symmetry in Heq. apply (arg_param_name_neq_k_param n c). exact Heq.
Qed.

Lemma eval_elim_wrapper_call:
  forall reg Φ_full σ t constrs c vs idx ats_c
         scrut' thunks thunkvals
         arm_f cap_c arm_params arm_body arm_tlab v,
    lookup_fun Φ_full (elim_name t)
      = Some (snd (fst (fst (gen_elim_fundef t constrs))),
              snd (fst (gen_elim_fundef t constrs)),
              snd (gen_elim_fundef t constrs)) ->
    eval reg Φ_full σ scrut' (VConstr t c vs) ->
    eval_args reg Φ_full σ thunks thunkvals ->
    length thunks = length constrs ->
    length thunkvals = length constrs ->
    nth_error constrs idx = Some (c, ats_c) ->
    length ats_c = length vs ->
    NoDup (map fst constrs) ->
    nth_error thunkvals idx = Some (VThunk arm_f cap_c) ->
    lookup_fun Φ_full arm_f = Some (arm_params, arm_body, arm_tlab) ->
    (forall p, In p arm_params -> snd p = None) ->
    length arm_params = length cap_c + length vs ->
    eval reg Φ_full (extend_env_list ENil (map fst arm_params) (cap_c ++ vs))
         arm_body v ->
    eval reg Φ_full σ (Call (elim_name t) (scrut' :: thunks)) v.
Proof.
  intros reg Φ_full σ t constrs c vs idx ats_c scrut' thunks thunkvals
         arm_f cap_c arm_params arm_body arm_tlab v
         Hwrap Hev_s Hev_th Hlen_th Hlen_thv Hidx Harity Hnd
         Hthv Harm_lk Harm_none Harm_len Harm_body.
  unfold gen_elim_fundef in Hwrap.
  cbn -[arg_param_names k_param_name arm_name default_arm_name] in Hwrap.
  set (knames := map (fun ca: cname * list typename => k_param_name (fst ca))
                   constrs) in *.
  assert (Hknames_nd: NoDup knames).
  { unfold knames.
    replace (map (fun ca: cname * list typename => k_param_name (fst ca)) constrs)
      with (map k_param_name (map fst constrs)) by (rewrite map_map; reflexivity).
    apply NoDup_map_k_param_name. exact Hnd. }
  assert (Hknames_len: length knames = length thunkvals).
  { unfold knames. rewrite length_map. rewrite Hlen_thv. reflexivity. }
  assert (Hknames_nth: nth_error knames idx = Some (k_param_name c)).
  { unfold knames.
    exact (map_nth_error (fun ca: cname * list typename => k_param_name (fst ca))
             idx constrs Hidx). }
  eapply eval_call with (vs := VConstr t c vs :: thunkvals).
  - exact Hwrap.
  - simpl. rewrite !length_map. lia.
  - apply eval_args_cons; [exact Hev_s | exact Hev_th].
  - simpl. constructor.
    + simpl. apply vht_constr.
    + apply Forall2_arg_type_check_all_none.
      * intros k Hk. apply in_map_iff in Hk.
        destruct Hk as [x [Heq _]]. subst k. reflexivity.
      * rewrite length_map. symmetry. exact Hknames_len.
  - cbn -[arg_param_names k_param_name find_branch].
    replace (map fst (map (fun x: var => (x, @None typename)) knames))
      with knames by (rewrite map_map; cbn [fst]; rewrite map_id; reflexivity).
    eapply eval_elim_hit with (c := c) (vs := vs).
    + apply eval_var. simpl. reflexivity.
    + eapply find_branch_map_constrs;
        [intros [c' ats']; reflexivity | exact Hnd | exact Hidx].
    + cbn -[arg_param_names k_param_name].
      rewrite arg_param_names_length. exact Harity.
    + cbn -[arg_param_names k_param_name].
      eapply eval_apply with (vs_captured := cap_c) (vs_args := vs).
      * apply eval_var.
        rewrite lookup_extend_env_list_notin by apply k_param_not_in_arg_param_names.
        simpl.
        destruct (String.eqb (k_param_name c) "scrut") eqn:Esc.
        { apply String.eqb_eq in Esc. exfalso. apply (k_param_name_neq_scrut c). exact Esc. }
        rewrite (lookup_extend_env_list_in ENil knames thunkvals (k_param_name c) idx
                   Hknames_nd Hknames_len Hknames_nth).
        exact Hthv.
      * apply eval_args_vars_of_extend;
          [apply arg_param_names_NoDup |
           rewrite arg_param_names_length; exact Harity].
      * exact Harm_lk.
      * rewrite Harm_len. reflexivity.
      * apply Forall2_arg_type_check_all_none.
        -- exact Harm_none.
        -- rewrite length_app. rewrite Harm_len. reflexivity.
      * exact Harm_body.
Qed.

Lemma NoDup_dedup_vars:
  forall xs, NoDup (dedup_vars xs).
Proof.
  induction xs as [|x rest IH]; simpl; [constructor|].
  destruct (var_mem x rest) eqn:E; [exact IH|].
  constructor; [|exact IH].
  intros Hin. apply (proj1 (In_dedup_vars x rest)) in Hin.
  apply var_mem_In_false in E. contradiction.
Qed.

Lemma default_dummy_names_length:
  forall k, length (default_dummy_names k) = k.
Proof.
  induction k as [|k IH]; simpl; [reflexivity|].
  rewrite length_app; simpl. rewrite IH. lia.
Qed.

Lemma eval_arm_bridge_default:
  forall reg Φ σ fvs dummies vs body v,
    NoDup fvs ->
    (forall x, In x (free_vars body) -> In x fvs) ->
    env_covers σ fvs ->
    eval reg Φ σ body v ->
    eval reg Φ (extend_env_list ENil (fvs ++ dummies)
                  (map (lookup_or_default σ) fvs ++ vs)) body v.
Proof.
  intros reg Φ σ fvs dummies vs body v Hnd Hsub Hcov Hev.
  eapply eval_env_extension; [|exact Hev].
  intros y Hy. apply Hsub in Hy.
  rewrite extend_env_list_app by (rewrite length_map; reflexivity).
  rewrite (lookup_extend_map (lookup_or_default σ) (extend_env_list ENil dummies vs)
             fvs y Hnd Hy).
  destruct (Hcov y Hy) as [w Hw]. unfold lookup_or_default. rewrite Hw. reflexivity.
Qed.

Lemma find_branch_cname:
  forall brs c br, find_branch brs c = Some br -> branch_cname br = c.
Proof.
  induction brs as [|b rest IH]; intros c br H; simpl in H; [discriminate|].
  destruct (String.eqb c (branch_cname b)) eqn:E.
  - injection H as <-. apply String.eqb_eq in E. symmetry; exact E.
  - eapply IH; eauto.
Qed.

Lemma find_user_branch_find_branch:
  forall brs c, find_user_branch brs c = find_branch brs c.
Proof.
  induction brs as [|b rest IH]; intros c; simpl; [reflexivity|].
  rewrite (String.eqb_sym (branch_cname b) c).
  destruct (String.eqb c (branch_cname b)); [reflexivity| apply IH].
Qed.

Lemma eval_arm_bridge:
  forall reg Φ σ fvs binders vs body v,
    NoDup fvs ->
    (forall x, In x binders -> ~ In x fvs) ->
    length binders = length vs ->
    (forall x, In x (free_vars body) -> In x fvs \/ In x binders) ->
    env_covers σ fvs ->
    eval reg Φ (extend_env_list σ binders vs) body v ->
    eval reg Φ (extend_env_list ENil (fvs ++ binders)
                  (map (lookup_or_default σ) fvs ++ vs)) body v.
Proof.
  intros reg Φ σ fvs binders vs body v Hnd Hexcl Hlen Hsub Hcov Hev.
  eapply eval_env_extension; [|exact Hev].
  intros y Hy. apply Hsub in Hy.
  rewrite extend_env_list_app by (rewrite length_map; reflexivity).
  destruct Hy as [Hyf | Hyb].
  - assert (Hynb: ~ In y binders).
    { intros Hyb. apply (Hexcl y Hyb Hyf). }
    rewrite (lookup_extend_env_list_notin σ binders vs y Hynb).
    rewrite (lookup_extend_map (lookup_or_default σ) (extend_env_list ENil binders vs)
               fvs y Hnd Hyf).
    destruct (Hcov y Hyf) as [w Hw]. unfold lookup_or_default. rewrite Hw. reflexivity.
  - destruct (in_dec String.string_dec y fvs) as [Hyf|Hynf].
    + assert (Hynb: ~ In y binders) by (intros HH; apply (Hexcl y HH Hyf)).
      contradiction.
    + rewrite (lookup_extend_env_list_notin (extend_env_list ENil binders vs) fvs
                 (map (lookup_or_default σ) fvs) y Hynf).
      apply lookup_extend_env_list_in_agree; [exact Hyb | exact Hlen].
Qed.

Theorem functionalize_exp_correct_mut:
  forall reg Φ Φ_full,
    Φ_bodies_closed Φ ->
    source_constr_wf reg Φ ->
    Φ_full_compat reg Φ Φ_full ->
    (forall σ e v,
       eval reg Φ σ e v ->
       forall st,
         (forall g xs body tlab,
            In (g, xs, body, tlab) (snd (func_exp reg st e)) ->
            lookup_fun Φ_full g = Some (xs, body, tlab)) ->
         env_covers σ (free_vars e) ->
         eval reg Φ_full σ (snd (fst (func_exp reg st e))) v) /\
    (forall σ args vs,
       eval_args reg Φ σ args vs ->
       forall st,
         (forall g xs body tlab,
            In (g, xs, body, tlab) (snd (func_list_top reg st args)) ->
            lookup_fun Φ_full g = Some (xs, body, tlab)) ->
         env_covers σ (flat_map free_vars args) ->
         eval_args reg Φ_full σ (snd (fst (func_list_top reg st args))) vs).
Proof.
  intros reg Φ Φ_full Hbodies Hcwf Hcompat.
  destruct Hcompat as [Hcompat_user [Hcompat_elim Hcompat_constr]].
  apply (eval_mut reg Φ
    (fun σ e v =>
       forall st,
         (forall g xs body tlab,
            In (g, xs, body, tlab) (snd (func_exp reg st e)) ->
            lookup_fun Φ_full g = Some (xs, body, tlab)) ->
         env_covers σ (free_vars e) ->
         eval reg Φ_full σ (snd (fst (func_exp reg st e))) v)
    (fun σ args vs =>
       forall st,
         (forall g xs body tlab,
            In (g, xs, body, tlab) (snd (func_list_top reg st args)) ->
            lookup_fun Φ_full g = Some (xs, body, tlab)) ->
         env_covers σ (flat_map free_vars args) ->
         eval_args reg Φ_full σ (snd (fst (func_list_top reg st args))) vs)).
  - intros σ x v Hlk st _ _. simpl. apply eval_var. exact Hlk.
  - intros σ x e1 e2 v1 v Hev1 IH1 Hev2 IH2 st Harms Hcov.
    simpl. destruct (func_exp reg st e1) as [[st1 e1'] fds1] eqn:Efe1.
    destruct (func_exp reg st1 e2) as [[st2 e2'] fds2] eqn:Efe2.
    simpl. eapply eval_let.
    + specialize (IH1 st). rewrite Efe1 in IH1. simpl in IH1. apply IH1.
      * intros g xs body tlab Hin.
        apply Harms. simpl. rewrite Efe1, Efe2. simpl. apply in_or_app; left. exact Hin.
      * eapply env_covers_incl; [|exact Hcov].
        intros y Hy. simpl. apply in_or_app; left; exact Hy.
    + specialize (IH2 st1). rewrite Efe2 in IH2. simpl in IH2. apply IH2.
      * intros g xs body tlab Hin.
        apply Harms. simpl. rewrite Efe1, Efe2. simpl. apply in_or_app; right. exact Hin.
      * apply env_covers_ECons. eapply env_covers_incl; [|exact Hcov].
        intros y Hy. simpl. apply in_or_app; right; exact Hy.
  - intros σ f xs body tlab args vs v Hlk Hlen Hev_args IHargs Htypes
           Hev_body IH_body st Harms Hcov.
    rewrite func_exp_Call_unfold.
    destruct (func_list_top reg st args) as [[st' args'] fds] eqn:Eflt.
    simpl.
    pose proof (Hcompat_user f xs body tlab Hlk) as
      [st_before [st_b [body' [fds_b [Eb [Hlk_full Harms_b]]]]]].
    eapply eval_call.
    + exact Hlk_full.
    + exact Hlen.
    + specialize (IHargs st). rewrite Eflt in IHargs. simpl in IHargs.
      apply IHargs.
      * intros g xs' body'' tlab' Hin.
        apply Harms. rewrite func_exp_Call_unfold, Eflt. simpl. exact Hin.
      * exact Hcov.
    + exact Htypes.
    + specialize (IH_body st_before). rewrite Eb in IH_body. simpl in IH_body.
      apply IH_body.
      * intros g xs' body'' tlab' Hin. apply Harms_b. exact Hin.
      * apply env_covers_extend_all.
        -- exact (Hbodies f xs body tlab Hlk).
        -- rewrite length_map. exact Hlen.
  - intros σ t c targs vs Hhas Hev_targs IH_targs Hht st Harms Hcov.
    rewrite func_exp_Constr_unfold.
    destruct (func_typed_list_top reg st targs) as [[st' args'] fds] eqn:Eftl.
    simpl.
    destruct Hhas as [constrs [Hlk Hin]].
    pose proof (Hcompat_constr t constrs c (map fst targs) Hlk Hin) as Hwrap.
    unfold gen_constr_wrapper in Hwrap. cbn -[arg_param_names] in Hwrap.
    pose (xs_pn := arg_param_names (Datatypes.length (map fst targs))).
    fold xs_pn in Hwrap.
    assert (Hlen_xs: Datatypes.length xs_pn = Datatypes.length (map fst targs))
      by (subst xs_pn; apply arg_param_names_length).
    assert (Hlen_vs: Datatypes.length targs = Datatypes.length vs).
    { rewrite <- (length_map snd targs). clear -Hev_targs.
      induction Hev_targs; simpl; congruence. }
    rewrite length_map in Hlen_xs.
    assert (Hlen_xs_vs: Datatypes.length xs_pn = Datatypes.length vs)
      by (rewrite Hlen_xs; exact Hlen_vs).
    eapply eval_call with (vs := vs).
    + exact Hwrap.
    + rewrite length_combine, length_map, length_map. lia.
    + specialize (IH_targs st). rewrite <- func_typed_list_top_eq in IH_targs.
      rewrite Eftl in IH_targs. simpl in IH_targs.
      apply IH_targs.
      * intros g xs body tlab Hin'. apply Harms.
        rewrite func_exp_Constr_unfold, Eftl. simpl. exact Hin'.
      * eapply env_covers_incl; [|exact Hcov].
        intros y Hy. simpl.
        apply in_flat_map in Hy. destruct Hy as [e [He Hy]].
        apply in_map_iff in He. destruct He as [ta [<- Hta]].
        apply in_flat_map. exists ta. split; assumption.
    + rewrite map_snd_combine; [|rewrite !length_map; exact Hlen_xs].
      clear -Hht. induction Hht; simpl; constructor; assumption.
    + rewrite map_fst_combine; [|rewrite !length_map; exact Hlen_xs].
      apply eval_constr.
      * exists constrs. split; [exact Hlk|].
        rewrite map_fst_combine; [exact Hin|].
        unfold vars_of. rewrite !length_map. symmetry. exact Hlen_xs.
      * rewrite map_snd_combine;
          [|unfold vars_of; rewrite !length_map; symmetry; exact Hlen_xs].
        apply eval_args_vars_of_extend;
          [subst xs_pn; apply arg_param_names_NoDup | exact Hlen_xs_vs].
      * rewrite map_fst_combine; [exact Hht|].
        unfold vars_of. rewrite !length_map. symmetry. exact Hlen_xs.
  - intros σ t scrut branches default c vs br v Hev_s IH_s Hfind Hlen Hev_b IH_b st Harms Hcov.
    destruct (lookup_type reg t) as [constrs|] eqn:Hlk.
    + destruct (Hcwf σ scrut t c vs Hev_s) as
        [constrs0 [ats_c [Hlk0 [Hreg_nd [Hin_c Harity]]]]].
      rewrite Hlk in Hlk0. injection Hlk0 as <-.
      apply In_nth_error in Hin_c. destruct Hin_c as [idx Hidx].
      pose proof (find_branch_cname _ _ _ Hfind) as Hcname.
      pose proof (Hcompat_elim t constrs Hlk) as Hwrap.
      rewrite (func_exp_Elim_unfold_Some _ _ _ _ _ _ _ Hlk).
      destruct (func_exp reg st scrut) as [[st1 scrut'] fds_s] eqn:Es.
      destruct (func_exp reg st1 default) as [[st2 default'] fds_d] eqn:Ed.
      cbn -[func_brs_top].
      destruct (func_brs_top reg (S st2) branches) as [[st4 branches'] fds_b] eqn:Eb.
      cbn -[func_brs_top].
      destruct (find_branch_func_brs_top _ _ _ _ _ _ _ _ Eb Hfind)
        as [st_b [st_b' [body' [fds_b_inner [Hfunc [Hfind' Hsub_fds]]]]]].
      rewrite Hcname in Hfind'.
      set (fvs_c := dedup_vars (remove_vars (branch_binders br) (free_vars body'))).
      pose proof (find_branch_In _ _ _ Hfind') as Hbr'_in.
      assert (Hfub: find_user_branch branches' c = Some (c, branch_binders br, body')).
      { rewrite find_user_branch_find_branch. rewrite Hfind'. reflexivity. }
      assert (Harm_lk: lookup_fun Φ_full (arm_name st2 c)
                = Some (map (fun x => (x, @None typename)) (fvs_c ++ branch_binders br),
                        body', None)).
      { apply Harms.
        rewrite (func_exp_Elim_unfold_Some _ _ _ _ _ _ _ Hlk).
        rewrite Es. cbn -[func_brs_top]. rewrite Ed. cbn -[func_brs_top]. rewrite Eb.
        cbn -[arm_name default_arm_name dedup_vars remove_vars free_vars].
        apply in_or_app; right. apply in_or_app; right. apply in_or_app; right.
        apply in_or_app; left.
        apply in_map_iff. exists (c, branch_binders br, body').
        split; [reflexivity| exact Hbr'_in]. }
      assert (Hthv: nth_error
                      (map (elim_thunk_value st2 branches'
                              (dedup_vars (free_vars default')) σ) constrs) idx
                    = Some (VThunk (arm_name st2 c) (map (lookup_or_default σ) fvs_c))).
      { rewrite (map_nth_error _ idx constrs Hidx).
        unfold elim_thunk_value. rewrite Hfub. reflexivity. }
      assert (Hcov_th: env_covers σ
                (flat_map free_vars
                   (map (thunk_for st2 branches' (dedup_vars (free_vars default')))
                      constrs))).
      { intros y Hy. apply Hcov.
        apply (free_vars_func_exp reg (Elim t scrut branches default) st y).
        rewrite (func_exp_Elim_unfold_Some _ _ _ _ _ _ _ Hlk).
        rewrite Es. cbn -[func_brs_top]. rewrite Ed. cbn -[func_brs_top]. rewrite Eb.
        cbn [free_vars flat_map]. apply in_or_app; right. exact Hy. }
      eapply eval_elim_wrapper_call with
        (constrs := constrs) (c := c) (vs := vs) (idx := idx) (ats_c := ats_c)
        (arm_f := arm_name st2 c)
        (cap_c := map (lookup_or_default σ) fvs_c)
        (arm_params := map (fun x => (x, @None typename)) (fvs_c ++ branch_binders br))
        (arm_body := body') (arm_tlab := None)
        (thunkvals := map (elim_thunk_value st2 branches'
                             (dedup_vars (free_vars default')) σ) constrs).
      * exact Hwrap.
      * specialize (IH_s st). rewrite Es in IH_s. simpl in IH_s. apply IH_s.
        -- intros g xs body0 tlab Hin. apply Harms.
           rewrite (func_exp_Elim_unfold_Some _ _ _ _ _ _ _ Hlk).
           rewrite Es. cbn -[func_brs_top]. rewrite Ed. cbn -[func_brs_top]. rewrite Eb.
           cbn [free_vars flat_map]. apply in_or_app; left; exact Hin.
        -- eapply env_covers_incl; [|exact Hcov].
           intros y Hy. simpl. apply in_or_app; left; exact Hy.
      * apply eval_thunks. exact Hcov_th.
      * rewrite length_map. reflexivity.
      * rewrite length_map. reflexivity.
      * exact Hidx.
      * exact Harity.
      * exact Hreg_nd.
      * exact Hthv.
      * exact Harm_lk.
      * intros p Hp. apply in_map_iff in Hp. destruct Hp as [x [<- _]]. reflexivity.
      * rewrite !length_map, length_app. lia.
      * rewrite map_map. cbn [fst]. rewrite map_id.
        apply eval_arm_bridge.
        -- subst fvs_c. apply NoDup_dedup_vars.
        -- intros x Hxb Hxf. subst fvs_c.
           apply (proj1 (In_dedup_vars x _)) in Hxf.
           apply (proj1 (In_remove_vars _ x _)) in Hxf. destruct Hxf as [Hnb _].
           contradiction.
        -- exact Hlen.
        -- intros x Hx. destruct (in_dec String.string_dec x (branch_binders br)) as [Hxb|Hxb].
           ++ right. exact Hxb.
           ++ left. subst fvs_c. apply In_dedup_vars. apply In_remove_vars. split; assumption.
        -- intros y Hy. apply Hcov. subst fvs_c.
           apply (proj1 (In_dedup_vars y _)) in Hy.
           apply (proj1 (In_remove_vars _ y _)) in Hy. destruct Hy as [Hnb Hy].
           assert (Hy_src: In y (free_vars (branch_body br))).
           { apply (free_vars_func_exp reg (branch_body br) st_b).
             rewrite Hfunc. exact Hy. }
           simpl. apply in_or_app; right. apply in_or_app; left.
           apply in_flat_map. exists br.
           split; [eapply find_branch_In; exact Hfind|].
           apply In_remove_vars. split; [exact Hnb| exact Hy_src].
        -- specialize (IH_b st_b). rewrite Hfunc in IH_b. simpl in IH_b. apply IH_b.
           ++ intros g xs body0 tlab Hin. apply Harms.
              rewrite (func_exp_Elim_unfold_Some _ _ _ _ _ _ _ Hlk).
              rewrite Es. cbn -[func_brs_top]. rewrite Ed. cbn -[func_brs_top]. rewrite Eb.
              cbn -[arm_name default_arm_name dedup_vars remove_vars free_vars].
              apply in_or_app; right. apply in_or_app; right. apply in_or_app; left.
              apply Hsub_fds. exact Hin.
           ++ apply env_covers_extend_binders; [exact Hlen|].
              eapply env_covers_incl; [|exact Hcov].
              intros y Hy. apply (proj1 (In_remove_vars _ y _)) in Hy.
              destruct Hy as [Hnb Hy].
              simpl. apply in_or_app; right. apply in_or_app; left.
              apply in_flat_map. exists br.
              split; [eapply find_branch_In; exact Hfind|].
              apply In_remove_vars. split; [exact Hnb| exact Hy].
    + rewrite (func_exp_Elim_unfold_None _ _ _ _ _ _ Hlk).
      destruct (func_exp reg st scrut) as [[st1 scrut'] fds_s] eqn:Es.
      destruct (func_exp reg st1 default) as [[st2 default'] fds_d] eqn:Ed.
      cbn -[func_brs_top].
      destruct (func_brs_top reg (S st2) branches) as [[st4 branches'] fds_b] eqn:Eb.
      simpl.
      destruct (find_branch_func_brs_top _ _ _ _ _ _ _ _ Eb Hfind)
        as [st_b [st_b' [body' [fds_b_inner [Hfunc [Hfind' Hsub]]]]]].
      eapply eval_elim_hit with (br := (branch_cname br, branch_binders br, body')).
      * specialize (IH_s st). rewrite Es in IH_s. simpl in IH_s. apply IH_s.
        -- intros g xs body0 tlab Hin. apply Harms.
           rewrite (func_exp_Elim_unfold_None _ _ _ _ _ _ Hlk).
           rewrite Es. cbn -[func_brs_top]. rewrite Ed. cbn -[func_brs_top].
           rewrite Eb. simpl. apply in_or_app; left; exact Hin.
        -- eapply env_covers_incl; [|exact Hcov].
           intros y Hy. simpl. apply in_or_app; left; exact Hy.
      * exact Hfind'.
      * exact Hlen.
      * unfold branch_body. simpl.
        specialize (IH_b st_b). rewrite Hfunc in IH_b. simpl in IH_b. apply IH_b.
        -- intros g xs body0 tlab Hin. apply Harms.
           rewrite (func_exp_Elim_unfold_None _ _ _ _ _ _ Hlk).
           rewrite Es. cbn -[func_brs_top]. rewrite Ed. cbn -[func_brs_top].
           rewrite Eb. simpl.
           apply in_or_app; right; apply in_or_app; right.
           apply Hsub. exact Hin.
        -- apply env_covers_extend_binders; [exact Hlen|].
           eapply env_covers_incl; [|exact Hcov].
           intros y Hy. simpl. apply in_or_app; right; apply in_or_app; left.
           apply in_flat_map. exists br. split;
             [eapply find_branch_In; exact Hfind | exact Hy].
  - intros σ t scrut branches default c vs v Hev_s IH_s Hfind Hev_d IH_d st Harms Hcov.
    destruct (lookup_type reg t) as [constrs|] eqn:Hlk.
    + destruct (Hcwf σ scrut t c vs Hev_s) as
        [constrs0 [ats_c [Hlk0 [Hreg_nd [Hin_c Harity]]]]].
      rewrite Hlk in Hlk0. injection Hlk0 as <-.
      apply In_nth_error in Hin_c. destruct Hin_c as [idx Hidx].
      pose proof (Hcompat_elim t constrs Hlk) as Hwrap.
      rewrite (func_exp_Elim_unfold_Some _ _ _ _ _ _ _ Hlk).
      destruct (func_exp reg st scrut) as [[st1 scrut'] fds_s] eqn:Es.
      destruct (func_exp reg st1 default) as [[st2 default'] fds_d] eqn:Ed.
      cbn -[func_brs_top].
      destruct (func_brs_top reg (S st2) branches) as [[st4 branches'] fds_b] eqn:Eb.
      cbn -[func_brs_top].
      set (default_fvs := dedup_vars (free_vars default')).
      assert (Hfub: find_user_branch branches' c = None).
      { rewrite find_user_branch_find_branch.
        eapply find_branch_func_brs_top_None; eauto. }
      assert (Harm_lk: lookup_fun Φ_full (default_arm_name st2 c)
                = Some (map (fun x => (x, @None typename))
                          (default_fvs ++ default_dummy_names (length ats_c)),
                        default', None)).
      { apply Harms.
        rewrite (func_exp_Elim_unfold_Some _ _ _ _ _ _ _ Hlk).
        rewrite Es. cbn -[func_brs_top]. rewrite Ed. cbn -[func_brs_top]. rewrite Eb.
        cbn -[arm_name default_arm_name default_dummy_names dedup_vars free_vars
              find_user_branch].
        apply in_or_app; right. apply in_or_app; right. apply in_or_app; right.
        apply in_or_app; right.
        apply in_flat_map. exists (c, ats_c).
        split; [eapply nth_error_In; exact Hidx|].
        rewrite Hfub. simpl. left. reflexivity. }
      assert (Hthv: nth_error
                      (map (elim_thunk_value st2 branches'
                              (dedup_vars (free_vars default')) σ) constrs) idx
                    = Some (VThunk (default_arm_name st2 c)
                              (map (lookup_or_default σ) default_fvs))).
      { rewrite (map_nth_error _ idx constrs Hidx).
        unfold elim_thunk_value. rewrite Hfub. reflexivity. }
      assert (Hcov_th: env_covers σ
                (flat_map free_vars
                   (map (thunk_for st2 branches' (dedup_vars (free_vars default')))
                      constrs))).
      { intros y Hy. apply Hcov.
        apply (free_vars_func_exp reg (Elim t scrut branches default) st y).
        rewrite (func_exp_Elim_unfold_Some _ _ _ _ _ _ _ Hlk).
        rewrite Es. cbn -[func_brs_top]. rewrite Ed. cbn -[func_brs_top]. rewrite Eb.
        cbn [free_vars flat_map]. apply in_or_app; right. exact Hy. }
      eapply eval_elim_wrapper_call with
        (constrs := constrs) (c := c) (vs := vs) (idx := idx) (ats_c := ats_c)
        (arm_f := default_arm_name st2 c)
        (cap_c := map (lookup_or_default σ) default_fvs)
        (arm_params := map (fun x => (x, @None typename))
                         (default_fvs ++ default_dummy_names (length ats_c)))
        (arm_body := default') (arm_tlab := None)
        (thunkvals := map (elim_thunk_value st2 branches'
                             (dedup_vars (free_vars default')) σ) constrs).
      * exact Hwrap.
      * specialize (IH_s st). rewrite Es in IH_s. simpl in IH_s. apply IH_s.
        -- intros g xs body0 tlab Hin. apply Harms.
           rewrite (func_exp_Elim_unfold_Some _ _ _ _ _ _ _ Hlk).
           rewrite Es. cbn -[func_brs_top]. rewrite Ed. cbn -[func_brs_top]. rewrite Eb.
           cbn [free_vars flat_map]. apply in_or_app; left; exact Hin.
        -- eapply env_covers_incl; [|exact Hcov].
           intros y Hy. simpl. apply in_or_app; left; exact Hy.
      * apply eval_thunks. exact Hcov_th.
      * rewrite length_map. reflexivity.
      * rewrite length_map. reflexivity.
      * exact Hidx.
      * exact Harity.
      * exact Hreg_nd.
      * exact Hthv.
      * exact Harm_lk.
      * intros p Hp. apply in_map_iff in Hp. destruct Hp as [x [<- _]]. reflexivity.
      * rewrite !length_map, length_app, default_dummy_names_length. lia.
      * rewrite map_map. cbn [fst]. rewrite map_id.
        apply eval_arm_bridge_default.
        -- subst default_fvs. apply NoDup_dedup_vars.
        -- intros x Hx. subst default_fvs. apply In_dedup_vars. exact Hx.
        -- intros y Hy. apply Hcov. subst default_fvs.
           apply (proj1 (In_dedup_vars y _)) in Hy.
           assert (Hy_src: In y (free_vars default)).
           { apply (free_vars_func_exp reg default st1). rewrite Ed. exact Hy. }
           simpl. apply in_or_app; right. apply in_or_app; right. exact Hy_src.
        -- specialize (IH_d st1). rewrite Ed in IH_d. simpl in IH_d. apply IH_d.
           ++ intros g xs body0 tlab Hin. apply Harms.
              rewrite (func_exp_Elim_unfold_Some _ _ _ _ _ _ _ Hlk).
              rewrite Es. cbn -[func_brs_top]. rewrite Ed. cbn -[func_brs_top]. rewrite Eb.
              cbn -[arm_name default_arm_name default_dummy_names dedup_vars
                    remove_vars free_vars find_user_branch].
              apply in_or_app; right. apply in_or_app; left. exact Hin.
           ++ eapply env_covers_incl; [|exact Hcov].
              intros y Hy. simpl. apply in_or_app; right. apply in_or_app; right.
              exact Hy.
    + rewrite (func_exp_Elim_unfold_None _ _ _ _ _ _ Hlk).
      destruct (func_exp reg st scrut) as [[st1 scrut'] fds_s] eqn:Es.
      destruct (func_exp reg st1 default) as [[st2 default'] fds_d] eqn:Ed.
      cbn -[func_brs_top].
      destruct (func_brs_top reg (S st2) branches) as [[st4 branches'] fds_b] eqn:Eb.
      simpl. eapply eval_elim_miss.
      * specialize (IH_s st). rewrite Es in IH_s. simpl in IH_s. apply IH_s.
        -- intros g xs body tlab Hin. apply Harms.
           rewrite (func_exp_Elim_unfold_None _ _ _ _ _ _ Hlk).
           rewrite Es. cbn -[func_brs_top]. rewrite Ed. cbn -[func_brs_top].
           rewrite Eb. simpl. apply in_or_app; left; exact Hin.
        -- eapply env_covers_incl; [|exact Hcov].
           intros y Hy. simpl. apply in_or_app; left; exact Hy.
      * eapply find_branch_func_brs_top_None; eauto.
      * specialize (IH_d st1). rewrite Ed in IH_d. simpl in IH_d. apply IH_d.
        -- intros g xs body tlab Hin. apply Harms.
           rewrite (func_exp_Elim_unfold_None _ _ _ _ _ _ Hlk).
           rewrite Es. cbn -[func_brs_top]. rewrite Ed. cbn -[func_brs_top].
           rewrite Eb. simpl. apply in_or_app; right; apply in_or_app; left; exact Hin.
        -- eapply env_covers_incl; [|exact Hcov].
           intros y Hy. simpl. apply in_or_app; right; apply in_or_app; right; exact Hy.
  - intros σ f args vs Hev_args IHargs st Harms Hcov.
    rewrite func_exp_Thunk_unfold.
    destruct (func_list_top reg st args) as [[st' args'] fds] eqn:Eflt.
    simpl. apply eval_thunk.
    specialize (IHargs st). rewrite Eflt in IHargs. simpl in IHargs.
    apply IHargs.
    + intros g xs body tlab Hin.
      apply Harms. rewrite func_exp_Thunk_unfold, Eflt. simpl. exact Hin.
    + exact Hcov.
  - intros σ e_k args f vs_captured vs_args params body tlab v
           Hev_ek IH_ek Hev_args IH_args Hlk Hlen Htypes Hev_body IH_body st Harms Hcov.
    rewrite func_exp_Apply_unfold.
    destruct (func_exp reg st e_k) as [[st1 ek'] fds_ek] eqn:Eek.
    destruct (func_list_top reg st1 args) as [[st2 args'] fds_args] eqn:Eflt.
    simpl.
    pose proof (Hcompat_user f params body tlab Hlk) as
      [st_before [st_b [body' [fds_b [Eb [Hlk_full Harms_b]]]]]].
    eapply eval_apply.
    + specialize (IH_ek st). rewrite Eek in IH_ek. simpl in IH_ek. apply IH_ek.
      * intros g xs body'' tlab' Hin. apply Harms.
        rewrite func_exp_Apply_unfold, Eek, Eflt. simpl.
        apply in_or_app; left; exact Hin.
      * eapply env_covers_incl; [|exact Hcov].
        intros y Hy. simpl. apply in_or_app; left; exact Hy.
    + specialize (IH_args st1). rewrite Eflt in IH_args. simpl in IH_args.
      apply IH_args.
      * intros g xs body'' tlab' Hin. apply Harms.
        rewrite func_exp_Apply_unfold, Eek, Eflt. simpl.
        apply in_or_app; right; exact Hin.
      * eapply env_covers_incl; [|exact Hcov].
        intros y Hy. simpl. apply in_or_app; right; exact Hy.
    + exact Hlk_full.
    + exact Hlen.
    + exact Htypes.
    + specialize (IH_body st_before). rewrite Eb in IH_body. simpl in IH_body.
      apply IH_body.
      * intros g xs body'' tlab' Hin. apply Harms_b. exact Hin.
      * apply env_covers_extend_all.
        -- exact (Hbodies f params body tlab Hlk).
        -- rewrite length_map, length_app. exact Hlen.
  -  intros σ st _ _. simpl. constructor.
  - intros σ e es v vs Hev_e IH_e Hev_args IH_args st Harms Hcov.
    simpl. destruct (func_exp reg st e) as [[st1 e'] fds1] eqn:Efe.
    destruct (func_list_top reg st1 es) as [[st2 es'] fds2] eqn:Eflt.
    simpl. apply eval_args_cons.
    + specialize (IH_e st). rewrite Efe in IH_e. simpl in IH_e. apply IH_e.
      * intros g xs body tlab Hin. apply Harms. simpl.
        rewrite Efe, Eflt. simpl. apply in_or_app; left; exact Hin.
      * eapply env_covers_incl; [|exact Hcov].
        intros y Hy. simpl. apply in_or_app; left; exact Hy.
    + specialize (IH_args st1). rewrite Eflt in IH_args. simpl in IH_args.
      apply IH_args.
      * intros g xs body tlab Hin. apply Harms. simpl.
        rewrite Efe, Eflt. simpl. apply in_or_app; right; exact Hin.
      * eapply env_covers_incl; [|exact Hcov].
        intros y Hy. simpl. apply in_or_app; right; exact Hy.
Qed.

Corollary functionalize_correct:
  forall reg Φ f args v,
    NoDup (map fst reg) ->
    NoDup (map fundef_name (functionalize_fundefs reg Φ)) ->
    wf_input reg Φ ->
    Φ_bodies_closed Φ ->
    source_constr_wf reg Φ ->
    (forall g xs body tlab,
       In (g, xs, body, tlab) (snd (func_exp reg 0 (Call f args))) ->
       lookup_fun (functionalize_fundefs reg Φ) g = Some (xs, body, tlab)) ->
    env_covers ENil (free_vars (Call f args)) ->
    eval reg Φ ENil (Call f args) v ->
    eval reg (functionalize_fundefs reg Φ) ENil
         (snd (fst (func_exp reg 0 (Call f args)))) v.
Proof.
  intros reg Φ f args v Hreg_nd Hnd_full Hwf Hbodies Hcwf Harms Hcov Hev.
  pose proof (build_Φ_full_compat reg Φ Hreg_nd Hnd_full Hwf) as Hcompat.
  destruct (functionalize_exp_correct_mut reg Φ (functionalize_fundefs reg Φ)
              Hbodies Hcwf Hcompat) as [Hmain _].
  exact (Hmain ENil (Call f args) v Hev 0 Harms Hcov).
Qed.
