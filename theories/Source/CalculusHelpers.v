From Stdlib Require Import Arith Lia String List.
Import ListNotations.
Open Scope string.

Require Import Calculus.

Lemma exp_strong_ind:
  forall P: exp -> Prop,
    (forall x, P (Var x)) ->
    (forall x e1 e2, P e1 -> P e2 -> P (Let x e1 e2)) ->
    (forall f args, Forall P args -> P (Call f args)) ->
    (forall t c args, Forall (fun te => P (snd te)) args -> P (Constr t c args)) ->
    (forall t scrut brs default,
        P scrut -> Forall (fun br => P (snd br)) brs -> P default ->
        P (Elim t scrut brs default)) ->
    (forall f args, Forall P args -> P (Thunk f args)) ->
    (forall ek args, P ek -> Forall P args -> P (Apply ek args)) ->
    forall e, P e.
Proof.
  intros P HVar HLet HCall HConstr HElim HThunk HApply.
  fix IH 1. intros e. destruct e.
  - apply HVar.
  - apply HLet; apply IH.
  - apply HCall. revert args.
    fix IHl 1. intros [|a rest]; constructor; [apply IH | apply IHl].
  - apply HConstr. revert args.
    fix IHl 1. intros [|[t' a] rest]; constructor; [apply IH | apply IHl].
  - apply HElim; [apply IH | | apply IH]. revert branches.
    fix IHl 1. intros [|[[c bs] body] rest]; constructor; [apply IH | apply IHl].
  - apply HThunk. revert args.
    fix IHl 1. intros [|a rest]; constructor; [apply IH | apply IHl].
  - apply HApply; [apply IH|]. revert args.
    fix IHl 1. intros [|a rest]; constructor; [apply IH | apply IHl].
Qed.

Lemma value_strong_ind:
  forall P: value -> Prop,
    (forall t c args, Forall P args -> P (VConstr t c args)) ->
    (forall f args, Forall P args -> P (VThunk f args)) ->
    forall v, P v.
Proof.
  intros P HConstr HThunk.
  fix IH 1. intros v. destruct v.
  - apply HConstr. revert args.
    fix IHl 1. intros [|a rest]; constructor; [apply IH | apply IHl].
  - apply HThunk. revert args.
    fix IHl 1. intros [|a rest]; constructor; [apply IH | apply IHl].
Qed.

Section Determinism.

  Variable reg: type_registry.
  
  Lemma eval_det': forall Φ,
      (forall σ e v, eval reg Φ σ e v -> forall v', eval reg Φ σ e v' -> v = v') /\
        (forall σ args vs, eval_args reg Φ σ args vs ->
                      forall vs', eval_args reg Φ σ args vs' -> vs = vs').
  Proof.
    intros Φ.
    apply eval_mut with
      (P := fun σ e v => forall v', eval reg Φ σ e v' -> v = v')
      (P0 := fun σ args vs => forall vs', eval_args reg Φ σ args vs' -> vs = vs').
    - intros σ x v Hlk v' Hev'.
      inversion Hev'; subst. congruence.
    - intros σ x e1 e2 v1 v Hev1 IH1 Hev2 IH2 v' Hev'.
      inversion Hev'; subst.
      match goal with H: eval reg _ _ e1 _ |- _ => apply IH1 in H; subst end.
      apply IH2; assumption.
    - intros σ f xs body tlab args vs v Hlk Hlen Hev_args IHargs Htypes Hev_body IHbody v' Hev'.
      inversion Hev'; subst.
      match goal with H: lookup_fun _ _ = _ |- _ =>
                        rewrite H in Hlk; injection Hlk as <- <- end.
      match goal with H: eval_args reg _ _ _ _ |- _ => apply IHargs in H; subst end.
      apply IHbody; assumption.
    - intros σ t c targs vs Hhas Hev_targs IHtargs Hht v' Hev'.
      inversion Hev'; subst.
      match goal with H: eval_args reg _ _ _ _ |- _ =>
                        apply IHtargs in H; subst end.
      reflexivity.
    - intros σ t scrut branches default c vs br v Hev_s IHs Hfind Hlen Hev_b IHb v' Hev'.
      inversion Hev'; subst.
      + match goal with H: eval reg _ _ scrut _ |- _ =>
                          apply IHs in H; injection H as <- <- end.
        match goal with H: find_branch _ _ = _ |- _ =>
                          rewrite Hfind in H; injection H as <- end.
        apply IHb; assumption.
      + match goal with H: eval reg _ _ scrut _ |- _ =>
                          apply IHs in H; injection H as <- <- end.
        match goal with H: find_branch _ _ = _ |- _ =>
                          rewrite Hfind in H; discriminate end.
    - intros σ t scrut branches default c vs v Hev_s IHs Hfind Hev_d IHd v' Hev'.
      inversion Hev'; subst.
      + match goal with H: eval reg _ _ scrut _ |- _ =>
                          apply IHs in H; injection H as <- <- end.
        match goal with H: find_branch _ _ = _ |- _ =>
                          rewrite Hfind in H; discriminate end.
      + match goal with H: eval reg _ _ scrut _ |- _ =>
                          apply IHs in H; injection H as <- <- end.
        apply IHd; assumption.
    - intros σ f args vs Hev_args IHargs v' Hev'.
      inversion Hev'; subst.
      match goal with H: eval_args reg _ _ _ _ |- _ => apply IHargs in H; subst end.
      reflexivity.
    - intros σ e_k args f vs_captured vs_args params body tlab v
        Hev_k IHk Hev_args IHargs Hlk Hlen Htypes Hev_body IHbody v' Hev'.
      inversion Hev'; subst.
      match goal with H: eval reg _ _ e_k _ |- _ =>
                        apply IHk in H; injection H as <- <- end.
      match goal with H: eval_args reg _ _ _ _ |- _ => apply IHargs in H; subst end.
      match goal with H: lookup_fun _ _ = _ |- _ =>
                        rewrite H in Hlk; injection Hlk as <- <- end.
      apply IHbody; assumption.
    - intros σ vs' Hev'. inversion Hev'; subst. reflexivity.
    - intros σ e es v vs Hev IH Hev_args IHargs vs' Hev'.
      inversion Hev'; subst.
      match goal with H: eval reg _ _ e _ |- _ => apply IH in H; subst end.
      match goal with H: eval_args reg _ _ es _ |- _ => apply IHargs in H; subst end.
      reflexivity.
  Qed.

  Lemma eval_det:
    forall Φ σ e v v', eval reg Φ σ e v -> eval reg Φ σ e v' -> v = v'.
  Proof.
    intros; eapply eval_det'; eauto.
  Qed.

  Lemma eval_args_det:
    forall Φ σ args vs vs',
      eval_args reg Φ σ args vs -> eval_args reg Φ σ args vs' -> vs = vs'.
  Proof.
    intros; eapply eval_det'; eauto.
  Qed.

End Determinism.

Section Fueled.
  Variable reg: type_registry.
  
  Inductive eval' (Φ: fundefs): nat -> env -> exp -> value -> Prop :=
  | eval'_var: forall n σ x v,
      lookup σ x = Some v ->
      eval' Φ n σ (Var x) v
  | eval'_let: forall n σ x e1 e2 v1 v,
      eval' Φ n σ e1 v1 ->
      eval' Φ n (ECons x v1 σ) e2 v ->
      eval' Φ (S n) σ (Let x e1 e2) v
  | eval'_call: forall n σ f xs body tlab args vs v,
      lookup_fun Φ f = Some (xs, body, tlab) ->
      length xs = length vs ->
      eval'_args Φ n σ args vs ->
      Forall2 arg_type_check vs (map snd xs) ->
      eval' Φ n (extend_env_list ENil (map fst xs) vs) body v ->
      eval' Φ (S n) σ (Call f args) v
  | eval'_constr: forall n σ t c targs vs,
      has_constructor reg t c (map fst targs) ->
      eval'_args Φ n σ (map snd targs) vs ->
      Forall2 value_has_type vs (map fst targs) ->
      eval' Φ (S n) σ (Constr t c targs) (VConstr t c vs)
  | eval'_elim_hit: forall n σ t scrut branches default c vs br v,
      eval' Φ n σ scrut (VConstr t c vs) ->
      find_branch branches c = Some br ->
      length (branch_binders br) = length vs ->
      eval' Φ n (extend_env_list σ (branch_binders br) vs) (branch_body br) v ->
      eval' Φ (S n) σ (Elim t scrut branches default) v
  | eval'_elim_miss: forall n σ t scrut branches default c vs v,
      eval' Φ n σ scrut (VConstr t c vs) ->
      find_branch branches c = None ->
      eval' Φ n σ default v ->
      eval' Φ (S n) σ (Elim t scrut branches default) v
  | eval'_thunk: forall n σ f args vs,
      eval'_args Φ n σ args vs ->
      eval' Φ (S n) σ (Thunk f args) (VThunk f vs)
  | eval'_apply: forall n σ e_k args f vs_captured vs_args params body tlab v,
      eval' Φ n σ e_k (VThunk f vs_captured) ->
      eval'_args Φ n σ args vs_args ->
      lookup_fun Φ f = Some (params, body, tlab) ->
      length params = length vs_captured + length vs_args ->
      Forall2 arg_type_check (vs_captured ++ vs_args) (map snd params) ->
      eval' Φ n (extend_env_list ENil (map fst params) (vs_captured ++ vs_args)) body v ->
      eval' Φ (S n) σ (Apply e_k args) v

  with eval'_args (Φ: fundefs): nat -> env -> list exp -> list value -> Prop :=
  | eval'_args_nil: forall n σ,
      eval'_args Φ n σ [] []
  | eval'_args_cons: forall n σ e es v vs,
      eval' Φ n σ e v ->
      eval'_args Φ n σ es vs ->
      eval'_args Φ (S n) σ (e :: es) (v :: vs).


  Scheme eval'_mind := Minimality for eval' Sort Prop
      with eval'_args_mind := Minimality for eval'_args Sort Prop.
  Combined Scheme eval'_mut from eval'_mind, eval'_args_mind.

  Lemma eval'_mono':
    forall Φ,
      (forall n σ e v, eval' Φ n σ e v -> eval' Φ (S n) σ e v) /\
        (forall n σ es vs, eval'_args Φ n σ es vs -> eval'_args Φ (S n) σ es vs).
  Proof.
    intros Φ.
    apply eval'_mut with
      (P := fun n σ e v => eval' Φ (S n) σ e v)
      (P0 := fun n σ es vs => eval'_args Φ (S n) σ es vs);
      intros; econstructor; eassumption.
  Qed.

  Lemma eval'_mono:
    forall Φ n σ e v, eval' Φ n σ e v -> eval' Φ (S n) σ e v.
  Proof. intros Φ. apply eval'_mono'. Qed.

  Lemma eval'_args_mono:
    forall Φ n σ es vs, eval'_args Φ n σ es vs -> eval'_args Φ (S n) σ es vs.
  Proof. intros Φ. apply eval'_mono'. Qed.

  Lemma eval'_mono_le:
    forall Φ n m σ e v,
      eval' Φ n σ e v -> n <= m -> eval' Φ m σ e v.
  Proof.
    intros Φ n m σ e v Hev Hle.
    induction Hle; [exact Hev | apply eval'_mono; exact IHHle].
  Qed.

  Lemma eval'_args_mono_le:
    forall Φ n m σ es vs,
      eval'_args Φ n σ es vs -> n <= m -> eval'_args Φ m σ es vs.
  Proof.
    intros Φ n m σ es vs Hev Hle.
    induction Hle; [exact Hev | apply eval'_args_mono; exact IHHle].
  Qed.


  Lemma eval_to_eval'':
    forall Φ,
      (forall σ e v, eval reg Φ σ e v -> exists n, eval' Φ n σ e v) /\
        (forall σ es vs, eval_args reg Φ σ es vs ->
                    exists n, eval'_args Φ n σ es vs).
  Proof.
    intros Φ.
    apply eval_mut with
      (P := fun σ e v => exists n, eval' Φ n σ e v)
      (P0 := fun σ es vs => exists n, eval'_args Φ n σ es vs).
    - intros. exists 0. constructor. assumption.
    - intros σ x e1 e2 v1 v _ [n1 IH1] _ [n2 IH2].
      exists (S (Nat.max n1 n2)). econstructor.
      + eapply eval'_mono_le; [exact IH1 | lia].
      + eapply eval'_mono_le; [exact IH2 | lia].
    - intros σ f xs body tlab args vs v Hlk Hlen _ [n1 IHargs] Htypes _ [n2 IHbody].
      exists (S (Nat.max n1 n2)). econstructor; try eassumption.
      + eapply eval'_args_mono_le; [exact IHargs | lia].
      + eapply eval'_mono_le; [exact IHbody | lia].
    - intros σ t c targs vs Hhas _ [n IH] Hht.
      exists (S n). econstructor; eassumption.
    - intros σ t scrut branches default c vs br v _ [n1 IH1] Hfind Hlen _ [n2 IH2].
      exists (S (Nat.max n1 n2)). econstructor; try eassumption.
      + eapply eval'_mono_le; [exact IH1 | lia].
      + eapply eval'_mono_le; [exact IH2 | lia].
    - intros σ t scrut branches default c vs v _ [n1 IH1] Hfind _ [n2 IH2].
      exists (S (Nat.max n1 n2)). eapply eval'_elim_miss; try eassumption.
      + eapply eval'_mono_le; [exact IH1 | lia].
      + eapply eval'_mono_le; [exact IH2 | lia].
    - intros σ f args vs _ [n IH]. exists (S n). constructor. assumption.
    - intros σ e_k args f vs_c vs_a params body tlab v _ [n1 IH1] _ [n2 IH2]
        Hlk Hlen Htypes _ [n3 IH3].
      exists (S (Nat.max n1 (Nat.max n2 n3))). econstructor; try eassumption.
      + eapply eval'_mono_le; [exact IH1 | lia].
      + eapply eval'_args_mono_le; [exact IH2 | lia].
      + eapply eval'_mono_le; [exact IH3 | lia].
    - intros. exists 0. constructor.
    - intros σ e es v vs _ [n1 IH1] _ [n2 IH2].
      exists (S (Nat.max n1 n2)). econstructor.
      + eapply eval'_mono_le; [exact IH1 | lia].
      + eapply eval'_args_mono_le; [exact IH2 | lia].
  Qed.

  Lemma eval_to_eval':
    forall Φ σ e v, eval reg Φ σ e v -> exists n, eval' Φ n σ e v.
  Proof. intros Φ. apply eval_to_eval''. Qed.

  Lemma eval_args_to_eval'_args:
    forall Φ σ es vs,
      eval_args reg Φ σ es vs -> exists n, eval'_args Φ n σ es vs.
  Proof. intros Φ. apply eval_to_eval''. Qed.

  Lemma eval'_to_eval'':
    forall Φ,
      (forall n σ e v, eval' Φ n σ e v -> eval reg Φ σ e v) /\
        (forall n σ es vs, eval'_args Φ n σ es vs -> eval_args reg Φ σ es vs).
  Proof.
    intros Φ.
    apply eval'_mut with
      (P := fun _ σ e v => eval reg Φ σ e v)
      (P0 := fun _ σ es vs => eval_args reg Φ σ es vs);
      intros; econstructor; eassumption.
  Qed.

  Lemma eval'_to_eval:
    forall Φ n σ e v, eval' Φ n σ e v -> eval reg Φ σ e v.
  Proof. intros Φ. apply eval'_to_eval''. Qed.

  Lemma eval'_args_to_eval_args:
    forall Φ n σ es vs, eval'_args Φ n σ es vs -> eval_args reg Φ σ es vs.
  Proof. intros Φ. apply eval'_to_eval''. Qed.

End Fueled.

