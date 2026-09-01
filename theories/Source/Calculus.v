From Stdlib Require Import Arith Lia String List.
Import ListNotations.
Open Scope string.

Definition var := string.
Definition typename := string.
Definition cname := string.

Inductive exp :=
| Var (x: var)
| Let (x: var) (e1 e2: exp)
| Call (f: var) (args: list exp)
| Constr (t: typename) (c: cname) (args: list (typename * exp))
| Elim (t: typename) (e: exp)
    (branches: list (cname * list var * exp)) (default: exp)
| Thunk (f: var) (args: list exp)
| Apply (e: exp) (args: list exp).

Definition branch: Type := (cname * list var * exp)%type.

Definition branch_cname (br: branch): cname := fst (fst br).
Definition branch_binders (br: branch): list var := snd (fst br).
Definition branch_body (br: branch): exp := snd br.

Definition MkBranch (c: cname) (binders: list var) (body: exp): branch :=
  (c, binders, body).

Inductive value: Type :=
| VConstr (t: typename) (c: cname) (args: list value)
| VThunk (f: var) (args: list value).

Fixpoint value_ind_strong (P: value -> Prop)
  (Hc: forall t c args, Forall P args -> P (VConstr t c args))
  (Ht: forall f args, Forall P args -> P (VThunk f args))
  (v: value) {struct v}: P v :=
  let fix go (l: list value): Forall P l :=
    match l return Forall P l with
    | nil => Forall_nil P
    | cons a l' => Forall_cons a (value_ind_strong P Hc Ht a) (go l')
    end in
  match v with
  | VConstr t c args => Hc t c args (go args)
  | VThunk f args => Ht f args (go args)
  end.

Definition thunk_typename: typename := "Thunk"%string.
Inductive value_has_type: value -> typename -> Prop :=
| vht_constr: forall t c args,
    value_has_type (VConstr t c args) t
| vht_thunk: forall f args,
    value_has_type (VThunk f args) thunk_typename.

Definition type_decl: Type := (typename * list (cname * list typename))%type.
Definition type_registry: Type := list type_decl.

Fixpoint lookup_type (reg: type_registry) (t: typename):
  option (list (cname * list typename)) :=
  match reg with
  | [] => None
  | (t', cs) :: rest =>
      if String.eqb t t' then Some cs else lookup_type rest t
  end.

Definition has_constructor (reg: type_registry) (t: typename) (c: cname)
  (arg_types: list typename): Prop :=
  exists cs, lookup_type reg t = Some cs /\ In (c, arg_types) cs.

Inductive env: Type :=
| ENil
| ECons (x: var) (v: value) (σ: env).

Fixpoint lookup (σ: env) (x: var): option value :=
  match σ with
  | ENil => None
  | ECons y v σ' => if String.eqb x y then Some v else lookup σ' x
  end.

Fixpoint extend_env_list (σ: env) (xs: list var) (vs: list value): env :=
  match xs, vs with
  | [], _ => σ
  | _, [] => σ
  | x :: xs', v :: vs' => ECons x v (extend_env_list σ xs' vs')
  end.

Variant typelabel :=
  | ConstrLabel (t: typename) (c: cname)
  | ElimLabel (t: typename) (cs: list cname).

Definition fundef: Type := (var * list (var * option typename) * exp * option typelabel)%type.
Definition fundefs: Type := list fundef.

Fixpoint lookup_fun (Φ: fundefs) (f: var):
  option (list (var * option typename) * exp * option typelabel) :=
  match Φ with
  | [] => None
  | (g, xs, body, tlab) :: Φ' =>
      if String.eqb f g then Some (xs, body, tlab) else lookup_fun Φ' f
  end.

Definition arg_type_check (v: value) (t: option typename): Prop :=
  match t with
  | Some τ => value_has_type v τ
  | None => True
  end.

Fixpoint find_branch (branches: list branch) (c: cname): option branch :=
  match branches with
  | [] => None
  | br :: rest =>
      if String.eqb c (branch_cname br) then Some br else find_branch rest c
  end.

Section EvalReg.
  Variable reg: type_registry.
  Variable alloc_ok: typename -> cname -> list value -> Prop.
  Variable alloc_ok_thunk: var -> list value -> Prop.

  Inductive eval (Φ: fundefs): env -> exp -> value -> Prop :=
  | eval_var: forall σ x v,
      lookup σ x = Some v ->
      eval Φ σ (Var x) v
  | eval_let: forall σ x e1 e2 v1 v,
      eval Φ σ e1 v1 ->
      eval Φ (ECons x v1 σ) e2 v ->
      eval Φ σ (Let x e1 e2) v
  | eval_call: forall σ f xs body tlab args vs v,
      lookup_fun Φ f = Some (xs, body, tlab) ->
      length xs = length vs ->
      eval_args Φ σ args vs ->
      Forall2 arg_type_check vs (map snd xs) ->
      eval Φ (extend_env_list ENil (map fst xs) vs) body v ->
      eval Φ σ (Call f args) v
  | eval_constr: forall σ t c targs vs,
      has_constructor reg t c (map fst targs) ->
      alloc_ok t c vs ->
      eval_args Φ σ (map snd targs) vs ->
      Forall2 value_has_type vs (map fst targs) ->
      eval Φ σ (Constr t c targs) (VConstr t c vs)
  | eval_elim_hit: forall σ t scrut branches default c vs br v,
      eval Φ σ scrut (VConstr t c vs) ->
      find_branch branches c = Some br ->
      length (branch_binders br) = length vs ->
      eval Φ (extend_env_list σ (branch_binders br) vs) (branch_body br) v ->
      eval Φ σ (Elim t scrut branches default) v
  | eval_elim_miss: forall σ t scrut branches default c vs v,
      eval Φ σ scrut (VConstr t c vs) ->
      find_branch branches c = None ->
      eval Φ σ default v ->
      eval Φ σ (Elim t scrut branches default) v
  | eval_thunk: forall σ f args vs params body tlab,
      eval_args Φ σ args vs ->
      lookup_fun Φ f = Some (params, body, tlab) ->
      length vs <= length params ->
      alloc_ok_thunk f vs ->
      eval Φ σ (Thunk f args) (VThunk f vs)
  | eval_apply: forall σ e_k args f vs_captured vs_args params body tlab v,
      eval Φ σ e_k (VThunk f vs_captured) ->
      eval_args Φ σ args vs_args ->
      lookup_fun Φ f = Some (params, body, tlab) ->
      length params = length vs_captured + length vs_args ->
      Forall2 arg_type_check (vs_captured ++ vs_args) (map snd params) ->
      eval Φ (extend_env_list ENil (map fst params) (vs_captured ++ vs_args)) body v ->
      eval Φ σ (Apply e_k args) v

  with eval_args (Φ: fundefs): env -> list exp -> list value -> Prop :=
  | eval_args_nil: forall σ,
      eval_args Φ σ [] []
  | eval_args_cons: forall σ e es v vs,
      eval Φ σ e v ->
      eval_args Φ σ es vs -> eval_args Φ σ (e :: es) (v :: vs)
  .

  Scheme eval_mind := Minimality for eval Sort Prop
      with eval_args_mind := Minimality for eval_args Sort Prop.
  Combined Scheme eval_mut from eval_mind, eval_args_mind.

  Inductive wf_value: value -> Prop :=
  | wf_value_constr: forall t c args arg_types,
      has_constructor reg t c arg_types ->
      Forall2 value_has_type args arg_types ->
      Forall wf_value args ->
      wf_value (VConstr t c args)
  | wf_value_thunk: forall f args,
      Forall wf_value args ->
      wf_value (VThunk f args).

  Inductive wf_env: env -> Prop :=
  | wf_env_nil: wf_env ENil
  | wf_env_cons: forall x v σ,
      wf_value v -> wf_env σ -> wf_env (ECons x v σ).

  Lemma lookup_wf: forall σ x v,
      wf_env σ -> lookup σ x = Some v -> wf_value v.
  Proof.
    induction σ as [|y w σ' IH]; intros x v Hwf Hlk; simpl in Hlk; [discriminate|].
    inversion Hwf; subst.
    destruct (_ =? _)%string; [inversion Hlk; subst; assumption | eauto].
  Qed.

  Lemma wf_extend_env_list: forall xs vs σ,
      wf_env σ -> Forall wf_value vs -> wf_env (extend_env_list σ xs vs).
  Proof.
    induction xs as [|x xs' IH]; intros vs σ Hσ Hvs; simpl; [assumption|].
    destruct vs as [|v vs']; [assumption|].
    inversion Hvs; subst. constructor; auto.
  Qed.

  Lemma wf_app: forall (vs ws: list value),
      Forall wf_value vs -> Forall wf_value ws -> Forall wf_value (vs ++ ws).
  Proof. intros vs ws Hv Hw. induction Hv; simpl; auto. Qed.

  Lemma eval_wf: forall Φ,
    (forall σ e v, eval Φ σ e v -> wf_env σ -> wf_value v) /\
    (forall σ es vs, eval_args Φ σ es vs -> wf_env σ -> Forall wf_value vs).
  Proof.
    intros Φ. apply (eval_mut Φ); intros;
      repeat match goal with
             | H: wf_env ?s -> wf_value _, H2: wf_env ?s |- _ =>
                 let Hw := fresh in
                 pose proof (H H2) as Hw; clear H;
                 match type of Hw with
                 | wf_value (VConstr _ _ _) => inversion Hw; subst
                 | wf_value (VThunk _ _) => inversion Hw; subst
                 | _ => idtac
                 end
             end;
      eauto 10 using lookup_wf, wf_env_cons, wf_extend_env_list, wf_env_nil, wf_app,
                     wf_value_constr, wf_value_thunk.
  Qed.

End EvalReg.
