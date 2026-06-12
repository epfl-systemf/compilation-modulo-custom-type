From Stdlib Require Import Arith Lia String List.
Import ListNotations.
Require Import Calculus.

Open Scope list_scope.

Fixpoint var_mem (x: var) (xs: list var): bool :=
  match xs with
  | [] => false
  | y :: ys => if String.eqb x y then true else var_mem x ys
  end.

Fixpoint remove_var (x: var) (xs: list var): list var :=
  match xs with
  | [] => []
  | y :: ys => if String.eqb x y then remove_var x ys else y :: remove_var x ys
  end.

Fixpoint remove_vars (toremove xs: list var): list var :=
  match toremove with
  | [] => xs
  | y :: ys => remove_vars ys (remove_var y xs)
  end.

Fixpoint dedup_vars (xs: list var): list var :=
  match xs with
  | [] => []
  | x :: rest => if var_mem x rest then dedup_vars rest else x :: dedup_vars rest
  end.

Fixpoint free_vars (e: exp): list var :=
  match e with
  | Var x => [x]
  | Let x e1 e2 => free_vars e1 ++ remove_var x (free_vars e2)
  | Call _ args => flat_map free_vars args
  | Constr _ _ args => flat_map (fun ta => free_vars (snd ta)) args
  | Elim _ scrut branches default =>
      free_vars scrut
      ++ flat_map (fun br =>
            remove_vars (branch_binders br) (free_vars (branch_body br)))
           branches
      ++ free_vars default
  | Thunk _ args => flat_map free_vars args
  | Apply e_k args => free_vars e_k ++ flat_map free_vars args
  end.

Definition constructors_arities (cs: list (cname * list typename)): list (cname * nat) :=
  map (fun ca => let '(c, ts) := ca in (c, length ts)) cs.

Definition elim_name (t: typename): var := (t ++ "_elim")%string.

Definition constr_name (t: typename) (c: cname): var :=
  (t ++ "_constr_" ++ c)%string.

Fixpoint nat_to_unary (n: nat): string :=
  match n with
  | 0 => ""
  | S n' => ("S" ++ nat_to_unary n')%string
  end.

Definition arm_name (tag: nat) (c: cname): var :=
  ("_arm_" ++ nat_to_unary tag ++ "_" ++ c)%string.

Definition default_arm_name (tag: nat) (c: cname): var :=
  ("_arm_" ++ nat_to_unary tag ++ "_default_" ++ c)%string.

Definition default_dummy_name (n: nat): var :=
  ("_def_arg_" ++ nat_to_unary n)%string.

Fixpoint default_dummy_names (k: nat): list var :=
  match k with
  | 0 => []
  | S k' => default_dummy_names k' ++ [default_dummy_name k']
  end.

Definition vars_of (xs: list var): list exp := map Var xs.

Fixpoint find_user_branch (branches: list branch) (c: cname): option branch :=
  match branches with
  | [] => None
  | br :: rest =>
      if String.eqb (branch_cname br) c then Some br else find_user_branch rest c
  end.

Fixpoint func_exp (reg: type_registry) (st: nat) (e: exp) {struct e}: nat * exp * fundefs :=
  let fix func_list (st: nat) (xs: list exp) {struct xs}: nat * list exp * fundefs :=
    match xs with
    | [] => (st, [], [])
    | y :: rest =>
        let '(st1, y', fds1) := func_exp reg st y in
        let '(st2, rest', fds2) := func_list st1 rest in
        (st2, y' :: rest', fds1 ++ fds2)
    end in
  let fix func_brs (st: nat) (brs: list branch) {struct brs}: nat * list branch * fundefs :=
    match brs with
    | [] => (st, [], [])
    | br :: rest =>
        let '(c, bs, body) := br in
        let '(st1, body', fds1) := func_exp reg st body in
        let '(st2, rest', fds2) := func_brs st1 rest in
        (st2, (c, bs, body') :: rest', fds1 ++ fds2)
    end in
  match e with
  | Var x => (st, Var x, [])
  | Let x e1 e2 =>
      let '(st1, e1', fds1) := func_exp reg st e1 in
      let '(st2, e2', fds2) := func_exp reg st1 e2 in
      let new_let: exp := Let x e1' e2' in
      (st2, new_let, fds1 ++ fds2)
  | Call f args =>
      let '(st', args', fds) := func_list st args in
      (st', Call f args', fds)
  | Constr t c args =>
      let fix func_typed_list (st: nat) (xs: list (typename * exp))
            {struct xs}: nat * list exp * fundefs :=
        match xs with
        | [] => (st, [], [])
        | (_, y) :: rest =>
            let '(st1, y', fds1) := func_exp reg st y in
            let '(st2, rest', fds2) := func_typed_list st1 rest in
            (st2, y' :: rest', fds1 ++ fds2)
        end in
      let '(st', args', fds) := func_typed_list st args in
      (st', Call (constr_name t c) args', fds)
  | Elim t scrut branches default =>
      let '(st1, scrut', fds_s) := func_exp reg st scrut in
      let '(st2, default', fds_d) := func_exp reg st1 default in
      let tag := st2 in
      let st3 := S st2 in
      let '(st4, branches', fds_b) := func_brs st3 branches in
      match lookup_type reg t with
      | None =>
          (st4, Elim t scrut' branches' default',
                fds_s ++ fds_d ++ fds_b)
      | Some constrs =>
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
                fds_s ++ fds_d ++ fds_b ++ user_arms ++ default_arms)
      end
  | Thunk f args =>
      let '(st', args', fds) := func_list st args in
      (st', Thunk f args', fds)
  | Apply e_k args =>
      let '(st1, e_k', fds1) := func_exp reg st e_k in
      let '(st2, args', fds2) := func_list st1 args in
      (st2, Apply e_k' args', fds1 ++ fds2)
  end.

Definition arg_param_name (n: nat): var := ("x_" ++ nat_to_unary n)%string.

Fixpoint arg_param_names (k: nat): list var :=
  match k with
  | 0 => []
  | S k' => arg_param_names k' ++ [arg_param_name k']
  end.

Definition k_param_name (c: cname): var := ("k_" ++ c)%string.

Definition gen_constr_wrapper (t: typename) (ca: cname * list typename): fundef :=
  let '(c, arg_types) := ca in
  let xs := arg_param_names (length arg_types) in
  (constr_name t c,
   combine xs (map (@Some typename) arg_types),
   Constr t c (combine arg_types (vars_of xs)),
   Some (ConstrLabel t c)).

Definition gen_elim_fundef (t: typename) (constrs: list (cname * list typename)): fundef :=
  let scrut_param := "scrut"%string in
  let k_params := map (fun ca => k_param_name (fst ca)) constrs in
  let branches: list branch :=
    map (fun ca: cname * list typename =>
           let '(c, arg_types) := ca in
           let xs := arg_param_names (length arg_types) in
           (c, xs, Apply (Var (k_param_name c)) (vars_of xs)))
        constrs in
  let default_body: exp :=
    match constrs with
    | [] => Var scrut_param
    | (c0, _) :: _ => Apply (Var (k_param_name c0)) []
    end in
  (elim_name t,
   (scrut_param, Some t)
     :: map (fun x => (x, @None typename)) k_params,
   Elim t (Var scrut_param) branches default_body,
   Some (ElimLabel t (map fst constrs))).

Definition gen_type_fundefs (reg: type_registry): fundefs :=
  flat_map (fun td: type_decl =>
              let '(t, constrs) := td in
              gen_elim_fundef t constrs ::
              map (fun ca => gen_constr_wrapper t ca) constrs)
           reg.

Definition functionalize_fundef
    (reg: type_registry) (st: nat) (fd: fundef): nat * fundef * fundefs :=
  let '(f, xs, body, tlab) := fd in
  let '(st', body', new_fds) := func_exp reg st body in
  (st', (f, xs, body', tlab), new_fds).

Fixpoint functionalize_fundefs_aux
    (reg: type_registry) (st: nat) (fds: fundefs): nat * fundefs :=
  match fds with
  | [] => (st, [])
  | fd :: rest =>
      let '(st1, fd', new_fds) := functionalize_fundef reg st fd in
      let '(st2, rest') := functionalize_fundefs_aux reg st1 rest in
      (st2, fd' :: new_fds ++ rest')
  end.

Definition functionalize_fundefs (reg: type_registry) (Φ: fundefs): fundefs :=
  let '(_, Φ') := functionalize_fundefs_aux reg 0 Φ in
  gen_type_fundefs reg ++ Φ'.
