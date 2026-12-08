From Stdlib Require Import String List ZArith Lia.
Import ListNotations.
Open Scope string_scope.

From compcert Require Import Integers AST Ctypes Cop Clight Memory Values Errors.
From compcert Require Import Globalenvs Coqlib Maps Events ClightBigstep.

From Source Require Import Calculus.
From Compiler Require Import LowerClight LowerClightCorrect LowerClightWF.
From Compiler Require LowerClightDefault LowerClightAlloc.
From Demo Require SortCompile.

Module Pool.

  Definition reg: type_registry :=
    [("Bool", [("False", []); ("True", [])]);
     ("List", [("Nil", []); ("Cons", ["Bool"; "List"])])].

  Definition main_body: exp :=
    Constr "List" "Cons"
      [("Bool", Call "not" [Constr "Bool" "True" []]);
       ("List", Constr "List" "Nil" [])].

  Definition Phi: fundefs :=
    [("not", [("b", Some "Bool")],
      Elim "Bool" (Var "b")
        [MkBranch "True" [] (Constr "Bool" "False" []);
         MkBranch "False" [] (Constr "Bool" "True" [])]
        (Constr "Bool" "False" []), None);
     ("main", [], main_body, None)].

  Definition fenv := fun s =>
    if s =? "not" then Some (20%positive, 1%nat)
    else if s =? "main" then Some (21%positive, 0%nat)
    else None.

  Definition pool_id: ident := 90%positive.
  Definition pool_data_id: ident := 91%positive.
  Definition pool_words: Z := 1024%Z.

  Lemma Hptr64: Archi.ptr64 = true.
  Proof. reflexivity. Qed.
  Lemma pool_pos: (1 <= pool_words)%Z.
  Proof. vm_compute; discriminate. Qed.
  Lemma pool_fit: (8 * pool_words <= Ptrofs.max_unsigned)%Z.
  Proof. vm_compute; discriminate. Qed.
  Lemma pool_small: (pool_words <= Int.max_signed)%Z.
  Proof. vm_compute; discriminate. Qed.

  Lemma tags_lt: forall t c, (Z.of_nat (tag reg t c) < Int64.modulus)%Z.
  Proof.
    intros. pose proof (SortCompile.tag_bound reg t c) as H.
    assert (Z.of_nat (tag reg t c) <= Z.of_nat (num_constructors reg))%Z by lia.
    assert (Z.of_nat (num_constructors reg) < Int64.modulus)%Z by (vm_compute; reflexivity).
    lia.
  Qed.

  Lemma constrs_small: forall t c ats,
      has_constructor reg t c ats -> (Z.of_nat (Datatypes.length ats) <= Int.max_signed)%Z.
  Proof.
    intros t c ats [cs [Hlt Hin]].
    pose proof (SortCompile.lookup_type_In _ _ _ _ Hlt Hin) as Hf. vm_compute in Hf.
    repeat (destruct Hf as [Hf|Hf]); try contradiction;
      inversion Hf; subst; vm_compute; discriminate.
  Qed.

  Inductive abk := KAlloc | KDef.
  Definition vbackend (v: value): abk :=
    match v with VConstr _ _ _ => KAlloc | VClos _ _ => KDef end.
  Lemma backend_dec: forall k1 k2: abk, {k1 = k2} + {k1 <> k2}.
  Proof. decide equality. Qed.
  Lemma vbackend_clos: forall f vs, vbackend (VClos f vs) <> KAlloc.
  Proof. discriminate. Qed.
  Lemma vbackend_kdef_clos: forall f vs, vbackend (VClos f vs) = KDef.
  Proof. reflexivity. Qed.

  Notation world := (block -> option abk).

  Definition uei_top := LowerClightDefault.uei reg.
  Lemma uei_top_boxed: forall t, uei_top t = LowerClightDefault.uei reg t.
  Proof. reflexivity. Qed.

  Definition uci := LowerClightAlloc.uci reg pool_id pool_words.
  Definition uti := LowerClightDefault.uti fenv.
  Definition uai := LowerClightDefault.uai Phi.

  Definition prog: res Clight.program :=
    build_program_ex fenv 100%positive uci uei_top uti uai []
      (LowerClightAlloc.pool_globals pool_id pool_words pool_data_id)
      21%positive Phi.

  Example prog_ok: match prog with OK _ => true | Error _ => false end = true.
  Proof. reflexivity. Qed.

  Definition cprog: Clight.program :=
    ltac:(let v := eval vm_compute in prog in
          match v with OK ?p => exact p | _ => fail 1 "prog did not compile" end).

  Definition ge: genv := Clight.globalenv cprog.

  Definition pg: block :=
    ltac:(let v := eval vm_compute in (Genv.find_symbol (Clight.genv_genv ge) pool_id) in
          match v with Some ?b => exact b | _ => fail 1 "no pool symbol" end).
  Definition pdb: block :=
    ltac:(let v := eval vm_compute in (Genv.find_symbol (Clight.genv_genv ge) pool_data_id) in
          match v with Some ?b => exact b | _ => fail 1 "no pool data symbol" end).

  Lemma pool_sym: Genv.find_symbol ge pool_id = Some pg.
  Proof. vm_compute; reflexivity. Qed.
  Lemma pool_data_sym: Genv.find_symbol ge pool_data_id = Some pdb.
  Proof. vm_compute; reflexivity. Qed.
  Lemma adb_ne_ag: pdb <> pg.
  Proof. vm_compute; discriminate. Qed.

  Lemma pool_sym_ast:
    Genv.find_symbol (Genv.globalenv (Ctypes.program_of_program cprog)) pool_id = Some pg.
  Proof. vm_compute; reflexivity. Qed.
  Lemma pool_data_sym_ast:
    Genv.find_symbol (Genv.globalenv (Ctypes.program_of_program cprog)) pool_data_id = Some pdb.
  Proof. vm_compute; reflexivity. Qed.

  Lemma var_info_ptr:
    Genv.find_var_info (Clight.genv_genv ge) pg
    = Some (LowerClightAlloc.pool_ptr_gv pool_data_id).
  Proof. vm_compute; reflexivity. Qed.
  Lemma var_info_data:
    Genv.find_var_info (Clight.genv_genv ge) pdb
    = Some (LowerClightAlloc.pool_data_gv pool_words).
  Proof. vm_compute; reflexivity. Qed.

  Lemma malloc_link:
    exists b, Genv.find_symbol ge _malloc = Some b /\
      Genv.find_funct ge (Vptr b Ptrofs.zero) =
        Some (Ctypes.External EF_malloc [tulong] tvoidptr cc_default).
  Proof. eexists; split; vm_compute; reflexivity. Qed.

  Definition name_table: list (ident * string) :=
    Eval vm_compute in
      ((_malloc, "malloc")
       :: (pool_id, "pool")
       :: (pool_data_id, "pool_data")
       :: fold_right
            (fun fd acc =>
               let '(f, _, _, _) := fd in
               match fenv f with Some (i, _) => (i, f) :: acc | None => acc end)
            [] Phi).

  Definition world_inv: world -> mem -> Prop :=
    LowerClightAlloc.pool_state abk KAlloc pg pool_words.

  Definition wf_world: world -> mem -> Prop :=
    LowerClightAlloc.wfW abk KAlloc pg pool_words.

  Lemma world_inv_stable: forall W m W' m',
      world_inv W m -> LowerClightCorrect.wle abk W m W' m' -> world_inv W' m'.
  Proof.
    exact (LowerClightAlloc.pool_state_wle abk KAlloc pg pool_words
             pool_pos pool_fit pool_small).
  Qed.

  Definition inv: world -> mem -> value -> val -> Prop :=
    LowerClightAlloc.pool_at reg abk KAlloc pg pool_words.

  Lemma inv_top_alloc: forall W m t c vs x,
      vbackend (VConstr t c vs) = KAlloc ->
      (inv W m (VConstr t c vs) x <->
       LowerClightAlloc.pool_at reg abk KAlloc pg pool_words W m (VConstr t c vs) x).
  Proof. intros. split; auto. Qed.

  Definition alloc_ok := LowerClightAlloc.alloc_ok pool_words.
  Definition alloc_ok_clos: var -> list value -> Prop := fun _ _ => True.
  Definition custom_funs: list (var * custom_impl) := [].

  Lemma funs_small: forall f xs body tlab,
      lookup_fun Phi f = Some (xs, body, tlab) ->
      (Z.of_nat (Datatypes.length xs) + 1 <= Int.max_signed)%Z.
  Proof.
    intros f xs body tlab Hl.
    destruct (f =? "not") eqn:E1;
      [apply String.eqb_eq in E1; subst f; vm_compute in Hl;
       inversion Hl; subst xs; vm_compute; discriminate|].
    destruct (f =? "main") eqn:E2;
      [apply String.eqb_eq in E2; subst f; vm_compute in Hl;
       inversion Hl; subst xs; vm_compute; discriminate|].
    unfold Phi, lookup_fun in Hl. rewrite E1, E2 in Hl. discriminate.
  Qed.

  Lemma fenv_arity: forall f fid n xs body tlab,
      fenv f = Some (fid, n) ->
      lookup_fun Phi f = Some (xs, body, tlab) ->
      n = Datatypes.length xs.
  Proof.
    intros f fid n xs body tlab Hf Hl. unfold fenv in Hf.
    destruct (f =? "not") eqn:E1;
      [apply String.eqb_eq in E1; subst f; vm_compute in Hf, Hl;
       inversion Hf; inversion Hl; reflexivity|].
    destruct (f =? "main") eqn:E2;
      [apply String.eqb_eq in E2; subst f; vm_compute in Hf, Hl;
       inversion Hf; inversion Hl; reflexivity|].
    discriminate Hf.
  Qed.

  Lemma fenv_symbol: forall f fid n xs body tlab,
      fenv f = Some (fid, n) ->
      lookup_fun Phi f = Some (xs, body, tlab) ->
      exists bf, Genv.find_symbol ge fid = Some bf.
  Proof.
    intros f fid n xs body tlab Hf Hl. unfold fenv in Hf.
    destruct (f =? "not") eqn:E1;
      [inversion Hf; subst; eexists; vm_compute; reflexivity|].
    destruct (f =? "main") eqn:E2;
      [inversion Hf; subst; eexists; vm_compute; reflexivity|].
    discriminate Hf.
  Qed.

  Lemma fun_compiled: forall f fid n xs body tlab,
      fenv f = Some (fid, n) ->
      find (fun '(id, _) => String.eqb id f) custom_funs = None ->
      lookup_fun Phi f = Some (xs, body, tlab) ->
      exists bfid fn params rho s e g0 g1 g2,
        Genv.find_symbol ge fid = Some bfid /\
        Genv.find_funct ge (Vptr bfid Ptrofs.zero) = Some (Internal fn) /\
        fn_params fn = params /\ fn_vars fn = [] /\ fn_return fn = tvalp /\
        type_of_function fn = ty_fn_n (Datatypes.length xs) /\
        list_norepet (var_names (fn_params fn)) /\
        list_disjoint (var_names (fn_params fn)) (var_names (fn_temps fn)) /\
        fn_body fn = Ssequence s (Sreturn (Some e)) /\
        mon_ok (bind_params xs g0) (params, rho) g1 /\
        mon_ok (lower_exp fenv uci uei_top uti uai rho body g1) (s, e) g2 /\
        typeof e = tvalp.
  Proof.
    intros f fid n xs body tlab Hf Hfind Hl.
    eapply build_program_ex_fun_compiled with (ft := 100%positive) (main := 21%positive)
      (extra := LowerClightAlloc.pool_globals pool_id pool_words pool_data_id);
      eauto using LowerClightAlloc.uci_fresh, LowerClightDefault.uei_fresh,
                  LowerClightDefault.uti_fresh, LowerClightDefault.uai_fresh.
    - vm_compute; reflexivity.
    - vm_compute; repeat constructor; simpl; intuition congruence.
    - apply LowerClightAlloc.uci_typeof.
    - apply LowerClightDefault.uei_typeof.
    - apply LowerClightDefault.uti_typeof.
    - apply LowerClightDefault.uai_typeof.
  Qed.

  Lemma forward_sim_funcall_custom:
    forall f fid n fd xs body tlab vs v (W: world) m vals,
      lookup_fun Phi f = Some (xs, body, tlab) ->
      find (fun '(id, _) => String.eqb id f) custom_funs = Some (f, fd) ->
      fenv f = Some (fid, n) ->
      Datatypes.length xs = Datatypes.length vs ->
      eval reg alloc_ok alloc_ok_clos Phi (extend_env_list ENil (map fst xs) vs) body v ->
      Forall (wf_value reg) vs ->
      Forall2 (LowerClightCorrect.val_rel reg fenv ge uei_top uai abk vbackend inv W m) vs vals ->
      wf_world W m ->
      exists (W': world) m' vres,
        LowerClightCorrect.has_call ge fid (ty_fn_n (Datatypes.length xs)) vals m m' vres /\
        LowerClightCorrect.wpres reg fenv ge uei_top uai abk vbackend inv W m W' m' /\
        wf_world W' m' /\
        LowerClightCorrect.val_rel reg fenv ge uei_top uai abk vbackend inv W' m' v vres.
  Proof. intros. inv H0. Qed.

  Ltac solve_miss :=
    let c := fresh "c" in let Hfb := fresh "Hfb" in
    intros c Hfb;
    repeat (simpl in Hfb;
            match goal with
            | [ H : (if (c =? ?s)%string then _ else _) = None |- _ ] =>
                destruct (c =? s)%string eqn:?; [discriminate H| ]
            end);
    unfold branch_cname in *; simpl in *;
    repeat constructor;
      unfold tag; simpl;
      repeat match goal with E : (c =? ?s)%string = false |- _ => rewrite E end;
      simpl; discriminate.

  Ltac solve_wf :=
    repeat first
      [ apply LowerClightCorrect.wf_var | apply LowerClightCorrect.wf_let
      | apply LowerClightCorrect.wf_call | apply LowerClightCorrect.wf_constr
      | apply LowerClightCorrect.wf_elim | apply Forall_nil | apply Forall_cons
      | match goal with |- NoDup _ =>
          vm_compute; repeat constructor; simpl; intuition discriminate end
      | match goal with |- (_ <= _)%Z => vm_compute; discriminate end
      | solve_miss ].

  Lemma Phi_wf: forall f xs body tlab,
      lookup_fun Phi f = Some (xs, body, tlab) -> LowerClightCorrect.exp_wf reg body.
  Proof.
    intros f xs body tlab Hl.
    destruct (f =? "not") eqn:E1;
      [apply String.eqb_eq in E1; subst f; vm_compute in Hl;
       inversion Hl; subst; solve_wf|].
    destruct (f =? "main") eqn:E2;
      [apply String.eqb_eq in E2; subst f; vm_compute in Hl;
       inversion Hl; subst; solve_wf|].
    simpl in Hl. rewrite E1, E2 in Hl. discriminate Hl.
  Qed.

  Lemma uci_correct_top:
    forall t c exs g s re g',
      mon_ok (uci t c exs g) (s, re) g' ->
      (Z.of_nat (Datatypes.length exs) <= Int.max_signed)%Z ->
      forall le (W: world) m vs xs,
        wf_world W m ->
        Forall2 (fun e x => typeof e = tvalp /\
                   forall le2, LowerClightCorrect.le_incr (gen_next g) le le2 ->
                               eval_expr ge empty_env le2 m e x) exs xs ->
        Forall2 (LowerClightCorrect.val_rel reg fenv ge uei_top uai abk vbackend inv W m) vs xs ->
        forall argtypes,
          has_constructor reg t c argtypes ->
          Forall2 value_has_type vs argtypes ->
          Forall (wf_value reg) vs ->
          alloc_ok t c vs ->
          exists le' W' m' x,
            Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
            LowerClightCorrect.wpres reg fenv ge uei_top uai abk vbackend inv W m W' m' /\
            wf_world W' m' /\
            eval_expr ge empty_env le' m' re x /\
            LowerClightCorrect.val_rel reg fenv ge uei_top uai abk vbackend inv W' m'
              (VConstr t c vs) x /\
            Ple (gen_next g) (gen_next g') /\
            LowerClightCorrect.le_incr (gen_next g) le le' /\
            (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros t c exs g s re g' Hmon Hsmall le W m vs xs Hwf Hexs Hvr
           argtypes Hhc Hvt Hwfv Halloc.
    eapply (LowerClightAlloc.uci_correct reg fenv ge Hptr64 tags_lt abk KAlloc vbackend
              backend_dec pool_id pg pool_sym malloc_link pool_words
              pool_pos pool_fit pool_small uei_top uei_top_boxed uai inv
              inv_top_alloc vbackend_clos);
      try eassumption.
    reflexivity.
  Qed.

  Definition uti_correct_top :=
    LowerClightDefault.uti_correct' reg fenv Phi ge Hptr64 abk KDef vbackend world_inv
      world_inv_stable uei_top inv malloc_link funs_small alloc_ok_clos
      vbackend_kdef_clos fenv_arity fenv_symbol.

  Definition forward_sim_pool :=
    LowerClightCorrect.forward_sim reg fenv Phi ge alloc_ok alloc_ok_clos uci uei_top uti uai
      abk vbackend wf_world inv custom_funs
      constrs_small uci_correct_top funs_small uti_correct_top
      (LowerClightDefault.uei_res_shape' reg uei_top uei_top_boxed)
      (LowerClightDefault.uai_res_shape Phi)
      fenv_arity fun_compiled forward_sim_funcall_custom Phi_wf.

  Definition forward_sim_call_pool :=
    LowerClightCorrect.forward_sim_call reg fenv Phi ge alloc_ok alloc_ok_clos uci uei_top uti uai
      abk vbackend wf_world inv custom_funs
      constrs_small uci_correct_top funs_small uti_correct_top
      (LowerClightDefault.uei_res_shape' reg uei_top uei_top_boxed)
      (LowerClightDefault.uai_res_shape Phi)
      fenv_arity fun_compiled forward_sim_funcall_custom Phi_wf.

  Lemma init_mem_exists: exists m0, Genv.init_mem cprog = Some m0.
  Proof.
    apply Genv.init_mem_exists. intros id v Hin.
    assert (Hcase: v = LowerClightAlloc.pool_data_gv pool_words \/
                   v = LowerClightAlloc.pool_ptr_gv pool_data_id).
    { vm_compute in Hin.
      destruct Hin as [Hd|Hin]; [discriminate Hd|].
      destruct Hin as [Hd|Hin];
        [injection Hd; intros Hgv _; subst v; left; vm_compute; reflexivity|].
      destruct Hin as [Hd|Hin];
        [injection Hd; intros Hgv _; subst v; right; vm_compute; reflexivity|].
      destruct Hin as [Hd|Hin]; [discriminate Hd|].
      destruct Hin as [Hd|Hin]; [discriminate Hd|].
      contradiction. }
    destruct Hcase as [Hv|Hv]; subst v; split.
    - vm_compute. split; [exists 0%Z; reflexivity|].
      split; [exists 8%Z; reflexivity | exact I].
    - intros i o Hio. vm_compute in Hio.
      destruct Hio as [Hb|[Hb|Hb]]; try discriminate. contradiction.
    - vm_compute. split; [exists 0%Z; reflexivity | exact I].
    - intros i o Hio. vm_compute in Hio.
      destruct Hio as [Hb|Hb]; [|contradiction].
      inversion Hb; subst. exists pdb. vm_compute. reflexivity.
  Qed.

  Definition W0: world :=
    fun b => if eq_block b pg then Some KAlloc
             else if eq_block b pdb then Some KAlloc else None.

  Lemma wf_world_init: forall m0, Genv.init_mem cprog = Some m0 -> wf_world W0 m0.
  Proof.
    intros m0 Hm0. unfold wf_world, LowerClightAlloc.wfW. split.
    - intros b Hb. unfold W0 in Hb.
      destruct (eq_block b pg) as [Hb1|Hb1];
        [subst b; eapply Genv.find_symbol_not_fresh; [exact Hm0 | exact pool_sym_ast]|].
      destruct (eq_block b pdb) as [Hb2|Hb2];
        [subst b; eapply Genv.find_symbol_not_fresh; [exact Hm0 | exact pool_data_sym_ast]|].
      congruence.
    - eapply (LowerClightAlloc.pool_state_init ge Hptr64 abk KAlloc pg pool_words
                pool_pos pool_fit pool_small pool_data_id pdb cprog m0 W0);
        [reflexivity | exact Hm0 | exact var_info_ptr | exact var_info_data
        | exact pool_data_sym | exact adb_ne_ag | | ].
      + unfold W0. destruct (eq_block pg pg); congruence.
      + unfold W0. destruct (eq_block pdb pg) as [Hc|_];
          [exact (match adb_ne_ag Hc with end)|].
        destruct (eq_block pdb pdb); congruence.
  Qed.

  Definition result: value :=
    VConstr "List" "Cons" [VConstr "Bool" "False" []; VConstr "List" "Nil" []].

  Lemma main_eval: eval reg alloc_ok alloc_ok_clos Phi ENil main_body result.
  Proof.
    unfold main_body, result.
    eapply eval_constr.
    - eexists; split; [reflexivity | simpl; tauto].
    - vm_compute; discriminate.
    - simpl. apply eval_args_cons.
      + eapply eval_call with (vs := [VConstr "Bool" "True" []]).
        * reflexivity.
        * reflexivity.
        * apply eval_args_cons; [|apply eval_args_nil].
          eapply eval_constr.
          -- eexists; split; [reflexivity | simpl; tauto].
          -- vm_compute; discriminate.
          -- simpl. apply eval_args_nil.
          -- simpl. constructor.
        * repeat constructor.
        * simpl. eapply eval_elim_hit with (c := "True") (vs := []).
          -- apply eval_var. reflexivity.
          -- reflexivity.
          -- reflexivity.
          -- simpl. eapply eval_constr.
             ++ eexists; split; [reflexivity | simpl; tauto].
             ++ vm_compute; discriminate.
             ++ simpl. apply eval_args_nil.
             ++ simpl. constructor.
      + apply eval_args_cons; [|apply eval_args_nil].
        eapply eval_constr.
        * eexists; split; [reflexivity | simpl; tauto].
        * vm_compute; discriminate.
        * simpl. apply eval_args_nil.
        * simpl. constructor.
    - simpl. repeat constructor.
  Qed.

  Theorem main_correct:
    exists m0 (W': world) m' x,
      Genv.init_mem cprog = Some m0 /\ 
      LowerClightCorrect.has_call ge 21%positive (ty_fn_n 0) [] m0 m' x /\ 
      wf_world W' m' /\ 
      LowerClightCorrect.val_rel reg fenv ge uei_top uai abk vbackend inv W' m' result x.
  Proof.
    destruct init_mem_exists as [m0 Hm0].
    destruct (forward_sim_call_pool "main"%string [] main_body None [] result W0 m0 []
                21%positive 0%nat
                ltac:(reflexivity) main_eval (Forall_nil _) eq_refl (Forall2_nil _)
                (wf_world_init m0 Hm0) ltac:(reflexivity))
      as (W' & m' & vres & Hcall & Hwpres & Hwf' & Hvr).
    exists m0, W', m', vres.
    split; [exact Hm0|]. split; [exact Hcall|]. split; [exact Hwf' | exact Hvr].
  Qed.

End Pool.
