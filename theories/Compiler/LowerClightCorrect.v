From Stdlib Require Import String ZArith List Lia.
Import ListNotations.

From Source Require Calculus.
From compcert Require Import Coqlib Maps Integers Values Memory AST Ctypes Cop.
From compcert Require Import Clight ClightBigstep Events Globalenvs Errors.
From Compiler Require Import LowerClight.

Module S := Calculus.

Create HintDb lower_clight discriminated.

Hint Unfold Clight2.exec_stmt: lower_clight.
Hint Constructors exec_stmt: lower_clight.
Hint Constructors eval_expr eval_lvalue: lower_clight.
Hint Resolve Ple_refl: lower_clight.

Definition mem_incr (m m': mem): Prop :=
  forall chunk b ofs v,
    Mem.load chunk m b ofs = Some v ->
    Mem.load chunk m' b ofs = Some v.

Lemma mem_incr_refl: forall m, mem_incr m m.
Proof. unfold mem_incr. auto. Qed.
Hint Resolve mem_incr_refl: lower_clight.

Lemma mem_incr_trans: forall m1 m2 m3,
    mem_incr m1 m2 ->
    mem_incr m2 m3 ->
    mem_incr m1 m3.
Proof.
  intros m1 m2 m3 H1 H2 chunk b ofs v LOAD; auto.
Qed.

Lemma loadv_mem_incr:
  forall chunk m m' a v,
    mem_incr m m' ->
    Mem.loadv chunk m a = Some v ->
    Mem.loadv chunk m' a = Some v.
Proof.
  intros. destruct a; try discriminate.
  now apply H.
Qed.

Lemma load_bitfield_mem_incr: forall ty sz sg pos width m m' addr v,
    mem_incr m m' ->
    load_bitfield ty sz sg pos width m addr v ->
    load_bitfield ty sz sg pos width m' addr v.
Proof.
  intros. inv H0.
  econstructor; eauto using loadv_mem_incr.
Qed.

Lemma deref_loc_mem_incr: forall ty m m' loc ofs bf v,
    mem_incr m m' ->
    deref_loc ty m loc ofs bf v ->
    deref_loc ty m' loc ofs bf v.
Proof.
  intros ty m m' loc ofs bf v Hmono Hd. inversion Hd; subst.
  - eapply deref_loc_value; [eassumption|]. eapply loadv_mem_incr; eassumption.
  - apply deref_loc_reference; assumption.
  - apply deref_loc_copy; assumption.
  - eapply deref_loc_bitfield. eapply load_bitfield_mem_incr; [exact Hmono | exact H].
Qed.

Hint Resolve loadv_mem_incr load_bitfield_mem_incr deref_loc_mem_incr: lower_clight.

Inductive exp_wf (reg: S.type_registry): S.exp -> Prop :=
| wf_var: forall x,
    exp_wf reg (S.Var x)
| wf_let: forall x e1 e2,
    exp_wf reg e1 ->
    exp_wf reg e2 ->
    exp_wf reg (S.Let x e1 e2)
| wf_call: forall f args,
    Forall (exp_wf reg) args ->
    exp_wf reg (S.Call f args)
| wf_constr: forall t c args,
    Forall (exp_wf reg) (map snd args) ->
    exp_wf reg (S.Constr t c args)
| wf_elim: forall t scrut branches default,
    exp_wf reg scrut ->
    Forall (fun br => exp_wf reg (snd br)) branches ->
    exp_wf reg default ->
    NoDup (map (fun br => tag reg t (S.branch_cname br)) branches) ->
    (forall c, S.find_branch branches c = None ->
          Forall (fun br => tag reg t (S.branch_cname br) <> tag reg t c) branches) ->
    Forall (fun br => Z.of_nat (Datatypes.length (S.branch_binders br)) <= Int.max_signed) branches ->
    exp_wf reg (S.Elim t scrut branches default)
| wf_thunk: forall f args,
    Forall (exp_wf reg) args ->
    exp_wf reg (S.Thunk f args)
| wf_apply: forall e args,
    exp_wf reg e ->
    Forall (exp_wf reg) args ->
    exp_wf reg (S.Apply e args)
.

Ltac inv_wf :=
  match goal with
  | H: exp_wf _ (S.Let _ _ _) |- _ => inv H
  | H: exp_wf _ (S.Call _ _) |- _ => inv H
  | H: exp_wf _ (S.Constr _ _ _) |- _ => inv H
  | H: exp_wf _ (S.Elim _ _ _ _) |- _ => inv H
  | H: exp_wf _ (S.Thunk _ _) |- _ => inv H
  | H: exp_wf _ (S.Apply _ _) |- _ => inv H
  end.
Hint Extern 3 => inv_wf : lower_clight.
Hint Extern 4 =>
       match goal with
       | H: Forall _ _ |- _ => rewrite Forall_forall in H
       end: lower_clight.

Lemma find_branch_In: forall (branches: list S.branch) c br,
    S.find_branch branches c = Some br -> In br branches.
Proof.
  induction branches; intros; simpl in *; try discriminate.
  destruct (_ =? _)%string; inv H; eauto.
Qed.
Hint Resolve find_branch_In : lower_clight.

Lemma find_branch_wf: forall reg branches c br,
    S.find_branch branches c = Some br ->
    Forall (fun b => exp_wf reg (snd b)) branches ->
    exp_wf reg (snd br).
Proof.
  intros; eauto with lower_clight.
Qed.
Hint Resolve find_branch_wf : lower_clight.

Lemma in_split_key_distinct:
  forall {A} (f: A -> nat) (l: list A) (x: A),
    In x l -> NoDup (map f l) ->
    exists pre post, l = pre ++ x :: post /\ Forall (fun y => f y <> f x) pre.
Proof.
  intros A f l x H H'.
  apply in_split in H as [pre [post ?]]; subst.
  eexists; eexists; split; [reflexivity |].
  rewrite map_app in H'. simpl in H'.
  apply NoDup_remove_2 in H'.
  rewrite Forall_forall; intros y Hy Hc.
  apply H', in_or_app; left; eauto.
  rewrite <- Hc; apply in_map; assumption.
Qed.

Section Correctness.

  Variable reg: S.type_registry.
  Variable fenv: S.var -> option (ident * nat).
  Variable Phi: S.fundefs.
  Definition max_arity: nat := prog_max_arity Phi.
  Variable ge: genv.
  Variable alloc_ok: S.typename -> S.cname -> list S.value -> Prop.
  Variable alloc_ok_thunk: S.var -> list S.value -> Prop.

  Variable uci: S.typename -> S.cname -> constr_impl.
  Variable uei: S.typename -> elim_impl.
  Variable uti: thunk_impl.
  Variable uai: apply_impl.
  Variable inv: mem -> S.value -> val -> Prop.
  Variable custom_funs: list (S.var * custom_impl).

  Ltac splits := repeat match goal with |- _ /\ _ => split end.
  Definition venv_below (rho: venv) (n: positive): Prop :=
    forall x i, lookup_venv rho x = Some i -> Plt i n.

  Hypothesis constrs_small:
    forall t c ats,
      S.has_constructor reg t c ats ->
      (Z.of_nat (Datatypes.length ats) <= Int.max_signed)%Z.

  Lemma constrs_small':
    forall {A} t c ats (l: list A),
      Datatypes.length l = Datatypes.length ats ->
      S.has_constructor reg t c ats ->
      (Z.of_nat (Datatypes.length l) <= Int.max_signed)%Z.
  Proof.
    intros. rewrite H. eapply constrs_small; eauto.
  Qed.
  Hint Resolve length_map constrs_small': lower_clight.

  Definition le_incr p (le1 le2: temp_env) :=
    forall j, Plt j p ->
         le2 ! j = le1 ! j.

  Lemma le_incr_refl:
    forall p le, le_incr p le le.
  Proof.
    intros. unfold le_incr. eauto.
  Qed.
  
  Lemma le_incr_trans:
    forall p le1 le2 le3,
      le_incr p le1 le2 ->
      le_incr p le2 le3 ->
      le_incr p le1 le3.
  Proof.
    unfold le_incr. intros. rewrite H0; eauto.
  Qed.
  
  Ltac solve_ple_plt := (unfold Plt, Ple in *; lia).
  
  Lemma le_incr_preserved_set_r: forall p p' (le le': temp_env),
      le_incr p le le' ->
      Ple p p' ->
      forall v, le_incr p le (PTree.set p' v le').
  Proof.
    unfold le_incr; intros;
      rewrite PTree.gso by solve_ple_plt.
    auto.
  Qed.

  Lemma le_incr_preserved_set_l: forall p p' (le le': temp_env),
      le_incr p le' le ->
      Ple p p' ->
      forall v, le_incr p (PTree.set p' v le') le.
  Proof.
    unfold le_incr; intros;
      rewrite PTree.gso by solve_ple_plt.
    auto.
  Qed.
  
  Lemma le_incr_weaken: forall p p' (le le': temp_env),
      le_incr p le le' ->
      Ple p' p ->
      le_incr p' le le'.
  Proof.
    unfold le_incr; intros. apply H. solve_ple_plt.
  Qed.

  Lemma le_incr_compose: forall p q (le1 le2 le3: temp_env),
      le_incr p le1 le2 ->
      le_incr q le2 le3 ->
      Ple p q ->
      le_incr p le1 le3.
  Proof.
    intros. eauto using le_incr_trans, le_incr_weaken.
  Qed.

  Lemma le_incr_excl: forall p q (le1 le2: temp_env) (excl: list ident),
      (forall j, ~ In j excl -> Plt j q -> le2 ! j = le1 ! j) ->
      (forall i, In i excl -> Ple p i) ->
      Ple p q ->
      le_incr p le1 le2.
  Proof.
    unfold le_incr; intros.
    apply H.
    - intros Hc; apply H0 in Hc; solve_ple_plt.
    - solve_ple_plt.
  Qed.

  Hint Extern 3 => solve_ple_plt: lower_clight.
  Hint Resolve le_incr_refl
    le_incr_preserved_set_r le_incr_preserved_set_l: lower_clight.
  Hint Extern 2 (le_incr _ _ _) =>
         eapply le_incr_weaken; [eassumption | solve_ple_plt]: lower_clight.
  Hint Extern 4 (le_incr ?p ?le ?le3) =>
         (match goal with
         | H : le_incr ?q _ le3 |- _ =>
             eapply le_incr_compose; [ | exact H | solve_ple_plt ]
         end): lower_clight.

  Definition elim_hit (t: S.typename) (c: S.cname) (n: nat)
    (m: mem) (x: val) (P: list val -> Prop): Prop :=
    forall nbody scrut_e lbrs pre post binds sb eb sd def_e g sbody res_e g' le,
      (* [sbody] is the statement generated for the eliminator, and
         the result lives in [res_e]. *)
      mon_ok (uei t scrut_e lbrs (sd, def_e) g) (sbody, res_e) g' ->
      eval_expr ge empty_env le m scrut_e x ->
      lbrs = pre ++ (c, binds, (sb, eb)) :: post ->
      (* well-formedness of the branches *)
      Forall (fun lb => tag reg t (fst (fst lb)) <> tag reg t c) pre ->
      (* The properties below are basically facts about the bound variables inside
         the branch we take. *)
      Datatypes.length binds = n ->
      (Z.of_nat n <= Int.max_signed)%Z ->
      NoDup (map snd binds) ->
      (forall i, In i (map snd binds) -> Plt i (gen_next g)) ->
      Ple nbody (gen_next g) ->
      exists ws le0,
        (* [P] here is going to be instantiated with [val_rel] later. *)
        P ws /\
          (* Reading the new [tempenv], we get the values in [ws]: morally those are
           going to be the parameters of the constructor. *)
          Forall2 (fun b w => le0 ! (snd b) = Some w) binds ws /\
          (* Other variables previously bound are unchanged.  *)  
          (forall j, ~ In j (map snd binds) -> Plt j (gen_next g) -> le0 ! j = le ! j) /\
          (* [sb] is the branch taken: if evaluating it in [le0] results in [le'] and [m'],
             with the result stored in [eb] evaluating to [x'], then
             evaluating the entire thing, [sbody], results in some [le'']
             with the result now stored in [res_e] evaluating to [x'] still. *)
          (forall le' m' x',
              Clight2.exec_stmt ge empty_env le0 m sb E0 le' m' Out_normal ->
              eval_expr ge empty_env le' m' eb x' ->
              le_incr nbody le0 le' ->
              exists le'',
                Clight2.exec_stmt ge empty_env le m sbody E0 le'' m' Out_normal /\
                  eval_expr ge empty_env le'' m' res_e x' /\
                  (forall j, ~ In j (map snd binds) -> Plt j nbody -> le'' ! j = le ! j)).

  (* This is similar to [elim_hit], except we don't bind variables. *)
  Definition elim_miss (t: S.typename) (c: S.cname) (m: mem) (x: val): Prop :=
    forall nbody scrut_e lbrs sd def_e g sbody res_e g' le,
      mon_ok (uei t scrut_e lbrs (sd, def_e) g) (sbody, res_e) g' ->
      eval_expr ge empty_env le m scrut_e x ->
      Forall (fun lb => tag reg t (fst (fst lb)) <> tag reg t c) lbrs ->
      Ple nbody (gen_next g) ->
      exists le0,
        le_incr (gen_next g) le le0 /\
          (forall le' m' x',
              Clight2.exec_stmt ge empty_env le0 m sd E0 le' m' Out_normal ->
              eval_expr ge empty_env le' m' def_e x' ->
              le_incr nbody le0 le' ->
              exists le'',
                Clight2.exec_stmt ge empty_env le m sbody E0 le'' m' Out_normal /\
                  eval_expr ge empty_env le'' m' res_e x' /\
                  le_incr nbody le le'').

  Lemma exec_Sseq_E0:
    forall e le m s1 le1 m1 s2 le2 m2 out,
      Clight2.exec_stmt ge e le m s1 E0 le1 m1 Out_normal ->
      Clight2.exec_stmt ge e le1 m1 s2 E0 le2 m2 out ->
      Clight2.exec_stmt ge e le m (Ssequence s1 s2) E0 le2 m2 out.
  Proof.
    intros.
    replace E0 with (E0 ** E0) by reflexivity.
    eauto with lower_clight.
  Qed.
  Hint Resolve exec_Sseq_E0: lower_clight.

  Variant has_call: ident -> type -> list val -> mem ->
                    mem -> val -> Prop :=
    | has_call_cons: forall id b fd ty args m m' res,
        Genv.find_symbol ge id = Some b ->
        Genv.find_funct_ptr ge b = Some fd ->
        type_of_fundef fd = ty ->
        Clight2.eval_funcall ge m fd args E0 m' res ->
        has_call id ty args m m' res.

  Definition apply_hit (f: S.var) (j: nat) (m: mem) (x: val)
    (P: list val -> Prop): Prop :=
    exists fid nf,
      fenv f = Some (fid, nf) /\
      forall k_e exs argvals g sp pe g' le,
        mon_ok (uai k_e exs g) (sp, pe) g' ->
        eval_expr ge empty_env le m k_e x ->
        Forall2 (fun e w => eval_expr ge empty_env le m e w) exs argvals ->
        Forall (fun e => exists i, e = Etempvar i tvalp /\ Plt i (gen_next g)) exs ->
        Forall (fun w => val_casted w tvalp) argvals ->
        (j + Datatypes.length exs)%nat = nf ->
        exists ws,
          P ws /\
          Datatypes.length ws = j /\
          (forall m' vres,
              has_call fid (ty_fn_n nf) (ws ++ argvals) m m' vres ->
              exists le'',
                Clight2.exec_stmt ge empty_env le m sp E0 le'' m' Out_normal /\
                eval_expr ge empty_env le'' m' pe vres /\
                le_incr (gen_next g) le le'').

  (* The value relation for the correctness theorem *)
  Inductive val_rel: mem -> S.value -> val -> Prop :=
  | vr_constr: forall m t c vs x,
      val_casted x tvalp ->
      (* This is the invariant that is carried along, given by the
         specific instantiation. *)
      (forall m', mem_incr m m' -> inv m' (S.VConstr t c vs) x) ->
      (* Behavioral description of the values *)
      (forall m',
          mem_incr m m' ->
          elim_hit t c (Datatypes.length vs) m' x
            (Forall2 (val_rel m') vs)) ->
      (forall m', mem_incr m m' ->
                  elim_miss t c m' x) ->
      val_rel m (S.VConstr t c vs) x
  | vr_thunk: forall m f vs x,
      val_casted x tvalp ->
      (forall m', mem_incr m m' ->
                  apply_hit f (Datatypes.length vs) m' x (Forall2 (val_rel m') vs)) ->
      val_rel m (S.VThunk f vs) x.

  Lemma val_rel_incr: forall m v x,
      val_rel m v x ->
      forall m',
        mem_incr m m' ->
        val_rel m' v x.
  Proof.
    intros * H. inv H; intros; constructor; eauto using mem_incr_trans.
  Qed.
  Hint Resolve val_rel_incr: lower_clight.

  Lemma val_rel_casted: forall m v x,
      val_rel m v x -> val_casted x tvalp.
  Proof.
    intros * H; inv H; auto.
  Qed.
  Hint Resolve val_rel_casted: lower_clight.

  Lemma val_rel_open: forall m t c vs x,
      val_rel m (S.VConstr t c vs) x -> inv m (S.VConstr t c vs) x.
  Proof.
    intros * H; inv H; auto using mem_incr_refl.
  Qed.
  Hint Resolve val_rel_open: lower_clight.

  Lemma val_rel_inv: forall m t c vs x,
      val_rel m (S.VConstr t c vs) x ->
      (forall m', mem_incr m m' -> elim_hit t c (Datatypes.length vs) m' x (Forall2 (val_rel m') vs)) /\
        (forall m', mem_incr m m' -> elim_miss t c m' x).
  Proof.
    intros * H; inv H; split; auto.
  Qed.

  Lemma val_rel_hit: forall m t c vs x,
      val_rel m (S.VConstr t c vs) x ->
      forall m', mem_incr m m' ->
            elim_hit t c (Datatypes.length vs) m' x (Forall2 (val_rel m') vs).
  Proof.
    eapply val_rel_inv; eauto.
  Qed.

  Lemma val_rel_miss: forall m t c vs x,
      val_rel m (S.VConstr t c vs) x ->
      forall m', mem_incr m m' -> elim_miss t c m' x.
  Proof.
    eapply val_rel_inv; eauto.
  Qed.

  Lemma val_rel_apply: forall m f vs x,
      val_rel m (S.VThunk f vs) x ->
      forall m', mem_incr m m' ->
            apply_hit f (Datatypes.length vs) m' x (Forall2 (val_rel m') vs).
  Proof.
    intros * H; inv H; auto.
  Qed.

  (* Environments are related when their content is pointwise related. *)
  Definition env_rel (rho: venv) (sigma: S.env) (le: temp_env) (m: mem): Prop :=
    forall x v,
      S.lookup sigma x = Some v ->
      exists i vx,
        lookup_venv rho x = Some i /\
          le ! i = Some vx /\
          val_rel m v vx.

  Hypothesis uci_correct:
    forall t c exs g s re g',
      mon_ok (uci t c exs g) (s, re) g' ->
      (Z.of_nat (Datatypes.length exs) <= Int.max_signed)%Z ->
      forall le m vs xs,
        (* Evaluating all arguments [exs] results in [xs]. *)
        Forall2 (fun e x =>
                   typeof e = tvalp /\
                     forall le2 m2, le_incr (gen_next g) le le2 ->
                                    mem_incr m m2 ->
                                    eval_expr ge empty_env le2 m2 e x) exs xs ->
        (* And these [xs] are related to the source values [vs]. *)
        Forall2 (val_rel m) vs xs -> 
        forall argtypes,
          S.has_constructor reg t c argtypes ->
          Forall2 S.value_has_type vs argtypes ->
          Forall (S.wf_value reg) vs ->
          (* Allocation allowed *)
          alloc_ok t c vs ->
          exists le' m' x,
            Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
              mem_incr m m' /\
              eval_expr ge empty_env le' m' re x /\
              val_rel m' (S.VConstr t c vs) x /\
              Ple (gen_next g) (gen_next g') /\
              le_incr (gen_next g) le le' /\
              (exists ri: ident, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).

  Hypothesis funs_small:
    forall f xs body tlab,
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      (Z.of_nat (Datatypes.length xs) + 1 <= Int.max_signed)%Z.

  Hypothesis uti_correct:
    forall f exs g s te g',
      mon_ok (uti f exs g) (s, te) g' ->
      (Z.of_nat (Datatypes.length exs) + 1 <= Int.max_signed)%Z ->
      forall le m vs xs,
        Forall2 (fun e x =>
                   typeof e = tvalp /\
                     forall le2 m2, le_incr (gen_next g) le le2 ->
                                    mem_incr m m2 ->
                                    eval_expr ge empty_env le2 m2 e x) exs xs ->
        Forall2 (val_rel m) vs xs ->
        forall params body tlab,
          S.lookup_fun Phi f = Some (params, body, tlab) ->
          (Datatypes.length vs <= Datatypes.length params)%nat ->
          Forall (S.wf_value reg) vs ->
          alloc_ok_thunk f vs ->
          exists le' m' x,
            Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
              mem_incr m m' /\
              eval_expr ge empty_env le' m' te x /\
              val_rel m' (S.VThunk f vs) x /\
              Ple (gen_next g) (gen_next g') /\
              le_incr (gen_next g) le le' /\
              (exists ri: ident, te = Etempvar ri tvalp /\ Plt ri (gen_next g')).

  (* We also require the custom eliminators to store their results
     in a temporary variable [ri] that won't be overwritten later. *)
  Hypothesis uei_res_shape:
    forall t scrut_e lbrs def g sbody res_e g',
      mon_ok (uei t scrut_e lbrs def g) (sbody, res_e) g' ->
      exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g').

  Hypothesis uai_res_shape:
    forall k_e exs g sp pe g',
      mon_ok (uai k_e exs g) (sp, pe) g' ->
      exists ri, pe = Etempvar ri tvalp /\ Plt ri (gen_next g').

  (* The simulation theorem we prove for the compilation of
     a single expression. *)
  Definition sim (sigma: S.env) (e: S.exp) (v: S.value): Prop :=
    forall rho le m s re g g',
      env_rel rho sigma le m ->
      venv_below rho (gen_next g) ->
      mon_ok (lower_exp fenv uci uei uti uai rho e g) (s, re) g' ->
      exists le' m' vx,
        Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
          mem_incr m m' /\
          eval_expr ge empty_env le' m' re vx /\
          val_rel m' v vx /\
          env_rel rho sigma le' m' /\
          Ple (gen_next g) (gen_next g') /\
          le_incr (gen_next g) le le' /\
          (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).

  Lemma forward_sim_Var:
    forall sigma x v,
      S.eval reg alloc_ok alloc_ok_thunk Phi sigma (S.Var x) v ->
      sim sigma (S.Var x) v.
  Proof.
    intros * EVAL rho le m s re g g' ENV BELOW LOW.
    inv EVAL. exploit ENV; eauto.
    intros (i & vx & LK_VENV & LE_I & V_VX).
    simpl in LOW.
    rewrite LK_VENV in LOW. monadInv LOW.
    eauto 16 with lower_clight.
  Qed.
  Hint Resolve forward_sim_Var: lower_clight.

  
  Lemma env_rel_preserved:
    forall rho p sigma le1 le2 m1 m2,
      le_incr p le1 le2 ->
      venv_below rho p ->
      mem_incr m1 m2 ->
      env_rel rho sigma le1 m1 ->
      env_rel rho sigma le2 m2.
  Proof.
    intros * LE_INCR BELOW1 INCR1 ENV1 x v LK.
    exploit ENV1; eauto.
    intros (i1 & v1 & LK1 & LE1 & REL1).
    exploit BELOW1; eauto. intros PLT1.
    eexists; eexists; splits; eauto with lower_clight.
    rewrite LE_INCR; eauto.
  Qed.
  Hint Extern 2 (env_rel ?rho ?sigma _ _) =>
         (match goal with
          | Hb : venv_below rho ?p, He : env_rel rho sigma ?le1 ?m1 |- _ =>
              eapply (env_rel_preserved rho p sigma le1 _ m1 _);
          [ solve [eauto with lower_clight]
          | exact Hb
          | solve [eauto using mem_incr_trans with lower_clight]
          | exact He ]
          end): lower_clight.

  Lemma forward_sim_Let:
    forall sigma x e1 e2 v1 v,
      sim sigma e1 v1 ->
      sim (S.ECons x v1 sigma) e2 v ->
      sim sigma (S.Let x e1 e2) v.
  Proof.
    intros sigma x e1 e2 v1 v IH1 IH2 rho le m s re g g' ENV BELOW LOW.
    simpl in LOW.
    monadInv LOW. monadInv LOW. monadInv LOW. monadInv LOW. monadInv EQ0.
    rename g0 into g1.
    exploit IH1; eauto.
    intros (le1 & m1 & vx1 & EXEC1 & INCR1 & EVAL1 & R1
            & ENV1 & PLE1 & LE_INCR1 & (ri & ? & PLT1)).
    subst.
    set (g2 := mkgenerator (Pos.succ (gen_next g1)) ((gen_next g1, tvalp) :: gen_trail g1)) in *.
    assert (g2_next: gen_next g2 = Pos.succ (gen_next g1)) by (unfold g2; reflexivity).
    assert (ENV2: env_rel ((x, gen_next g1) :: rho) (S.ECons x v1 sigma)
                    (PTree.set (gen_next g1) vx1 le1) m1).
    { intros y w Hlook. simpl in Hlook.
      destruct (String.eqb y x) eqn:Eyx.
      - inversion Hlook; subst w.
        exists (gen_next g1), vx1. simpl. rewrite Eyx.
        splits; eauto using PTree.gss.
      - destruct (ENV1 y w Hlook) as [i' [vx' [Hv' [Hle' Hvr']]]].
        exists i', vx'. simpl. rewrite Eyx.
        pose proof (BELOW y i' Hv') as Hi'.
        splits; eauto.
        rewrite PTree.gso by solve_ple_plt. exact Hle'. }
    assert (BELOW2: venv_below ((x, gen_next g1) :: rho) (gen_next g2)).
    { intros y j Hlook. simpl in Hlook.
      rewrite g2_next.
      destruct (String.eqb y x) eqn:Eyx.
      - inversion Hlook; subst j. solve_ple_plt.
      - pose proof (BELOW y j Hlook) as Hj.
        solve_ple_plt. }
    exploit IH2; eauto.
    intros (le2 & m2 & vx2 & EXEC2 & INCR2 & EVAL2 & R2 & ENV2' & PLE2 & LE_INCR2 & (ri' & ? & PLT2)).
    subst. rewrite g2_next in *.
    eexists; eexists; eexists.
    splits;
      eauto using mem_incr_trans with lower_clight.
  Qed.
  Hint Resolve forward_sim_Let: lower_clight.

  Lemma call_bridge:
    forall fid tyargs tyres cc argexprs argvals le m r m' res,
      has_call fid (Tfunction tyargs tyres cc) argvals m m' res ->
      eval_exprlist ge empty_env le m argexprs tyargs argvals ->
      Clight2.exec_stmt ge empty_env le m
        (Scall (Some r) (Evar fid (Tfunction tyargs tyres cc)) argexprs)
        E0 (PTree.set r res le) m' Out_normal.
  Proof.
    intros * HC EVALS. inv HC.
    eapply exec_Scall with (optid := Some r) (vres := res);
      eauto using PTree.gempty, deref_loc_reference with lower_clight.
    reflexivity.
  Qed.

  Lemma internal_funcall:
    forall fid bfn fn args m vret m2 le2,
      Genv.find_symbol ge fid = Some bfn ->
      Genv.find_funct ge (Vptr bfn Ptrofs.zero) = Some (Ctypes.Internal fn) ->
      fn_vars fn = [] ->
      list_norepet (var_names (fn_params fn)) ->
      list_disjoint (var_names (fn_params fn)) (var_names (fn_temps fn)) ->
      fn_return fn = tvalp ->
      bind_parameter_temps (fn_params fn) args (create_undef_temps (fn_temps fn)) = Some le2 ->
      (exists le3, Clight2.exec_stmt ge empty_env le2 m (fn_body fn) E0 le3 m2
                     (Out_return (Some (vret, tvalp)))) ->
      sem_cast vret tvalp tvalp m2 = Some vret ->
      has_call fid (type_of_function fn) args m m2 vret.
  Proof.
    intros fid bfn fn args m vret m2 le2
      Hsym Hfunct Hvars Hnorepetp Hdisj Hret Hbind [le3 Hbody] Hcast.
    econstructor; eauto.
    eapply eval_funcall_internal; eauto.
    + eapply function_entry2_intro; eauto.
      * rewrite Hvars. constructor.
      * rewrite Hvars. constructor.
    + rewrite Hret. unfold outcome_result_value.
      split; auto. discriminate.
  Qed.

  Lemma bind_parameter_temps_outside:
    forall params vals le le2 id,
      bind_parameter_temps params vals le = Some le2 ->
      ~ In id (map fst params) ->
      le2 ! id = le ! id.
  Proof.
    induction params as [| [p t] params' IH]; intros.
    - destruct vals; simpl in *; inv H; auto.
    - destruct vals; simpl in *; inv H.
      assert (Hne: id <> p) by (intro Heq; subst; apply H0; left; reflexivity).
      erewrite (IH _ (PTree.set p v le)); eauto.
      rewrite PTree.gso; eauto.
  Qed.

  Lemma bind_params_correct:
    forall xs g params rho g',
      mon_ok (bind_params_aux xs g) (params, rho) g' ->
      forall vs vals le0 m,
        Forall2 (val_rel m) vs vals ->
        Datatypes.length xs = Datatypes.length vs ->
        exists le2,
          bind_parameter_temps params vals le0 = Some le2 /\
            env_rel rho (S.extend_env_list S.ENil (map fst xs) vs) le2 m.
  Proof.
    induction xs as [|[x ot] rest IH];
      intros g params rho g' BIND vs vals le0 m RELS LEN; simpl in BIND.
    - monadInv BIND.
      destruct vs as [|? ?]; [|simpl in LEN; discriminate]. inv RELS.
      eexists; split; simpl; eauto.
      intros ?? H; inv H.
    - monadInv BIND. monadInv BIND. monadInv BIND.
      apply new_ident_inv in EQ as [? ?]. subst.
      destruct vs as [|v vs']; [simpl in LEN; discriminate|].
      inv RELS.
      exploit IH; eauto.
      intros (le2 & BIND' & ENV).
      exploit bind_params_struct; eauto.
      intros (_ & _ & BND & _).
      exists le2. split.
      + simpl. eauto.
      + intros z w LK; simpl in LK.
        simpl.
        destruct (_ =? _)%string eqn:z_x; inv LK; eauto.
        eexists; eexists; splits; eauto.
        erewrite (bind_parameter_temps_outside _ _ (PTree.set _ _ _)); eauto using PTree.gss.
        intros Hc; apply BND in Hc; simpl in Hc. auto with lower_clight.
  Qed.
  Hint Resolve bind_params_correct: lower_clight.

  (* Some well-formedness properties about compiled functions *)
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
          Genv.find_funct ge (Vptr bfid Ptrofs.zero) =
            Some (Ctypes.Internal fn) /\
          fn_params fn = params /\
          fn_vars fn = [] /\
          fn_return fn = tvalp /\
          type_of_function fn = ty_fn_n (Datatypes.length xs) /\
          list_norepet (var_names (fn_params fn)) /\
          list_disjoint (var_names (fn_params fn)) (var_names (fn_temps fn)) /\
          fn_body fn = Ssequence s (Sreturn (Some e)) /\
          mon_ok (bind_params xs g0) (params, rho) g1 /\
          mon_ok (lower_exp fenv uci uei uti uai rho body g1) (s, e) g2 /\
          typeof e = tvalp.

  Lemma lookup_venv_in: forall rho y i,
      lookup_venv rho y = Some i -> In i (map snd rho).
  Proof.
    induction rho as [|[z j] rho' IH]; intros y i H; inv H.
    destruct (_ =? _)%string; inv H1.
    - now left.
    - right; eauto.
  Qed.

  Lemma forward_sim_funcall:
    forall f xs body tlab vs v m vals fid n,
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      Datatypes.length xs = Datatypes.length vs ->
      sim (S.extend_env_list S.ENil (map fst xs) vs) body v ->
      Forall2 (val_rel m) vs vals ->
      fenv f = Some (fid, n) ->
      find (fun '(id, _) => String.eqb id f) custom_funs = None ->
      exists m' vres,
        has_call fid (ty_fn_n (Datatypes.length xs)) vals m m' vres /\
          mem_incr m m' /\ val_rel m' v vres.
  Proof.
    intros f xs body tlab vs v m vals fid n Hlk Hlen IHbody Hvr Ef Ecustom.
    destruct (fun_compiled f fid n xs body tlab Ef Ecustom Hlk)
      as (bfid & fn & params & rho & s & e & g0 & g1 & g2 &
            Hsym & Hfunct & Hparams & Hvars & Hretty & Htyfn & Hnorepet & Hdisj &
            Hbody & Hbp & Hle & Htye).
    destruct (bind_params_correct xs g0 params rho g1 Hbp vs vals
                (create_undef_temps (fn_temps fn)) m Hvr Hlen)
      as (le2 & Hbind & Henv2).
    pose proof (bind_params_struct xs g0 params rho g1 Hbp) as [Hmf [Hms [Hbnd Hpleg]]].
    assert (Hbelow1: venv_below rho (gen_next g1)).
    { intros y i Hy. apply lookup_venv_in in Hy. rewrite <- Hms in Hy.
      apply Hbnd in Hy. destruct Hy as [_ Hlt]. exact Hlt. }
    destruct (IHbody rho le2 m s e g1 g2 Henv2 Hbelow1 Hle)
      as (le3 & m' & vres & Hexecs & Hmono & Hevale & Hvres & Henv3 & Hpleg2 & Hframe & Hre).
    exists m', vres. split.
    { rewrite <- Htyfn.
      eapply internal_funcall; eauto.
      - rewrite Hparams; eauto.
      - eexists; rewrite Hbody, <- Htye; eauto with lower_clight.
      - apply cast_val_casted. eapply val_rel_casted; eauto. }
    split; eauto.
  Qed.

  Lemma eval_Etempvar_inv:
    forall e le m i ty v,
      eval_expr ge e le m (Etempvar i ty) v -> le ! i = Some v.
  Proof.
    intros. inv H; auto. inv H0.
  Qed.

  Lemma exec_seq_inv: forall e le m s1 s2 le' m',
      Clight2.exec_stmt ge e le m (Ssequence s1 s2) E0 le' m' Out_normal ->
      exists le1 m1,
        Clight2.exec_stmt ge e le m s1 E0 le1 m1 Out_normal /\
          Clight2.exec_stmt ge e le1 m1 s2 E0 le' m' Out_normal.
  Proof.
    intros e le m s1 s2 le' m' H. inversion H; subst.
    - repeat match goal with
             | Ht: _ = ?a ** ?b |- _ => symmetry in Ht
             | Ht: ?a ** ?b = _ |- _ =>
                 apply app_eq_nil in Ht; destruct Ht; subst
             end; eauto.
    - congruence.
  Qed.

  Lemma exec_set_inv: forall e le m i a le' m',
      Clight2.exec_stmt ge e le m (Sset i a) E0 le' m' Out_normal ->
      exists v, eval_expr ge e le m a v /\ le' = PTree.set i v le /\ m' = m.
  Proof. intros e le m i a le' m' H. inversion H; subst. eauto. Qed.

  Lemma exec_skip_inv: forall e le m le' m',
      Clight2.exec_stmt ge e le m Sskip E0 le' m' Out_normal -> le' = le /\ m' = m.
  Proof. intros e le m le' m' H. inversion H; subst. auto. Qed.

  Lemma exec_ite_inv: forall e le m a s1 s2 le' m' out,
      Clight2.exec_stmt ge e le m (Sifthenelse a s1 s2) E0 le' m' out ->
      exists v b, eval_expr ge e le m a v /\ bool_val v (typeof a) m = Some b /\
                    Clight2.exec_stmt ge e le m (if b then s1 else s2) E0 le' m' out.
  Proof. intros e le m a s1 s2 le' m' out H. inversion H; subst. eauto. Qed.

  Lemma eval_binop_inv: forall e le m op a1 a2 ty v,
      eval_expr ge e le m (Ebinop op a1 a2 ty) v ->
      exists v1 v2, eval_expr ge e le m a1 v1 /\ eval_expr ge e le m a2 v2 /\
                      sem_binary_operation ge op v1 (typeof a1) v2 (typeof a2) m = Some v.
  Proof.
    intros e le m op a1 a2 ty v H. inversion H; subst; [eauto|].
    match goal with Hl: eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
  Qed.

  Lemma sem_eq_ulong_inv: forall m v k r,
      sem_binary_operation ge Oeq v tulong (Vlong k) tulong m = Some r ->
      exists n, v = Vlong n /\ r = Val.of_bool (Int64.eq n k).
  Proof.
    intros m v k r H. destruct v; simpl in H; try discriminate.
    injection H as H. exists i. split; [reflexivity | symmetry; exact H].
  Qed.

  Lemma bool_val_of_bool_inv: forall m b b',
      bool_val (Val.of_bool b) tint m = Some b' -> b' = b.
  Proof. intros m b b' H. destruct b; simpl in H; injection H as H; auto. Qed.


  Definition lower_args_tl (rho: venv) (es: list S.exp):
    mon (statement * list expr) :=
    lower_args (lower_exp fenv uci uei uti uai) rho es.

  Definition sim_args (sigma: S.env) (es: list S.exp) (vs: list S.value): Prop :=
    forall rho le m sa exs g g',
      env_rel rho sigma le m ->
      venv_below rho (gen_next g) ->
      mon_ok (lower_args_tl rho es g) (sa, exs) g' ->
      exists le' m' vals,
        Clight2.exec_stmt ge empty_env le m sa E0 le' m' Out_normal /\
          mem_incr m m' /\
          Forall2 (eval_expr ge empty_env le' m') exs vals /\
          Forall2 (fun vv w => val_rel m' vv w) vs vals /\
          env_rel rho sigma le' m' /\
          Ple (gen_next g) (gen_next g') /\
          le_incr (gen_next g) le le' /\
          Forall (fun e => exists j, e = Etempvar j tvalp /\ Plt j (gen_next g')) exs.

  Lemma forward_sim_args:
    forall sigma es vs,
      Forall2 (sim sigma) es vs ->
      sim_args sigma es vs.
  Proof.
    intros sigma es vs HF.
    induction HF as [| e v es' vs' He HF' IH];
      intros rho le m sa exs g g' Henv Hbelow Hlow.
    - simpl in Hlow. mokret Hlow.
      eauto 12 with lower_clight.
    - unfold lower_args_tl in Hlow. simpl in Hlow.
      monadInv Hlow. monadInv Hlow. monadInv Hlow.
      exploit He; eauto.
      intros (le1 & m1 & vx & Hexec1 & Hmono1 & Heval1 & Hvr1 & Henv1 & Hple1 & Hframe1 & Hre1).
      assert (Hbelow1: venv_below rho (gen_next g0)).
      { intros ???; exploit Hbelow; eauto with lower_clight. }
      exploit IH; eauto.
      intros (le2 & m2 & vals & Hexec2 & Hmono2 & Hevals & Hvrs & Henv2 & Hple2 & Hframe2 & Hbtv_tl).
      destruct Hre1 as [ri [Hreq Hri]]; subst.
      apply eval_Etempvar_inv in Heval1.
      exists le2, m2, (vx :: vals).
      splits;
        eauto using mem_incr_trans with lower_clight.
      { constructor; eauto. apply eval_Etempvar.
        rewrite Hframe2; eauto with lower_clight. }
  Qed.
  Hint Resolve forward_sim_args: lower_clight.

  Lemma eval_exprlist_tvalp:
    forall le m0 exs vs vals,
      Forall2 (eval_expr ge empty_env le m0) exs vals ->
      Forall (fun e => typeof e = tvalp) exs ->
      Forall2 (val_rel m0) vs vals ->
      eval_exprlist ge empty_env le m0 exs (List.repeat tvalp (Datatypes.length exs)) vals.
  Proof.
    intros * H; revert vs.
    induction H; intros.
    - constructor.
    - destruct vs; inv H2.
      exploit Forall_inv; eauto.
      exploit Forall_inv_tail; eauto.
      intros.
      econstructor; eauto with lower_clight.
      rewrite H3; eapply cast_val_casted, val_rel_casted; eauto.
  Qed.

  Hypothesis forward_sim_funcall_custom:
    forall f fid n fd xs body tlab vs v m vals,
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      find (fun '(id, _) => String.eqb id f) custom_funs = Some (f, fd) ->
      fenv f = Some (fid, n) ->
      Datatypes.length xs = Datatypes.length vs ->
      S.eval reg alloc_ok alloc_ok_thunk Phi (S.extend_env_list S.ENil (map fst xs) vs) body v ->
      Forall (S.wf_value reg) vs ->
      Forall2 (val_rel m) vs vals ->
      exists m' vres,
        has_call fid (ty_fn_n (Datatypes.length xs)) vals m m' vres /\
          mem_incr m m' /\ val_rel m' v vres.

  Lemma forward_sim_Call_custom:
    forall sigma f fd args xs body tlab vs v,
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      find (fun '(id, _) => String.eqb id f) custom_funs = Some (f, fd) ->
      Datatypes.length xs = Datatypes.length vs ->
      S.eval reg alloc_ok alloc_ok_thunk Phi (S.extend_env_list S.ENil (map fst xs) vs) body v ->
      Forall (S.wf_value reg) vs ->
      sim_args sigma args vs ->
      sim sigma (S.Call f args) v.
  Proof.
    intros * LK E LEN IH WFVS SA ? * ENV BELOW LOW.
    simpl in LOW.
    destruct (fenv f) as [[fid n]|] eqn:Ef; monadInv LOW.
    monadInv LOW. monadInv LOW.
    eapply gensym_inv in EQ0 as [? ?]; subst.
    pose proof (fenv_arity _ _ _ _ _ _ Ef LK) as Hnar; subst n.
    exploit SA; eauto.
    intros (le1 & m1 & vals & Hexec1 & INCR & EVALS & RELS & Henv1 & Hple1 & Hframe1 & ?).
    assert (LEN': Datatypes.length xs = Datatypes.length b).
    { rewrite LEN, (Forall2_length RELS), <- (Forall2_length EVALS). reflexivity. }
    exploit forward_sim_funcall_custom; eauto.
    intros (m2 & vres & CALL & INCR' & Hvres).
    rewrite LEN' in CALL |- *. unfold ty_fn_n in CALL.
    assert (Htyp: Forall (fun e => typeof e = tvalp) b).
    { eapply Forall_impl; eauto. intros ? [? [-> _]]; auto. }
    eexists; exists m2; exists vres.
    splits;
      simpl;
      eauto using mem_incr_trans, PTree.gss with lower_clight.
    eapply exec_Sseq_E0; eauto. unfold ty_fn_n.
    eapply call_bridge; eauto.
    eapply eval_exprlist_tvalp; eauto.
  Qed.
  Hint Resolve forward_sim_Call_custom: lower_clight.
  
  Lemma forward_sim_Call:
    forall sigma f args xs body tlab vs v,
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      find (fun '(id, _) => String.eqb id f) custom_funs = None ->
      Datatypes.length xs = Datatypes.length vs ->
      sim (S.extend_env_list S.ENil (map fst xs) vs) body v ->
      sim_args sigma args vs ->
      sim sigma (S.Call f args) v.
  Proof.
    intros * LK E LEN IH SA ? * ENV BELOW LOW.
    simpl in LOW.
    destruct (fenv f) as [[fid n]|] eqn:Ef; monadInv LOW.
    monadInv LOW. monadInv LOW.
    eapply gensym_inv in EQ0 as [? ?]; subst.
    pose proof (fenv_arity _ _ _ _ _ _ Ef LK) as Hnar; subst n.
    exploit SA; eauto.
    intros (le1 & m1 & vals & Hexec1 & INCR & EVALS & RELS & Henv1 & Hple1 & Hframe1 & ?).
    assert (LEN': Datatypes.length xs = Datatypes.length b).
    { rewrite LEN, (Forall2_length RELS), <- (Forall2_length EVALS). reflexivity. }
    exploit forward_sim_funcall; eauto.
    intros (m2 & vres & CALL & INCR' & Hvres).
    rewrite LEN' in CALL |- *. unfold ty_fn_n in CALL.
    assert (Htyp: Forall (fun e => typeof e = tvalp) b).
    { eapply Forall_impl; eauto. intros ? [? [-> _]]; auto. }
    eexists; exists m2; exists vres.
    splits;
      simpl;
      eauto using mem_incr_trans, PTree.gss with lower_clight.
    eapply exec_Sseq_E0; eauto. unfold ty_fn_n.
    eapply call_bridge; eauto.
    eapply eval_exprlist_tvalp; eauto.
  Qed.
  Hint Resolve forward_sim_Call: lower_clight.

  Lemma funcall_any:
    forall f xs body tlab vs v m vals fid n,
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      Datatypes.length xs = Datatypes.length vs ->
      S.eval reg alloc_ok alloc_ok_thunk Phi
        (S.extend_env_list S.ENil (map fst xs) vs) body v ->
      sim (S.extend_env_list S.ENil (map fst xs) vs) body v ->
      Forall (S.wf_value reg) vs ->
      Forall2 (val_rel m) vs vals ->
      fenv f = Some (fid, n) ->
      exists m' vres,
        has_call fid (ty_fn_n (Datatypes.length xs)) vals m m' vres /\
          mem_incr m m' /\ val_rel m' v vres.
  Proof.
    intros f xs body tlab vs v m vals fid n Hlk Hlen Heval IH Hwf Hvr Ef.
    destruct (find (fun '(id, _) => String.eqb id f) custom_funs) as [[f' fd]|] eqn:Ec.
    - apply find_some in Ec as Ec'; destruct Ec' as [_ Ec'].
      apply String.eqb_eq in Ec'; subst f'.
      eapply forward_sim_funcall_custom; eauto.
    - eapply forward_sim_funcall; eauto.
  Qed.

  Lemma forward_sim_Apply:
    forall sigma e_k args f vsc vsa params body tlab v,
      sim sigma e_k (S.VThunk f vsc) ->
      sim_args sigma args vsa ->
      S.lookup_fun Phi f = Some (params, body, tlab) ->
      Datatypes.length params = (Datatypes.length vsc + Datatypes.length vsa)%nat ->
      S.eval reg alloc_ok alloc_ok_thunk Phi
        (S.extend_env_list S.ENil (map fst params) (vsc ++ vsa)) body v ->
      sim (S.extend_env_list S.ENil (map fst params) (vsc ++ vsa)) body v ->
      Forall (S.wf_value reg) (vsc ++ vsa) ->
      sim sigma (S.Apply e_k args) v.
  Proof.
    intros sigma e_k args f vsc vsa params body tlab v IHk SA Hlk Hlen Heval IHbody Hwf
      rho le m s re g g' Henv Hbelow Hlow.
    simpl in Hlow.
    monadInv Hlow. monadInv Hlow. monadInv Hlow. monadInv Hlow.
    rename a into sf; rename b into k_e; rename EQ into Ek.
    rename a0 into sa; rename b0 into exs; rename EQ0 into Eargs.
    rename a1 into sp; rename EQ1 into Euai.
    destruct (IHk rho le m sf k_e g g0 Henv Hbelow Ek)
      as (le1 & m1 & xk & Hexec1 & Hincr1 & Hevk & Hvrk & Henv1 & Hple1 & Hframe1 & Hres1).
    assert (Hbelow1: venv_below rho (gen_next g0))
      by (intros y i Hy; pose proof (Hbelow y i Hy); solve_ple_plt).
    destruct (SA rho le1 m1 sa exs g0 g1 Henv1 Hbelow1 Eargs)
      as (le2 & m2 & argvals & Hexec2 & Hincr2 & Hevargs & Hvrargs & Henv2 & Hple2 & Hframe2 & Hexs).
    pose proof (mon_ok_incr _ _ _ Euai) as Hple3.
    destruct Hres1 as (rik & Hk_e & Hltk).
    assert (Hevk2: eval_expr ge empty_env le2 m2 k_e xk).
    { subst k_e. eapply eval_Etempvar. rewrite Hframe2 by exact Hltk.
      eapply eval_Etempvar_inv; exact Hevk. }
    destruct (val_rel_apply _ _ _ _ Hvrk _ Hincr2) as (fid & nf & Ef & Happ).
    pose proof (fenv_arity _ _ _ _ _ _ Ef Hlk) as Hnf; subst nf.
    assert (Hlenall: Datatypes.length params = Datatypes.length (vsc ++ vsa))
      by (rewrite length_app; exact Hlen).
    assert (Harity: (Datatypes.length vsc + Datatypes.length exs)%nat
                    = Datatypes.length params).
    { rewrite (Forall2_length Hevargs), <- (Forall2_length Hvrargs).
      symmetry; exact Hlen. }
    assert (Hcasted: Forall (fun w => val_casted w tvalp) argvals).
    { clear -Hvrargs. induction Hvrargs; constructor; eauto using val_rel_casted. }
    destruct (Happ k_e exs argvals g1 sp re g' le2 Euai Hevk2 Hevargs Hexs Hcasted Harity)
      as (ws & Hws & Hlenws & Hdisch).
    assert (Hvrall: Forall2 (val_rel m2) (vsc ++ vsa) (ws ++ argvals))
      by (apply Forall2_app; assumption).
    destruct (funcall_any f params body tlab (vsc ++ vsa) v m2 (ws ++ argvals) fid
                (Datatypes.length params) Hlk Hlenall Heval IHbody Hwf Hvrall Ef)
      as (m3 & vres & Hcall & Hincr3 & Hvrv).
    destruct (Hdisch m3 vres Hcall) as (le3 & Hexec3 & Hevpe & Hframe3).
    exists le3, m3, vres.
    splits;
      eauto using mem_incr_trans, exec_Sseq_E0, env_rel_preserved with lower_clight.
  Qed.
  Hint Resolve forward_sim_Apply: lower_clight.

  Definition lower_targs_tl (rho: venv) (es: list (S.typename * S.exp))
    : mon (statement * list expr) :=
    lower_targs (lower_exp fenv uci uei uti uai) rho es.

  Definition sim_targs (sigma: S.env) (es: list (S.typename * S.exp)) (vs: list S.value): Prop :=
    forall rho le m sa exs g g',
      env_rel rho sigma le m ->
      venv_below rho (gen_next g) ->
      mon_ok (lower_targs_tl rho es g) (sa, exs) g' ->
      exists le' m' vals,
        Clight2.exec_stmt ge empty_env le m sa E0 le' m' Out_normal /\
          mem_incr m m' /\
          Forall2 (eval_expr ge empty_env le' m') exs vals /\
          Forall2 (fun vv w => val_rel m' vv w) vs vals /\
          env_rel rho sigma le' m' /\
          Ple (gen_next g) (gen_next g') /\
          le_incr (gen_next g) le le' /\
          Forall (fun e => exists j, e = Etempvar j tvalp /\ Plt j (gen_next g')) exs.

  Lemma lower_targs_eq: forall rho es,
      lower_targs_tl rho es = lower_args_tl rho (map snd es).
  Proof.
    intros rho es. unfold lower_targs_tl, lower_args_tl.
    induction es as [|[tt x] es' IH]; [reflexivity|].
    simpl. rewrite IH. reflexivity.
  Qed.

  Lemma forall2_snd': forall sigma (es: list (S.typename * S.exp)) vs,
      Forall2 (fun te v => sim sigma (snd te) v) es vs ->
      Forall2 (sim sigma) (map snd es) vs.
  Proof.
    induction 1; simpl; constructor; assumption.
  Qed.

  Lemma forward_sim_targs:
    forall sigma es vs,
      Forall2 (fun te v => sim sigma (snd te) v) es vs ->
      sim_targs sigma es vs.
  Proof.
    intros sigma es vs HF.
    pose proof (forward_sim_args sigma (map snd es) vs (forall2_snd' sigma es vs HF)) as Hargs.
    intros rho le m sa exs g g' Henv Hbelow Hlow.
    rewrite lower_targs_eq in Hlow.
    exact (Hargs rho le m sa exs g g' Henv Hbelow Hlow).
  Qed.
  Hint Resolve forward_sim_targs: lower_clight.

  Lemma eval_expr_list_incr:
    forall (exs: list expr) (vals: list val) le1 m1 n,
      Forall2 (eval_expr ge empty_env le1 m1) exs vals ->
      Forall (fun e => exists j, e = Etempvar j tvalp /\ Plt j n) exs ->
      Forall2 (fun e x =>
                 typeof e = tvalp /\
                   forall le2 m2,
                     le_incr n le1 le2 ->
                     mem_incr m1 m2 ->
                     eval_expr ge empty_env le2 m2 e x) exs vals.
  Proof.
    induction 1; intros; constructor.
    - exploit Forall_inv; eauto. intros [? [-> ?]].
      split; eauto.
      intros. eapply eval_Etempvar; eauto.
      rewrite H3; eauto.
      eapply eval_Etempvar_inv; eauto.
    - exploit Forall_inv_tail; eauto.
  Qed.
  Hint Resolve eval_expr_list_incr: lower_clight.

  Lemma forward_sim_Constr:
          forall sigma t c targs vs,
            S.has_constructor reg t c (map fst targs) ->
            alloc_ok t c vs ->
            (Z.of_nat (Datatypes.length targs) <= Int.max_signed)%Z ->
            Forall2 S.value_has_type vs (map fst targs) ->
            Forall (S.wf_value reg) vs ->
            Forall2 (fun te v => sim sigma (snd te) v) targs vs ->
            sim sigma (S.Constr t c targs) (S.VConstr t c vs).
  Proof.
    intros sigma t c targs vs Hhc Halloc Htargs_bound Hwt Hwf HF.
    pose proof (forward_sim_targs sigma targs vs HF) as Hst.
    intros rho le m s re g g' ENV BELOW LOW.
    simpl in LOW. monadInv LOW. monadInv LOW. monadInv LOW.
    exploit Hst; eauto.
    intros (le1 & m1 & vals & Hexec1 & Hmono1 & Hevals & Hvrs & Henv1 & Hple1 & Hframe1 & Hbtv_exs).
    assert (Hbound: (Z.of_nat (Datatypes.length b) <= Int.max_signed)%Z).
    { pose proof (Forall2_length Hevals) as L1.
      pose proof (Forall2_length Hvrs) as L2.
      pose proof (Forall2_length HF) as L3.
      rewrite L1, <- L2, <- L3. exact Htargs_bound. }
    exploit uci_correct; eauto with lower_clight.
    intros (le' & m' & x & EXEC & INCR & EXPR & VR & PLE & PLT & RI).
    exists le', m', x.
    splits;
      eauto using mem_incr_trans with lower_clight.
  Qed.
  Hint Resolve forward_sim_Constr: lower_clight.

  Lemma forward_sim_Thunk:
    forall sigma f args vs params body tlab,
      sim_args sigma args vs ->
      S.lookup_fun Phi f = Some (params, body, tlab) ->
      (Datatypes.length vs <= Datatypes.length params)%nat ->
      Forall (S.wf_value reg) vs ->
      alloc_ok_thunk f vs ->
      sim sigma (S.Thunk f args) (S.VThunk f vs).
  Proof.
    intros sigma f args vs params body tlab SA Hlk Hlen Hwf Halloc
      rho le m s re g g' Henv Hbelow Hlow.
    simpl in Hlow. monadInv Hlow. monadInv Hlow. monadInv Hlow.
    exploit SA; eauto.
    intros (le1 & m1 & vals & Hexec1 & Hincr1 & Hevals & Hvrs & Henv1 & Hple1 & Hframe1 & Hexs).
    assert (Hbnd: (Z.of_nat (Datatypes.length b) + 1 <= Int.max_signed)%Z).
    { rewrite (Forall2_length Hevals), <- (Forall2_length Hvrs).
      pose proof (funs_small _ _ _ _ Hlk). lia. }
    exploit uti_correct; eauto with lower_clight.
    intros (le' & m' & x & EXEC & INCR & EXPR & VR & PLE & PLT & RI).
    exists le', m', x.
    splits;
      eauto using mem_incr_trans with lower_clight.
  Qed.
  Hint Resolve forward_sim_Thunk: lower_clight.

  Definition lower_brs_tl (rho: venv) (brs: list S.branch)
    : mon (list (S.cname * list (S.var * ident) * (statement * expr))) :=
    lower_brs (lower_exp fenv uci uei uti uai) rho brs.

  Lemma bind_temps_struct: forall bs g binds g',
      mon_ok (bind_temps bs g) binds g' ->
      map fst binds = bs /\
        NoDup (map snd binds) /\
        (forall i, In i (map snd binds) -> Ple (gen_next g) i /\ Plt i (gen_next g')) /\
        Ple (gen_next g) (gen_next g').
  Proof.
    induction bs as [|x bs' IH]; intros; simpl in *.
    - mokret H. splits; eauto.
      + constructor.
      + intros i Hi; inv Hi.
    - monadInv H. monadInv H. monadInv H.
      apply gensym_inv in EQ as [? ?]; subst.
      exploit IH; eauto.
      intros [? [? [? ?]]]; subst.
      split; auto.
      split.
      + constructor; auto.
        intros Hc. apply H1 in Hc as [? ?].
        simpl in *; eauto with lower_clight.
      + simpl in *; split; eauto with lower_clight.
        intros; destruct H; subst; eauto with lower_clight.
        apply H1 in H; eauto with lower_clight.
  Qed.

  Lemma lookup_venv_app: forall l1 l2 x i,
      lookup_venv (l1 ++ l2) x = Some i ->
      In i (map snd l1) \/ lookup_venv l2 x = Some i.
  Proof.
    induction l1; intros; simpl in *; eauto.
    destruct a.
    destruct (_ =? _)%string; inv H; eauto.
    exploit IHl1; eauto. intros [|]; eauto. right; congruence.
  Qed.

  Lemma lower_brs_cnames: forall branches rho g lbrs g',
      mon_ok (lower_brs_tl rho branches g) lbrs g' ->
      map (fun lb => fst (fst lb)) lbrs = map (fun br => fst (fst br)) branches.
  Proof.
    induction branches; intros; unfold lower_brs_tl in *; simpl in *; eauto.
    - mokret H; auto.
    - destruct a, p. monadInv H. monadInv H. monadInv H. monadInv H.
      simpl. exploit IHbranches; eauto.
      intros ->; auto.
  Qed.

  Lemma lower_brs_struct: forall branches rho g lbrs g',
      mon_ok (lower_brs_tl rho branches g) lbrs g' ->
      Ple (gen_next g) (gen_next g') /\
        (forall c, S.find_branch branches c = None ->
                   forall binds sb eb, ~ In (c, binds, (sb, eb)) lbrs) /\
        (forall c br, S.find_branch branches c = Some br ->
                      exists binds sb eb gb gb',
                        In (c, binds, (sb, eb)) lbrs /\
                          map fst binds = S.branch_binders br /\
                          NoDup (map snd binds) /\
                          (forall i, In i (map snd binds) -> Ple (gen_next g) i) /\
                          (forall i, In i (map snd binds) -> Plt i (gen_next gb)) /\
                          Ple (gen_next g) (gen_next gb) /\
                          mon_ok (lower_exp fenv uci uei uti uai (binds ++ rho) (S.branch_body br) gb) (sb, eb) gb' /\
                          Ple (gen_next gb') (gen_next g')).
  Proof.
    induction branches; unfold lower_brs_tl; simpl; intros.
    - mokret H.
      split; now eauto with lower_clight.
    - destruct a, p. monadInv H. monadInv H. monadInv H. monadInv H.
      exploit bind_temps_struct; eauto. intros (? & ? & ? & ?); subst.
      exploit IHbranches; eauto with lower_clight.
      intros (Hple3 & Hnone & Hsome).
      pose proof (mon_ok_incr _ _ _ EQ0) as Hple2.
      assert (Hgg2: Ple (gen_next g) (gen_next g1)) by (eapply Ple_trans; eauto).
      splits; eauto using Ple_trans.
      + intros ? Hfb *. simpl in Hfb. unfold S.branch_cname in Hfb; simpl in Hfb.
        destruct (_ =? _)%string eqn:Ecc; inv Hfb.
        simpl; intros Hc; destruct Hc.
        * inv H. rewrite String.eqb_refl in Ecc; inv Ecc.
        * eapply Hnone; eauto.
      + intros ? ? Hfb. simpl in Hfb. unfold S.branch_cname in Hfb; simpl in Hfb.
        destruct (_ =? _)%string eqn:Ecc.
        * apply String.eqb_eq in Ecc; subst c. inv Hfb.
          do 5 eexists.
          unfold S.branch_binders, S.branch_body; simpl.
          split; [| split; [| split; [| split; [| split]]]];
            eauto with lower_clight;
            intros; exploit H1; now eauto.
        * exploit Hsome; eauto.
          intros (binds & sb & eb & gb & gb' & Hin & Hmfb & Hndb & Hgeb & Hltb & Hplegb & Hbodyb & Hpleg'b).
          exists binds, sb, eb, gb, gb'.
          splits; simpl; eauto using Ple_trans with lower_clight.
  Qed.

  Lemma env_rel_extend:
    forall binds_c vs ws rho sigma le0 le1 m1 n,
      Forall2 (val_rel m1) vs ws ->
      Forall2 (fun b w => le0 ! (snd b) = Some w) binds_c ws ->
      env_rel rho sigma le1 m1 ->
      venv_below rho n ->
      (forall i, In i (map snd binds_c) -> Ple n i) ->
      (forall j, ~ In j (map snd binds_c) -> Plt j n -> le0 ! j = le1 ! j) ->
      env_rel (binds_c ++ rho) (S.extend_env_list sigma (map fst binds_c) vs) le0 m1.
  Proof.
    intros binds_c vs ws rho sigma le0 le1 m1 n Hvs Hbind Henv1 Hvb Hbnd Hagree.
    revert vs Hvs Hbnd Hagree.
    induction Hbind as [|[x0 i0] w0 binds' ws' Hi0 Hbind' IH]; intros vs Hvs Hbnd Hagree.
    - inversion Hvs; subst. simpl.
      intros y w Hlk.
      destruct (Henv1 y w Hlk) as [iy [vy [Hlky [Hley Hvry]]]].
      exists iy, vy. splits; eauto.
      assert (Heq: le0 ! iy = le1 ! iy).
      { apply Hagree; [intros HH; destruct HH | apply (Hvb y iy Hlky)]. }
      rewrite Heq; exact Hley.
    - inversion Hvs as [|v0 w0' vs' ws'' Hv0w0 Hvs' Heqs]; subst.
      simpl. intros y w Hlk. simpl in Hlk.
      destruct (String.eqb y x0) eqn:Eyx0.
      + inversion Hlk; subst w.
        exists i0, w0. simpl. rewrite Eyx0.
        splits; eauto.
      + assert (Henv': env_rel (binds' ++ rho) (S.extend_env_list sigma (map fst binds') vs') le0 m1).
        { apply IH; [assumption| |].
          - intros i Hi. apply Hbnd. now right.
          - intros j Hj1 Hj2. apply Hagree; [| assumption].
            simpl. intros [Heq|Hin]; [|apply Hj1; assumption].
            pose proof (Hbnd i0 (or_introl eq_refl)) as Hi0n.
            subst i0. solve_ple_plt. }
        simpl. rewrite Eyx0. apply (Henv' y w Hlk).
  Qed.

  Lemma forward_sim_Elim_hit:
    forall sigma t scrut branches default c vs br v,
      sim sigma scrut (S.VConstr t c vs) ->
      S.find_branch branches c = Some br ->
      Datatypes.length (S.branch_binders br) = Datatypes.length vs ->
      NoDup (map (fun br0 => tag reg t (S.branch_cname br0)) branches) ->
      (Z.of_nat (Datatypes.length (S.branch_binders br)) <= Int.max_signed)%Z ->
      sim (S.extend_env_list sigma (S.branch_binders br) vs) (S.branch_body br) v ->
      sim sigma (S.Elim t scrut branches default) v.
  Proof.
    intros sigma t scrut branches default c vs br v IHscrut Hfind Hlenbr Hnodup Hbrbnd IHbody
      rho le m s re g g' Henv Hbelow Hlow.
    simpl in Hlow.
    monadInv Hlow. monadInv Hlow. monadInv Hlow. monadInv Hlow. monadInv Hlow.
    rename a into ss; rename b into scrut_e; rename EQ into Escrut.
    rename a0 into sd; rename b0 into def_e; rename EQ0 into Edef.
    rename v0 into lbrs; rename EQ1 into Ebrs.
    rename a1 into sbody; rename EQ2 into Euei.
    rename g2 into g3; rename g1 into g2; rename g0 into g1.
    destruct (IHscrut rho le m ss scrut_e g g1 Henv Hbelow Escrut)
      as (le1 & m1 & vk & Hexecs & Hmonos & Hevscrut & Hvrk & Henv1 & Hples & Hframes & Hres_s).
    pose proof (mon_ok_incr _ _ _ Edef) as Hg12.
    destruct (lower_brs_struct branches rho g2 lbrs g3 Ebrs) as [Hg23 [_ Hsome]].
    pose proof (mon_ok_incr _ _ _ Euei) as Hg34.
    destruct (Hsome c br Hfind)
      as [binds_c [sb_c [eb_c [gb [gb' [Hin [Hmfb [Hndb [Hge2b [Hltgb [Hg2gb [Ebody_c Hgb3]]]]]]]]]]]].
    assert (Hlenbc: Datatypes.length binds_c = Datatypes.length vs).
    { pose proof (f_equal (@length _) Hmfb) as Hl. rewrite length_map in Hl.
      rewrite Hl. exact Hlenbr. }
    assert (Hgg2: Ple (gen_next g) (gen_next g2)) by (eapply Ple_trans; [exact Hples|exact Hg12]).
    assert (Hgg3: Ple (gen_next g) (gen_next g3)) by (eapply Ple_trans; [exact Hgg2|exact Hg23]).
    assert (Hg_gb: Ple (gen_next g) (gen_next gb))
      by (eapply Ple_trans; [exact Hgg2|exact Hg2gb]).
    assert (Hgb_g3: Ple (gen_next gb) (gen_next g3))
      by (eapply Ple_trans; [eapply mon_ok_incr; exact Ebody_c | exact Hgb3]).
    pose proof (lower_brs_cnames branches rho g2 lbrs g3 Ebrs) as Hcn.
    assert (Heqmap: map (fun lb => tag reg t (fst (fst lb))) lbrs
                    = map (fun br0 => tag reg t (S.branch_cname br0)) branches).
    { unfold S.branch_cname.
      transitivity (map (tag reg t) (map (fun lb => fst (fst lb)) lbrs)).
      - rewrite map_map. reflexivity.
      - rewrite Hcn. rewrite map_map. reflexivity. }
    assert (Hnodup_l: NoDup (map (fun lb => tag reg t (fst (fst lb))) lbrs))
      by (rewrite Heqmap; exact Hnodup).
    destruct (in_split_key_distinct (fun lb => tag reg t (fst (fst lb)))
                lbrs (c, binds_c, (sb_c, eb_c)) Hin Hnodup_l)
      as [pre [post [Hsplit Hpredist]]].
    simpl in Hpredist.
    assert (Hbinders_g: forall i, In i (map snd binds_c) -> Plt i (gen_next g3)).
    { intros i Hi. pose proof (Hltgb i Hi). solve_ple_plt. }
    assert (Hbcbnd: (Z.of_nat (Datatypes.length binds_c) <= Int.max_signed)%Z).
    { pose proof (f_equal (@length _) Hmfb) as Hl. rewrite length_map in Hl.
      rewrite Hl. exact Hbrbnd. }
    assert (Hvsbnd: (Z.of_nat (Datatypes.length vs) <= Int.max_signed)%Z)
      by (rewrite <- Hlenbc; exact Hbcbnd).
    pose proof (val_rel_hit _ _ _ _ _ Hvrk _ (mem_incr_refl m1)) as Hhit.
    exploit (Hhit (gen_next gb)); eauto.
    intros (ws & le0 & Hws & Hbinds & Hframe0 & Hsim).
    assert (Henvext: env_rel (binds_c ++ rho)
                       (S.extend_env_list sigma (S.branch_binders br) vs) le0 m1).
    { rewrite <- Hmfb.
      eapply env_rel_extend with (ws := ws) (le1 := le1) (n := gen_next g);
        [ exact Hws | exact Hbinds | exact Henv1 | exact Hbelow | | ].
      - intros i Hi. eapply Ple_trans; [exact Hgg2 | apply Hge2b; exact Hi].
      - intros j Hj1 Hj2. apply Hframe0; [exact Hj1 | solve_ple_plt]. }
    assert (Hvbbody: venv_below (binds_c ++ rho) (gen_next gb)).
    { intros y i Hy. apply lookup_venv_app in Hy. destruct Hy as [Hi|Hi].
      - apply Hltgb. exact Hi.
      - pose proof (Hbelow y i Hi). solve_ple_plt. }
    destruct (IHbody (binds_c ++ rho) le0 m1 sb_c eb_c gb gb' Henvext Hvbbody Ebody_c)
      as (le_b & m_b & vxb & Hexecb & Hmonob & Hevb & Hvrvb & Henvb & Hpleb & Hframeb & Hreb).
    destruct (Hsim le_b m_b vxb Hexecb Hevb Hframeb) as (le'' & Hexecu & Hevu & Hframeu).
    assert (Hleincru: le_incr (gen_next g) le1 le'').
    { eapply le_incr_excl; eauto using Ple_trans. }
    pose proof (uei_res_shape _ _ _ _ _ _ _ _ Euei) as Hriu.
    exists le'', m_b, vxb.
    splits;
      eauto using mem_incr_trans with lower_clight.
  Qed.
  Hint Resolve forward_sim_Elim_hit: lower_clight.

  Lemma forward_sim_Elim_miss:
    forall sigma t scrut branches default c vs v,
      sim sigma scrut (S.VConstr t c vs) ->
      S.find_branch branches c = None ->
      Forall (fun br => tag reg t (S.branch_cname br) <> tag reg t c) branches ->
      sim sigma default v ->
      sim sigma (S.Elim t scrut branches default) v.
  Proof.
    intros sigma t scrut branches default c vs v IHscrut Hfind Hmissdist IHdefault
      rho le m s re g g' Henv Hbelow Hlow.
    simpl in Hlow.
    monadInv Hlow. monadInv Hlow. monadInv Hlow. monadInv Hlow. monadInv Hlow.
    rename a into ss; rename b into scrut_e; rename EQ into Escrut.
    rename a0 into sd; rename b0 into def_e; rename EQ0 into Edef.
    rename v0 into lbrs; rename EQ1 into Ebrs.
    rename a1 into sbody; rename EQ2 into Euei.
    rename g2 into g3; rename g1 into g2; rename g0 into g1.
    destruct (IHscrut rho le m ss scrut_e g g1 Henv Hbelow Escrut)
      as (le1 & m1 & vk & Hexecs & Hmonos & Hevscrut & Hvrk & Henv1 & Hples & Hframes & Hres_s).
    pose proof (mon_ok_incr _ _ _ Edef) as Hg12.
    destruct (lower_brs_struct branches rho g2 lbrs g3 Ebrs) as [Hg23 [Hnone _]].
    pose proof (mon_ok_incr _ _ _ Euei) as Hg34.
    assert (Hgg2: Ple (gen_next g) (gen_next g2)) by (eapply Ple_trans; [exact Hples|exact Hg12]).
    assert (Hgg3: Ple (gen_next g) (gen_next g3)) by (eapply Ple_trans; [exact Hgg2|exact Hg23]).
    assert (Hg13: Ple (gen_next g1) (gen_next g3))
      by (eapply Ple_trans; [exact Hg12|exact Hg23]).
    assert (Hbelow1: venv_below rho (gen_next g1)).
    { intros y i Hy. pose proof (Hbelow y i Hy). solve_ple_plt. }
    pose proof (lower_brs_cnames branches rho g2 lbrs g3 Ebrs) as Hcn.
    assert (Hmiss_l: Forall (fun lb => tag reg t (fst (fst lb)) <> tag reg t c) lbrs).
    { 
      assert (Hmissk: Forall (fun k => tag reg t k <> tag reg t c)
                        (map (fun lb => fst (fst lb)) lbrs)).
      { rewrite Hcn. rewrite Forall_map. unfold S.branch_cname in Hmissdist. exact Hmissdist. }
      rewrite Forall_map in Hmissk. exact Hmissk. }
    pose proof (val_rel_miss _ _ _ _ _ Hvrk _ (mem_incr_refl m1)) as Hmiss.
    exploit (Hmiss (gen_next g1)); eauto.
    intros (le0 & Hle0 & Hsim).
    assert (Henv0: env_rel rho sigma le0 m1) by eauto with lower_clight.
    destruct (IHdefault rho le0 m1 sd def_e g1 g2 Henv0 Hbelow1 Edef)
      as (le_d & m_d & vd & Hexecd & Hmonod & Hevd & Hvrd & Henvd & Hpled & Hframed & Hred).
    destruct (Hsim le_d m_d vd Hexecd Hevd Hframed) as (le'' & Hexecu & Hevu & Hframeu).
    pose proof (uei_res_shape _ _ _ _ _ _ _ _ Euei) as Hriu.
    exists le'', m_d, vd.
    splits;
      eauto using mem_incr_trans with lower_clight.
  Qed.
  Hint Resolve forward_sim_Elim_miss: lower_clight.

  Lemma forall2_snd:
    forall sigma (targs: list (S.typename * S.exp)) vs,
      Forall2 (sim sigma) (map snd targs) vs ->
      Forall2 (fun te v => sim sigma (snd te) v) targs vs.
  Proof.
    intros sigma targs. induction targs as [|te targs' IH]; intros vs H; simpl in H.
    - inversion H; subst; constructor.
    - inversion H; subst.
      constructor; [assumption | apply IH; assumption].
  Qed.
  Hint Resolve forall2_snd: lower_clight.

  Hypothesis Phi_wf:
    forall f xs body tlab,
      S.lookup_fun Phi f = Some (xs, body, tlab) -> exp_wf reg body.

  Hint Constructors S.eval: lower_clight.

  Hint Resolve Forall_inv_tail: lower_clight.
  Hint Extern 4 =>
         match goal with
         | H: Forall ?P (_ :: _) |- ?P ?a => exact (Forall_inv H)
         end: lower_clight.
  
  Hint Constructors S.wf_env: lower_clight.
  Hint Resolve S.wf_extend_env_list S.wf_app: lower_clight.
  Hint Extern 2 (S.wf_value reg _) =>
         eapply (proj1 (S.eval_wf reg alloc_ok alloc_ok_thunk Phi)); eassumption : lower_clight.
  Hint Extern 2 (Forall (S.wf_value reg) _) =>
         eapply (proj2 (S.eval_wf reg alloc_ok alloc_ok_thunk Phi)); eassumption : lower_clight.

  Lemma forward_sim_all:
    (forall sigma e v, S.eval reg alloc_ok alloc_ok_thunk Phi sigma e v ->
                       exp_wf reg e -> S.wf_env reg sigma -> sim sigma e v) /\
      (forall sigma es vs, S.eval_args reg alloc_ok alloc_ok_thunk Phi sigma es vs ->
                           Forall (exp_wf reg) es -> S.wf_env reg sigma ->
                           Forall2 (sim sigma) es vs).
  Proof.
    apply (S.eval_mut); intros.
    - eauto 10 with lower_clight.
    - eauto 10 with lower_clight.
    - destruct (find (fun '(id, _) => String.eqb id f) custom_funs) as [[]|] eqn:E.
      + apply find_some in E as E'; destruct E' as [_ E']; apply String.eqb_eq in E'; subst.
        assert (Hwfvs: Forall (S.wf_value reg) vs).
        { match goal with H: S.eval_args reg alloc_ok alloc_ok_thunk Phi _ _ _ |- _ =>
                            exact (proj2 (S.eval_wf reg alloc_ok alloc_ok_thunk Phi) _ _ _ H ltac:(assumption)) end. }
        eapply forward_sim_Call_custom; eauto 10 with lower_clight.
      + eapply forward_sim_Call; eauto 10 with lower_clight.
    - eauto 10 with lower_clight.
    - match goal with
      | H: S.eval reg alloc_ok alloc_ok_thunk Phi _ _ (S.VConstr _ _ _) |- _ =>
          pose proof (proj1 (S.eval_wf reg alloc_ok alloc_ok_thunk Phi) _ _ _ H ltac:(assumption)) as Hwv
      end.
      inversion Hwv; subst.
      eauto 10 with lower_clight.
    - eauto 10 with lower_clight.
    - inv H4.
      eapply forward_sim_Thunk; eauto using forward_sim_args with lower_clight.
    - inv H8.
      assert (Hwfc: Forall (S.wf_value reg) vs_captured).
      { assert (Hth: S.wf_value reg (S.VThunk f vs_captured))
          by eauto with lower_clight.
        inv Hth; assumption. }
      assert (Hwfa: Forall (S.wf_value reg) vs_args) by eauto with lower_clight.
      assert (Hwfall: Forall (S.wf_value reg) (vs_captured ++ vs_args))
        by (apply Forall_app; split; assumption).
      eapply forward_sim_Apply; eauto using forward_sim_args with lower_clight.
    - eauto 10 with lower_clight.
    - eauto 10 with lower_clight.
  Qed.

  Theorem forward_sim:
    forall sigma e v rho le m s re g g',
      S.eval reg alloc_ok alloc_ok_thunk Phi sigma e v ->
      exp_wf reg e ->
      S.wf_env reg sigma ->
      env_rel rho sigma le m ->
      venv_below rho (gen_next g) ->
      mon_ok (lower_exp fenv uci uei uti uai rho e g) (s, re) g' ->
      exists le' m' vx,
        Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
          mem_incr m m' /\
          eval_expr ge empty_env le' m' re vx /\
          val_rel m' v vx /\
          env_rel rho sigma le' m'.
  Proof.
    intros.
    exploit (proj1 forward_sim_all); eauto.
    intros (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?); eauto 10.
  Qed.

End Correctness.

Section HELPERS.

  Variable ge: genv.
  Hypothesis Hptr64: Archi.ptr64 = true.

  Lemma mem_incr_alloc:
    forall m lo hi m' b, Mem.alloc m lo hi = (m', b) -> mem_incr m m'.
  Proof.
    unfold mem_incr. intros m lo hi m' b Ha chunk b0 ofs v Hl.
    eapply Mem.load_alloc_other; eauto.
  Qed.

  Lemma mem_incr_store_fresh:
    forall chunk m1 b ofs v m2 m,
      mem_incr m m1 -> Ple (Mem.nextblock m) b ->
      Mem.store chunk m1 b ofs v = Some m2 -> mem_incr m m2.
  Proof.
    unfold mem_incr.
    intros chunk m1 b ofs v m2 m Hincr Hge Hstore chunk0 b0 ofs0 v0 Hl.
    assert (Hvb: Mem.valid_block m b0).
    { eapply Mem.valid_access_valid_block.
      eapply Mem.valid_access_implies; [ eapply Mem.load_valid_access; exact Hl | constructor ]. }
    erewrite Mem.load_store_other; [ apply Hincr; exact Hl | exact Hstore | ].
    left. unfold Mem.valid_block, Plt, Ple in *. lia.
  Qed.

  Lemma load_result_tvalp: forall x,
    val_casted x tvalp -> Val.load_result Mptr x = x.
  Proof.
    intros x Hc. unfold Mptr; rewrite Hptr64.
    inversion Hc; subst.
    - simpl. rewrite Hptr64; reflexivity.
    - congruence.
    - reflexivity.
  Qed.

  Lemma sizeof_tvalp: sizeof ge tvalp = 8%Z.
  Proof. unfold tvalp, sizeof. rewrite Hptr64. reflexivity. Qed.

  Lemma slot_sem: forall (m: mem) b ofs i,
      (Z.of_nat i <= Int.max_signed)%Z ->
      sem_binary_operation ge Oadd (Vptr b ofs) (Tpointer tvalp noattr)
        (Vint (Int.repr (Z.of_nat i))) tint m
      = Some (Vptr b (Ptrofs.add ofs (Ptrofs.repr (8 * Z.of_nat i)))).
  Proof.
    intros m b ofs i Hi.
    assert (HMu: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIs: Int.max_signed = 2147483647%Z) by reflexivity.
    change (Some (Vptr b (Ptrofs.add ofs
              (Ptrofs.mul (Ptrofs.repr (sizeof ge tvalp)) (Ptrofs.of_ints (Int.repr (Z.of_nat i))))))
            = Some (Vptr b (Ptrofs.add ofs (Ptrofs.repr (8 * Z.of_nat i))))).
    rewrite sizeof_tvalp.
    unfold Ptrofs.of_ints. rewrite Int.signed_repr by (pose proof Int.min_signed_neg; lia).
    unfold Ptrofs.mul.
    rewrite (Ptrofs.unsigned_repr 8) by lia.
    rewrite (Ptrofs.unsigned_repr (Z.of_nat i)) by lia.
    reflexivity.
  Qed.

  Lemma slot_addr: forall p0 b ofs i le1 mm,
    le1 ! p0 = Some (Vptr b ofs) ->
    (Z.of_nat i <= Int.max_signed)%Z ->
    eval_lvalue ge empty_env le1 mm (slot p0 i) b
      (Ptrofs.add ofs (Ptrofs.repr (8 * Z.of_nat i))) Full.
  Proof.
    intros p0 b ofs i le1 mm Hp0 Hi.
    unfold slot. apply eval_Ederef. eapply eval_Ebinop.
    - apply eval_Etempvar. exact Hp0.
    - apply eval_Econst_int.
    - apply slot_sem. exact Hi.
  Qed.

  Lemma sem_cast_tulong_tvalp: forall (m: mem) n,
      sem_cast (Vlong n) tulong tvalp m = Some (Vlong n).
  Proof. intros m n. unfold sem_cast. simpl. rewrite Hptr64. reflexivity. Qed.

End HELPERS.
