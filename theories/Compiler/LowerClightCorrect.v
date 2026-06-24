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
    exp_wf reg (S.Elim t scrut branches default).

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

Definition res_get {A} {g: generator} (r: result A g): option (A * generator) :=
  match r with Res a g' _ => Some (a, g') | Err _ => None end.

Definition mon_ok {A} {g: generator} (r: result A g) (a: A) (g': generator): Prop :=
  exists i, r = Res a g' i.

Lemma mon_ok_incr: forall {A} {g} (r: result A g) a g',
  mon_ok r a g' -> Ple (gen_next g) (gen_next g').
Proof.
  now intros * [? _].
Qed.

Lemma bind_inv:
  forall {A B} (mm: mon A) (ff: A -> mon B) gg r gg',
    mon_ok (bind mm ff gg) r gg' ->
    exists a g1, mon_ok (mm gg) a g1 /\ mon_ok (ff a g1) r gg'.
Proof.
  intros * [? H]. unfold bind in H.
  destruct (mm _); try discriminate.
  destruct (ff _ _) eqn:?; try discriminate.
  inv H. eexists; eexists; unfold mon_ok; split; eauto.
Qed.

Lemma gensym_inv: forall ty g a g',
  mon_ok (gensym ty g) a g' ->
  a = gen_next g /\
  g' = mkgenerator (Pos.succ (gen_next g)) ((gen_next g, ty) :: gen_trail g).
Proof.
  intros * [? H]. unfold gensym in H. inv H. auto.
Qed.

Lemma ret_inv: forall {A} (x: A) g a g',
  mon_ok (ret x g) a g' -> a = x /\ g' = g.
Proof.
  intros * [? H]. unfold ret in H. inv H. auto.
Qed.

Lemma new_ident_inv: forall g a g',
  mon_ok (new_ident g) a g' ->
  a = gen_next g /\ g' = mkgenerator (Pos.succ (gen_next g)) (gen_trail g).
Proof.
  intros * [? H]. unfold new_ident in H. inv H. auto.
Qed.

Ltac mokret H :=
  let iz := fresh "iz" in destruct H as [iz H];
  apply (f_equal res_get) in H; cbn in H; injection H; clear H; intros; subst.

Ltac monadInv H :=
  cbv beta iota in H;
  match type of H with
  | mon_ok (fail _ _) _ _ =>
      let iz := fresh "iz" in destruct H as [iz H]; unfold fail in H; discriminate
  | mon_ok (ret _ _) _ _ => mokret H
  | mon_ok (gensym _ _) _ _ => mokret H
  | mon_ok (bind _ _ _) _ _ =>
      let v := fresh "v" in let gg := fresh "g" in let E := fresh "EQ" in
      apply bind_inv in H; destruct H as [v [gg [E H]]];
      try (match type of v with
           | (_ * _)%type => let a := fresh "a" in let b := fresh "b" in destruct v as [a b]
           end);
      cbv beta iota in H
  | _ => idtac
  end.

Section Correctness.

  Variable reg: S.type_registry.
  Variable fenv: S.var -> option ident.
  Variable Phi: S.fundefs.
  Variable ge: genv.
  Variable alloc_ok: S.typename -> S.cname -> list S.value -> Prop.

  Variable uci: S.typename -> S.cname -> constr_impl.
  Variable uei: S.typename -> elim_impl.
  Variable custom_funs: list (S.var * custom_impl).
  Variable val_rel: mem -> type -> S.value -> val -> Prop.
  Hypothesis val_rel_incr: forall m ty v x,
      val_rel m ty v x ->
      forall m', mem_incr m m' ->
            val_rel m' ty v x.

  Hypothesis val_rel_casted: forall m ty v x,
      val_rel m ty v x -> val_casted x ty.

  Definition env_rel (rho: venv) (sigma: S.env) (le: temp_env) (m: mem): Prop :=
    forall x v,
      S.lookup sigma x = Some v ->
      exists i vx,
        lookup_venv rho x = Some i /\
          le ! i = Some vx /\
          val_rel m tvalp v vx.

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
  Ltac splits := repeat match goal with |- _ /\ _ => split end.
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
    intros. eapply le_incr_trans; [eassumption|].
    eapply le_incr_weaken; eassumption.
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
    eapply le_incr_weaken; [eassumption | solve_ple_plt] : lower_clight.
  Hint Extern 4 (le_incr ?p ?le ?le3) =>
    match goal with
    | H : le_incr ?q _ le3 |- _ =>
        eapply le_incr_compose; [ | exact H | solve_ple_plt ]
    end : lower_clight.

  
  Hypothesis uci_correct:
    forall t c exs g s re g',
      mon_ok (uci t c exs g) (s, re) g' ->
      (Z.of_nat (Datatypes.length exs) <= Int.max_signed)%Z ->
      forall le m vs xs,
        (* Evaluating all arguments [exs] results in [xs] *)
        Forall2 (fun e x =>
                   typeof e = tvalp /\
                     forall le2 m2, le_incr (gen_next g) le le2 ->
                               mem_incr m m2 ->
                               eval_expr ge empty_env le2 m2 e x) exs xs ->
        (* And these [xs] are related to the source values [vs] *)
        Forall2 (val_rel m tvalp) vs xs -> 
        forall argtypes,
          S.has_constructor reg t c argtypes ->
          Forall2 S.value_has_type vs argtypes ->
          (* Allocation allowed *)
          alloc_ok t c vs ->
        exists le' m' x,
          Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
            mem_incr m m' /\
            eval_expr ge empty_env le' m' re x /\
            val_rel m' tvalp (S.VConstr t c vs) x /\
            Ple (gen_next g) (gen_next g') /\
            le_incr (gen_next g) le le' /\
            (exists ri: ident, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).

  (* These two are a bit more complicated *)
  Hypothesis uei_correct_hit:
    forall t scrut_e lbrs sd def_e g sbody res_e g',
      mon_ok (uei t scrut_e lbrs (sd, def_e) g) (sbody, res_e) g' ->
      forall le m c vs vk v binds_c sb_c eb_c nbody pre post,
        (* The subject of pattern matching evalues to [vk] in the right relation *)
        eval_expr ge empty_env le m scrut_e vk ->
        val_rel m tvalp (S.VConstr t c vs) vk ->
        (* Finding the branch corresponding to constructor [c] *)
        lbrs = pre ++ (c, binds_c, (sb_c, eb_c)) :: post ->
        Forall (fun lb => tag reg t (fst (fst lb)) <> tag reg t c) pre ->
        Datatypes.length binds_c = Datatypes.length vs ->
        (Z.of_nat (Datatypes.length binds_c) <= Int.max_signed)%Z ->
        NoDup (map snd binds_c) ->
        (forall i, In i (map snd binds_c) -> Plt i (gen_next g)) ->
        Ple nbody (gen_next g) ->
        (* For any target values [ws] related to the source arguments [vs] of
         the constructor, binding them and executing [sb_c] returns a value
         [x] in the relation *)
        (forall le0 ws,
            Forall2 (val_rel m tvalp) vs ws ->
            Forall2 (fun b w => le0 ! (snd b) = Some w) binds_c ws ->
            (forall j, ~ In j (map snd binds_c) -> Plt j (gen_next g) -> le0 ! j = le ! j) ->
            exists le' m' x,
              Clight2.exec_stmt ge empty_env le0 m sb_c E0 le' m' Out_normal /\
              mem_incr m m' /\
              eval_expr ge empty_env le' m' eb_c x /\
              val_rel m' tvalp v x /\
              le_incr nbody le0 le') ->
        exists le' m' x,
          Clight2.exec_stmt ge empty_env le m sbody E0 le' m' Out_normal /\
          mem_incr m m' /\
          eval_expr ge empty_env le' m' res_e x /\
          val_rel m' tvalp v x /\
          Ple (gen_next g) (gen_next g') /\
          (forall j, ~ In j (map snd binds_c) -> Plt j nbody -> le' ! j = le ! j) /\
          (exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g')).

  Hypothesis uei_correct_miss:
    forall t scrut_e lbrs sd def_e g sbody res_e g',
      mon_ok (uei t scrut_e lbrs (sd, def_e) g) (sbody, res_e) g' ->
      forall le m c vs vk v nbody,
        (* The subject of pattern matching evalues to [vk] in the right relation *)
        eval_expr ge empty_env le m scrut_e vk ->
        val_rel m tvalp (S.VConstr t c vs) vk ->
        (* Can't find the branch corresponding to constructor [c] *)
        Forall (fun lb => tag reg t (fst (fst lb)) <> tag reg t c) lbrs ->
        Ple nbody (gen_next g) ->
        (* Executing the default case succeeds, without binding anything *)
        (forall le0,
            le_incr (gen_next g) le le0 ->
            exists le' m' x,
              Clight2.exec_stmt ge empty_env le0 m sd E0 le' m' Out_normal /\
              mem_incr m m' /\
              eval_expr ge empty_env le' m' def_e x /\
              val_rel m' tvalp v x /\
              le_incr nbody le0 le') ->
        exists le' m' x,
          Clight2.exec_stmt ge empty_env le m sbody E0 le' m' Out_normal /\
          mem_incr m m' /\
          eval_expr ge empty_env le' m' res_e x /\
          val_rel m' tvalp v x /\
          Ple (gen_next g) (gen_next g') /\
          le_incr nbody le le' /\  
          (exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g')).

  Definition sim (sigma: S.env) (e: S.exp) (v: S.value): Prop :=
    forall rho le m s re g g',
      env_rel rho sigma le m ->
      venv_below rho (gen_next g) ->
      mon_ok (lower_exp fenv uci uei rho e g) (s, re) g' ->
      exists le' m' vx,
        Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
        mem_incr m m' /\
        eval_expr ge empty_env le' m' re vx /\
        val_rel m' tvalp v vx /\
        env_rel rho sigma le' m' /\
        Ple (gen_next g) (gen_next g') /\
        le_incr (gen_next g) le le' /\
        (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).

  Lemma forward_sim_Var:
    forall sigma x v,
      S.eval reg alloc_ok Phi sigma (S.Var x) v ->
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
    match goal with
    | Hb : venv_below rho ?p, He : env_rel rho sigma ?le1 ?m1 |- _ =>
        eapply (env_rel_preserved rho p sigma le1 _ m1 _);
          [ solve [eauto with lower_clight]
          | exact Hb
          | solve [eauto using mem_incr_trans with lower_clight]
          | exact He ]
    end : lower_clight.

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

  Variant has_call: ident -> type -> list val -> mem ->
                    mem -> val -> Prop :=
    | has_call_cons: forall id b fd ty args m m' res,
        Genv.find_symbol ge id = Some b ->
        Genv.find_funct_ptr ge b = Some fd ->
        type_of_fundef fd = ty ->
        Clight2.eval_funcall ge m fd args E0 m' res ->
        has_call id ty args m m' res.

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

  Lemma bind_params_struct: forall xs g params rho g',
    mon_ok (bind_params_aux xs g) (params, rho) g' ->
    map fst rho = map fst xs /\
    map fst params = map snd rho /\
    (forall i, In i (map fst params) -> Ple (gen_next g) i /\ Plt i (gen_next g')) /\
    Ple (gen_next g) (gen_next g').
  Proof.
    induction xs as [|[x ot] rest IH]; intros g params rho g' H.
    - apply ret_inv in H as [A ?]. inv A.
      splits; eauto with lower_clight.
      intros; inv H.
    - simpl in H.
      monadInv H; monadInv H. monadInv H.
      apply new_ident_inv in EQ as [? ?].
      subst.
      exploit IH; eauto. intros (? & ? &? & ?). simpl in *.
      splits; eauto with lower_clight; try congruence.
      intros i Hi. destruct Hi as [Hi|Hi]; auto with lower_clight.
      exploit H1; eauto with lower_clight.
  Qed.

  Lemma bind_params_correct:
    forall xs g params rho g',
      mon_ok (bind_params_aux xs g) (params, rho) g' ->
      forall vs vals le0 m,
        Forall2 (val_rel m tvalp) vs vals ->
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

  Hypothesis fun_compiled:
    forall f fid xs body tlab,
      fenv f = Some fid ->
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
        mon_ok (lower_exp fenv uci uei rho body g1) (s, e) g2 /\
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
    forall f xs body tlab vs v m vals fid,
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      Datatypes.length xs = Datatypes.length vs ->
      sim (S.extend_env_list S.ENil (map fst xs) vs) body v ->
      Forall2 (val_rel m tvalp) vs vals ->
      fenv f = Some fid ->
      find (fun '(id, _) => String.eqb id f) custom_funs = None ->
    exists m' vres,
      has_call fid (ty_fn_n (Datatypes.length xs)) vals m m' vres /\
      mem_incr m m' /\ val_rel m' tvalp v vres.
  Proof.
    intros f xs body tlab vs v m vals fid Hlk Hlen IHbody Hvr Ef Ecustom.
    destruct (fun_compiled f fid xs body tlab Ef Ecustom Hlk)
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

  Definition lower_args_tl (rho: venv) (es: list S.exp):
    mon (statement * list expr) :=
    lower_args (lower_exp fenv uci uei) rho es.

  Definition sim_args (sigma: S.env) (es: list S.exp) (vs: list S.value): Prop :=
    forall rho le m sa exs g g',
      env_rel rho sigma le m ->
      venv_below rho (gen_next g) ->
      mon_ok (lower_args_tl rho es g) (sa, exs) g' ->
      exists le' m' vals,
        Clight2.exec_stmt ge empty_env le m sa E0 le' m' Out_normal /\
        mem_incr m m' /\
        Forall2 (eval_expr ge empty_env le' m') exs vals /\
        Forall2 (fun vv w => val_rel m' tvalp vv w) vs vals /\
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
      Forall2 (val_rel m0 tvalp) vs vals ->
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
    forall f fid fd xs body tlab vs v m vals,
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      find (fun '(id, _) => String.eqb id f) custom_funs = Some (f, fd) ->
      fenv f = Some fid ->
      Datatypes.length xs = Datatypes.length vs ->
      S.eval reg alloc_ok Phi (S.extend_env_list S.ENil (map fst xs) vs) body v ->
      Forall2 (val_rel m tvalp) vs vals ->
      exists m' vres,
        has_call fid (ty_fn_n (Datatypes.length xs)) vals m m' vres /\
          mem_incr m m' /\ val_rel m' tvalp v vres.

  Lemma forward_sim_Call_custom:
    forall sigma f fd args xs body tlab vs v,
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      find (fun '(id, _) => String.eqb id f) custom_funs = Some (f, fd) ->
      Datatypes.length xs = Datatypes.length vs ->
      S.eval reg alloc_ok Phi (S.extend_env_list S.ENil (map fst xs) vs) body v ->
      sim_args sigma args vs ->
      sim sigma (S.Call f args) v.
  Proof.
    intros * LK E LEN IH SA ? * ENV BELOW LOW.
    simpl in LOW.
    destruct (fenv f) as [fid|] eqn:Ef; monadInv LOW.
    monadInv LOW. monadInv LOW.
    eapply gensym_inv in EQ0 as [? ?]; subst.
    exploit SA; eauto.
    intros (le1 & m1 & vals & Hexec1 & INCR & EVALS & RELS & Henv1 & Hple1 & Hframe1 & ?).
    assert (LEN': Datatypes.length xs = Datatypes.length b).
    { rewrite LEN, (Forall2_length RELS), <- (Forall2_length EVALS). reflexivity. }
    exploit forward_sim_funcall_custom; eauto.
    intros (m2 & vres & CALL & INCR' & Hvres).
    rewrite LEN' in CALL. unfold ty_fn_n in CALL.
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
    destruct (fenv f) as [fid|] eqn:Ef; monadInv LOW.
    monadInv LOW. monadInv LOW.
    eapply gensym_inv in EQ0 as [? ?]; subst.
    exploit SA; eauto.
    intros (le1 & m1 & vals & Hexec1 & INCR & EVALS & RELS & Henv1 & Hple1 & Hframe1 & ?).
    assert (LEN': Datatypes.length xs = Datatypes.length b).
    { rewrite LEN, (Forall2_length RELS), <- (Forall2_length EVALS). reflexivity. }
    exploit forward_sim_funcall; eauto.
    intros (m2 & vres & CALL & INCR' & Hvres).
    rewrite LEN' in CALL. unfold ty_fn_n in CALL.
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

  Definition lower_targs_tl (rho: venv) (es: list (S.typename * S.exp))
    : mon (statement * list expr) :=
    lower_targs (lower_exp fenv uci uei) rho es.

  Definition sim_targs (sigma: S.env) (es: list (S.typename * S.exp)) (vs: list S.value): Prop :=
    forall rho le m sa exs g g',
      env_rel rho sigma le m ->
      venv_below rho (gen_next g) ->
      mon_ok (lower_targs_tl rho es g) (sa, exs) g' ->
      exists le' m' vals,
        Clight2.exec_stmt ge empty_env le m sa E0 le' m' Out_normal /\
        mem_incr m m' /\
        Forall2 (eval_expr ge empty_env le' m') exs vals /\
        Forall2 (fun vv w => val_rel m' tvalp vv w) vs vals /\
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
      Forall2 (fun te v => sim sigma (snd te) v) targs vs ->
      sim sigma (S.Constr t c targs) (S.VConstr t c vs).
  Proof.
    intros sigma t c targs vs Hhc Halloc Htargs_bound Hwt HF.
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

  Definition lower_brs_tl (rho: venv) (brs: list S.branch)
    : mon (list (S.cname * list (S.var * ident) * (statement * expr))) :=
    lower_brs (lower_exp fenv uci uei) rho brs.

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
         mon_ok (lower_exp fenv uci uei (binds ++ rho) (S.branch_body br) gb) (sb, eb) gb' /\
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
      Forall2 (val_rel m1 tvalp) vs ws ->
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
    assert (Hbranch: forall le0 ws,
               Forall2 (val_rel m1 tvalp) vs ws ->
               Forall2 (fun b w => le0 ! (snd b) = Some w) binds_c ws ->
               (forall j, ~ In j (map snd binds_c) -> Plt j (gen_next g3) -> le0 ! j = le1 ! j) ->
               exists le'0 m'0 x0,
                 Clight2.exec_stmt ge empty_env le0 m1 sb_c E0 le'0 m'0 Out_normal /\
                 mem_incr m1 m'0 /\
                 eval_expr ge empty_env le'0 m'0 eb_c x0 /\
                 val_rel m'0 tvalp v x0 /\
                 le_incr (gen_next gb) le0 le'0).
    { intros le0 ws Hvsws Hbinds Hag.
      assert (Henvext: env_rel (binds_c ++ rho)
                          (S.extend_env_list sigma (S.branch_binders br) vs) le0 m1).
      { rewrite <- Hmfb.
        eapply env_rel_extend with (ws := ws) (le1 := le1) (n := gen_next g);
          [ exact Hvsws | exact Hbinds | exact Henv1 | exact Hbelow | | ].
        - intros i Hi. eapply Ple_trans; [exact Hgg2 | apply Hge2b; exact Hi].
        - intros j Hj1 Hj2. apply Hag; [exact Hj1 | solve_ple_plt]. }
      assert (Hvbbody: venv_below (binds_c ++ rho) (gen_next gb)).
      { intros y i Hy. apply lookup_venv_app in Hy. destruct Hy as [Hi|Hi].
        - apply Hltgb. exact Hi.
        - pose proof (Hbelow y i Hi). solve_ple_plt. }
      destruct (IHbody (binds_c ++ rho) le0 m1 sb_c eb_c gb gb' Henvext Hvbbody Ebody_c)
        as (le_b & m_b & vxb & Hexecb & Hmonob & Hevb & Hvrvb & Henvb & Hpleb & Hframeb & Hreb).
      exists le_b, m_b, vxb; eauto. }
    exploit uei_correct_hit; eauto.
    intros (le' & m' & x & Hexecu & Hmonou & Hevu & Hvru & Hpleu & Hframeu & Hriu).
    assert (Hleincru: le_incr (gen_next g) le1 le').
    { eapply le_incr_excl; eauto using Ple_trans. }
    exists le', m', x.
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
    exploit uei_correct_miss; eauto.
    { intros.
      assert (Henv0: env_rel rho sigma le0 m1).
      { eauto with lower_clight. }
      exploit IHdefault; eauto.
      intros (le_d & m_d & vd & Hexecd & Hmonod & Hevd & Hvrd & Henvd & Hpled & Hframed & Hred).
      exists le_d, m_d, vd; eauto with lower_clight. }
    intros (le' & m' & x & Hexecu & Hmonou & Hevu & Hvru & Hpleu & Hframeu & Hriu).
    exists le', m', x.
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
  
  Lemma forward_sim_all:
    (forall sigma e v, S.eval reg alloc_ok Phi sigma e v -> exp_wf reg e -> sim sigma e v) /\
    (forall sigma es vs, S.eval_args reg alloc_ok Phi sigma es vs ->
                         Forall (exp_wf reg) es -> Forall2 (sim sigma) es vs).
  Proof.
    apply (S.eval_mut);
      intros; eauto 10 with lower_clight.
    destruct (find (fun '(id, _) => String.eqb id f) custom_funs) as [[]|] eqn:E.
    - apply find_some in E as E'; destruct E' as [_ E']; apply String.eqb_eq in E'; subst.
      eapply forward_sim_Call_custom; eauto with lower_clight.
    - eapply forward_sim_Call; eauto with lower_clight.
  Qed.

  Theorem forward_sim:
    forall sigma e v rho le m s re g g',
      S.eval reg alloc_ok Phi sigma e v ->
      exp_wf reg e ->
      env_rel rho sigma le m ->
      venv_below rho (gen_next g) ->
      mon_ok (lower_exp fenv uci uei rho e g) (s, re) g' ->
      exists le' m' vx,
        Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
        mem_incr m m' /\
        eval_expr ge empty_env le' m' re vx /\
        val_rel m' tvalp v vx /\
          env_rel rho sigma le' m'.
  Proof.
    intros.
    exploit (proj1 forward_sim_all); eauto.
    intros (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?); eauto 10.
  Qed.

End Correctness.

Lemma build_program_defs:
  forall fenv ft uci uei cf main Phi p,
    build_program fenv ft uci uei cf main Phi = OK p ->
    exists defs,
      lower_fundefs fenv ft uci uei cf Phi = OK defs /\
      prog_defs p = malloc_def :: defs /\
      prog_main p = main.
Proof.
  intros fenv ft uci uei cf main Phi p H.
  unfold build_program in H.
  destruct (lower_fundefs fenv ft uci uei cf Phi) as [defs|e] eqn:E; simpl in H; [|discriminate].
  exists defs. split; [reflexivity|].
  unfold Ctypes.make_program in H.
  change (build_composite_env (@nil composite_definition))
    with (@OK composite_env (Maps.PTree.empty composite)) in H.
  cbn in H. inversion H; subst p. split; reflexivity.
Qed.

Lemma find_funct_of_In:
  forall (p: Clight.program) id f,
    list_norepet (map fst (prog_defs p)) ->
    In (id, Gfun f) (prog_defs p) ->
    exists b, Genv.find_symbol (Clight.globalenv p) id = Some b /\
              Genv.find_funct (Clight.globalenv p) (Vptr b Ptrofs.zero) = Some f.
Proof.
  intros p id f Hnr Hin.
  assert (Hdm: (prog_defmap p) ! id = Some (Gfun f)).
  { apply PTree_Properties.of_list_norepet; auto. }
  apply Genv.find_def_symbol in Hdm. destruct Hdm as [b [Hsym Hdef]].
  exists b. split.
  - exact Hsym.
  - assert (Hg: Genv.find_def (Clight.globalenv p) b = Some (Gfun f)) by exact Hdef.
    unfold Genv.find_funct. rewrite pred_dec_true by reflexivity.
    unfold Genv.find_funct_ptr. rewrite Hg. reflexivity.
Qed.

Lemma build_program_malloc_link:
  forall fenv ft uci uei cf main Phi p,
    build_program fenv ft uci uei cf main Phi = OK p ->
    list_norepet (map fst (prog_defs p)) ->
    exists b, Genv.find_symbol (Clight.globalenv p) _malloc = Some b /\
              Genv.find_funct (Clight.globalenv p) (Vptr b Ptrofs.zero) =
                Some (Ctypes.External EF_malloc [tulong] tvoidptr cc_default).
Proof.
  intros fenv ft uci uei cf main Phi p Hbp Hnr.
  destruct (build_program_defs _ _ _ _ _ _ _ _ Hbp) as [defs [_ [Hdefs _]]].
  apply (find_funct_of_In p _malloc
           (Ctypes.External EF_malloc [tulong] tvoidptr cc_default) Hnr).
  rewrite Hdefs. left. unfold malloc_def. reflexivity.
Qed.

Import Calculus.

Fixpoint exp_ind_strong (P: exp -> Prop)
  (HVar: forall x, P (Var x))
  (HLet: forall x e1 e2, P e1 -> P e2 -> P (Let x e1 e2))
  (HCall: forall f args, Forall P args -> P (Call f args))
  (HConstr: forall t c args, Forall (fun te => P (snd te)) args -> P (Constr t c args))
  (HElim: forall t e brs def, P e -> Forall (fun br => P (branch_body br)) brs -> P def ->
          P (Elim t e brs def))
  (HThunk: forall f args, Forall P args -> P (Thunk f args))
  (HApply: forall e args, P e -> Forall P args -> P (Apply e args))
  (e: exp) {struct e} : P e :=
  let rec := exp_ind_strong P HVar HLet HCall HConstr HElim HThunk HApply in
  let fix lst (l: list exp) : Forall P l :=
      match l with [] => Forall_nil P | x :: r => Forall_cons x (rec x) (lst r) end in
  let fix lstt (l: list (typename * exp)) : Forall (fun te => P (snd te)) l :=
      match l with [] => Forall_nil _ | te :: r => Forall_cons te (rec (snd te)) (lstt r) end in
  let fix lstb (l: list branch) : Forall (fun br => P (branch_body br)) l :=
      match l with [] => Forall_nil _ | br :: r => Forall_cons br (rec (branch_body br)) (lstb r) end in
  match e with
  | Var x => HVar x
  | Let x e1 e2 => HLet x e1 e2 (rec e1) (rec e2)
  | Call f args => HCall f args (lst args)
  | Constr t c args => HConstr t c args (lstt args)
  | Elim t e0 brs def => HElim t e0 brs def (rec e0) (lstb brs) (rec def)
  | Thunk f args => HThunk f args (lst args)
  | Apply e0 args => HApply e0 args (rec e0) (lst args)
  end.

Definition trail_fresh {A} (m: mon A) : Prop :=
  forall g a g', mon_ok (m g) a g' ->
    forall j ty, In (j, ty) (gen_trail g') ->
      In (j, ty) (gen_trail g) \/ Coqlib.Ple (gen_next g) j.

Lemma trail_fresh_ret: forall A (x:A), trail_fresh (ret x).
Proof. intros A x g a g' H. apply ret_inv in H as [_ ->]. auto. Qed.

Lemma trail_fresh_gensym: forall ty, trail_fresh (gensym ty).
Proof.
  intros ty g a g' H. apply gensym_inv in H as [_ ->]. intros j ty' Hin.
  simpl in Hin. destruct Hin as [Heq|Hin].
  - inversion Heq; subst. right. apply Coqlib.Ple_refl.
  - left; exact Hin.
Qed.

Lemma trail_fresh_new_ident: trail_fresh new_ident.
Proof. intros g a g' H. apply new_ident_inv in H as [_ ->]. intros j ty Hin; left; exact Hin. Qed.

Lemma trail_fresh_fail: forall A (e:errmsg), trail_fresh (@fail A e).
Proof. intros A e g a g' [i Hi]. unfold fail in Hi. discriminate Hi. Qed.

Lemma trail_fresh_bind: forall A B (m: mon A) (f: A -> mon B),
  trail_fresh m -> (forall a, trail_fresh (f a)) -> trail_fresh (bind m f).
Proof.
  intros A B m f Hm Hf g a g' H.
  apply bind_inv in H. destruct H as [b [g1 [Hm1 Hf1]]].
  pose proof (mon_ok_incr _ _ _ Hm1) as Hle1.
  intros j ty Hin.
  destruct (Hf b g1 a g' Hf1 j ty Hin) as [Hin1 | Hge1].
  - destruct (Hm g b g1 Hm1 j ty Hin1) as [Hin0 | Hge0]; auto.
  - right. eapply Coqlib.Ple_trans; eauto.
Qed.

Lemma trail_fresh_bind_temps: forall bs, trail_fresh (bind_temps bs).
Proof.
  induction bs as [|x r IH]; simpl.
  - apply trail_fresh_ret.
  - apply trail_fresh_bind; [apply trail_fresh_gensym|].
    intros i. apply trail_fresh_bind; [exact IH|]. intros rest. apply trail_fresh_ret.
Qed.

Lemma trail_fresh_lower_args:
  forall (lower: venv -> exp -> mon (statement * expr)) rho es,
    (forall x, In x es -> trail_fresh (lower rho x)) ->
    trail_fresh (lower_args lower rho es).
Proof.
  intros lower rho es; induction es as [|x rest IH]; intros Hall; simpl.
  - apply trail_fresh_ret.
  - apply trail_fresh_bind; [apply Hall; left; reflexivity|].
    intros [s1 ex]. apply trail_fresh_bind.
    + apply IH. intros y Hy. apply Hall. right; exact Hy.
    + intros [s2 exs]. apply trail_fresh_ret.
Qed.

Lemma trail_fresh_lower_targs:
  forall (lower: venv -> exp -> mon (statement * expr)) rho es,
    (forall te, In te es -> trail_fresh (lower rho (snd te))) ->
    trail_fresh (lower_targs lower rho es).
Proof.
  intros lower rho es; induction es as [|[t x] rest IH]; intros Hall; simpl.
  - apply trail_fresh_ret.
  - apply trail_fresh_bind; [apply (Hall (t,x)); left; reflexivity|].
    intros [s1 ex]. apply trail_fresh_bind.
    + apply IH. intros te Hte. apply Hall. right; exact Hte.
    + intros [s2 exs]. apply trail_fresh_ret.
Qed.

Lemma trail_fresh_lower_brs:
  forall (lower: venv -> exp -> mon (statement * expr)) rho brs,
    (forall br rho', In br brs -> trail_fresh (lower rho' (branch_body br))) ->
    trail_fresh (lower_brs lower rho brs).
Proof.
  intros lower rho brs; induction brs as [|[[c bs] body] rest IH]; intros Hall; simpl.
  - apply trail_fresh_ret.
  - apply trail_fresh_bind; [apply trail_fresh_bind_temps|].
    intros binds. apply trail_fresh_bind.
    + apply (Hall (c,bs,body) (binds ++ rho)%list). left; reflexivity.
    + intros [sb eb]. apply trail_fresh_bind.
      * apply IH. intros br rho' Hbr. apply Hall. right; exact Hbr.
      * intros others. apply trail_fresh_ret.
Qed.

Lemma lower_exp_fresh:
  forall fenv uci uei,
    (forall t c exs, trail_fresh (uci t c exs)) ->
    (forall t se lbrs def, trail_fresh (uei t se lbrs def)) ->
    forall e rho, trail_fresh (lower_exp fenv uci uei rho e).
Proof.
  intros fenv uci uei Huci Huei e.
  induction e using exp_ind_strong; intros rho; simpl.
  - destruct (lookup_venv rho x); [apply trail_fresh_ret|apply trail_fresh_fail].
  - apply trail_fresh_bind; [apply IHe1|]. intros [s1 ex1].
    apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros i.
    apply trail_fresh_bind; [apply IHe2|]. intros [s2 ex2]. apply trail_fresh_ret.
  - destruct (fenv f); [|apply trail_fresh_fail].
    apply trail_fresh_bind.
    + apply trail_fresh_lower_args. intros x Hx. rewrite Forall_forall in H. apply H; exact Hx.
    + intros [sa exs]. apply trail_fresh_bind; [apply trail_fresh_gensym|].
      intros r. apply trail_fresh_ret.
  - apply trail_fresh_bind.
    + apply trail_fresh_lower_targs. intros te Hte. rewrite Forall_forall in H. apply H; exact Hte.
    + intros [sa exs]. apply trail_fresh_bind; [apply Huci|]. intros [sk cell]. apply trail_fresh_ret.
  - apply trail_fresh_bind; [apply IHe1|]. intros [ss scrut_e].
    apply trail_fresh_bind; [apply IHe2|]. intros [sd def_e].
    apply trail_fresh_bind.
    + apply trail_fresh_lower_brs. intros br rho' Hbr. rewrite Forall_forall in H. apply H; exact Hbr.
    + intros lbrs. apply trail_fresh_bind; [apply Huei|]. intros [sbody res_e]. apply trail_fresh_ret.
  - apply trail_fresh_fail.
  - apply trail_fresh_fail.
Qed.


Lemma bind_params_trail: forall xs g params rho g',
  mon_ok (bind_params_aux xs g) (params, rho) g' -> gen_trail g' = gen_trail g.
Proof.
  induction xs as [|[x ot] rest IH]; intros g params rho g' H; simpl in H.
  - apply ret_inv in H as [_ ->]. reflexivity.
  - apply bind_inv in H. destruct H as [xi [g1 [Hni Hrest]]].
    apply new_ident_inv in Hni as [_ ->].
    apply bind_inv in Hrest. destruct Hrest as [[p0 r0] [g2 [Hbp Hret]]].
    apply ret_inv in Hret as [_ ->].
    apply IH in Hbp. rewrite Hbp. reflexivity.
Qed.

Lemma bind_params_norepet: forall xs g params rho g',
  mon_ok (bind_params_aux xs g) (params, rho) g' -> list_norepet (map fst params).
Proof.
  induction xs as [|[x ot] rest IH]; intros g params rho g' H; simpl in H.
  - apply ret_inv in H as [Ha _]. inversion Ha; subst. constructor.
  - apply bind_inv in H. destruct H as [xi [g1 [Hni Hrest]]].
    apply new_ident_inv in Hni as [Hxi Hg1].
    apply bind_inv in Hrest. destruct Hrest as [[p0 r0] [g2 [Hbp Hret]]].
    apply ret_inv in Hret as [Hpair _].
    inversion Hpair; subst params. simpl.
    constructor.
    + intros Hin.
      destruct (bind_params_struct rest g1 p0 r0 g2 Hbp) as [_ [_ [Hrange _]]].
      destruct (Hrange _ Hin) as [Hle _].
      subst xi g1. rewrite gen_next_mk in Hle.
      unfold Coqlib.Ple in Hle. lia.
    + eapply IH; exact Hbp.
Qed.

Lemma run_ok: forall ft A (m: mon A) a g',
  run ft m = OK (a, g') -> mon_ok (m (mkgenerator ft [])) a g'.
Proof.
  intros ft A m a g' H. unfold run in H.
  destruct (m (mkgenerator ft [])) as [err|a0 g0 i] eqn:Em; [discriminate|].
  inversion H; subst. exists i; reflexivity.
Qed.

Lemma lower_fundef_spec: forall fenv ft uci uei f xs body tlab fn,
  lower_fundef ft (lower_exp fenv uci uei) (f, xs, body, tlab) = OK fn ->
  exists params rho s e g1 g2,
    mon_ok (bind_params xs (mkgenerator ft [])) (params, rho) g1 /\
    mon_ok (lower_exp fenv uci uei rho body g1) (s, e) g2 /\
    fn = mkfunction tvalp cc_default params nil (rev (gen_trail g2))
                    (Ssequence s (Sreturn (Some e))).
Proof.
  intros fenv ft uci uei f xs body tlab fn H.
  unfold lower_fundef in H.
  destruct (run ft _) as [[[[params s0] e0] final]|err] eqn:Erun; [|discriminate H].
  apply run_ok in Erun.
  apply bind_inv in Erun. destruct Erun as [[params1 rho1] [g1 [Hbp Hcont]]].
  simpl in Hcont.
  apply bind_inv in Hcont. destruct Hcont as [[s2 e2] [g2 [Hle Hret]]].
  apply ret_inv in Hret as [Hr Hfinal].
  inversion Hr; subst.
  exists params1, rho1, s2, e2, g1, g2.
  inversion H; subst fn.
  split; [exact Hbp | split; [exact Hle | reflexivity]].
Qed.

Opaque lower_fundef.

Lemma lower_fundefs_spec: forall fenv ft uci uei cf Phi defs f fid xs body tlab,
  lower_fundefs fenv ft uci uei cf Phi = OK defs ->
  fenv f = Some fid ->
  find (fun '(id, _) => String.eqb id f) cf = None ->
  lookup_fun Phi f = Some (xs, body, tlab) ->
  exists fn, In (fid, Gfun (Internal fn)) defs /\
             lower_fundef ft (lower_exp fenv uci uei) (f, xs, body, tlab) = OK fn.
Proof.
  intros fenv ft uci uei cf Phi. induction Phi as [|[[[g xs0] body0] tlab0] rest IH];
    intros defs f fid xs body tlab Hlf Hfenv Hfind Hlk; simpl in Hlf, Hlk.
  - discriminate Hlk.
  - destruct (fenv g) as [fid0|] eqn:Eg; [|discriminate Hlf].
    destruct (f =? g)%string eqn:Efg.
    + apply String.eqb_eq in Efg; subst g.
      inversion Hlk; subst xs0 body0 tlab0.
      rewrite Hfenv in Eg; inversion Eg; subst fid0.
      rewrite Hfind in Hlf.
      destruct (lower_fundef ft (lower_exp fenv uci uei) (f, xs, body, tlab))
        as [func|] eqn:Elf; [|discriminate Hlf].
      destruct (lower_fundefs fenv ft uci uei cf rest) as [gs|] eqn:Elfs;
        [|discriminate Hlf].
      simpl in Hlf. inversion Hlf; subst defs.
      exists func. split; [left; reflexivity | reflexivity].
    + (* f <> g: recurse in tail *)
      destruct (find (fun '(id, _) => String.eqb id g) cf) as [[gid genfunc]|] eqn:Efc.
      * destruct (lower_fundef ft (fun rho _ => genfunc rho) (g, xs0, body0, tlab0)) as [func|] eqn:Elf;
          [|discriminate Hlf].
        destruct (lower_fundefs fenv ft uci uei cf rest) as [gs|] eqn:Elfs;
          [|discriminate Hlf].
        simpl in Hlf. inversion Hlf; subst defs.
        destruct (IH gs f fid xs body tlab eq_refl Hfenv Hfind Hlk) as [fn [Hin Helf]].
        exists fn. split; [right; exact Hin | exact Helf].
      * destruct (lower_fundef ft (lower_exp fenv uci uei) (g, xs0, body0, tlab0)) as [func|] eqn:Elf;
          [|discriminate Hlf].
        destruct (lower_fundefs fenv ft uci uei cf rest) as [gs|] eqn:Elfs;
          [|discriminate Hlf].
        simpl in Hlf. inversion Hlf; subst defs.
        destruct (IH gs f fid xs body tlab eq_refl Hfenv Hfind Hlk) as [fn [Hin Helf]].
        exists fn. split; [right; exact Hin | exact Helf].
Qed.

Lemma bind_params_types: forall xs g params rho g',
  mon_ok (bind_params_aux xs g) (params, rho) g' ->
  map snd params = List.repeat tvalp (length xs).
Proof.
  induction xs as [|[x ot] rest IH]; intros g params rho g' H; simpl in H.
  - apply ret_inv in H as [Ha _]. inversion Ha; subst. reflexivity.
  - apply bind_inv in H. destruct H as [xi [g1 [Hni Hrest]]].
    apply new_ident_inv in Hni as [_ ->].
    apply bind_inv in Hrest. destruct Hrest as [[p0 r0] [g2 [Hbp Hret]]].
    apply ret_inv in Hret as [Hpair _]. inversion Hpair; subst params.
    simpl. f_equal. eapply IH; exact Hbp.
Qed.

Lemma lower_exp_typed:
  forall fenv uci uei,
    (forall t c exs s re g g', mon_ok (uci t c exs g) (s, re) g' -> typeof re = tvalp) ->
    (forall t se lbrs def s re g g', mon_ok (uei t se lbrs def g) (s, re) g' -> typeof re = tvalp) ->
    forall e rho s e' g g',
      mon_ok (lower_exp fenv uci uei rho e g) (s, e') g' -> typeof e' = tvalp.
Proof.
  intros fenv uci uei Huci Huei e.
  induction e as [x | x e1 e2 IHe1 IHe2 | f args | t c args
                  | t e0 brs def IHe0 IHdef | f args | e0 args IHe0];
    intros rho s e' g g' H; simpl in H.
  - destruct (lookup_venv rho x).
    + apply ret_inv in H as [Ha _]. inversion Ha; subst. reflexivity.
    + destruct H as [i Hi]; discriminate Hi.
  - apply bind_inv in H. destruct H as [[s1 ex1] [g1 [H1 Hc]]].
    apply bind_inv in Hc. destruct Hc as [i [g2 [Hg Hc2]]].
    apply bind_inv in Hc2. destruct Hc2 as [[s2 ex2] [g3 [H2 Hret]]].
    apply ret_inv in Hret as [Hr _]. inversion Hr; subst e'. eapply IHe2; exact H2.
  - destruct (fenv f).
    + apply bind_inv in H. destruct H as [[sa exs] [g1 [Ha Hc]]].
      apply bind_inv in Hc. destruct Hc as [r [g2 [Hg Hret]]].
      apply ret_inv in Hret as [Hr _]. inversion Hr; subst e'. reflexivity.
    + destruct H as [i Hi]; discriminate Hi.
  - apply bind_inv in H. destruct H as [[sa exs] [g1 [Ha Hc]]].
    apply bind_inv in Hc. destruct Hc as [[sk cell] [g2 [Hu Hret]]].
    apply ret_inv in Hret as [Hr _]. inversion Hr; subst e'. eapply Huci; exact Hu.
  - apply bind_inv in H. destruct H as [[ss scrut_e] [g1 [Hs Hc]]].
    apply bind_inv in Hc. destruct Hc as [[sd def_e] [g2 [Hd Hc2]]].
    apply bind_inv in Hc2. destruct Hc2 as [lbrs [g3 [Hb Hc3]]].
    apply bind_inv in Hc3. destruct Hc3 as [[sbody res_e] [g4 [Hu Hret]]].
    apply ret_inv in Hret as [Hr _]. inversion Hr; subst e'. eapply Huei; exact Hu.
  - destruct H as [i Hi]; discriminate Hi.
  - destruct H as [i Hi]; discriminate Hi.
Qed.

Lemma type_of_params_map: forall ps, type_of_params ps = map snd ps.
Proof. induction ps as [|[id ty] r IH]; simpl; [reflexivity|rewrite IH; reflexivity]. Qed.

Lemma build_program_fun_compiled:
  forall fenv ft uci uei cf main Phi p,
    build_program fenv ft uci uei cf main Phi = OK p ->
    list_norepet (map fst (prog_defs p)) ->
    (forall t c exs, trail_fresh (uci t c exs)) ->
    (forall t se lbrs def, trail_fresh (uei t se lbrs def)) ->
    (forall t c exs s re g g', mon_ok (uci t c exs g) (s, re) g' -> typeof re = tvalp) ->
    (forall t se lbrs def s re g g', mon_ok (uei t se lbrs def g) (s, re) g' -> typeof re = tvalp) ->
    forall f fid xs body tlab,
      fenv f = Some fid ->
      find (fun '(id, _) => String.eqb id f) cf = None ->
      lookup_fun Phi f = Some (xs, body, tlab) ->
      exists bfid fn params rho s e g0 g1 g2,
        Genv.find_symbol (Clight.globalenv p) fid = Some bfid /\
        Genv.find_funct (Clight.globalenv p) (Vptr bfid Ptrofs.zero) = Some (Internal fn) /\
        fn_params fn = params /\ fn_vars fn = [] /\ fn_return fn = tvalp /\
        type_of_function fn = ty_fn_n (length xs) /\
        list_norepet (var_names (fn_params fn)) /\
        list_disjoint (var_names (fn_params fn)) (var_names (fn_temps fn)) /\
        fn_body fn = Ssequence s (Sreturn (Some e)) /\
        mon_ok (bind_params xs g0) (params, rho) g1 /\
        mon_ok (lower_exp fenv uci uei rho body g1) (s, e) g2 /\
        typeof e = tvalp.
Proof.
  intros fenv ft uci uei cf main Phi p Hok Hnr Hucifr Hueifr Hucity Hueity
         f fid xs body tlab Hfenv Hfind Hlk.
  destruct (build_program_defs _ _ _ _ _ _ _ _ Hok) as [defs [Hlfs [Hpdefs _]]].
  destruct (lower_fundefs_spec _ _ _ _ _ _ _ _ _ _ _ _ Hlfs Hfenv Hfind Hlk) as [fn [Hin Helf]].
  assert (Hin': In (fid, Gfun (Internal fn)) (prog_defs p)) by (rewrite Hpdefs; right; exact Hin).
  destruct (find_funct_of_In p fid (Internal fn) Hnr Hin') as [bfid [Hsym Hfunct]].
  destruct (lower_fundef_spec _ _ _ _ _ _ _ _ _ Helf)
    as [params [rho [s [e [g1 [g2 [Hbpm [Hlem Hfn]]]]]]]].
  exists bfid, fn, params, rho, s, e, (mkgenerator ft []), g1, g2.
  pose proof (bind_params_norepet xs (mkgenerator ft []) params rho g1 Hbpm) as Hnorep.
  pose proof (bind_params_trail xs (mkgenerator ft []) params rho g1 Hbpm) as Htr.
  pose proof (bind_params_types xs (mkgenerator ft []) params rho g1 Hbpm) as Htypes.
  pose proof (bind_params_struct xs (mkgenerator ft []) params rho g1 Hbpm) as [_ [_ [Hrange _]]].
  assert (Hg1nil: gen_trail g1 = []) by (rewrite Htr; reflexivity).
  split; [exact Hsym|].
  split; [exact Hfunct|].
  split; [rewrite Hfn; reflexivity|].
  split; [rewrite Hfn; reflexivity|].
  split; [rewrite Hfn; reflexivity|].
  split; [rewrite Hfn; unfold type_of_function, ty_fn_n;
          cbn [fn_params fn_return fn_callconv]; rewrite type_of_params_map, Htypes; reflexivity|].
  split; [rewrite Hfn; simpl; unfold var_names; exact Hnorep|].
  split.
  { rewrite Hfn; simpl; unfold var_names.
    intros x y Hx Hy.
    destruct (Hrange x Hx) as [_ Hxlt].
    rewrite map_rev in Hy. rewrite <- in_rev in Hy.
    apply in_map_iff in Hy. destruct Hy as [[y' ty] [Hy' Hyin]]. simpl in Hy'; subst y'.
    pose proof (lower_exp_fresh fenv uci uei Hucifr Hueifr body rho g1 (s,e) g2 Hlem y ty Hyin)
      as Hfr.
    rewrite Hg1nil in Hfr. destruct Hfr as [[]|Hyge].
    intros Heq; subst y. unfold Coqlib.Ple, Coqlib.Plt in *; lia. }
  split; [rewrite Hfn; reflexivity|].
  split; [exact Hbpm|].
  split; [exact Hlem|].
  eapply lower_exp_typed; eauto.
Qed.
