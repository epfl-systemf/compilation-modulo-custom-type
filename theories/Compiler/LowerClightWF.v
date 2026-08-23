From Stdlib Require Import String ZArith List Lia.
Import ListNotations.

From Source Require Import Calculus.
From compcert Require Import Coqlib Maps Integers Values Memory AST Ctypes Cop.
From compcert Require Import Clight ClightBigstep Events Globalenvs Errors.
From Compiler Require Import LowerClight.

Module S := Calculus.

Definition build_program_ex
  (fenv: var -> option (ident * nat)) (ft: positive)
  (uci: typename -> cname -> constr_impl) (uei: typename -> elim_impl)
  (uti: thunk_impl) (uai: apply_impl)
  (cf: list (var * custom_impl))
  (extra: list (ident * globdef Clight.fundef type))
  (main: ident) (Phi: fundefs): res Clight.program :=
  do defs <- lower_fundefs fenv ft uci uei uti uai cf Phi;
  let alldefs := malloc_def :: extra ++ defs in
  Ctypes.make_program [] alldefs (map fst alldefs) main.

Lemma build_program_ex_is_build_program:
  forall fenv ft uci uei uti uai cf main Phi,
    build_program_ex fenv ft uci uei uti uai cf [] main Phi
    = build_program fenv ft uci uei uti uai cf main Phi.
Proof. reflexivity. Qed.

Lemma build_program_ex_defs:
  forall fenv ft uci uei uti uai cf extra main Phi p,
    build_program_ex fenv ft uci uei uti uai cf extra main Phi = OK p ->
    exists defs,
      lower_fundefs fenv ft uci uei uti uai cf Phi = OK defs /\
        prog_defs p = malloc_def :: extra ++ defs /\
        prog_main p = main.
Proof.
  intros fenv ft uci uei uti uai cf extra main Phi p H.
  unfold build_program_ex in H.
  destruct (lower_fundefs fenv ft uci uei uti uai cf Phi) as [defs|e] eqn:E; simpl in H; [|discriminate].
  exists defs. split; [reflexivity|].
  unfold Ctypes.make_program in H.
  change (build_composite_env (@nil composite_definition))
    with (@OK composite_env (Maps.PTree.empty composite)) in H.
  cbn in H. inversion H; subst p. split; reflexivity.
Qed.

Lemma build_program_defs:
  forall fenv ft uci uei uti uai cf main Phi p,
    build_program fenv ft uci uei uti uai cf main Phi = OK p ->
    exists defs,
      lower_fundefs fenv ft uci uei uti uai cf Phi = OK defs /\
        prog_defs p = malloc_def :: defs /\
        prog_main p = main.
Proof.
  intros fenv ft uci uei uti uai cf main Phi p H.
  unfold build_program in H.
  destruct (lower_fundefs fenv ft uci uei uti uai cf Phi) as [defs|e] eqn:E; simpl in H; [|discriminate].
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
  forall fenv ft uci uei uti uai cf main Phi p,
    build_program fenv ft uci uei uti uai cf main Phi = OK p ->
    list_norepet (map fst (prog_defs p)) ->
    exists b, Genv.find_symbol (Clight.globalenv p) _malloc = Some b /\
           Genv.find_funct (Clight.globalenv p) (Vptr b Ptrofs.zero) =
             Some (Ctypes.External EF_malloc [tulong] tvoidptr cc_default).
Proof.
  intros fenv ft uci uei uti uai cf main Phi p Hbp Hnr.
  destruct (build_program_defs _ _ _ _ _ _ _ _ _ _ Hbp) as [defs [_ [Hdefs _]]].
  apply (find_funct_of_In p _malloc
           (Ctypes.External EF_malloc [tulong] tvoidptr cc_default) Hnr).
  rewrite Hdefs. left. unfold malloc_def. reflexivity.
Qed.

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
  forall fenv uci uei uti uai,
    (forall t c exs, trail_fresh (uci t c exs)) ->
    (forall t se lbrs def, trail_fresh (uei t se lbrs def)) ->
    (forall f exs, trail_fresh (uti f exs)) ->
    (forall k exs, trail_fresh (uai k exs)) ->
    forall e rho, trail_fresh (lower_exp fenv uci uei uti uai rho e).
Proof.
  intros fenv uci uei uti uai Huci Huei Huti Huai e.
  induction e using exp_ind_strong; intros rho; simpl.
  - destruct (lookup_venv rho x); [apply trail_fresh_ret|apply trail_fresh_fail].
  - apply trail_fresh_bind; [apply IHe1|]. intros [s1 ex1].
    apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros i.
    apply trail_fresh_bind; [apply IHe2|]. intros [s2 ex2]. apply trail_fresh_ret.
  - destruct (fenv f) as [[fid n]|]; [|apply trail_fresh_fail].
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
  - apply trail_fresh_bind.
    + apply trail_fresh_lower_args. intros x Hx. rewrite Forall_forall in H. apply H; exact Hx.
    + intros [sa exs]. apply trail_fresh_bind; [apply Huti|].
      intros [st te]. apply trail_fresh_ret.
  - apply trail_fresh_bind; [apply IHe|]. intros [sf k].
    apply trail_fresh_bind.
    + apply trail_fresh_lower_args. intros x Hx. rewrite Forall_forall in H. apply H; exact Hx.
    + intros [sa exs]. apply trail_fresh_bind; [apply Huai|].
      intros [sp pe]. apply trail_fresh_ret.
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

Lemma lower_fundef_spec: forall fenv ft uci uei uti uai f xs body tlab fn,
    lower_fundef ft (lower_exp fenv uci uei uti uai) (f, xs, body, tlab) = OK fn ->
    exists params rho s e g1 g2,
      mon_ok (bind_params xs (mkgenerator ft [])) (params, rho) g1 /\
        mon_ok (lower_exp fenv uci uei uti uai rho body g1) (s, e) g2 /\
        fn = mkfunction tvalp cc_default params nil (rev (gen_trail g2))
               (Ssequence s (Sreturn (Some e))).
Proof.
  intros fenv ft uci uei uti uai f xs body tlab fn H.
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

Lemma lower_fundefs_spec: forall fenv ft uci uei uti uai cf Phi defs f fid n xs body tlab,
    lower_fundefs fenv ft uci uei uti uai cf Phi = OK defs ->
    fenv f = Some (fid, n) ->
    find (fun '(id, _) => String.eqb id f) cf = None ->
    lookup_fun Phi f = Some (xs, body, tlab) ->
    exists fn, In (fid, Gfun (Internal fn)) defs /\
                 lower_fundef ft (lower_exp fenv uci uei uti uai) (f, xs, body, tlab) = OK fn.
Proof.
  intros fenv ft uci uei uti uai cf Phi. induction Phi as [|[[[g xs0] body0] tlab0] rest IH];
    intros defs f fid n xs body tlab Hlf Hfenv Hfind Hlk; simpl in Hlf, Hlk.
  - discriminate Hlk.
  - destruct (fenv g) as [[fid0 n0]|] eqn:Eg; [|discriminate Hlf].
    destruct (f =? g)%string eqn:Efg.
    + apply String.eqb_eq in Efg; subst g.
      inversion Hlk; subst xs0 body0 tlab0.
      rewrite Hfenv in Eg; inversion Eg; subst fid0 n0.
      rewrite Hfind in Hlf.
      destruct (lower_fundef ft (lower_exp fenv uci uei uti uai) (f, xs, body, tlab))
        as [func|] eqn:Elf; [|discriminate Hlf].
      destruct (lower_fundefs fenv ft uci uei uti uai cf rest) as [gs|] eqn:Elfs;
        [|discriminate Hlf].
      simpl in Hlf. inversion Hlf; subst defs.
      exists func. split; [left; reflexivity | reflexivity].
    + destruct (find (fun '(id, _) => String.eqb id g) cf) as [[gid genfunc]|] eqn:Efc.
      * destruct (lower_fundef ft (fun rho _ => genfunc rho) (g, xs0, body0, tlab0)) as [func|] eqn:Elf;
          [|discriminate Hlf].
        destruct (lower_fundefs fenv ft uci uei uti uai cf rest) as [gs|] eqn:Elfs;
          [|discriminate Hlf].
        simpl in Hlf. inversion Hlf; subst defs.
        destruct (IH gs f fid n xs body tlab eq_refl Hfenv Hfind Hlk) as [fn [Hin Helf]].
        exists fn. split; [right; exact Hin | exact Helf].
      * destruct (lower_fundef ft (lower_exp fenv uci uei uti uai) (g, xs0, body0, tlab0)) as [func|] eqn:Elf;
          [|discriminate Hlf].
        destruct (lower_fundefs fenv ft uci uei uti uai cf rest) as [gs|] eqn:Elfs;
          [|discriminate Hlf].
        simpl in Hlf. inversion Hlf; subst defs.
        destruct (IH gs f fid n xs body tlab eq_refl Hfenv Hfind Hlk) as [fn [Hin Helf]].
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
  forall fenv uci uei uti uai,
    (forall t c exs s re g g', mon_ok (uci t c exs g) (s, re) g' -> typeof re = tvalp) ->
    (forall t se lbrs def s re g g', mon_ok (uei t se lbrs def g) (s, re) g' -> typeof re = tvalp) ->
    (forall f exs s re g g', mon_ok (uti f exs g) (s, re) g' -> typeof re = tvalp) ->
    (forall k exs s re g g', mon_ok (uai k exs g) (s, re) g' -> typeof re = tvalp) ->
    forall e rho s e' g g',
      mon_ok (lower_exp fenv uci uei uti uai rho e g) (s, e') g' -> typeof e' = tvalp.
Proof.
  intros fenv uci uei uti uai Huci Huei Huti Huai e.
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
  - destruct (fenv f) as [[fid n]|].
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
  - apply bind_inv in H. destruct H as [[sa exs] [g1 [Ha Hc]]].
    apply bind_inv in Hc. destruct Hc as [[st te] [g2 [Hu Hret]]].
    apply ret_inv in Hret as [Hr _]. inversion Hr; subst e'. eapply Huti; exact Hu.
  - apply bind_inv in H. destruct H as [[sf k] [g1 [Hk Hc]]].
    apply bind_inv in Hc. destruct Hc as [[sa exs] [g2 [Ha Hc2]]].
    apply bind_inv in Hc2. destruct Hc2 as [[sp pe] [g3 [Hu Hret]]].
    apply ret_inv in Hret as [Hr _]. inversion Hr; subst e'. eapply Huai; exact Hu.
Qed.

Lemma type_of_params_map: forall ps, type_of_params ps = map snd ps.
Proof. induction ps as [|[id ty] r IH]; simpl; [reflexivity|rewrite IH; reflexivity]. Qed.

Lemma build_program_ex_fun_compiled:
  forall fenv ft uci uei uti uai cf extra main Phi p,
    build_program_ex fenv ft uci uei uti uai cf extra main Phi = OK p ->
    list_norepet (map fst (prog_defs p)) ->
    (forall t c exs, trail_fresh (uci t c exs)) ->
    (forall t se lbrs def, trail_fresh (uei t se lbrs def)) ->
    (forall t c exs s re g g', mon_ok (uci t c exs g) (s, re) g' -> typeof re = tvalp) ->
    (forall t se lbrs def s re g g', mon_ok (uei t se lbrs def g) (s, re) g' -> typeof re = tvalp) ->
    (forall f exs, trail_fresh (uti f exs)) ->
    (forall k exs, trail_fresh (uai k exs)) ->
    (forall f exs s re g g', mon_ok (uti f exs g) (s, re) g' -> typeof re = tvalp) ->
    (forall k exs s re g g', mon_ok (uai k exs g) (s, re) g' -> typeof re = tvalp) ->
    forall f fid n xs body tlab,
      fenv f = Some (fid, n) ->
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
          mon_ok (lower_exp fenv uci uei uti uai rho body g1) (s, e) g2 /\
          typeof e = tvalp.
Proof.
  intros fenv ft uci uei uti uai cf extra main Phi p Hok Hnr Hucifr Hueifr Hucity Hueity
    Hutifr Huaifr Hutity Huaity f fid n xs body tlab Hfenv Hfind Hlk.
  destruct (build_program_ex_defs _ _ _ _ _ _ _ _ _ _ _ Hok) as [defs [Hlfs [Hpdefs _]]].
  destruct (lower_fundefs_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hlfs Hfenv Hfind Hlk) as [fn [Hin Helf]].
  assert (Hin': In (fid, Gfun (Internal fn)) (prog_defs p))
    by (rewrite Hpdefs; right; apply in_or_app; right; exact Hin).
  destruct (find_funct_of_In p fid (Internal fn) Hnr Hin') as [bfid [Hsym Hfunct]].
  destruct (lower_fundef_spec _ _ _ _ _ _ _ _ _ _ _ Helf)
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
    pose proof (lower_exp_fresh fenv uci uei uti uai Hucifr Hueifr Hutifr Huaifr body rho g1 (s,e) g2 Hlem y ty Hyin)
      as Hfr.
    rewrite Hg1nil in Hfr. destruct Hfr as [[]|Hyge].
    intros Heq; subst y. unfold Coqlib.Ple, Coqlib.Plt in *; lia. }
  split; [rewrite Hfn; reflexivity|].
  split; [exact Hbpm|].
  split; [exact Hlem|].
  eapply lower_exp_typed; eauto.
Qed.

Lemma build_program_fun_compiled:
  forall fenv ft uci uei uti uai cf main Phi p,
    build_program fenv ft uci uei uti uai cf main Phi = OK p ->
    list_norepet (map fst (prog_defs p)) ->
    (forall t c exs, trail_fresh (uci t c exs)) ->
    (forall t se lbrs def, trail_fresh (uei t se lbrs def)) ->
    (forall t c exs s re g g', mon_ok (uci t c exs g) (s, re) g' -> typeof re = tvalp) ->
    (forall t se lbrs def s re g g', mon_ok (uei t se lbrs def g) (s, re) g' -> typeof re = tvalp) ->
    (forall f exs, trail_fresh (uti f exs)) ->
    (forall k exs, trail_fresh (uai k exs)) ->
    (forall f exs s re g g', mon_ok (uti f exs g) (s, re) g' -> typeof re = tvalp) ->
    (forall k exs s re g g', mon_ok (uai k exs g) (s, re) g' -> typeof re = tvalp) ->
    forall f fid n xs body tlab,
      fenv f = Some (fid, n) ->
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
          mon_ok (lower_exp fenv uci uei uti uai rho body g1) (s, e) g2 /\
          typeof e = tvalp.
Proof.
  intros fenv ft uci uei uti uai cf main Phi p Hok.
  rewrite <- build_program_ex_is_build_program in Hok.
  exact (build_program_ex_fun_compiled fenv ft uci uei uti uai cf [] main Phi p Hok).
Qed.
