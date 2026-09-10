From Stdlib Require Import String Ascii List Bool ZArith Lia Permutation Sorted.
Import ListNotations.
Open Scope string_scope.

From compcert Require Import Integers AST Ctypes Cop Clight Memory Values.
From compcert Require Import Errors.
From compcert Require Import Ctypes.
From compcert Require Import Globalenvs Coqlib Maps Events ClightBigstep.

From Source Require Import Calculus.
From Demo Require SortProgram.
From Demo Require SortProof.
From Demo Require Import Char_Le.
From Compiler Require Import LowerClight LowerClightCorrect LowerClightWF.

From Compiler Require LowerClightDefault LowerClightChar LowerClightArray.

Module SP := SortProgram.

Lemma index_in_bound : forall cs c k, index_in cs c = Some k -> (k < length cs)%nat.
Proof.
  induction cs as [|[c' ats] rest IH]; intros c k H; simpl in *.
  - discriminate.
  - destruct (String.eqb c c') eqn:E.
    + inversion H; subst. lia.
    + destruct (index_in rest c) as [m|] eqn:Em; [|discriminate].
      inversion H; subst. apply IH in Em. lia.
Qed.

Lemma fresh_tag_aux_bound : forall reg t c acc n,
  fresh_tag_aux reg t c acc = Some n -> (n < acc + num_constructors reg)%nat.
Proof.
  induction reg as [|[t' cs] rest IH]; intros t c acc n H; simpl in *.
  - discriminate.
  - destruct (String.eqb t t') eqn:E.
    + destruct (index_in cs c) as [k|] eqn:Ei; [|discriminate].
      inversion H; subst. apply index_in_bound in Ei. lia.
    + apply IH in H. lia.
Qed.

Lemma tag_bound : forall reg t c, (tag reg t c <= num_constructors reg)%nat.
Proof.
  intros. unfold tag. destruct (fresh_tag_aux reg t c 0) eqn:E.
  - apply fresh_tag_aux_bound in E. lia.
  - lia.
Qed.

Lemma lookup_type_In : forall reg t cs y,
  lookup_type reg t = Some cs -> In y cs -> In y (flat_map snd reg).
Proof.
  induction reg as [|[t' cs'] rest IH]; intros t cs y Hlt Hin; simpl in *.
  - discriminate.
  - destruct (String.eqb t t') eqn:E.
    + inversion Hlt; subst. apply in_or_app; left; exact Hin.
    + apply in_or_app; right; eapply IH; eauto.
Qed.

Lemma tags_lt : forall t c, (Z.of_nat (tag SP.reg t c) < Int64.modulus)%Z.
Proof.
  intros. pose proof (tag_bound SP.reg t c) as H.
  assert (Z.of_nat (tag SP.reg t c) <= Z.of_nat (num_constructors SP.reg))%Z by lia.
  assert (Z.of_nat (num_constructors SP.reg) < Int64.modulus)%Z by (vm_compute; reflexivity).
  lia.
Qed.

Lemma constrs_small : forall t c ats,
  has_constructor SP.reg t c ats -> (Z.of_nat (length ats) <= Int.max_signed)%Z.
Proof.
  intros t c ats [cs [Hlt Hin]].
  pose proof (lookup_type_In _ _ _ _ Hlt Hin) as Hf. vm_compute in Hf.
  repeat (destruct Hf as [Hf|Hf]); try contradiction;
    inversion Hf; subst; vm_compute; discriminate.
Qed.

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
    | match goal with |- NoDup _ => vm_compute; repeat constructor; simpl; intuition discriminate end
    | match goal with |- (_ <= _)%Z => vm_compute; discriminate end
    | solve_miss ].

Lemma Phi_wf : forall f xs body tlab,
  lookup_fun SP.program f = Some (xs, body, tlab) -> exp_wf SP.reg body.
Proof.
  intros f xs body tlab Hl.
  destruct (f =? "not") eqn:E1; [apply String.eqb_eq in E1; subst f; vm_compute in Hl; inversion Hl; subst; solve_wf | ].
  destruct (f =? "beq") eqn:E2; [apply String.eqb_eq in E2; subst f; vm_compute in Hl; inversion Hl; subst; solve_wf | ].
  destruct (f =? "char_le") eqn:E3; [apply String.eqb_eq in E3; subst f; vm_compute in Hl; inversion Hl; subst; solve_wf | ].
  destruct (f =? "insert") eqn:E4; [apply String.eqb_eq in E4; subst f; vm_compute in Hl; inversion Hl; subst; solve_wf | ].
  destruct (f =? "sort") eqn:E5; [apply String.eqb_eq in E5; subst f; vm_compute in Hl; inversion Hl; subst; solve_wf | ].
  destruct (f =? "print") eqn:E6; [apply String.eqb_eq in E6; subst f; vm_compute in Hl; inversion Hl; subst; solve_wf | ].
  destruct (f =? "main") eqn:E7; [apply String.eqb_eq in E7; subst f; vm_compute in Hl; inversion Hl; subst; solve_wf | ].
  simpl in Hl; rewrite E1, E2, E3, E4, E5, E6, E7 in Hl; discriminate Hl.
Qed.

Ltac solve_mon_ok :=
  match goal with
  | |- mon_ok ?r ?a ?g =>
    let rv := eval vm_compute in r in
    match rv with Res ?a0 ?g0 ?i => unify a a0; unify g g0; exists i; vm_compute; reflexivity end
  end.

Inductive bk := KDef | KArr.

Module Default.
  #[local] Definition Φ := SP.program.

  Lemma Hptr64: Archi.ptr64 = true.
  Proof. reflexivity. Qed.

  Definition backend := bk.
  Definition kdef: backend := KDef.
  Definition vbackend: S.value -> backend := fun _ => KDef.
  Definition world_inv: (block -> option backend) -> mem -> Prop := fun _ _ => True.
  Lemma world_inv_stable: forall W m W' m',
      world_inv W m -> LowerClightCorrect.wle backend W m W' m' -> world_inv W' m'.
  Proof. intros; exact I. Qed.
  Lemma vbackend_kdef: forall t c vs, vbackend (S.VConstr t c vs) = kdef.
  Proof. reflexivity. Qed.
  Lemma vbackend_kdef_clos: forall f vs, vbackend (S.VClos f vs) = kdef.
  Proof. reflexivity. Qed.
  Lemma backend_dec: forall k1 k2: backend, {k1 = k2} + {k1 <> k2}.
  Proof. decide equality. Qed.
  Notation world := (block -> option backend).

  Definition uei_top := LowerClightDefault.uei SP.reg.
  Lemma uei_top_boxed: forall t, uei_top t = LowerClightDefault.uei SP.reg t.
  Proof. reflexivity. Qed.

  Definition inv_top := LowerClightDefault.boxed_inv SP.reg backend kdef.
  Lemma inv_top_boxed: forall (W: world) m v x,
      LowerClightDefault.boxed_inv SP.reg backend kdef W m v x -> inv_top W m v x.
  Proof. intros. exact H. Qed.

  #[local] Definition fenv := fun s =>
                if s =? "not" then Some (20%positive, 1%nat)
                else if s =? "beq" then Some (21%positive, 2%nat)
                else if s =? "char_le" then Some (22%positive, 2%nat)
                else if s =? "insert" then Some (23%positive, 2%nat)
                else if s =? "sort" then Some (24%positive, 1%nat)
                else if s =? "print" then Some (25%positive, 1%nat)
                else if s =? "main" then Some (26%positive, 0%nat)
                else None.

  #[local] Definition prog: res Clight.program :=
    build_program fenv 100%positive
      (LowerClightDefault.uci SP.reg)
      uei_top
      (LowerClightDefault.uti fenv)
      (LowerClightDefault.uai Φ)
      []
      26%positive Φ.

  Example prog_ok: match prog with OK _ => true | Error _ => false end = true.
  Proof. reflexivity. Qed.

  Definition cprog : Clight.program :=
    ltac:(let v := eval vm_compute in prog in
          match v with OK ?p => exact p | _ => fail 1 "prog did not compile" end).
  Definition ge : genv := Clight.globalenv cprog.

  Definition name_table : list (ident * string) :=
    Eval vm_compute in
      ((_malloc, "malloc")
       :: fold_right
            (fun fd acc =>
               let '(f, _, _, _) := fd in
               match fenv f with Some (i, _) => (i, f) :: acc | None => acc end)
            [] Φ).

  Lemma malloc_link :
    exists b, Genv.find_symbol ge _malloc = Some b /\
      Genv.find_funct ge (Vptr b Ptrofs.zero) =
        Some (Ctypes.External EF_malloc [tulong] tvoidptr cc_default).
  Proof. eexists; split; vm_compute; reflexivity. Qed.

  #[local] Definition custom_funs: list (var * custom_impl) := [].

  Lemma fenv_arity: forall f fid n xs body tlab,
      fenv f = Some (fid, n) ->
      lookup_fun SP.program f = Some (xs, body, tlab) ->
      n = Datatypes.length xs.
  Proof.
    intros f fid n xs body tlab Hf Hl.
    unfold fenv in Hf.
    repeat match goal with
           | H : (if (?x =? ?y)%string then _ else _) = Some _ |- _ =>
               let E := fresh "E" in
               destruct ((x =? y)%string) eqn:E;
               [ apply String.eqb_eq in E; subst;
                 vm_compute in H, Hl; inversion H; inversion Hl; reflexivity
               | clear E ]
           end.
    discriminate Hf.
  Qed.

  Lemma fun_compiled: forall f fid n xs body tlab,
    fenv f = Some (fid, n) ->
    find (fun '(id, _) => String.eqb id f) custom_funs = None ->
    lookup_fun SP.program f = Some (xs, body, tlab) ->
    exists bfid fn params rho s e g0 g1 g2,
      Genv.find_symbol ge fid = Some bfid /\
      Genv.find_funct ge (Vptr bfid Ptrofs.zero) = Some (Internal fn) /\
      fn_params fn = params /\ fn_vars fn = [] /\ fn_return fn = tvalp /\
      type_of_function fn = ty_fn_n (length xs) /\
      list_norepet (var_names (fn_params fn)) /\
      list_disjoint (var_names (fn_params fn)) (var_names (fn_temps fn)) /\
      fn_body fn = Ssequence s (Sreturn (Some e)) /\
      mon_ok (bind_params xs g0) (params, rho) g1 /\
      mon_ok (lower_exp fenv (LowerClightDefault.uci SP.reg) (LowerClightDefault.uei SP.reg) (LowerClightDefault.uti fenv) (LowerClightDefault.uai Φ) rho body g1) (s, e) g2 /\
      typeof e = tvalp.
  Proof.
    intros f fid n xs body tlab Hf Hfind Hl.
    eapply build_program_fun_compiled with (ft := 100%positive) (main := 26%positive);
      eauto using LowerClightDefault.uci_fresh, LowerClightDefault.uei_fresh,
                  LowerClightDefault.uti_fresh, LowerClightDefault.uai_fresh.
    - vm_compute; reflexivity.
    - vm_compute; repeat constructor; simpl; intuition congruence.
    - apply LowerClightDefault.uci_typeof.
    - apply LowerClightDefault.uei_typeof.
    - apply LowerClightDefault.uti_typeof.
    - apply LowerClightDefault.uai_typeof.
  Qed.

  Lemma forward_sim_funcall_custom:
    forall f fid n fd xs body tlab vs v (W: world) m vals,
      S.lookup_fun SP.program f = Some (xs, body, tlab) ->
      find (fun '(id, _) => String.eqb id f) custom_funs = Some (f, fd) ->
      fenv f = Some (fid, n) ->
      Datatypes.length xs = Datatypes.length vs ->
      S.eval SP.reg (fun _ _ _ => True) (fun _ _ => True) SP.program (S.extend_env_list S.ENil (map fst xs) vs) body v ->
      Forall (S.wf_value SP.reg) vs ->
      Forall2 (LowerClightCorrect.val_rel SP.reg fenv ge uei_top (LowerClightDefault.uai Φ)
                 backend vbackend inv_top W m) vs vals ->
      LowerClightDefault.wfW backend world_inv W m ->
      exists (W': world) m' vres,
        has_call ge fid (ty_fn_n (Datatypes.length xs)) vals m m' vres /\
          LowerClightCorrect.wpres SP.reg fenv ge uei_top (LowerClightDefault.uai Φ)
            backend vbackend inv_top W m W' m' /\
          LowerClightDefault.wfW backend world_inv W' m' /\
          LowerClightCorrect.val_rel SP.reg fenv ge uei_top (LowerClightDefault.uai Φ)
            backend vbackend inv_top W' m' v vres.
  Proof. intros. inv H0. Qed.
    
  Definition alloc_ok: typename -> cname -> list value -> Prop := fun _ _ _ => True.

  Lemma funs_small: forall f xs body tlab,
      lookup_fun SP.program f = Some (xs, body, tlab) ->
      (Z.of_nat (Datatypes.length xs) + 1 <= Int.max_signed)%Z.
  Proof.
    intros f xs body tlab Hl.
    pose proof (LowerClightDefault.lookup_fun_max_arity SP.program f xs body tlab Hl) as H.
    assert (Hpm: (Z.of_nat (prog_max_arity SP.program) <= 2147483646)%Z)
      by (vm_compute; discriminate).
    assert (Int.max_signed = 2147483647%Z) by reflexivity. lia.
  Qed.

  Lemma fenv_symbol: forall f fid n xs body tlab,
      fenv f = Some (fid, n) ->
      lookup_fun SP.program f = Some (xs, body, tlab) ->
      exists bf, Genv.find_symbol ge fid = Some bf.
  Proof.
    intros f fid n xs body tlab Hf Hl.
    unfold fenv in Hf.
    repeat match goal with
           | H : (if (?x =? ?y)%string then _ else _) = Some _ |- _ =>
               let E := fresh "E" in
               destruct ((x =? y)%string) eqn:E;
               [ inversion H; subst; eexists; vm_compute; reflexivity | clear E ]
           end.
    discriminate Hf.
  Qed.

  Definition forward_sim_sort_default :=
    LowerClightDefault.forward_sim_default SP.reg fenv SP.program ge Hptr64
      backend kdef vbackend world_inv world_inv_stable uei_top inv_top malloc_link tags_lt constrs_small funs_small
      custom_funs alloc_ok (fun _ _ => True) uei_top_boxed vbackend_kdef vbackend_kdef_clos inv_top_boxed
      fenv_arity fenv_symbol fun_compiled forward_sim_funcall_custom Phi_wf.

  Lemma init_mem_exists: exists m0, Genv.init_mem cprog = Some m0.
  Proof.
    apply Genv.init_mem_exists.
    intros id v Hin. vm_compute in Hin.
    repeat (destruct Hin as [Hbad|Hin]; [discriminate Hbad|]). contradiction.
  Qed.

  Theorem main_correct:
    exists m0 W' m' x,
      Genv.init_mem cprog = Some m0 /\
      Permutation SortProof.main_input (SortProof.sort_m SortProof.main_input) /\
      Sorted SortProof.le_rel (SortProof.sort_m SortProof.main_input) /\
      LowerClightCorrect.has_call ge 26%positive (ty_fn_n 0) [] m0 m' x /\
      LowerClightCorrect.val_rel SP.reg fenv ge uei_top (LowerClightDefault.uai Φ)
        backend vbackend inv_top W' m'
        (SortProof.l2v (SortProof.sort_m SortProof.main_input)) x.
  Proof.
    destruct init_mem_exists as [m0 Hm0].
    destruct (LowerClightDefault.forward_sim_call_default SP.reg fenv SP.program ge Hptr64
                backend kdef vbackend world_inv world_inv_stable uei_top inv_top malloc_link tags_lt constrs_small funs_small
                custom_funs alloc_ok (fun _ _ => True) uei_top_boxed vbackend_kdef vbackend_kdef_clos inv_top_boxed
                fenv_arity fenv_symbol fun_compiled forward_sim_funcall_custom Phi_wf
                "main"%string [] _ None [] _ (fun _ => None) m0 []
                26%positive 0%nat
                ltac:(reflexivity)
                (proj1 SortProof.main_sorted)
                (Forall_nil _) eq_refl (Forall2_nil _)
                ltac:(split; [intros b0 Hb0; congruence | exact I])
                ltac:(reflexivity))
      as (W' & m' & vres & Hcall & Hwpres & Hwf' & Hvr).
    exists m0, W', m', vres.
    split; [exact Hm0|].
    split; [apply SortProof.sort_perm|].
    split; [apply SortProof.sort_sorted|].
    split; [exact Hcall | exact Hvr].
  Qed.

End Default.

Module Char.
  #[local] Definition Φ := SP.program.

  Lemma Hptr64: Archi.ptr64 = true.
  Proof. reflexivity. Qed.

  Definition backend := bk.
  Definition kdef: backend := KDef.
  Definition vbackend: S.value -> backend := fun _ => KDef.
  Definition world_inv: (block -> option backend) -> mem -> Prop := fun _ _ => True.
  Lemma world_inv_stable: forall W m W' m',
      world_inv W m -> LowerClightCorrect.wle backend W m W' m' -> world_inv W' m'.
  Proof. intros; exact I. Qed.
  Lemma vbackend_kdef: forall t c vs, vbackend (S.VConstr t c vs) = kdef.
  Proof. reflexivity. Qed.
  Lemma vbackend_kdef_clos: forall f vs, vbackend (S.VClos f vs) = kdef.
  Proof. reflexivity. Qed.
  Lemma backend_dec: forall k1 k2: backend, {k1 = k2} + {k1 <> k2}.
  Proof. decide equality. Qed.
  Notation world := (block -> option backend).

  Definition inner_uci := LowerClightDefault.uci SP.reg.
  Definition inner_uei := LowerClightDefault.uei SP.reg.
  Definition inner_inv := LowerClightDefault.boxed_inv SP.reg backend kdef.

  Definition uei_top := LowerClightChar.cuei SP.reg inner_uei.
  Lemma uei_top_bool: uei_top "Bool" = LowerClightChar.cuei SP.reg inner_uei "Bool".
  Proof. reflexivity. Qed.
  Lemma uei_top_char: uei_top "Char" = LowerClightChar.cuei SP.reg inner_uei "Char".
  Proof. reflexivity. Qed.
  Lemma uei_top_default: forall t, t <> "Bool" -> t <> "Char" ->
      uei_top t = inner_uei t.
  Proof.
    intros t Hb Hc. unfold uei_top, LowerClightChar.cuei.
    destruct (String.eqb t "Char") eqn:E1;
      [apply String.eqb_eq in E1; contradiction|].
    destruct (String.eqb t "Bool") eqn:E2;
      [apply String.eqb_eq in E2; contradiction|].
    reflexivity.
  Qed.

  Definition inv_top (W: world) (m: mem) (v: value) (x: val): Prop :=
    match v with
    | VConstr t _ _ =>
        if String.eqb t "Bool" then x = Vlong (Int64.repr (LowerClightChar.boolval v))
        else if String.eqb t "Char" then x = Vlong (Int64.repr (LowerClightChar.charval v))
        else inner_inv W m v x
    | _ => False
    end.

  Lemma inv_top_bool: forall (W: world) m c vs x,
      inv_top W m (VConstr "Bool" c vs) x
      <-> x = Vlong (Int64.repr (LowerClightChar.boolval (VConstr "Bool" c vs))).
  Proof. intros. simpl. tauto. Qed.

  Lemma inv_top_char: forall (W: world) m c vs x,
      inv_top W m (VConstr "Char" c vs) x
      <-> x = Vlong (Int64.repr (LowerClightChar.charval (VConstr "Char" c vs))).
  Proof. intros. simpl. tauto. Qed.

  Lemma inv_top_list: forall (W: world) m c vs x,
      inv_top W m (VConstr "List" c vs) x <-> inner_inv W m (VConstr "List" c vs) x.
  Proof. intros. simpl. tauto. Qed.

  Lemma inv_top_default: forall (W: world) m t c vs x, t <> "Bool" -> t <> "Char" ->
      inner_inv W m (VConstr t c vs) x -> inv_top W m (VConstr t c vs) x.
  Proof.
    intros W m t c vs x Hb Hc H. simpl.
    destruct (String.eqb t "Bool") eqn:E1; [apply String.eqb_eq in E1; contradiction|].
    destruct (String.eqb t "Char") eqn:E2; [apply String.eqb_eq in E2; contradiction|].
    exact H.
  Qed.

  #[local] Definition fenv := fun s =>
                if s =? "not" then Some (20%positive, 1%nat)
                else if s =? "beq" then Some (21%positive, 2%nat)
                else if s =? "char_le" then Some (22%positive, 2%nat)
                else if s =? "insert" then Some (23%positive, 2%nat)
                else if s =? "sort" then Some (24%positive, 1%nat)
                else if s =? "print" then Some (25%positive, 1%nat)
                else if s =? "main" then Some (26%positive, 0%nat)
                else None.
                                                          
  Definition char_le_gen: custom_impl := fun rho =>
    match lookup_venv rho "a", lookup_venv rho "b" with
    | Some ia, Some ib => ret (Sskip, Char_Le.char_le_expr ia ib)
    | _, _ => fail (msg "char_le_gen: unbound parameter")
    end.

  Definition cl_a: ident := 100%positive.
  Definition cl_b: ident := 101%positive.
  Lemma cl_ne: cl_a <> cl_b.
  Proof. discriminate. Qed.

  #[local] Definition custom_funs: list (var * custom_impl) := [("char_le", char_le_gen)].

  #[local] Definition prog: res Clight.program :=
    build_program fenv 100%positive
      (LowerClightChar.cuci SP.reg inner_uci)
      uei_top
      (LowerClightDefault.uti fenv)
      (LowerClightDefault.uai Φ)
      custom_funs
      26%positive Φ.

  Example prog_ok: match prog with OK _ => true | Error _ => false end = true.
  Proof. reflexivity. Qed.

  Definition cprog : Clight.program :=
    ltac:(let v := eval vm_compute in prog in
          match v with OK ?p => exact p | _ => fail 1 "prog did not compile" end).

  Definition ge : genv := Clight.globalenv cprog.

  Lemma char_le_install: forall fid n,
    fenv "char_le" = Some (fid, n) ->
    exists b, Genv.find_symbol ge fid = Some b /\
              Genv.find_funct_ptr ge b = Some (Internal (Char_Le.char_le_fn cl_a cl_b)).
  Proof.
    intros fid n Hf. vm_compute in Hf. inversion Hf; subst.
    eexists; split; vm_compute; reflexivity.
  Qed.

  Definition name_table : list (ident * string) :=
    Eval vm_compute in
      ((_malloc, "malloc")
       :: fold_right
            (fun fd acc =>
               let '(f, _, _, _) := fd in
               match fenv f with Some (i, _) => (i, f) :: acc | None => acc end)
            [] Φ).

  Lemma malloc_link :
    exists b, Genv.find_symbol ge _malloc = Some b /\
      Genv.find_funct ge (Vptr b Ptrofs.zero) =
        Some (Ctypes.External EF_malloc [tulong] tvoidptr cc_default).
  Proof. eexists; split; vm_compute; reflexivity. Qed.

  Lemma Bool_reg: lookup_type SP.reg "Bool" = Some [("False", []); ("True", [])].
  Proof. reflexivity. Qed.

  Lemma Char_reg: lookup_type SP.reg "Char" = Some [("MkChar", repeat "Bool" 8%nat)].
  Proof. reflexivity. Qed.

  Lemma Hbool_false: tag SP.reg "Bool" "False" = 0%nat.
  Proof. vm_compute; reflexivity. Qed.

  Lemma Hbool_true: tag SP.reg "Bool" "True" = 1%nat.
  Proof. vm_compute; reflexivity. Qed.

  Lemma fenv_arity: forall f fid n xs body tlab,
      fenv f = Some (fid, n) ->
      lookup_fun SP.program f = Some (xs, body, tlab) ->
      n = Datatypes.length xs.
  Proof.
    intros f fid n xs body tlab Hf Hl.
    unfold fenv in Hf.
    repeat match goal with
           | H : (if (?x =? ?y)%string then _ else _) = Some _ |- _ =>
               let E := fresh "E" in
               destruct ((x =? y)%string) eqn:E;
               [ apply String.eqb_eq in E; subst;
                 vm_compute in H, Hl; inversion H; inversion Hl; reflexivity
               | clear E ]
           end.
    discriminate Hf.
  Qed.

  Lemma fun_compiled: forall f fid n xs body tlab,
    fenv f = Some (fid, n) ->
    find (fun '(id, _) => String.eqb id f) custom_funs = None ->
    lookup_fun SP.program f = Some (xs, body, tlab) ->
    exists bfid fn params rho s e g0 g1 g2,
      Genv.find_symbol ge fid = Some bfid /\
      Genv.find_funct ge (Vptr bfid Ptrofs.zero) = Some (Internal fn) /\
      fn_params fn = params /\ fn_vars fn = [] /\ fn_return fn = tvalp /\
      type_of_function fn = ty_fn_n (length xs) /\
      list_norepet (var_names (fn_params fn)) /\
      list_disjoint (var_names (fn_params fn)) (var_names (fn_temps fn)) /\
      fn_body fn = Ssequence s (Sreturn (Some e)) /\
      mon_ok (bind_params xs g0) (params, rho) g1 /\
      mon_ok (lower_exp fenv (LowerClightChar.cuci SP.reg inner_uci) uei_top (LowerClightDefault.uti fenv) (LowerClightDefault.uai Φ) rho body g1) (s, e) g2 /\
      typeof e = tvalp.
  Proof.
    intros f fid n xs body tlab Hf Hfind Hl.
    eapply build_program_fun_compiled with (ft := 100%positive) (main := 26%positive);
      eauto using LowerClightChar.cuci_fresh, LowerClightChar.cuei_fresh,
                  LowerClightDefault.uci_fresh, LowerClightDefault.uei_fresh,
                  LowerClightDefault.uti_fresh, LowerClightDefault.uai_fresh.
    - vm_compute; reflexivity.
    - vm_compute; repeat constructor; simpl; intuition congruence.
    - apply LowerClightChar.cuci_typeof, LowerClightDefault.uci_typeof.
    - apply LowerClightChar.cuei_typeof, LowerClightDefault.uei_typeof.
    - apply LowerClightDefault.uti_typeof.
    - apply LowerClightDefault.uai_typeof.
  Qed.

  Definition alloc_ok: typename -> cname -> list value -> Prop := fun _ _ _ => True.

  Lemma inner_res_shape: forall t scrut_e lbrs def g sbody res_e g',
      mon_ok (inner_uei t scrut_e lbrs def g) (sbody, res_e) g' ->
      exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g').
  Proof.
    intros t scrut_e lbrs def g sbody res_e g' Hmon.
    eapply LowerClightDefault.uei_res_shape; exact Hmon.
  Qed.

  Lemma inner_uci_correct:
    forall t c exs g s re g',
      t <> "Bool" -> t <> "Char" ->
      mon_ok (inner_uci t c exs g) (s, re) g' ->
      (Z.of_nat (Datatypes.length exs) <= Int.max_signed)%Z ->
      forall le (W: world) m vs xs,
        LowerClightChar.wfW backend world_inv W m ->
        Forall2 (fun e x => typeof e = tvalp /\
                   forall le2, LowerClightCorrect.le_incr (gen_next g) le le2 ->
                                  eval_expr ge empty_env le2 m e x) exs xs ->
        Forall2 (LowerClightCorrect.val_rel SP.reg fenv ge uei_top (LowerClightDefault.uai Φ)
                   backend vbackend inv_top W m) vs xs ->
        forall argtypes,
          S.has_constructor SP.reg t c argtypes ->
          Forall2 S.value_has_type vs argtypes ->
          Forall (S.wf_value SP.reg) vs ->
          alloc_ok t c vs ->
        exists le' (W': world) m' x,
          Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
          LowerClightCorrect.wpres SP.reg fenv ge uei_top (LowerClightDefault.uai Φ)
            backend vbackend inv_top W m W' m' /\
          LowerClightChar.wfW backend world_inv W' m' /\
          eval_expr ge empty_env le' m' re x /\
          LowerClightCorrect.val_rel SP.reg fenv ge uei_top (LowerClightDefault.uai Φ)
            backend vbackend inv_top W' m' (S.VConstr t c vs) x /\
          Ple (gen_next g) (gen_next g') /\
          LowerClightCorrect.le_incr (gen_next g) le le' /\
          (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros t c exs g s re g' HtB HtC Hmon Hsmall le W m vs xs Hwf0 Hflds Hvr argtypes Hhc Hwt Hwf _.
    destruct (LowerClightDefault.uci_correct SP.reg fenv SP.program ge Hptr64
                backend kdef vbackend uei_top inv_top malloc_link
                t c exs g s re g' Hmon Hsmall le W m vs xs (proj1 Hwf0) Hflds Hvr)
      as (le' & W' & m' & x & Hexec & Hincr & Hwf' & Hev & Hbx & Hple & Hfr & Hri).
    assert (Hinv2: forall W2 m2,
               LowerClightCorrect.wlek backend kdef W' m' W2 m2 ->
               inv_top W2 m2 (VConstr t c vs) x).
    { intros W2 m2 Hincr2. apply inv_top_default; try assumption.
      eapply LowerClightDefault.boxed_inv_incr;
        [ eapply LowerClightDefault.concrete_rel_boxed_inv; exact Hbx | exact Hincr2 ]. }
    exists le', W', m', x.
    split; [exact Hexec|].
    split; [apply LowerClightCorrect.wle_wpres; exact Hincr|].
    split; [split; [exact Hwf' | exact I]|]. split; [exact Hev|].
    split; [eapply LowerClightDefault.concrete_rel_grel;
            eauto using Hptr64, tags_lt, uei_top_default, vbackend_kdef|].
    split; [exact Hple|]. split; [exact Hfr|]. exact Hri.
  Qed.

  Lemma fenv_symbol: forall f fid n xs body tlab,
      fenv f = Some (fid, n) ->
      lookup_fun SP.program f = Some (xs, body, tlab) ->
      exists bf, Genv.find_symbol ge fid = Some bf.
  Proof.
    intros f fid n xs body tlab Hf Hl.
    unfold fenv in Hf.
    repeat match goal with
           | H : (if (?x =? ?y)%string then _ else _) = Some _ |- _ =>
               let E := fresh "E" in
               destruct ((x =? y)%string) eqn:E;
               [ inversion H; subst; eexists; vm_compute; reflexivity | clear E ]
           end.
    discriminate Hf.
  Qed.

  Definition forward_sim_sort_char :=
    LowerClightChar.forward_sim_char SP.reg fenv Φ ge Hptr64
      Bool_reg Char_reg
      inner_uci inner_uei
      uei_top uei_top_bool uei_top_char
      backend vbackend world_inv inv_top inv_top_bool inv_top_char
      (LowerClightDefault.uti fenv) (LowerClightDefault.uai Φ)
      uei_top_default inner_res_shape alloc_ok (fun _ _ => True) inner_uci_correct constrs_small
      custom_funs fenv_arity fun_compiled
      (Char_Le.forward_sim_funcall_custom_char_le ge fenv char_le_gen Hptr64
         Bool_reg Char_reg inner_uei uei_top uei_top_bool
         backend vbackend (LowerClightChar.wfW backend world_inv)
         inv_top inv_top_bool inv_top_char
         (LowerClightDefault.uai Φ)
         cl_a cl_b cl_ne char_le_install)
      Phi_wf Default.funs_small (LowerClightDefault.uai_res_shape Φ)
      (LowerClightDefault.uti_correct' SP.reg fenv Φ ge Hptr64 backend kdef vbackend world_inv world_inv_stable uei_top inv_top
         malloc_link Default.funs_small (fun _ _ => True) vbackend_kdef_clos fenv_arity fenv_symbol).

  Definition forward_sim_call_sort_char :=
    LowerClightChar.forward_sim_call_char SP.reg fenv Φ ge Hptr64
      Bool_reg Char_reg
      inner_uci inner_uei
      uei_top uei_top_bool uei_top_char
      backend vbackend world_inv inv_top inv_top_bool inv_top_char
      (LowerClightDefault.uti fenv) (LowerClightDefault.uai Φ)
      uei_top_default inner_res_shape alloc_ok (fun _ _ => True) inner_uci_correct constrs_small
      custom_funs fenv_arity fun_compiled
      (Char_Le.forward_sim_funcall_custom_char_le ge fenv char_le_gen Hptr64
         Bool_reg Char_reg inner_uei uei_top uei_top_bool
         backend vbackend (LowerClightChar.wfW backend world_inv)
         inv_top inv_top_bool inv_top_char
         (LowerClightDefault.uai Φ)
         cl_a cl_b cl_ne char_le_install)
      Phi_wf Default.funs_small (LowerClightDefault.uai_res_shape Φ)
      (LowerClightDefault.uti_correct' SP.reg fenv Φ ge Hptr64 backend kdef vbackend world_inv world_inv_stable uei_top inv_top
         malloc_link Default.funs_small (fun _ _ => True) vbackend_kdef_clos fenv_arity fenv_symbol).

  Lemma init_mem_exists: exists m0, Genv.init_mem cprog = Some m0.
  Proof.
    apply Genv.init_mem_exists.
    intros id v Hin. vm_compute in Hin.
    repeat (destruct Hin as [Hbad|Hin]; [discriminate Hbad|]). contradiction.
  Qed.

  Theorem main_correct:
    exists m0 W' m' x,
      Genv.init_mem cprog = Some m0 /\
      Permutation SortProof.main_input (SortProof.sort_m SortProof.main_input) /\
      Sorted SortProof.le_rel (SortProof.sort_m SortProof.main_input) /\
      LowerClightCorrect.has_call ge 26%positive (ty_fn_n 0) [] m0 m' x /\
      LowerClightCorrect.val_rel SP.reg fenv ge uei_top (LowerClightDefault.uai Φ)
        backend vbackend inv_top W' m'
        (SortProof.l2v (SortProof.sort_m SortProof.main_input)) x.
  Proof.
    destruct init_mem_exists as [m0 Hm0].
    destruct (forward_sim_call_sort_char
                "main"%string [] _ None [] _ (fun _ => None) m0 []
                26%positive 0%nat
                ltac:(reflexivity)
                (proj1 SortProof.main_sorted)
                (Forall_nil _) eq_refl (Forall2_nil _)
                ltac:(split; [intros b0 Hb0; congruence | exact I])
                ltac:(reflexivity))
      as (W' & m' & vres & Hcall & Hwpres & Hwf' & Hvr).
    exists m0, W', m', vres.
    split; [exact Hm0|].
    split; [apply SortProof.sort_perm|].
    split; [apply SortProof.sort_sorted|].
    split; [exact Hcall | exact Hvr].
  Qed.

End Char.

Module CharArray.
  #[local] Definition Φ := SP.program.

  Lemma Hptr64: Archi.ptr64 = true.
  Proof. reflexivity. Qed.

  #[local] Definition fenv := fun s =>
                if s =? "not" then Some (20%positive, 1%nat)
                else if s =? "beq" then Some (21%positive, 2%nat)
                else if s =? "char_le" then Some (22%positive, 2%nat)
                else if s =? "insert" then Some (23%positive, 2%nat)
                else if s =? "sort" then Some (24%positive, 1%nat)
                else if s =? "print" then Some (26%positive, 1%nat)
                else if s =? "main" then Some (27%positive, 0%nat)
                else None.
                                                          
  Definition inner_uci := LowerClightChar.cuci SP.reg (LowerClightDefault.uci SP.reg).
  Definition inner_uei := LowerClightChar.cuei SP.reg (LowerClightDefault.uei SP.reg).

  #[local] Definition prog: res Clight.program :=
    build_program fenv 100%positive
      (LowerClightArray.ccuci SP.reg inner_uci)
      (LowerClightArray.ccuei SP.reg inner_uei)
      (LowerClightDefault.uti fenv)
      (LowerClightDefault.uai Φ)
      []
      26%positive Φ.

  Example prog_ok: match prog with OK _ => true | Error _ => false end = true.
  Proof. reflexivity. Qed.

  Definition cprog : Clight.program :=
    ltac:(let v := eval vm_compute in prog in
          match v with OK ?p => exact p | _ => fail 1 "prog did not compile" end).

  Definition name_table : list (ident * string) :=
    Eval vm_compute in
      ((_malloc, "malloc")
       :: fold_right
            (fun fd acc =>
               let '(f, _, _, _) := fd in
               match fenv f with Some (i, _) => (i, f) :: acc | None => acc end)
            [] Φ).

End CharArray.

Module ArrayDefault.
  #[local] Definition Φ := SP.program.

  Lemma Hptr64: Archi.ptr64 = true.
  Proof. reflexivity. Qed.

  #[local] Definition fenv := fun s =>
                if s =? "not" then Some (20%positive, 1%nat)
                else if s =? "beq" then Some (21%positive, 2%nat)
                else if s =? "char_le" then Some (22%positive, 2%nat)
                else if s =? "insert" then Some (23%positive, 2%nat)
                else if s =? "sort" then Some (24%positive, 1%nat)
                else if s =? "print" then Some (26%positive, 1%nat)
                else if s =? "main" then Some (27%positive, 0%nat)
                else None.

  Definition inner_uci := LowerClightDefault.uci SP.reg.
  Definition inner_uei := LowerClightDefault.uei SP.reg.

  #[local] Definition prog: res Clight.program :=
    build_program fenv 100%positive
      (LowerClightArray.ccuci SP.reg inner_uci)
      (LowerClightArray.ccuei SP.reg inner_uei)
      (LowerClightDefault.uti fenv)
      (LowerClightDefault.uai Φ)
      []
      26%positive Φ.

  Example prog_ok: match prog with OK _ => true | Error _ => false end = true.
  Proof. reflexivity. Qed.

  Definition cprog : Clight.program :=
    ltac:(let v := eval vm_compute in prog in
          match v with OK ?p => exact p | _ => fail 1 "prog did not compile" end).

  Definition name_table : list (ident * string) :=
    Eval vm_compute in
      ((_malloc, "malloc")
       :: fold_right
            (fun fd acc =>
               let '(f, _, _, _) := fd in
               match fenv f with Some (i, _) => (i, f) :: acc | None => acc end)
            [] Φ).

End ArrayDefault.
