From Stdlib Require Import String Ascii List Bool ZArith Lia.
Import ListNotations.
Open Scope string_scope.

From compcert Require Import Integers AST Ctypes Cop Clight Memory Values.
From compcert Require Import Errors.
From compcert Require Import Ctypes.
From compcert Require Import Globalenvs Coqlib Maps Events ClightBigstep.

From Source Require Import Calculus.
From Demo Require SortProgram.
From Compiler Require Import LowerClight LowerClightCorrect.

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

Ltac finish_fc :=
  match goal with H : lookup_fun _ _ = Some _ |- _ => vm_compute in H; inversion H; subst; clear H end;
  match goal with H : _ = Some _ |- _ => vm_compute in H; inversion H; subst; clear H end;
  do 6 eexists; exists (mkgenerator 100%positive []); do 2 eexists;
  split; [vm_compute; reflexivity|];
  split; [vm_compute; reflexivity|];
  split; [vm_compute; reflexivity|];
  split; [vm_compute; reflexivity|];
  split; [vm_compute; reflexivity|];
  split; [vm_compute; reflexivity|];
  split; [vm_compute; repeat constructor; simpl; intuition congruence|];
  split; [vm_compute; intros x y Hx Hy;
          repeat (destruct Hx as [Hx|Hx]); repeat (destruct Hy as [Hy|Hy]);
          subst; try discriminate; try contradiction|];
  split; [vm_compute; reflexivity|];
  split; [solve_mon_ok|];
  split; [solve_mon_ok|];
  vm_compute; reflexivity.

Module Default.
  #[local] Definition Φ := SP.program.

  Lemma Hptr64: Archi.ptr64 = true.
  Proof. reflexivity. Qed.
  

  Definition leaf_dec: value -> bool := fun _ => false.
  Definition leaf_rel: mem -> value -> val -> Prop := fun _ _ _ => False.
  Lemma leaf_incr: forall m v x,
      leaf_rel m v x -> forall m', mem_incr m m' -> leaf_rel m' v x.
  Proof. intros. auto. Qed.
  Lemma leaf_casted: forall m v x,
      leaf_rel m v x -> val_casted x tvalp.
  Proof. intros. inversion H. Qed.

  #[local] Definition fenv := fun s =>
                if s =? "not" then Some 20%positive
                else if s =? "beq" then Some 21%positive
                else if s =? "char_le" then Some 22%positive
                else if s =? "insert" then Some 23%positive
                else if s =? "sort" then Some 24%positive
                else if s =? "print" then Some 25%positive
                else if s =? "main" then Some 26%positive
                else None.
                                                          
  #[local] Definition prog: res Clight.program :=
    build_program fenv 100%positive
      (LowerClightDefault.uci SP.reg)
      (LowerClightDefault.uei SP.reg)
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
               match fenv f with Some i => (i, f) :: acc | None => acc end)
            [] Φ).

  Lemma default_no_leaf : forall t c vs, leaf_dec (VConstr t c vs) = false.
  Proof. reflexivity. Qed.

  Lemma malloc_link :
    exists b, Genv.find_symbol ge _malloc = Some b /\
      Genv.find_funct ge (Vptr b Ptrofs.zero) =
        Some (Ctypes.External EF_malloc [tulong] tvoidptr cc_default).
  Proof. eexists; split; vm_compute; reflexivity. Qed.

  #[local] Definition custom_funs: list (var * function) := [].

  Lemma fun_compiled: forall f fid xs body tlab,
    fenv f = Some fid ->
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
      mon_ok (lower_exp fenv (LowerClightDefault.uci SP.reg) (LowerClightDefault.uei SP.reg) rho body g1) (s, e) g2 /\
      typeof e = tvalp.
  Proof.
    intros f fid xs body tlab Hf Hfind Hl. unfold fenv in Hf.
    destruct (f =? "not") eqn:E; [apply String.eqb_eq in E; subst f; finish_fc | clear E].
    destruct (f =? "beq") eqn:E; [apply String.eqb_eq in E; subst f; finish_fc | clear E].
    destruct (f =? "char_le") eqn:E; [apply String.eqb_eq in E; subst f; finish_fc | clear E].
    destruct (f =? "insert") eqn:E; [apply String.eqb_eq in E; subst f; finish_fc | clear E].
    destruct (f =? "sort") eqn:E; [apply String.eqb_eq in E; subst f; finish_fc | clear E].
    destruct (f =? "print") eqn:E; [apply String.eqb_eq in E; subst f; finish_fc | clear E].
    destruct (f =? "main") eqn:E; [apply String.eqb_eq in E; subst f; finish_fc | clear E].
    inv Hf.
  Qed.

  Lemma forward_sim_Call_custom:
    forall sigma f fd args xs body tlab vs v,
      lookup_fun SP.program f = Some (xs, body, tlab) ->
      find (fun '(id, _) => String.eqb id f) custom_funs = Some fd ->
      Datatypes.length xs = Datatypes.length vs ->
      eval SP.reg (fun _ _ _ => True) SP.program (extend_env_list ENil (map fst xs) vs) body v ->
      LowerClightCorrect.sim_args fenv ge (LowerClightDefault.uci SP.reg) (LowerClightDefault.uei SP.reg)
        (LowerClightDefault.val_rel SP.reg leaf_dec leaf_rel) sigma args vs ->
      LowerClightCorrect.sim fenv ge (LowerClightDefault.uci SP.reg) (LowerClightDefault.uei SP.reg)
        (LowerClightDefault.val_rel SP.reg leaf_dec leaf_rel) sigma (Call f args) v.
  Proof. intros. inv H0. Qed.

  Definition forward_sim_sort_default :=
    LowerClightDefault.forward_sim_default SP.reg fenv SP.program ge Hptr64
      leaf_dec leaf_rel leaf_incr leaf_casted malloc_link tags_lt constrs_small
      custom_funs fun_compiled Phi_wf default_no_leaf forward_sim_Call_custom.
End Default.

Module Char.
  #[local] Definition Φ := SP.program.

  Lemma Hptr64: Archi.ptr64 = true.
  Proof. reflexivity. Qed.

  Definition leaf_dec: value -> bool := fun _ => false.
  Definition leaf_rel: mem -> value -> val -> Prop := fun _ _ _ => False.
  Lemma leaf_incr: forall m v x,
      leaf_rel m v x -> forall m', mem_incr m m' -> leaf_rel m' v x.
  Proof. intros. auto. Qed.
  Lemma leaf_casted: forall m v x,
      leaf_rel m v x -> val_casted x tvalp.
  Proof. intros. inversion H. Qed.

  #[local] Definition fenv := fun s =>
                if s =? "not" then Some 20%positive
                else if s =? "beq" then Some 21%positive
                else if s =? "char_le" then Some 22%positive
                else if s =? "insert" then Some 23%positive
                else if s =? "sort" then Some 24%positive
                else if s =? "print" then Some 25%positive
                else if s =? "main" then Some 26%positive
                else None.
                                                          
  #[local] Definition prog: res Clight.program :=
    build_program fenv 100%positive
      (LowerClightChar.cuci SP.reg)
      (LowerClightChar.cuei SP.reg)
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
               match fenv f with Some i => (i, f) :: acc | None => acc end)
            [] Φ).
End Char.

Module CharArray.
  #[local] Definition Φ := SP.program.

  Lemma Hptr64: Archi.ptr64 = true.
  Proof. reflexivity. Qed.

  Definition leaf_dec: value -> bool := fun _ => false.
  Definition leaf_rel: mem -> value -> val -> Prop := fun _ _ _ => False.
  Lemma leaf_incr: forall m v x,
      leaf_rel m v x -> forall m', mem_incr m m' -> leaf_rel m' v x.
  Proof. intros. auto. Qed.
  Lemma leaf_casted: forall m v x,
      leaf_rel m v x -> val_casted x tvalp.
  Proof. intros. inversion H. Qed.

  #[local] Definition fenv := fun s =>
                if s =? "not" then Some 20%positive
                else if s =? "beq" then Some 21%positive
                else if s =? "char_le" then Some 22%positive
                else if s =? "insert" then Some 23%positive
                else if s =? "sort" then Some 24%positive
                else if s =? "print" then Some 26%positive
                else if s =? "main" then Some 27%positive
                else None.
                                                          
  #[local] Definition prog: res Clight.program :=
    build_program fenv 100%positive
      (LowerClightArray.ccuci SP.reg)
      (LowerClightArray.ccuei SP.reg)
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
               match fenv f with Some i => (i, f) :: acc | None => acc end)
            [] Φ).

End CharArray.
