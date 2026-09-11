From MetaRocq.Utils Require Import utils.
From Stdlib Require Import List String.
Import ListNotations.
Local Open Scope string_scope.
From Malfunction Require Import Mcase.
From MetaRocq.Utils Require Import ReflectEq bytestring MRList.
From MetaRocq Require Import EWcbvEvalNamed.

From Malfunction Require Import Compile SemanticsSpec utils_array.

From Equations Require Import Equations.

Definition lookup {A} (E : list (Kernames.ident * A)) (x : string) :=
  match find (fun '(s, _) => String.eqb x s) E with
  | Some (_, v) => Some v
  | None => None
  end.

Definition to_primitive `{Heap} (v : EPrimitive.prim_val EWcbvEvalNamed.value) : SemanticsSpec.value :=
    match projT2 v with
    | EPrimitive.primIntModel i => value_Int (Malfunction.Int , Malfunction.Int63.to_Z i)
    | EPrimitive.primFloatModel f => Float f
    (* error: primitive arrayss and strings not supported *)
    | EPrimitive.primStringModel f => value_Int (Malfunction.Int, Malfunction.Int63.to_Z (int_of_nat 0))
    | EPrimitive.primArrayModel a =>  value_Int (Malfunction.Int , Malfunction.Int63.to_Z (int_of_nat 0))
    end.


From Stdlib Require Import FunctionalExtensionality.

Lemma to_string_of_string s :
  String.to_string (String.of_string s) = s.
Proof.
  induction s; cbn.
  - reflexivity.
  - now rewrite Ascii.ascii_of_byte_of_ascii, IHs.
Qed.

Lemma of_string_to_string s :
  String.of_string (String.to_string s) = s.
Proof.
  induction s; cbn.
  - reflexivity.
  - now rewrite Ascii.byte_of_ascii_of_byte, IHs.
Qed.

Lemma lookup_map {A B} (f : A -> B) Γ x :
  lookup (map (fun '(x0, v) => (x0, f v)) Γ) x = option_map f (lookup Γ x).
Proof.
  unfold lookup.
  induction Γ as [ | []].
  - reflexivity.
  - cbn in *. change (String.eqb x i) with (eqb x i). destruct (eqb_spec x i).
    + subst. reflexivity.
    + eapply IHΓ.
Qed.

Lemma lookup_map_mangle {A B} (f : A -> B) Γ x :
  lookup (map (fun '(x0, v) => (mangle x0, f v)) Γ) (mangle x)
  = option_map f (lookup Γ x).
Proof.
  unfold lookup.
  induction Γ as [ | [i a] Γ IHΓ ].
  - reflexivity.
  - cbn in *. change (String.eqb (mangle x) (mangle i)) with (eqb (mangle x) (mangle i)).
    change (String.eqb x i) with (eqb x i).
    destruct (eqb_spec (mangle x) (mangle i)) as [Hm | Hm].
    + apply mangle_inj in Hm as ->. now rewrite eqb_refl.
    + destruct (eqb_spec x i) as [-> | _]; [ contradiction | ]. eapply IHΓ.
Qed.

Lemma lookup_add a v Γ na :
  lookup (add a v Γ) na = if na == a then Some v else lookup Γ na.
Proof.
  unfold add, lookup. cbn. change (String.eqb na a) with (na == a).
  destruct (eqb_spec na a); congruence.
Qed.

From Stdlib Require Import Lia.

Lemma lookup_multiple nms args Γ na :
  List.length nms = List.length args ->
  lookup (add_multiple nms args Γ) na = match find (fun x => na == fst x) (map2 pair nms args) with
                                        | Some (_, y) => Some y
                                        | None => lookup Γ na
                                        end.
Proof.
  intros Hlen. induction nms in args, Hlen |- *.
  - destruct args; cbn in *; congruence.
  - destruct args; cbn in *; try congruence.
    rewrite lookup_add, IHnms. 2: cbn in *; lia.
    destruct (eqb_spec na a).
    + eauto.
    + reflexivity.
Qed.

Arguments SemanticsSpec.eval {_ _}.

Fixpoint Mnapply (l : Malfunction.t) (args : list Malfunction.t) :=
  match args with
    [] => l
  | a :: args => Mnapply (Mapply_ (l, [a])) args
  end.

Lemma Mnapply_app l args1 args2 :
  Mnapply l (args1 ++ args2) = Mnapply (Mnapply l args1) args2.
Proof.
  induction args1 in l, args2 |- *; cbn.
  - reflexivity.
  - now rewrite IHargs1.
Qed.

Lemma eval_app_nested_ `{Heap} globals locals args l args' v h h' :
  SemanticsSpec.eval globals locals h (Mnapply l (args' ++ args)) h' v ->
  SemanticsSpec.eval globals locals h (Mapply_ (Mnapply l args', args)) h' v.
Proof.
  rename H into HP; rename H0 into HH.
  induction args in args' |- *.
  - cbn. now rewrite app_nil_r.
  - cbn. intros H. specialize (IHargs (args' ++ [a])%list). destruct args.
    + now rewrite Mnapply_app in H.
    + econstructor. cbn in *.
      rewrite !Mnapply_app in IHargs.
      eapply IHargs. rewrite Mnapply_app in H. cbn in H.
      cbn. eauto.
Qed.

Lemma eval_app_nested_inv `{Heap} globals locals args l args' v h h' :
  SemanticsSpec.eval globals locals h (Mapply_ (Mnapply l args', args)) h' v ->
  SemanticsSpec.eval globals locals h (Mnapply l (args' ++ args)) h' v.
Proof.
  rename H into HP; rename H0 into HH.
  induction args in args' |- *.
  - cbn. now rewrite app_nil_r.
  - cbn. intros H. specialize (IHargs (args' ++ [a])%list). destruct args.
    + rewrite Mnapply_app. cbn. eauto.
    + cbn in *. rewrite <- app_assoc in *. cbn in IHargs.
      eapply IHargs.
      inversion H; subst.
      rewrite Mnapply_app. eauto.
Qed.

Lemma Mapply_eval `{Heap} globals locals (x : Malfunction.Ident.t)
    (locals' : Malfunction.Ident.Map.t)
    (e e2 : Malfunction.t) (v2 : SemanticsSpec.value)
    (e1 : Malfunction.t) (v : SemanticsSpec.value) args h1 h2 h3 h4 :
    SemanticsSpec.eval globals locals h1 (Mapply_ (e1, args)) h2 (Func (locals', x, e)) ->
    SemanticsSpec.eval globals locals h2 e2 h3 v2 ->
    SemanticsSpec.eval globals (Malfunction.Ident.Map.add x v2 locals') h3 e h4 v ->
    SemanticsSpec.eval globals locals h1 (Malfunction.Mapply (e1, args ++ [e2]))%list h4 v.
Proof.
  replace e1 with (Mnapply e1 []) by reflexivity.
  generalize (@nil Malfunction.t) at 1 2.
  induction args in e1 |- *; intros l Hleft Hright Happ; cbn.
  - econstructor; cbn in *; eauto.
  - cbn. destruct args; econstructor.
    * replace (Malfunction.Mapply (Mnapply e1 l, [a])) with
        (Mnapply e1 (l ++ [a])) by now rewrite Mnapply_app. cbn.
      eapply IHargs; eauto.
      cbn in Hleft.
      eapply eval_app_nested_inv with (args := a :: []) in Hleft.
      eapply eval_app_nested_. now rewrite <- app_assoc.
    * replace (Malfunction.Mapply (Mnapply e1 l, [a])) with
        (Mnapply e1 (l ++ [a])) by now rewrite Mnapply_app. cbn.
      eapply IHargs; eauto.
      cbn in Hleft.
      eapply eval_app_nested_inv with (args := a :: t :: args) in Hleft.
      eapply eval_app_nested_. now rewrite <- app_assoc.
Qed.

Lemma Mapply_eval_rec `{H : Heap} globals locals (x : Malfunction.Ident.t)
    (locals' : Malfunction.Ident.Map.t)
    (e2 : Malfunction.t) (v2 : SemanticsSpec.value)
    (e1 : Malfunction.t) (v : SemanticsSpec.value) args h1 h2 h3 h4
    self mfix n e :
    nth n mfix Bad_recursive_value = RFunc (x , e) ->
    SemanticsSpec.eval globals locals h1 (Mapply_ (e1, args)) h2 (RClos (locals', self, mfix, n)) ->
    SemanticsSpec.eval globals locals h2 e2 h3 v2 ->
    SemanticsSpec.eval globals (Malfunction.Ident.Map.add x v2 (add_self self mfix locals')) h3 e h4 v ->
    SemanticsSpec.eval globals locals h1 (Malfunction.Mapply (e1, args ++ [e2]))%list h4 v.
Proof.
  replace e1 with (Mnapply e1 []) by reflexivity.
  generalize (@nil Malfunction.t) at 1 2.
  induction args in e1 |- *; intros l Hnth Hleft Hright Happ; cbn.
  - eapply eval_app_sing_rec; eauto.
  - cbn. destruct args; econstructor.
    + replace (Malfunction.Mapply (Mnapply e1 l, [a])) with
      (Mnapply e1 (l ++ [a])) by now rewrite Mnapply_app. cbn.
      eapply IHargs; eauto.
      cbn in Hleft.
      eapply eval_app_nested_inv with (args := a :: []) in Hleft.
      eapply eval_app_nested_. now rewrite <- app_assoc.
    + replace (Malfunction.Mapply (Mnapply e1 l, [a])) with
      (Mnapply e1 (l ++ [a])) by now rewrite Mnapply_app. cbn.
      eapply IHargs; eauto.
      cbn in Hleft.
      eapply eval_app_nested_inv with (args := a :: t :: args) in Hleft.
      eapply eval_app_nested_. now rewrite <- app_assoc.
Qed.

Lemma Mapply_u_spec f a :
   ~ (exists n, f = Malfunction.Mapply (n, [])) ->
   (exists fn args, f = Mapply_ (fn, args) /\ Mapply_u f a = Mapply_ (fn, args ++ [a]))%list \/
   (~ (exists fn args, f = Malfunction.Mapply (fn, args)) /\ Mapply_u f a = Mapply_ (f, [a])).
Proof.
  destruct f; cbn; firstorder try congruence.
  left. destruct p. exists t, l; cbn. destruct l; cbn; eauto.
  edestruct H; eauto.
Qed.

Lemma lookup_env_In d Σ :
  EGlobalEnv.lookup_env Σ (fst d) = Some (snd d) -> In d Σ.
Proof.
  induction Σ; cbn in *.
  - congruence.
  - destruct (eqb_spec (fst d) (fst a)). intros [=]. destruct a, d; cbn in *; intuition auto.
    left; subst; auto.
    intros hl; specialize (IHΣ hl); intuition auto.
Qed.

(* Fixpoint add_recs'' (locals : Malfunction.Ident.Map.t) allrecs recs  := *)
(*   match recs with *)
(*   | [] => locals *)
(*   | (x, (y, e)) :: recs =>   *)
(*     let locals' := add_recs'' locals allrecs recs in *)
(*     Malfunction.Ident.Map.add x (Func (y, locals, Malfunction.Mlet ([Malfunction.Recursive allrecs], e))) locals' *)
(*   end. *)

(* Lemma add_recs''_spec locals allrecs recs x y t : *)
(*   NoDup (map fst recs) -> *)
(*   In (x, (y, t)) recs -> *)
(*   Malfunction.Ident.Map.find x (add_recs'' locals allrecs recs) = *)
(*   (Func (y, locals, Malfunction.Mlet ([Malfunction.Recursive allrecs], t))). *)
(* Proof. *)
(*   intros Hdup Hin. induction recs. *)
(*   - cbn in *. tauto. *)
(*   - cbn in *. inversion Hdup as [ | a_ b Hdup1 Hdup2 e ]; subst. *)
(*     destruct Hin. *)
(*     + subst. unfold Malfunction.Ident.Map.add, Malfunction.Ident.eqb. now rewrite String.eqb_refl. *)
(*     + destruct a as [? [] ]. unfold Malfunction.Ident.Map.add, Malfunction.Ident.eqb. *)
(*       destruct (String.eqb_spec x t0). *)
(*       * subst. cbn in *. destruct Hdup1. eapply in_map_iff. eexists (_ ,(_, _)); cbn. eauto. *)
(*       * eapply IHrecs; eauto. *)
(* Qed. *)

(* Lemma add_recs''_not locals allrecs recs x : *)
(*   ~ In x (map fst recs) -> *)
(*   Malfunction.Ident.Map.find x (add_recs'' locals allrecs recs) = *)
(*     locals x. *)
(* Proof. *)
(*   intros Hin. induction recs. *)
(*   - cbn in *. tauto. *)
(*   - cbn in *. destruct a. destruct p. *)
(*     cbn in *. *)
(*     unfold Malfunction.Ident.Map.add. *)
(*     unfold Malfunction.Ident.eqb. destruct (String.eqb_spec x t). *)
(*     + subst. destruct Hin; eauto. *)
(*     + eapply IHrecs. firstorder. *)
(* Qed. *)

Lemma Mapply_spec fn args :
  args <> nil ->
  Mapply_ (fn, args) = Malfunction.Mapply (fn, args).
Proof.
  destruct args; cbn; congruence.
Qed.

Lemma All2_nth_error_Some_right {A B} {P : A -> B -> Type} {l l'} n t :
  All_Forall.All2 P l l' ->
  nth_error l' n = Some t ->
  { t' : A & (nth_error l n = Some t') * P t' t}%type.
Proof.
  intros Hall. revert n.
  induction Hall; destruct n; simpl; try congruence. intros [= ->]. exists x. intuition auto.
  eauto.
Qed.

Lemma eval_Mvar `{Heap} globals (locals : Malfunction.Ident.Map.t) (id : Malfunction.Ident.t) v h :
  v = (Malfunction.Ident.Map.find id locals) ->
  SemanticsSpec.eval globals locals h (Malfunction.Mvar id) h v.
Proof.
  intros ->. econstructor.
Qed.

Lemma eval_num `{Heap} Σ Γ_ i z h :
  BinInt.Z.le BinNums.Z0 z ->
  BinInt.Z.lt z Malfunction.Int63.wB ->
  Uint63.of_Z z = i ->
  SemanticsSpec.eval Σ Γ_ h
    (Malfunction.Mnum
       (Malfunction.numconst_Int i)) h
    (value_Int
       (Malfunction.Int, z)).
Proof.
  intros. subst.
  pose proof (Malfunction.Int63.of_Z_spec z) as Heq.
  rewrite Zdiv.Zmod_small in Heq; [| lia_max_length].
  set (Malfunction.Mnum _). rewrite <- Heq. econstructor.
Qed.

Lemma find_add_self `{Heap} idx d na recs locals :
  NoDup (map fst recs) ->
  nth_error recs idx = Some (na, d) ->
  Malfunction.Ident.Map.find na (add_self (map fst recs) (RFunc_build (map snd recs)) locals)
  = RClos (locals, map fst recs, RFunc_build (map snd recs), idx).
Proof.
  rename H into HP; rename H0 into HH.
  intros Hdup Hnth. unfold add_self, add_recs, List.mapi.
  unfold Malfunction.Ident.Map.find.
  revert Hnth Hdup.
  change idx with (0 + idx) at 2.
  generalize 0 as i.
  generalize recs at 1 2 5. induction recs0 in recs, locals, idx |- *; intros.
  - destruct idx; cbn in *; congruence.
  - cbn. destruct a as [na' e].
    destruct idx; cbn in Hnth; inversion Hnth.
    + subst. unfold Malfunction.Ident.Map.add, Malfunction.Ident.eqb.
      rewrite eqb_refl. repeat f_equal. lia.
    + unfold Malfunction.Ident.Map.add, Malfunction.Ident.eqb.
      cbn. destruct (eqb_spec na na').
      * subst. exfalso. inversion Hdup; subst. eapply H2.
        eapply nth_error_In. rewrite nth_error_map, H0. reflexivity.
      * eapply IHrecs0 in Hnth. cbn. rewrite Hnth. f_equal. f_equal. lia. now inversion Hdup.
Qed.

Lemma nth_error_fix_env idx mfix Γ :
  idx < #|mfix| ->
  nth_error (fix_env mfix Γ) idx = Some (vRecClos mfix (#|mfix| - S idx) Γ).
Proof.
  unfold fix_env. induction #|mfix| in idx |- *; cbn.
  - lia.
  - intros. destruct idx.
    + cbn. now rewrite Nat.sub_0_r.
    + cbn. eapply IHn. lia.
Qed.


Lemma wB_200 : (Z.of_nat 200 < Malfunction.Int63.wB)%Z.
Proof.
  lazy. reflexivity.
Qed.

Opaque Malfunction.Int63.wB PArray.max_length.


(* We disable primitive arrays and fix/cofix for correctness. *)
Definition extraction_env_flags_mlf :=
  let nolazy_array_term_flags := {|
    EWellformed.has_tBox := false;
    EWellformed.has_tRel := true;
    EWellformed.has_tVar := false;
    EWellformed.has_tEvar := false;
    EWellformed.has_tLambda := true;
    EWellformed.has_tLetIn := true;
    EWellformed.has_tApp := true;
    EWellformed.has_tConst := true;
    EWellformed.has_tConstruct := true;
    EWellformed.has_tCase := true;
    EWellformed.has_tProj := false;
    EWellformed.has_tFix := true;
    EWellformed.has_tCoFix := false;
    EWellformed.has_tPrim :=
      {| EWellformed.has_primint := true;
         EWellformed.has_primfloat := true;
         EWellformed.has_primstring := false;
         EWellformed.has_primarray := false |};
    EWellformed.has_tLazy_Force := false
  |}
  in
  {|
  EWellformed.has_axioms := false;
  EWellformed.has_cstr_params := false;
  EWellformed.term_switches := nolazy_array_term_flags;
  EWellformed.cstr_as_blocks := true |}.


Definition mlf_named_flags := EWcbvEvalNamed.switch_env_flags_to_named extraction_env_flags_mlf.

Definition binding_names (b : Malfunction.binding) :=
  match b with
  | Malfunction.Unnamed _ => []
  | Malfunction.Named (x, _) => [x]
  | Malfunction.Recursive b => map fst b
  end.

Section fix_global.

  Variable Σ : list Malfunction.Ident.t.

  Fixpoint wellformed (Γ : list Malfunction.Ident.t) (t : Malfunction.t) :=
    match t with
    | Malfunction.Mvar x => match in_dec eq_dec x Γ with left _ => true | _ => false end
    | Malfunction.Mlambda (ids, x) => negb (EWellformed.is_nil ids) && wellformed (ids ++ Γ) x
    | Malfunction.Mapply (x, args) => negb (EWellformed.is_nil args) && wellformed Γ x && forallb (wellformed Γ) args
    | Malfunction.Mlet (binds, x) => negb (EWellformed.is_nil binds) && forallb (wellformed_binding Γ) binds && wellformed (flat_map binding_names binds ++ Γ) x
    | Malfunction.Mnum x => true
    | Malfunction.Mstring x => false
    | Malfunction.Mglobal id =>
        match
        in_dec eq_dec id Σ
        with left _ => true | _ => false end
    | Malfunction.Mswitch (x, sels) =>  negb (EWellformed.is_nil sels) && wellformed Γ x && forallb (fun '(_, x) => wellformed Γ x) sels
    | Malfunction.Mnumop1 (op, num, x) => wellformed Γ x
    | Malfunction.Mnumop2 (op, num, x1, x2) => wellformed Γ x1 && wellformed Γ x2
    | Malfunction.Mconvert (from, to, x) => wellformed Γ x
    | Malfunction.Mblock (tag, xs) => Nat.ltb (int_to_nat tag) 200 && forallb (wellformed Γ) xs
    | Malfunction.Mfield (i, x) => wellformed Γ x
    (* | Malfunction.Mlazy x => wellformed Γ x *)
    (* | Malfunction.Mforce x => wellformed Γ x *)
    | _ => false
(*    | Malfunction.Mvecnew (ty, x1, x2) => wellformed Γ x1 && wellformed Γ x2
    | Malfunction.Mvecget (ty, x1, x2) => wellformed Γ x1 && wellformed Γ x2
    | Malfunction.Mvecset (ty, x1, x2, x3) => wellformed Γ x1 && wellformed Γ x2 && wellformed Γ x3
    | Malfunction.Mveclen (ty, x) => false
     *)
    end
  with wellformed_binding Γ (b : Malfunction.binding) :=
         match b with
         | Malfunction.Unnamed x => wellformed Γ x
         | Malfunction.Named (id, x) => wellformed Γ x
         | Malfunction.Recursive recs => forallb (fun '(id,x) => wellformed (List.rev (map fst recs) ++ Γ) x) recs
         end.

End fix_global.

Lemma wellformed_Mapply_ Σ Γ x args :
  wellformed Σ Γ x -> forallb (wellformed Σ Γ) args -> wellformed Σ Γ (Mapply_ (x, args)).
Proof.
  intros. unfold Mapply_. destruct args.
  - eauto.
  - cbn in *; rtoProp; eauto.
Qed.

Lemma wellformed_Mlambda_ Σ Γ x ids :
  wellformed Σ (ids ++ Γ) x -> wellformed Σ Γ (Mlambda_ (ids, x)).
Proof.
  intros. unfold Mapply_. destruct ids.
  - eauto.
  - cbn in *; rtoProp; eauto.
Qed.

Fixpoint wellformed_subset Σ Γ1 Γ2 x :
  incl Γ2 Γ1 -> wellformed Σ Γ2 x -> wellformed Σ Γ1 x
with wellformed_binding_subset Σ Γ1 Γ2 x :
  incl Γ2 Γ1 -> wellformed_binding Σ Γ2 x -> wellformed_binding Σ Γ1 x.
Proof.
  2: destruct x. destruct x.
  all: intros Hincl Hwf; cbn in *; eauto.
  - destruct in_dec; try congruence.
    destruct in_dec; firstorder congruence.
  - destruct p. rtoProp. split. eauto.
    eapply wellformed_subset. 2: eauto. intros ?. rewrite !in_app_iff.
    intros [ | ? % Hincl]; auto.
  - destruct p. rtoProp. repeat split; auto.
    + eapply wellformed_subset; eauto.
    + clear H. induction l.
      * econstructor.
      * cbn in *. rtoProp. split. eapply wellformed_subset; eauto. eapply IHl; eauto.
  - destruct p. rtoProp. repeat split; eauto.
    2:{ eapply wellformed_subset; eauto. intros ?. rewrite !in_app_iff. intros [ | ? % Hincl]; eauto. }
    clear H H0. induction l.
    + econstructor.
    + cbn in *. rtoProp. split. eapply wellformed_binding_subset; eauto. eapply IHl; eauto.
  - destruct p. rtoProp. repeat split; eauto.
    clear H. induction l; cbn in *.
    + econstructor.
    + destruct a. rtoProp. split; eauto.
  - destruct p as [ [] ]. eauto.
  - destruct p as [ [[]] ]. rtoProp. split; eauto.
  - destruct p as [ [] ]. eauto.
  - destruct p; rtoProp; eauto. split; eauto.
     induction l; cbn in *; eauto. rtoProp. split; eauto.
  - destruct p; rtoProp; eauto.
  - destruct p; rtoProp; eauto.
  - revert Hwf. generalize l at 1 3. induction l; cbn in *.
    + eauto.
    + intros. destruct a. rtoProp. split; eauto.
      eapply wellformed_subset. 2: eauto.
      intros ?. rewrite !in_app_iff. intros [ ] ; eauto.
Qed.


Lemma filter_first_lt (i : nat) (p : nat -> bool) (n : nat) l2 :
    i < n -> #|filter p (firstn i l2)| <= #|filter p (firstn n l2)|.
Proof.
  induction l2 in i,n |- *; intros.
  - destruct i, n; cbn; lia.
  - destruct n. lia.
    destruct i.
    + cbn. lia.
    + cbn. destruct p. cbn.
      eapply le_n_S. eapply  IHl2. lia.
      eapply IHl2. lia.
Qed.


Lemma Mapply_eval_fail `{Heap} globals locals
    (e e2 : Malfunction.t) (v2 : SemanticsSpec.value)
    (e1 : Malfunction.t) (v : SemanticsSpec.value) args h1 h2 :
    SemanticsSpec.eval globals locals h1 (Mapply_ (e1, args)) h2 v ->
    isFunction v = false ->
    SemanticsSpec.eval globals locals h1 (Malfunction.Mapply (e1, args ++ [e2]))%list h2 (fail "not a function:  evaluated to: ").
Proof.
  replace e1 with (Mnapply e1 []) by reflexivity.
  generalize (@nil Malfunction.t) at 1 2.
  induction args in e1 |- *; intros l Hleft Hfun; cbn.
  - eapply eval_app_fail; eauto.
  - cbn. destruct args; econstructor.
    * replace (Malfunction.Mapply (Mnapply e1 l, [a])) with
        (Mnapply e1 (l ++ [a])) by now rewrite Mnapply_app. cbn.
      eapply IHargs; eauto.
      cbn in Hleft.
      eapply eval_app_nested_inv with (args := a :: []) in Hleft.
      eapply eval_app_nested_. now rewrite <- app_assoc.
    * replace (Malfunction.Mapply (Mnapply e1 l, [a])) with
        (Mnapply e1 (l ++ [a])) by now rewrite Mnapply_app. cbn.
      eapply IHargs; eauto.
      cbn in Hleft.
      eapply eval_app_nested_inv with (args := a :: t :: args) in Hleft.
      eapply eval_app_nested_. now rewrite <- app_assoc.
Qed.

Lemma Mapply_eval_last `{Heap} f l a Σ locals h h' v:
  eval Σ locals h (Malfunction.Mapply (Mapply_ (f, l),[a])) h' v ->
  eval Σ locals h (Mapply_ (f, (l ++ [a])%list)) h' v.
Proof.
  revert f v h h' a. induction l; cbn; intros ? ? ? ? ? Heval; eauto.
  rewrite app_comm_cons. inversion Heval.
  - eapply Mapply_eval; eauto.
  - eapply Mapply_eval_rec; eauto.
  - subst. eapply Mapply_eval_fail; eauto.
Qed.

Lemma Mapply_u_eval `{Heap} f a Σ locals h v:
  ~ (exists n : Malfunction.t, f = Malfunction.Mapply (n, [])) ->
  eval Σ locals h (Malfunction.Mapply (f,[a])) h v ->
  eval Σ locals h (Mapply_u f a) h v.
Proof.
  intro Hn. destruct (Mapply_u_spec f a Hn).
  - destruct H1 as [? [? [? ?]]]. rewrite H2. subst. clear H2.
    eapply Mapply_eval_last.
  - destruct H1 as [? ?]. rewrite H2. cbn; eauto.
Qed.


Definition heap_incr `{Heap} (h h' : heap) : Prop :=
  forall ptr vs, deref h ptr vs -> deref h' ptr vs.

Lemma heap_incr_refl `{Heap} h : heap_incr h h.
Proof. now intros ptr vs. Qed.

Lemma heap_incr_trans `{Heap} h1 h2 h3 :
  heap_incr h1 h2 -> heap_incr h2 h3 -> heap_incr h1 h3.
Proof. intros H1 H2 ptr vs Hd. now apply H2, H1. Qed.

(* Worlds.  [heap_incr] above is mypatcher's [mem_incr]: it forbids disturbing
   any existing cell, so it only admits backends that allocate.  A world is an
   ownership map from pointers to backends, and [wlek k] — mypatcher's [wlek],
   its [Mem.unchanged_on (fun b _ => W b = Some k)] — only promises to leave the
   cells owned by backend [k] alone.  Everything else may be *mutated*. *)

Definition world `{Pointer} (backend : Type) := pointer -> option backend.

Definition wext `{Pointer} {backend} (W W' : world backend) : Prop :=
  forall p k, W p = Some k -> W' p = Some k.

Definition wlek `{Heap} {backend} (k : backend)
    (W : world backend) (h : heap) (W' : world backend) (h' : heap) : Prop :=
  wext W W' /\ forall ptr vs, W ptr = Some k -> deref h ptr vs -> deref h' ptr vs.

Lemma wext_refl `{Pointer} {backend} (W : world backend) : wext W W.
Proof. now intros p k. Qed.

Lemma wext_trans `{Pointer} {backend} (W1 W2 W3 : world backend) :
  wext W1 W2 -> wext W2 W3 -> wext W1 W3.
Proof. intros H1 H2 p k Hk. now apply H2, H1. Qed.

Lemma wlek_refl `{Heap} {backend} (k : backend) W h : wlek k W h W h.
Proof. split; [ apply wext_refl | now intros ptr vs ]. Qed.

Lemma wlek_trans `{Heap} {backend} (k : backend) W1 h1 W2 h2 W3 h3 :
  wlek k W1 h1 W2 h2 -> wlek k W2 h2 W3 h3 -> wlek k W1 h1 W3 h3.
Proof.
  intros [Hx1 Hu1] [Hx2 Hu2]. split; [ eauto using wext_trans | ].
  intros ptr vs Hown Hd. apply Hu2; [ now apply Hx1 | now apply Hu1 ].
Qed.

Lemma value_ind_strong (P : EWcbvEvalNamed.value -> Prop)
  (Hclos : forall na b env, Forall (fun p => P (snd p)) env -> P (vClos na b env))
  (Hconstr : forall i c args, Forall P args -> P (vConstruct i c args))
  (Hrec : forall b idx env, Forall (fun p => P (snd p)) env -> P (vRecClos b idx env))
  (Hprim : forall p, P (vPrim p))
  (Hlazy : forall p env, Forall (fun p => P (snd p)) env -> P (vLazy p env))
  : forall v, P v.
Proof.
  fix IH 1. intros [na b env | i c args | b idx env | p | p env].
  - apply Hclos.
    revert env. fix IHe 1. intros [| [x v] env]; constructor; [apply IH | apply IHe].
  - apply Hconstr.
    revert args. fix IHa 1. intros [| v args]; constructor; [apply IH | apply IHa].
  - apply Hrec.
    revert env. fix IHe 1. intros [| [x v] env]; constructor; [apply IH | apply IHe].
  - apply Hprim.
  - apply Hlazy.
    revert env. fix IHe 1. intros [| [x v] env]; constructor; [apply IH | apply IHe].
Qed.

Lemma All2_Set_length {A B : Set} (R : A -> B -> Set) l l' :
  EPrimitive.All2_Set R l l' -> #|l| = #|l'|.
Proof. induction 1; cbn; congruence. Qed.

Lemma forallb_impl_In {A} (f g : A -> bool) (l : list A) :
  (forall x, In x l -> f x = true -> g x = true) ->
  forallb f l = true -> forallb g l = true.
Proof.
  intros Himp. induction l as [ | a l IH ]; cbn; [ auto | ].
  intros Hf. apply andb_true_iff in Hf as [ Ha Hl ].
  apply andb_true_iff. split.
  - apply Himp; [ now left | exact Ha ].
  - apply IH; [ intros x Hx; apply Himp; now right | exact Hl ].
Qed.

Lemma wellformed_named_depth Sigma k k' s :
  EWellformed.wellformed (efl := mlf_named_flags) Sigma k s = true ->
  EWellformed.wellformed (efl := mlf_named_flags) Sigma k' s = true.
Proof.
  revert k k'.
  induction s using EInduction.term_forall_list_ind; intros k k' Hwf;
    cbn in *; rtoProp; unfold is_true in *; intuition eauto.
  all: repeat match goal with Hall : All _ _ |- _ => apply All_Forall in Hall end.
  all: repeat match goal with
              | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H as [ ? ? ]
              end.
  all: repeat (apply andb_true_iff; split); auto.
  all: try (match goal with
            | HF : Forall _ ?l, Hf : forallb _ ?l = true |- forallb _ ?l = true =>
                eapply forallb_impl_In; [ | exact Hf ];
                intros q Hq; rewrite Forall_forall in HF; now apply HF
            end).
  all: try (now eauto).
  all: try (unfold EWellformed.wf_fix_gen in *;
            repeat match goal with
                   | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H as [ ? ? ]
                   end;
            repeat (apply andb_true_iff; split); auto).
  all: try (match goal with
            | HF : Forall _ ?l, Hf : forallb _ ?l = true |- forallb _ ?l = true =>
                eapply forallb_impl_In; [ | exact Hf ];
                intros q Hq; rewrite Forall_forall in HF; now apply HF
            end).
  all: try (apply EPrimitive.primProp_impl_test_prim;
            match goal with
            | Hp : EPrimitive.primProp _ ?q, Hf : is_true (EPrimitive.test_prim _ ?q) |- _ =>
                apply EPrimitive.test_prim_impl_primProp in Hf;
                eapply EPrimitive.primProp_impl; [ exact Hp | ];
                intros z Hz; eauto
            end).
  apply EPrimitive.primProp_impl_test_prim.
  apply EPrimitive.test_prim_impl_primProp in H0.
  eapply EPrimitive.primProp_impl;
    [ eapply EPrimitive.primProp_conj; [ exact X | exact H0 ] | ].
  intros z [ Hz1 Hz2 ]. eapply Hz1. exact Hz2.
Qed.

Inductive wf_value (Sigma : EAst.global_declarations) : EWcbvEvalNamed.value -> Prop :=
| wf_vClos na b env :
    EWellformed.wellformed (efl := mlf_named_flags) Sigma 0 b = true ->
    Forall (fun p => wf_value Sigma (snd p)) env ->
    wf_value Sigma (vClos na b env)
| wf_vConstruct i m args num_args :
    lookup_constructor_args Sigma i = Some num_args ->
    nth_error num_args m = Some (List.length args) ->
    Forall (wf_value Sigma) args ->
    wf_value Sigma (vConstruct i m args)
| wf_vRecClos b idx env :
    forallb (fun p => EWellformed.wellformed (efl := mlf_named_flags) Sigma 0 (snd p)) b = true ->
    Forall (fun p => wf_value Sigma (snd p)) env ->
    wf_value Sigma (vRecClos b idx env)
| wf_vPrim p : wf_value Sigma (vPrim p).

Lemma Forall2_map_self {A B} (f : A -> B) (R : A -> B -> Prop) l :
  Forall (fun a => R a (f a)) l -> Forall2 R l (map f l).
Proof. induction 1; simpl; constructor; auto. Qed.

Lemma nth_error_map_inv {A B} (f : A -> B) l n b :
  nth_error (map f l) n = Some b -> exists a, nth_error l n = Some a /\ f a = b.
Proof.
  induction l in n |- *; destruct n; simpl; try discriminate.
  - intros Hb. injection Hb as <-. eauto.
  - apply IHl.
Qed.

Lemma lookup_In_snd (E : EWcbvEvalNamed.environment) y v :
  lookup E y = Some v -> exists p, In p E /\ snd p = v.
Proof.
  unfold lookup.
  destruct (find _ _) as [ [z w] | ] eqn:Ef; intros Hv; [ | discriminate ].
  injection Hv as <-. apply find_some in Ef as [ Hin _ ].
  exists (z, w). split; [ exact Hin | reflexivity ].
Qed.

Lemma lookup_constructor_args_inv Sigma i num_args :
  lookup_constructor_args Sigma i = Some num_args ->
  exists mb ob, EGlobalEnv.lookup_inductive Sigma i = Some (mb, ob) /\
                num_args = map EAst.cstr_nargs ob.(EAst.ind_ctors).
Proof.
  unfold lookup_constructor_args.
  destruct (EGlobalEnv.lookup_inductive Sigma i) as [ [mb ob] | ] eqn:E;
    intros Hq; [ | discriminate ].
  injection Hq as <-. exists mb, ob. split; reflexivity.
Qed.

Lemma lookup_constructor_args_spec Sigma i m mb ob cb :
  EGlobalEnv.lookup_constructor Sigma i m = Some (mb, ob, cb) ->
  EGlobalEnv.lookup_inductive Sigma i = Some (mb, ob) /\
  lookup_constructor_args Sigma i = Some (map EAst.cstr_nargs ob.(EAst.ind_ctors)) /\
  nth_error ob.(EAst.ind_ctors) m = Some cb /\
  nth_error (map EAst.cstr_nargs ob.(EAst.ind_ctors)) m = Some (EAst.cstr_nargs cb).
Proof.
  intros Hq.
  unfold EGlobalEnv.lookup_constructor in Hq.
  unfold lookup_constructor_args.
  destruct (EGlobalEnv.lookup_inductive Sigma i) as [ [mb' ob'] | ] eqn:Eli;
    cbn in Hq; [ | discriminate ].
  destruct (nth_error (EAst.ind_ctors ob') m) as [ cb' | ] eqn:Ec; [ | discriminate ].
  inversion Hq; subst; clear Hq.
  split; [ reflexivity | split; [ reflexivity | split; [ exact Ec | ] ] ].
  now rewrite nth_error_map, Ec.
Qed.

Lemma forall2_nNamed_map l l' :
  Forall2 (fun x y => x = BasicAst.nNamed y) l l' ->
  map (fun nm => BasicAst.string_of_name nm) l = l'.
Proof. induction 1; cbn; [ reflexivity | subst; now f_equal ]. Qed.

Lemma rev_map_string_of_name l l' :
  Forall2 (fun x y => x = BasicAst.nNamed y) l l' ->
  rev_map (fun nm => BasicAst.string_of_name nm) l = List.rev l'.
Proof.
  intros Hf. rewrite rev_map_spec. f_equal. now apply forall2_nNamed_map.
Qed.

Lemma rev_map_mangle_string_of_name l l' :
  Forall2 (fun x y => x = BasicAst.nNamed y) l l' ->
  rev_map (fun nm => mangle (BasicAst.string_of_name nm)) l = map mangle (List.rev l').
Proof.
  intros Hf. rewrite rev_map_spec, map_rev. f_equal.
  rewrite <- (forall2_nNamed_map _ _ Hf). now rewrite map_map.
Qed.


Lemma add_self_not_in `{Heap} nms self bodies G y :
  ~ In y nms ->
  Malfunction.Ident.Map.find y
    (List.fold_right (fun '(x, t) l => Malfunction.Ident.Map.add x t l) G
       (List.mapi (fun n x => (x, RClos (G, self, bodies, n))) nms))
  = Malfunction.Ident.Map.find y G.
Proof.
  unfold List.mapi. generalize 0.
  induction nms as [ | nm nms IH ]; intros n Hnin; cbn; [ reflexivity | ].
  unfold Malfunction.Ident.Map.find, Malfunction.Ident.Map.add, Malfunction.Ident.eqb in *.
  change string with Malfunction.Ident.t in *.
  destruct (eqb_spec y nm).
  - subst. exfalso. apply Hnin. now left.
  - apply IH. intros Hc. apply Hnin. now right.
Qed.


Lemma find_none_not_in (l : list Malfunction.Ident.t) (vs : list EWcbvEvalNamed.value) y :
  List.length l = List.length vs ->
  find (fun x => y == fst x) (map2 pair l vs) = None ->
  ~ In y l.
Proof.
  induction l as [ | a l IH ] in vs |- *; intros Hlen Hf Hin; destruct vs as [ | v vs ];
    cbn in *; try (exfalso; lia); try exact Hin.
  change string with Malfunction.Ident.t in *.
  destruct (eqb_spec y a) as [ -> | Hne ]; [ discriminate | ].
  destruct Hin as [ -> | Hin ]; [ congruence | ].
  eapply (IH vs); [ lia | exact Hf | exact Hin ].
Qed.


Lemma nth_of_nth_error {A} (l : list A) n (x d : A) :
  nth_error l n = Some x -> nth n l d = x.
Proof.
  induction l as [ | a l IH ] in n |- *; destruct n; cbn; try discriminate.
  - now intros [= ->].
  - apply IH.
Qed.


Fixpoint nolazy (t : EAst.term) : bool :=
  match t with
  | EAst.tLazy _ => false
  | EAst.tForce _ => false
  | EAst.tLambda _ b => nolazy b
  | EAst.tLetIn _ d b => nolazy d && nolazy b
  | EAst.tApp f a => nolazy f && nolazy a
  | EAst.tConstruct _ _ args => forallb nolazy args
  | EAst.tCase _ d brs => nolazy d && forallb (fun br => nolazy (snd br)) brs
  | EAst.tFix mfix _ => forallb (fun d => nolazy (EAst.dbody d)) mfix
  | EAst.tProj _ b => nolazy b
  | _ => true
  end.

Inductive nolazy_value : EWcbvEvalNamed.value -> Prop :=
| nl_clos na b env :
    nolazy b -> Forall (fun p => nolazy_value (snd p)) env ->
    nolazy_value (vClos na b env)
| nl_constr i m args :
    Forall nolazy_value args -> nolazy_value (vConstruct i m args)
| nl_recclos mfix idx env :
    forallb (fun p => nolazy (snd p)) mfix ->
    Forall (fun p => nolazy_value (snd p)) env ->
    nolazy_value (vRecClos mfix idx env)
| nl_prim p : nolazy_value (vPrim p).

Definition nolazy_env (Gamma : EWcbvEvalNamed.environment) : Prop :=
  Forall (fun p => nolazy_value (snd p)) Gamma.

Definition nolazy_globals (Sigma : EAst.global_declarations) : Prop :=
  forall c decl body,
    EGlobalEnv.declared_constant Sigma c decl ->
    EAst.cst_body decl = Some body -> nolazy body.

Lemma nolazy_env_add Gamma na v :
  nolazy_env Gamma -> nolazy_value v -> nolazy_env (add na v Gamma).
Proof. intros HG Hv. now constructor. Qed.

Lemma nolazy_env_lookup Gamma y v :
  nolazy_env Gamma -> lookup Gamma y = Some v -> nolazy_value v.
Proof.
  intros HG Hlk. apply lookup_In_snd in Hlk as (q & Hin & <-).
  unfold nolazy_env in HG. rewrite Forall_forall in HG. now apply HG.
Qed.

Lemma nolazy_env_add_multiple nms vs Gamma :
  nolazy_env Gamma -> Forall nolazy_value vs ->
  nolazy_env (add_multiple nms vs Gamma).
Proof.
  intros HG Hvs. revert nms.
  induction Hvs as [ | v vs Hv Hvs IH ]; intros nms; cbn.
  - destruct nms; exact HG.
  - destruct nms as [ | nm nms ]; cbn; [ exact HG | ].
    apply nolazy_env_add; [ apply IH | exact Hv ].
Qed.

Lemma nolazy_fix_env mfix Genv :
  forallb (fun p => nolazy (snd p)) mfix -> nolazy_env Genv ->
  Forall nolazy_value (fix_env mfix Genv).
Proof.
  intros Hm HG. unfold fix_env.
  generalize #|mfix| as n. induction n as [ | n IH ]; cbn; [ constructor | ].
  constructor; [ now constructor | exact IH ].
Qed.


Lemma nolazy_constr_args i m args :
  nolazy_value (vConstruct i m args) -> Forall nolazy_value args.
Proof. intros Hv. now inversion Hv. Qed.

Lemma In_map2_inv {A B C} (f : A -> B -> C) l1 l2 x :
  In x (map2 f l1 l2) -> exists u v, In v l2 /\ x = f u v.
Proof.
  induction l1 as [ | u l1 IH ] in l2 |- *; destruct l2 as [ | v l2 ]; cbn; try contradiction.
  intros [ <- | Hin ].
  - exists u, v. split; [ now left | reflexivity ].
  - destruct (IH _ Hin) as (u' & v' & Hv & ->).
    exists u', v'. split; [ now right | reflexivity ].
Qed.

Definition wf_env_val (Sigma : EAst.global_declarations)
    (Gamma : EWcbvEvalNamed.environment) : Prop :=
  Forall (fun p => wf_value Sigma (snd p)) Gamma.

Definition wf_globals (Sigma : EAst.global_declarations) : Prop :=
  EWellformed.wf_glob (efl := mlf_named_flags) Sigma.

(* The malfunction flags set [has_tLazy_Force := false], so well-formedness
   already rules out [tLazy]/[tForce] syntactically.  These four bridges turn
   the three [nolazy] hypotheses of [forward_sim] into consequences of the
   well-formedness hypotheses it already takes, which is what lets the
   framework route avoid [unsupported_lazy] and [unsupported_force]. *)

Lemma wellformed_nolazy Sigma k s :
  EWellformed.wellformed (efl := mlf_named_flags) Sigma k s -> nolazy s.
Proof.
  revert k.
  induction s using EInduction.term_forall_list_ind; intros k Hwf;
    cbn in *; rtoProp; unfold is_true in *; auto.
  all: repeat match goal with Hall : All _ _ |- _ => apply All_Forall in Hall end.
  all: unfold EWellformed.wf_fix_gen in *.
  all: repeat match goal with
              | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H as [ ? ? ]
              end.
  all: repeat split; eauto.
  all: try (match goal with
            | HF : Forall _ ?l, Hf : forallb _ ?l = true |- forallb _ ?l = true =>
                eapply forallb_impl_In; [ | exact Hf ];
                intros q Hq; rewrite Forall_forall in HF; now eapply HF
            end).
  all: try discriminate.
Qed.

Lemma wf_value_nolazy Sigma v : wf_value Sigma v -> nolazy_value v.
Proof.
  revert v.
  eapply (value_ind_strong (fun v => wf_value Sigma v -> nolazy_value v)).
  - intros na b env IH Hwf. inversion Hwf; subst.
    constructor; [ eapply wellformed_nolazy; eassumption | ].
    rewrite Forall_forall in IH |- *. intros p Hp. apply IH; [ exact Hp | ].
    match goal with Hf : Forall _ env |- _ =>
      rewrite Forall_forall in Hf; now apply Hf end.
  - intros i c args IH Hwf. inversion Hwf; subst.
    constructor. rewrite Forall_forall in IH |- *. intros p Hp. apply IH; [ exact Hp | ].
    match goal with Hf : Forall _ args |- _ =>
      rewrite Forall_forall in Hf; now apply Hf end.
  - intros b idx env IH Hwf. inversion Hwf; subst.
    constructor.
    + match goal with Hf : forallb _ b = true |- _ =>
        eapply forallb_impl_In; [ | exact Hf ] end.
      intros q Hq Hq'. cbn in Hq' |- *. eapply wellformed_nolazy; eassumption.
    + rewrite Forall_forall in IH |- *. intros p Hp. apply IH; [ exact Hp | ].
      match goal with Hf : Forall _ env |- _ =>
        rewrite Forall_forall in Hf; now apply Hf end.
  - intros p Hwf. constructor.
  - intros p env IH Hwf. inversion Hwf.
Qed.

Lemma wf_env_val_nolazy Sigma Gamma : wf_env_val Sigma Gamma -> nolazy_env Gamma.
Proof.
  unfold wf_env_val, nolazy_env. intros HG.
  rewrite Forall_forall in HG |- *. intros p Hp.
  eapply wf_value_nolazy. now apply HG.
Qed.

Lemma wf_globals_body Sigma c decl body :
  wf_globals Sigma ->
  EGlobalEnv.declared_constant Sigma c decl ->
  EAst.cst_body decl = Some body ->
  EWellformed.wellformed (efl := mlf_named_flags) Sigma 0 body.
Proof.
  intros Hwf Hdecl Hbody.
  unfold EGlobalEnv.declared_constant in Hdecl.
  eapply EWellformed.lookup_env_wellformed in Hdecl; [ | exact Hwf ].
  cbn in Hdecl. now rewrite Hbody in Hdecl.
Qed.

Lemma wf_globals_nolazy Sigma : wf_globals Sigma -> nolazy_globals Sigma.
Proof.
  intros Hwf c decl body Hdecl Hbody.
  eapply wellformed_nolazy. eapply wf_globals_body; eassumption.
Qed.

Lemma wf_env_add Sigma Gamma na v :
  wf_env_val Sigma Gamma -> wf_value Sigma v -> wf_env_val Sigma (add na v Gamma).
Proof. intros HG Hv. now constructor. Qed.

Lemma wf_env_lookup Sigma Gamma y v :
  wf_env_val Sigma Gamma -> lookup Gamma y = Some v -> wf_value Sigma v.
Proof.
  intros HG Hlk. apply lookup_In_snd in Hlk as (q & Hin & <-).
  unfold wf_env_val in HG. rewrite Forall_forall in HG. now apply HG.
Qed.

Lemma wf_env_add_multiple Sigma nms vs Gamma :
  wf_env_val Sigma Gamma -> Forall (wf_value Sigma) vs ->
  wf_env_val Sigma (add_multiple nms vs Gamma).
Proof.
  intros HG Hvs. revert nms.
  induction Hvs as [ | v vs Hv Hvs IH ]; intros nms; cbn.
  - destruct nms; exact HG.
  - destruct nms as [ | nm nms ]; cbn; [ exact HG | ].
    apply wf_env_add; [ apply IH | exact Hv ].
Qed.

Lemma wf_fix_env Sigma mfix Genv :
  forallb (fun p => EWellformed.wellformed (efl := mlf_named_flags) Sigma 0 (snd p)) mfix = true ->
  wf_env_val Sigma Genv -> Forall (wf_value Sigma) (fix_env mfix Genv).
Proof.
  intros Hm HG. unfold fix_env.
  generalize #|mfix| as n. induction n as [ | n IH ]; cbn; [ constructor | ].
  constructor; [ now constructor | exact IH ].
Qed.

Lemma wf_recclos_inv Sigma mfix idx env :
  wf_value Sigma (vRecClos mfix idx env) ->
  forallb (fun p => EWellformed.wellformed (efl := mlf_named_flags) Sigma 0 (snd p)) mfix /\
  wf_env_val Sigma env.
Proof. intros Hw; inversion Hw; subst; split; assumption. Qed.

Lemma wf_clos_inv Sigma na b env :
  wf_value Sigma (vClos na b env) ->
  EWellformed.wellformed (efl := mlf_named_flags) Sigma 0 b /\ wf_env_val Sigma env.
Proof. intros Hw; inversion Hw; subst; split; assumption. Qed.

Lemma wf_constr_args Sigma i m args :
  wf_value Sigma (vConstruct i m args) -> Forall (wf_value Sigma) args.
Proof. intros Hw; inversion Hw; subst; assumption. Qed.

Lemma eval_wf Sigma Gamma s t :
  wf_globals Sigma ->
  EWcbvEvalNamed.eval Sigma Gamma s t ->
  EWellformed.wellformed (efl := mlf_named_flags) Sigma 0 s ->
  wf_env_val Sigma Gamma ->
  wf_value Sigma t.
Proof.
  intros Hglob Heval.
  induction Heval; cbn; intros Hs HG; rtoProp; unfold is_true in *;
    try match goal with Hb : false = true |- _ => discriminate Hb end.
  - eapply wf_env_lookup; eassumption.
  - specialize (IHHeval1 ltac:(assumption) HG). inversion IHHeval1 as [ ? ? ? Hb Henv | | | ]; subst.
    specialize (IHHeval2 ltac:(assumption) HG).
    eapply IHHeval3; [ exact Hb | now apply wf_env_add ].
  - apply wf_vClos; [ eapply wellformed_named_depth; exact Hs | assumption ].
  - specialize (IHHeval1 ltac:(eapply wellformed_named_depth; eassumption) HG).
    eapply IHHeval2; [ eapply wellformed_named_depth; eassumption
                     | now apply wf_env_add ].
  - specialize (IHHeval1 H1 HG).
    inversion IHHeval1 as [ | ? ? ? ? Hla Hnth Hargs | | ]; subst.
    eapply IHHeval2.
    + rewrite forallb_forall in H0. apply nth_error_In in e1.
      specialize (H0 _ e1). eapply wellformed_named_depth; exact H0.
    + apply wf_env_add_multiple; assumption.
  - specialize (IHHeval1 H HG).
    inversion IHHeval1 as [ | | ? ? ? Hbod Henv | ]; subst.
    specialize (IHHeval3 H0 HG).
    eapply IHHeval2.
    + unfold is_true in Hbod. rewrite forallb_forall in Hbod.
      apply nth_error_In in e0. specialize (Hbod _ e0). cbn in Hbod.
      rtoProp. eapply wellformed_named_depth; eassumption.
    + apply wf_env_add; [ | assumption ].
      apply wf_env_add_multiple; [ assumption | ].
      apply wf_fix_env; assumption.
  - apply wf_vRecClos; [ | assumption ].
    unfold EWellformed.wf_fix_gen in H0.
    apply andb_true_iff in H0 as [ H0 Hbod ].
    rewrite forallb_forall. intros q Hq.
    apply In_map2_inv in Hq as (u & d & Hd & ->). cbn.
    rewrite forallb_forall in Hbod. specialize (Hbod _ Hd). cbn in Hbod.
    eapply wellformed_named_depth; exact Hbod.
  - eapply IHHeval; [ | constructor ].
    unfold EGlobalEnv.declared_constant in *.
    match goal with
    | Hl : EGlobalEnv.lookup_env Sigma _ = Some _, Hb : EAst.cst_body _ = Some _ |- _ =>
        pose proof (EWellformed.lookup_env_wellformed Hglob Hl) as Hd;
        cbn in Hd; rewrite Hb in Hd; exact Hd
    end.
  - destruct (lookup_constructor_args_spec _ _ _ _ _ _ e) as (Hli & Hla & Hnth & Hnth2).
    econstructor; [ exact Hla | | ].
    + rewrite Hnth2. f_equal.
      assert (Hlen : #|args'| = #|args|) by (symmetry; eapply All2_Set_length; exact a).
      unfold EGlobalEnv.lookup_inductive, EGlobalEnv.lookup_minductive in Hli.
      cbn in Hli.
      destruct (EGlobalEnv.lookup_env Sigma (Kernames.inductive_mind ind))
        as [ [ | md ] | ] eqn:Hle; cbn in Hli, H0; try discriminate.
      destruct (nth_error (EAst.ind_bodies md) (Kernames.inductive_ind ind))
        as [ ib | ] eqn:Hib; cbn in Hli, H0; try discriminate.
      inversion Hli; subst.
      rewrite Hnth in H0. cbn in H0.
      pose proof (EWellformed.lookup_env_wellformed Hglob Hle) as Hd.
      cbn in Hd. unfold EWellformed.wf_minductive in Hd.
      apply andb_true_iff in Hd as [ Hnp0 _ ]. cbn in Hnp0.
      apply eqb_eq in Hnp0. apply eqb_eq in H0.
      rewrite Hlen. lia.
    + clear -IHa H1 HG.
      revert H1 IHa.
      induction a as [ | x y xs ys r a IH ]; cbn; intros H1 IHa; [ constructor | ].
      apply andb_true_iff in H1 as [ Hx Hl ].
      destruct IHa as [ IH1 IH2 ].
      constructor; [ now apply IH1 | now apply IH ].
  - destruct (lookup_constructor_args_spec _ _ _ _ _ _ e) as (Hli & Hla & Hnth & Hnth2).
    econstructor; [ exact Hla | | constructor ].
    rewrite Hnth2. f_equal.
    unfold EGlobalEnv.lookup_inductive, EGlobalEnv.lookup_minductive in Hli.
    cbn in Hli.
    destruct (EGlobalEnv.lookup_env Sigma (Kernames.inductive_mind ind))
      as [ [ | md ] | ] eqn:Hle; cbn in Hli, H0; try discriminate.
    destruct (nth_error (EAst.ind_bodies md) (Kernames.inductive_ind ind))
      as [ ib | ] eqn:Hib; cbn in Hli, H0; try discriminate.
    inversion Hli; subst.
    rewrite Hnth in H0. cbn in H0.
    pose proof (EWellformed.lookup_env_wellformed Hglob Hle) as Hd.
    cbn in Hd. unfold EWellformed.wf_minductive in Hd.
    apply andb_true_iff in Hd as [ Hnp0 _ ]. cbn in Hnp0.
    apply eqb_eq in Hnp0. apply eqb_eq in H0. cbn. lia.
  - constructor.
Qed.

Lemma eval_wf_args Sigma Gamma args args' :
  wf_globals Sigma ->
  EPrimitive.All2_Set (EWcbvEvalNamed.eval Sigma Gamma) args args' ->
  forallb (EWellformed.wellformed (efl := mlf_named_flags) Sigma 0) args ->
  wf_env_val Sigma Gamma ->
  Forall (wf_value Sigma) args'.
Proof.
  intros Hg Ha. induction Ha; cbn; intros Hw He; [ constructor | ].
  apply andb_true_iff in Hw as [ Hx Hl ].
  constructor; [ eapply eval_wf; eassumption | now apply IHHa ].
Qed.

(* [wf_value] records the constructor's arity, so a well-formed constructor
   value is fully applied.  This is what [uci_correct]'s full-application
   hypothesis is discharged from. *)
Lemma wf_value_nth Sigma i m args num_args :
  wf_value Sigma (EWcbvEvalNamed.vConstruct i m args) ->
  lookup_constructor_args Sigma i = Some num_args ->
  nth_error num_args m = Some (List.length args).
Proof. intros Hw Hlk. inversion Hw; subst. congruence. Qed.



Lemma eval_nolazy Sigma Gamma s t :
  nolazy_globals Sigma ->
  EWcbvEvalNamed.eval Sigma Gamma s t ->
  nolazy s -> nolazy_env Gamma -> nolazy_value t.
Proof.
  intros Hglob Heval.
  induction Heval; cbn; intros Hs HG; rtoProp; unfold is_true in *;
    try match goal with Hb : false = true |- _ => discriminate Hb end.
  - eapply nolazy_env_lookup; eassumption.
  - specialize (IHHeval1 ltac:(assumption) HG). inversion IHHeval1; subst.
    specialize (IHHeval2 ltac:(assumption) HG).
    eapply IHHeval3; [ assumption | now apply nolazy_env_add ].
  - constructor; assumption.
  - specialize (IHHeval1 ltac:(assumption) HG).
    eapply IHHeval2; [ assumption | now apply nolazy_env_add ].
  - specialize (IHHeval1 ltac:(assumption) HG).
    inversion IHHeval1 as [ | ? ? ? Hargs | | ]; subst.
    eapply IHHeval2.
    + rewrite forallb_forall in H0. apply nth_error_In in e1. now apply (H0 _ e1).
    + apply nolazy_env_add_multiple; assumption.
  - specialize (IHHeval1 ltac:(assumption) HG).
    inversion IHHeval1 as [ | | ? ? ? Hbod Henv | ]; subst.
    specialize (IHHeval3 ltac:(assumption) HG).
    eapply IHHeval2.
    + unfold is_true in Hbod. rewrite forallb_forall in Hbod.
      match goal with Hn : nth_error mfix _ = Some _ |- _ =>
        apply nth_error_In in Hn; specialize (Hbod _ Hn) end.
      cbn in Hbod. exact Hbod.
    + apply nolazy_env_add; [ | assumption ].
      apply nolazy_env_add_multiple; [ assumption | ].
      now apply nolazy_fix_env.
  - constructor; [ | assumption ].
    unfold is_true in *. rewrite forallb_forall. intros q Hq.
    apply In_map2_inv in Hq as (u & d & Hd & ->). cbn.
    rewrite forallb_forall in Hs. now apply Hs.
  - eapply IHHeval; [ | constructor ].
    eapply Hglob; eassumption.
  - constructor.
    unfold is_true in Hs. rewrite forallb_forall in Hs.
    clear - a IHa Hs HG.
    induction a; cbn in *; constructor.
    + destruct IHa as [IH1 _]. apply IH1; [ apply Hs; now left | exact HG ].
    + destruct IHa as [_ IH2]. eapply IHa0; [ exact IH2 | ].
      intros q Hq. apply Hs. now right.
  - constructor. constructor.
  - constructor.
Qed.

Section Correctness.

  Context `{Heap}.
  Variable Sigma : EAst.global_declarations.
  Variable uci : Kernames.inductive -> list nat -> nat -> constr_impl.
  Variable uei : Kernames.inductive -> list nat -> elim_impl.
  Variable upi : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl.
  (* The abstract type of backends, and the backend owning a given source
     value, exactly as mypatcher's [Variable backend: Type] / [vbackend]. *)
  Variable backend : Type.
  Variable vbackend : EWcbvEvalNamed.value -> backend.
  Variable inv : world backend -> heap -> EWcbvEvalNamed.value -> SemanticsSpec.value -> Prop.

  Definition elim_hit (i : Kernames.inductive) (num_args : list nat) (m n : nat)
      (h : heap) (x : SemanticsSpec.value) (P : list SemanticsSpec.value -> Prop) : Prop :=
    forall globals locals discr brs nms br,
      (* The eliminator is handed a *variable*, never the scrutinee expression:
         [compile]'s [tCase] binds it with an [Mlet] first.  So [discr] may be
         re-read at any heap, which is what lets [uei] mention it once per
         field without re-running the scrutinee. *)
      (forall hx, SemanticsSpec.eval globals locals hx discr hx x) ->
      nth_error brs m = Some (nms, br) ->
      List.length nms = n ->
      NoDup nms ->
      nth_error num_args m = Some n ->
      List.length num_args < BinInt.Z.to_nat Malfunction.Int63.wB ->
      n < int_to_nat PArray.max_length ->
      exists ws,
        P ws /\ List.length ws = n /\
        forall h' v,
          SemanticsSpec.eval globals (Mcase.add_multiple nms ws locals) h br h' v ->
          SemanticsSpec.eval globals locals h (uei i num_args discr brs) h' v.

  (* Both directions, but only at names in the image of [mangle].  The second
     conjunct is what pins [G] to be the compiled environment; it survives the
     compiler's own binders because [discr_ident] is not a mangled name. *)
  Definition env_rel (R : EWcbvEvalNamed.value -> SemanticsSpec.value -> Prop)
      (env : list (Kernames.ident * EWcbvEvalNamed.value))
      (G : @Malfunction.Ident.Map.t SemanticsSpec.value) : Prop :=
    (forall y v, lookup env y = Some v -> R v (Malfunction.Ident.Map.find (mangle y) G))
    /\ (forall y, lookup env y = None ->
          Malfunction.Ident.Map.find (mangle y) G = fail "notfound").

  (* Closures are described observationally, in mypatcher's [apply_hit] style
     (LowerClightCorrect.v's [vr_thunk]): instead of pinning [x] to a [Func]
     literal we say what applying it does.  Nothing else can: a closure built
     under the scrutinee binder carries [add discr_ident xd G] where one built
     outside carries [G], and the two are extensionally different maps even
     though they behave identically on every name the body can mention. *)
  Definition apply_hit (na : Kernames.ident) (b : EAst.term)
      (G : @Malfunction.Ident.Map.t SemanticsSpec.value)
      (x : SemanticsSpec.value) : Prop :=
    forall globals locals e1 e2 h0 h1 h2 h3 v2 v,
      ~ (exists t', e1 = Malfunction.Mapply (t', [])) ->
      SemanticsSpec.eval globals locals h0 e1 h1 x ->
      SemanticsSpec.eval globals locals h1 e2 h2 v2 ->
      SemanticsSpec.eval globals (Malfunction.Ident.Map.add (mangle na) v2 G) h2
        (compile Sigma uci uei upi b) h3 v ->
      SemanticsSpec.eval globals locals h0 (Mapply_u e1 e2) h3 v.

  Definition rec_bodies (mfix : list (Kernames.ident * EAst.term)) : list rec_value :=
    map (fun '(_, b) =>
           match b with
           | EAst.tLambda na bd =>
               RFunc (mangle (BasicAst.string_of_name na), compile Sigma uci uei upi bd)
           | _ => Bad_recursive_value
           end) mfix.

  Definition rec_self (mfix : list (Kernames.ident * EAst.term)) : list Malfunction.Ident.t :=
    map (fun p => mangle (fst p)) mfix.

  Definition rec_apply_hit (mfix : list (Kernames.ident * EAst.term)) (idx : nat)
      (G : @Malfunction.Ident.Map.t SemanticsSpec.value)
      (x : SemanticsSpec.value) : Prop :=
    forall globals locals e1 e2 h0 h1 h2 h3 v2 v na' na body,
      nth_error mfix idx = Some (na', EAst.tLambda (BasicAst.nNamed na) body) ->
      ~ (exists t', e1 = Malfunction.Mapply (t', [])) ->
      SemanticsSpec.eval globals locals h0 e1 h1 x ->
      SemanticsSpec.eval globals locals h1 e2 h2 v2 ->
      SemanticsSpec.eval globals
        (Malfunction.Ident.Map.add (mangle na) v2
           (add_self (rec_self mfix) (rec_bodies mfix) G)) h2
        (compile Sigma uci uei upi body) h3 v ->
      SemanticsSpec.eval globals locals h0 (Mapply_u e1 e2) h3 v.

  Lemma apply_hit_Func na b G :
    apply_hit na b G (Func (G, mangle na, compile Sigma uci uei upi b)).
  Proof.
    intros globals locals e1 e2 h0 h1 h2 h3 v2 v Hnn He1 He2 Hbody.
    destruct (Mapply_u_spec e1 e2) as [(fn & arg & E & Hu) | (E & Hu) ];
      [ exact Hnn | rewrite Hu | rewrite Hu ].
    - rewrite Mapply_spec; [ | destruct arg; cbn; congruence ].
      eapply Mapply_eval; [ rewrite <- E; exact He1 | exact He2 | exact Hbody ].
    - cbn. econstructor; [ exact He1 | exact He2 | exact Hbody ].
  Qed.

  Lemma rec_apply_hit_RClos mfix idx G :
    rec_apply_hit mfix idx G (RClos (G, rec_self mfix, rec_bodies mfix, idx)).
  Proof.
    intros globals locals e1 e2 h0 h1 h2 h3 v2 v na' na body Hnth Hnn He1 He2 Hbody.
    assert (Hb : nth idx (rec_bodies mfix) Bad_recursive_value
                 = RFunc (mangle na, compile Sigma uci uei upi body)).
    { eapply nth_of_nth_error. unfold rec_bodies. now rewrite nth_error_map, Hnth. }
    destruct (Mapply_u_spec e1 e2) as [(fn & arg & E & Hu) | (E & Hu) ];
      [ exact Hnn | rewrite Hu | rewrite Hu ].
    - rewrite Mapply_spec; [ | destruct arg; cbn; congruence ].
      eapply Mapply_eval_rec; [ exact Hb | rewrite <- E; exact He1 | exact He2 | exact Hbody ].
    - cbn. eapply Mapply_eval_rec with (args := []);
        [ exact Hb | exact He1 | exact He2 | exact Hbody ].
  Qed.

  Inductive val_rel : world backend -> heap -> EWcbvEvalNamed.value -> SemanticsSpec.value -> Prop :=
  | vr_construct W h i m args num_args x :
      lookup_constructor_args Sigma i = Some num_args ->
      (forall W' h', wlek (vbackend (vConstruct i m args)) W h W' h' ->
         inv W' h' (vConstruct i m args) x) ->
      (forall W' h', wlek (vbackend (vConstruct i m args)) W h W' h' ->
         elim_hit i num_args m (List.length args) h' x (Forall2 (val_rel W' h') args)) ->
      val_rel W h (vConstruct i m args) x
  | vr_clos W h na b env G x :
      (* [isFunction] is the shape constraint mypatcher's [vr_thunk] spells as
         [val_casted x tvalp]: the representation is free, but it must still be
         recognisable as a function. *)
      SemanticsSpec.isFunction x = true ->
      env_rel (val_rel W h) env G ->
      apply_hit na b G x ->
      val_rel W h (vClos na b env) x
  | vr_recclos W h mfix idx env G x :
      SemanticsSpec.isFunction x = true ->
      env_rel (val_rel W h) env G ->
      rec_apply_hit mfix idx G x ->
      val_rel W h (vRecClos mfix idx env) x
  | vr_prim W h v : val_rel W h (vPrim v) (to_primitive v).

  (* mypatcher's [wpres]: the world extends and every related pair survives.
     This replaces [heap_incr] as the notion of an acceptable step. *)
  Definition wpres (W : world backend) (h : heap) (W' : world backend) (h' : heap) : Prop :=
    wext W W' /\ forall v x, val_rel W h v x -> val_rel W' h' v x.

  Lemma wpres_refl W h : wpres W h W h.
  Proof. split; [ apply wext_refl | now intros v x ]. Qed.

  Lemma wpres_trans W1 h1 W2 h2 W3 h3 :
    wpres W1 h1 W2 h2 -> wpres W2 h2 W3 h3 -> wpres W1 h1 W3 h3.
  Proof.
    intros [Hx1 Hp1] [Hx2 Hp2]. split; [ eauto using wext_trans | ].
    intros v x Hr. now apply Hp2, Hp1.
  Qed.

  Lemma Forall2_val_rel_wpres W h W' h' vs xs :
    wpres W h W' h' -> Forall2 (val_rel W h) vs xs -> Forall2 (val_rel W' h') vs xs.
  Proof.
    intros [_ Hp]. induction 1; constructor; [ now apply Hp | assumption ].
  Qed.

  Lemma val_rel_open W h v x : val_rel W h v x -> forall i m args,
      v = vConstruct i m args -> inv W h v x.
  Proof.
    intros Hr; destruct Hr; intros; try discriminate.
    match goal with Heq : vConstruct _ _ _ = vConstruct _ _ _ |- _ => inversion Heq; subst end.
    eauto using wlek_refl.
  Qed.

  Lemma val_rel_hit W h i m args x :
    val_rel W h (vConstruct i m args) x ->
    exists num_args, lookup_constructor_args Sigma i = Some num_args /\
      forall W' h', wlek (vbackend (vConstruct i m args)) W h W' h' ->
        elim_hit i num_args m (List.length args) h' x (Forall2 (val_rel W' h') args).
  Proof. intros Hr; inversion Hr; subst; eauto. Qed.

  Lemma In_mangle_inv y l : In (mangle y) (map mangle l) -> In y l.
  Proof.
    intros Hin. apply in_map_iff in Hin as (z & Hz & Hin).
    now apply mangle_inj in Hz as ->.
  Qed.

  Lemma NoDup_map_mangle l : NoDup l -> NoDup (map mangle l).
  Proof.
    induction 1 as [ | z l Hni Hnd IH ]; cbn; constructor; [ | exact IH ].
    intros Hin. apply Hni. now apply In_mangle_inv.
  Qed.

  Lemma env_rel_add R Gamma Gamma' na v x :
    env_rel R Gamma Gamma' -> R v x ->
    env_rel R (add na v Gamma) (Malfunction.Ident.Map.add (mangle na) x Gamma').
  Proof.
    intros [Hs Hn] Hvx. split.
    - intros y w Hlk. rewrite lookup_add in Hlk.
      unfold Malfunction.Ident.Map.find, Malfunction.Ident.Map.add, Malfunction.Ident.eqb.
      change string with Malfunction.Ident.t in *.
      destruct (eqb_spec (mangle y) (mangle na)) as [Hy | Hy].
      + apply mangle_inj in Hy. subst. rewrite eqb_refl in Hlk.
        injection Hlk as <-. exact Hvx.
      + assert (Hne : y <> na) by (intros ->; now apply Hy).
        destruct (eqb_spec y na); [ contradiction | ].
        now apply Hs.
    - intros y Hlk. rewrite lookup_add in Hlk.
      unfold Malfunction.Ident.Map.find, Malfunction.Ident.Map.add, Malfunction.Ident.eqb.
      change string with Malfunction.Ident.t in *.
      destruct (eqb_spec (mangle y) (mangle na)) as [Hy | Hy].
      + apply mangle_inj in Hy. subst. rewrite eqb_refl in Hlk. discriminate.
      + assert (Hne : y <> na) by (intros ->; now apply Hy).
        destruct (eqb_spec y na); [ contradiction | ].
        now apply Hn.
  Qed.

  Lemma env_rel_add_multiple R nms vs ws Gamma Gamma' :
    env_rel R Gamma Gamma' -> Forall2 R vs ws ->
    env_rel R (add_multiple nms vs Gamma) (Mcase.add_multiple (map mangle nms) ws Gamma').
  Proof.
    intros HG Hvw. revert nms.
    induction Hvw as [ | v w vs ws Hvw Hrest IH ]; intros nms; cbn.
    - destruct nms; exact HG.
    - destruct nms as [ | nm nms ]; cbn; [ exact HG | ].
      apply env_rel_add; [ apply IH | exact Hvw ].
  Qed.

  Lemma env_rel_wpres Gamma Gamma' W h W' h' :
    wpres W h W' h' ->
    env_rel (val_rel W h) Gamma Gamma' ->
    env_rel (val_rel W' h') Gamma Gamma'.
  Proof.
    intros [_ Hp] [Hs Hn]. split; [ | exact Hn ].
    intros y v Hlk. now apply Hp, Hs.
  Qed.

  Lemma vr_recclos_alt W h mfix idx Genv G self bodies :
    self = rec_self mfix ->
    bodies = rec_bodies mfix ->
    env_rel (val_rel W h) Genv G ->
    val_rel W h (vRecClos mfix idx Genv) (RClos (G, self, bodies, idx)).
  Proof.
    intros -> -> HG. econstructor;
      [ reflexivity | exact HG | apply rec_apply_hit_RClos ].
  Qed.

  Lemma env_rel_add_self W h mfix recs Genv G self bodies :
    Forall2 (fun '(na1, e1) '(na2, e2) => na1 = mangle na2 /\ e1 = compile Sigma uci uei upi e2) recs mfix ->
    env_rel (val_rel W h) Genv G ->
    NoDup (map fst recs) ->
    forallb (fun b => EAst.isLambda b.2) mfix ->
    self = map fst recs ->
    bodies = RFunc_build (map snd recs) ->
    env_rel (val_rel W h)
      (add_multiple (List.rev (map fst mfix)) (fix_env mfix Genv) Genv)
      (add_self self bodies G).
  Proof.
    intros Hall HGenv Hdup Hlam -> ->.
    assert (Hnames : map fst recs = map (fun p => mangle (fst p)) mfix).
    { clear - Hall. induction Hall; cbn; f_equal; eauto.
      destruct x, y; cbn in *;
      match goal with Hp : _ /\ _ |- _ => destruct Hp end; congruence. }
    assert (Hbodies : RFunc_build (map snd recs) =
              map (fun '(_, b) =>
                     match b with
                     | EAst.tLambda na bd =>
                         RFunc (mangle (BasicAst.string_of_name na), compile Sigma uci uei upi bd)
                     | _ => Bad_recursive_value
                     end) mfix).
    { unfold RFunc_build. clear - Hall Hlam. induction Hall; cbn in *; f_equal; rtoProp; eauto.
      destruct x, y; cbn in *; rtoProp.
      match goal with Hp : _ /\ _ |- _ => destruct Hp end; subst.
      match goal with b : EAst.term |- _ => destruct b end; cbn in *; eauto. now simp compile. }
    assert (Hlenm : List.length (List.rev (map fst mfix)) = List.length (fix_env mfix Genv))
      by now rewrite List.length_rev, length_map, fix_env_length.
    split.
    - intros y v Hlk. rewrite lookup_multiple in Hlk; [ | exact Hlenm ].
      destruct (find _ _) as [ [na' v'] | ] eqn:E.
      + injection Hlk as <-.
        eapply find_some in E as [Hin Heq]. cbn in Heq.
        eapply eqb_eq in Heq. subst na'.
        eapply In_nth_error in Hin as [idx Hnth].
        eapply PCUICReduction.nth_error_map2 in Hnth as (na_ & v_ & [H1 H2] & [= <- <-]).
        assert (Hidx : idx < #|mfix|).
        { erewrite <- fix_env_length. eapply nth_error_Some. rewrite H2. congruence. }
        rewrite nth_error_fix_env in H2; [ | exact Hidx ].
        inversion H2; subst; clear H2.
        rewrite nth_error_rev_inv in H1; [ | now rewrite length_map ].
        rewrite length_map in H1.
        rewrite nth_error_map in H1.
        destruct (nth_error mfix _) eqn:Em; cbn in *; inversion H1; subst; clear H1.
        eapply Forall2_nth_error_Some_r in Hall as Hs; [ | exact Em ].
        destruct Hs as (r & Hr & Hpair). destruct r as [rna rb]. destruct p as [mna mb].
        destruct Hpair as [-> ->].
        erewrite find_add_self; [ | exact Hdup | exact Hr ].
        eapply vr_recclos_alt; [ exact Hnames | exact Hbodies | exact HGenv ].
      + assert (Hni : ~ In (mangle y) (map fst recs)).
        { rewrite Hnames.
          rewrite <- (map_map fst mangle).
          intros Hin%In_mangle_inv. revert Hin. rewrite in_rev.
          eapply find_none_not_in; [ exact Hlenm | exact E ]. }
        unfold add_self, add_recs. rewrite add_self_not_in; [ | exact Hni ].
        now apply (proj1 HGenv).
    - intros y Hlk. rewrite lookup_multiple in Hlk; [ | exact Hlenm ].
      destruct (find _ _) as [ [na' v'] | ] eqn:E; [ discriminate | ].
      assert (Hni : ~ In (mangle y) (map fst recs)).
      { rewrite Hnames.
        rewrite <- (map_map fst mangle).
        intros Hin%In_mangle_inv. revert Hin. rewrite in_rev.
        eapply find_none_not_in; [ exact Hlenm | exact E ]. }
      unfold add_self, add_recs. rewrite add_self_not_in; [ | exact Hni ].
      now apply (proj2 HGenv).
  Qed.

  Lemma env_rel_add_self_compiled W h mfix Genv G :
    env_rel (val_rel W h) Genv G ->
    NoDup (map fst mfix) ->
    forallb (fun b => EAst.isLambda b.2) mfix ->
    env_rel (val_rel W h)
      (add_multiple (List.rev (map fst mfix)) (fix_env mfix Genv) Genv)
      (add_self (rec_self mfix) (rec_bodies mfix) G).
  Proof.
    intros HGenv Hdup Hlam. unfold rec_self, rec_bodies.
    eapply (env_rel_add_self W h mfix
              (map (fun p : Kernames.ident * EAst.term =>
                      (mangle (fst p), compile Sigma uci uei upi (snd p))) mfix) Genv G).
    - clear. induction mfix as [ | [na b] mfix IH ]; cbn; constructor; auto.
    - exact HGenv.
    - assert (Heq : map fst (map (fun p : Kernames.ident * EAst.term =>
                      (mangle (fst p), compile Sigma uci uei upi (snd p))) mfix)
                    = map mangle (map fst mfix))
        by (rewrite !map_map; reflexivity).
      rewrite Heq. now apply NoDup_map_mangle.
    - exact Hlam.
    - now rewrite map_map.
    - unfold RFunc_build. rewrite !map_map. clear - Hlam.
      induction mfix as [ | [na b] mfix IH ]; cbn in *; [ reflexivity | ].
      rtoProp. destruct b; cbn in *; try discriminate; f_equal; [ now simp compile | now apply IH ].
  Qed.

  (* mypatcher's [wf_world] (LowerClightCorrect.v:137): the global invariant a
     backend maintains about the heap -- e.g. "the hash-cons tables agree and
     every set slot holds a well-formed interned value".  [inv] cannot express
     that: it is indexed by a value, so it says nothing before the first value
     of that backend exists.  Threaded like mypatcher's: assumed on entry to
     every obligation, re-established on exit, beside [wpres] rather than
     inside it. *)
  Variable wf_world : world backend -> heap -> Prop.

  (* What a backend demands of the Malfunction global environment -- e.g. "the
     hash-cons tables are there".  mypatcher gets this for free by fixing [ge]
     as a section variable; ours quantifies [globals], so it needs a hook. *)
  Variable globals_ok : list (Malfunction.Ident.t * SemanticsSpec.value) -> Prop.

  Hypothesis uci_correct :
    forall globals locals i num_args m args es W h Wn hn xs cn,
      globals_ok globals ->
      lookup_constructor_args Sigma i = Some num_args ->
      (* the arity of constructor [m], as [eval_construct_block] reports it.
         A layer that owns an all-nullary type reads [args = []] off this. *)
      nth_error num_args m = Some cn ->
      (List.length args <= cn)%nat ->
      (* Full application.  The source term's own wellformedness forces it
         ([cstr_as_blocks] checks [p + a == #|block_args|], EWellformed.v:147),
         and a layer that inspects its arguments needs it: a two-field
         constructor has no representation with one field.  Layers that ignore
         their arguments -- anything all-nullary -- simply do not use this. *)
      nth_error num_args m = Some (List.length args) ->
      List.length num_args < BinInt.Z.to_nat Malfunction.Int63.wB ->
      List.length args < int_to_nat PArray.max_length ->
      (* Unlike mypatcher, [uci] is handed the argument *terms*, not temporaries
         holding their values, so the arguments are evaluated by the code [uci]
         emits.  They run left to right, carrying (W,h) to (Wn,hn); [uci]'s own
         work starts from there. *)
      Forall2_acc (SemanticsSpec.eval globals locals) h es hn xs ->
      wpres W h Wn hn ->
      wf_world Wn hn ->
      Forall2 (val_rel Wn hn) args xs ->
      Forall (wf_value Sigma) args ->
      exists W' h' x,
        SemanticsSpec.eval globals locals h (uci i num_args m es) h' x /\
        wpres Wn hn W' h' /\
        wf_world W' h' /\
        val_rel W' h' (vConstruct i m args) x.

  Lemma val_rel_clos_inv W h na b env x :
    val_rel W h (vClos na b env) x ->
    SemanticsSpec.isFunction x = true /\
    exists G, env_rel (val_rel W h) env G /\ apply_hit na b G x.
  Proof. intros Hr; inversion Hr; subst; eauto. Qed.

  Lemma val_rel_isFunction W h v x :
    val_rel W h v x ->
    match v with
    | vClos _ _ _ | vRecClos _ _ _ => SemanticsSpec.isFunction x = true
    | _ => True
    end.
  Proof.
    intros Hr. destruct v; try exact I; inversion Hr; subst; assumption.
  Qed.

  Lemma val_rel_recclos_inv W h mfix idx env x :
    val_rel W h (vRecClos mfix idx env) x ->
    SemanticsSpec.isFunction x = true /\
    exists G, env_rel (val_rel W h) env G /\ rec_apply_hit mfix idx G x.
  Proof. intros Hr; inversion Hr; subst; eauto. Qed.

  Hypothesis backend_dec : forall k1 k2 : backend, {k1 = k2} + {k1 <> k2}.

  Lemma clause_trans (k : backend) (P : world backend -> heap -> Prop) W h W' h' :
    (forall W2 h2, wlek k W h W2 h2 -> P W2 h2) ->
    wlek k W h W' h' ->
    forall W2 h2, wlek k W' h' W2 h2 -> P W2 h2.
  Proof. intros HP Hw W2 h2 H2. apply HP. eapply wlek_trans; eassumption. Qed.

  (* mypatcher's [wpres_step].  This is what makes [wpres] dischargeable by a
     backend that *mutates*: leave the other backends' cells alone -- automatic
     if you only touch your own -- and re-establish the guarantees of your own
     values.  Read without it, [wpres] looks like "nothing may change". *)
  Lemma wpres_step (k : backend) W h W' h' :
    wext W W' ->
    (forall k0, k0 <> k -> wlek k0 W h W' h') ->
    (forall i m args x,
       vbackend (vConstruct i m args) = k ->
       (forall W2 h2, wlek k W h W2 h2 -> inv W2 h2 (vConstruct i m args) x) ->
       forall W2 h2, wlek k W' h' W2 h2 -> inv W2 h2 (vConstruct i m args) x) ->
    (forall i num_args m args x,
       vbackend (vConstruct i m args) = k ->
       (forall W2 h2, wlek k W h W2 h2 ->
          elim_hit i num_args m (List.length args) h2 x (Forall2 (val_rel W2 h2) args)) ->
       forall W2 h2, wlek k W' h' W2 h2 ->
          elim_hit i num_args m (List.length args) h2 x (Forall2 (val_rel W2 h2) args)) ->
    wpres W h W' h'.
  Proof.
    intros Hx Hother Hinvp Hhitp. split; [ exact Hx | ].
    intros v. revert v.
    eapply (value_ind_strong (fun v => forall x, val_rel W h v x -> val_rel W' h' v x)).
    - intros na b env IH x Hr.
      apply val_rel_clos_inv in Hr as (Hfun & G & Hs & Hhit).
      econstructor; [ exact Hfun | | exact Hhit ].
      split; [ | exact (proj2 Hs) ].
      intros y w Hlk. pose proof Hlk as Hlk'.
      apply lookup_In_snd in Hlk' as (q & Hin & <-).
      rewrite Forall_forall in IH. eapply IH; [ exact Hin | now apply (proj1 Hs) ].
    - intros i c args IH x Hr.
      inversion Hr as [ W0 h0 i0 m0 args0 num_args0 x0 Hlk Hinv0 Hhit0 | | | ]; subst.
      destruct (backend_dec (vbackend (vConstruct i c args)) k) as [Heq | Hne].
      + rewrite Heq in Hinv0, Hhit0.
        econstructor;
          [ exact Hlk
          | rewrite Heq; eapply Hinvp; [ exact Heq | exact Hinv0 ]
          | rewrite Heq; eapply Hhitp; [ exact Heq | exact Hhit0 ] ].
      + pose proof (Hother _ Hne) as Hw.
        econstructor;
          [ exact Hlk
          | eapply (clause_trans _ (fun W2 h2 => inv W2 h2 (vConstruct i c args) x));
            [ exact Hinv0 | exact Hw ]
          | eapply (clause_trans _ (fun W2 h2 =>
              elim_hit i num_args0 c (List.length args) h2 x (Forall2 (val_rel W2 h2) args)));
            [ exact Hhit0 | exact Hw ] ].
    - intros mfix idx env IH x Hr.
      apply val_rel_recclos_inv in Hr as (Hfun & G & Hs & Hhit).
      econstructor; [ exact Hfun | | exact Hhit ].
      split; [ | exact (proj2 Hs) ].
      intros y w Hlk. pose proof Hlk as Hlk'.
      apply lookup_In_snd in Hlk' as (q & Hin & <-).
      rewrite Forall_forall in IH. eapply IH; [ exact Hin | now apply (proj1 Hs) ].
    - intros pr x Hr. inversion Hr; subst. econstructor.
    - intros pr env IH x Hr. inversion Hr.
  Qed.

  Hypothesis uprim_strings :
    forall globals locals h a p' Gamma,
      EWcbvEval.eval_primitive (EWcbvEvalNamed.eval Sigma Gamma)
        (Primitive.primString; EPrimitive.primStringModel a) p' ->
      SemanticsSpec.eval globals locals h
        (compile Sigma uci uei upi
           (EAst.tPrim (Primitive.primString; EPrimitive.primStringModel a))) h (to_primitive p').

  Hypothesis uprim_arrays :
    forall globals locals h a p' Gamma,
      EWcbvEval.eval_primitive (EWcbvEvalNamed.eval Sigma Gamma)
        (Primitive.primArray; EPrimitive.primArrayModel a) p' ->
      SemanticsSpec.eval globals locals h
        (compile Sigma uci uei upi
           (EAst.tPrim (Primitive.primArray; EPrimitive.primArrayModel a))) h (to_primitive p').

  Hypothesis uci_wf :
    forall i num_args m es t', uci i num_args m es <> Malfunction.Mapply (t', []).
  Hypothesis uei_wf :
    forall i num_args discr brs t', uei i num_args discr brs <> Malfunction.Mapply (t', []).
  Hypothesis upi_wf :
    forall i args n bod t', upi i args n bod <> Malfunction.Mapply (t', []).

  Lemma compile_not_nil_mapply t :
    ~ (exists t', compile Sigma uci uei upi t = Malfunction.Mapply (t', [])).
  Proof.
    induction t; intros [t' Ht']; try solve [inversion Ht'].
    - erewrite compile_equation_7 in Ht'.
      destruct (compile _ uci uei upi t1); cbn in Ht'; inversion Ht'.
      destruct p; inversion Ht'. destruct l; inversion H2.
    - destruct args.
      + erewrite compile_equation_9 in Ht'.
        destruct lookup_constructor_args; [ eapply uci_wf; exact Ht' | inversion Ht' ].
      + erewrite compile_equation_10 in Ht'.
        destruct lookup_constructor_args; [ eapply uci_wf; exact Ht' | inversion Ht' ].
    - destruct brs.
      + erewrite compile_equation_11 in Ht'. inversion Ht'.
      + erewrite compile_equation_12 in Ht'.
        (* the scrutinee binder makes this an [Mlet], never a nullary [Mapply] *)
        destruct lookup_constructor_args; inversion Ht'.
    - destruct p. erewrite compile_equation_13 in Ht'.
      unfold compile_unfold_clause_11 in Ht'.
      destruct lookup_record_projs; [ eapply upi_wf; exact Ht' | inversion Ht' ].
    - destruct prim as [? []]; simp compile in Ht'; congruence.
  Qed.

  Local Notation VR := val_rel.

  (* Adding the compiler's own binder cannot disturb [env_rel]: source names
     reach the target only through [mangle], and [discr_ident] is outside its
     image.  This is what replaces mypatcher's generator-based freshness. *)
  Lemma env_rel_add_discr R Gamma G x :
    env_rel R Gamma G ->
    env_rel R Gamma (Malfunction.Ident.Map.add discr_ident x G).
  Proof.
    intros [Hs Hn]. split.
    - intros y v Hlk.
      unfold Malfunction.Ident.Map.find, Malfunction.Ident.Map.add, Malfunction.Ident.eqb.
      change string with Malfunction.Ident.t in *.
      destruct (eqb_spec (mangle y) discr_ident) as [Heq | _].
      + exfalso. exact (mangle_not_discr y Heq).
      + now apply Hs.
    - intros y Hlk.
      unfold Malfunction.Ident.Map.find, Malfunction.Ident.Map.add, Malfunction.Ident.eqb.
      change string with Malfunction.Ident.t in *.
      destruct (eqb_spec (mangle y) discr_ident) as [Heq | _].
      + exfalso. exact (mangle_not_discr y Heq).
      + now apply Hn.
  Qed.

  Definition malfunction_env_rel (Sigma' : list (Malfunction.Ident.t * SemanticsSpec.value))
      (W : world backend) (h : heap) : Prop :=
    forall c decl body v,
      EGlobalEnv.declared_constant Sigma c decl ->
      EAst.cst_body decl = Some body ->
      EWcbvEvalNamed.eval Sigma [] body v ->
      exists x, In (Kernames.string_of_kername c, x) Sigma' /\ VR W h v x.

  Lemma malfunction_env_rel_wpres Sigma' W h W' h' :
    wpres W h W' h' -> malfunction_env_rel Sigma' W h -> malfunction_env_rel Sigma' W' h'.
  Proof.
    intros [_ Hp] HS c decl body v Hd Hb He.
    destruct (HS c decl body v Hd Hb He) as (x & Hin & Hrel).
    exists x. split; [ exact Hin | now apply Hp ].
  Qed.

  Lemma forward_sim Sigma' s t Gamma Gamma' W h :
    (forall i mb ob, EGlobalEnv.lookup_inductive Sigma i = Some (mb, ob) ->
       List.length ob.(EAst.ind_ctors) < BinInt.Z.to_nat Malfunction.Int63.wB /\
       forall n b, nth_error ob.(EAst.ind_ctors) n = Some b ->
         b.(EAst.cstr_nargs) < int_to_nat PArray.max_length) ->
    env_rel (VR W h) Gamma Gamma' ->
    malfunction_env_rel Sigma' W h ->
    globals_ok Sigma' ->
    nolazy_globals Sigma ->
    nolazy s -> nolazy_env Gamma ->
    wf_globals Sigma ->
    EWellformed.wellformed (efl := mlf_named_flags) Sigma 0 s ->
    wf_env_val Sigma Gamma ->
    wf_world W h ->
    EWcbvEvalNamed.eval Sigma Gamma s t ->
    exists v W' h', SemanticsSpec.eval Sigma' Gamma' h (compile Sigma uci uei upi s) h' v
                 /\ wpres W h W' h' /\ wf_world W' h' /\ VR W' h' t v.
  Proof.
    intros Hextr HG HS Hgo Hglob Hs Hnl Hwfg Hwfs Hwfe Hww Heval.
    revert Gamma' W h HG HS Hs Hnl Hwfs Hwfe Hww.
    induction Heval; intros Gamma_ W h HG HS Hs Hnl Hwfs Hwfe Hww;
      (* keep the term's wellformedness intact: [uci_correct]'s
         full-application hypothesis is read off it via [eval_wf] *)
      pose proof Hwfs as Hwfs0;
      cbn in Hs, Hwfs; rtoProp; simp compile; try rewrite <- !compile_equation_1.
    1: {
      pose proof HG as HG1.
      unfold EWcbvEvalNamed.lookup, lookup in *.
      do 3 eexists. split; [ econstructor | split; [ apply wpres_refl | split; [ eassumption | ] ] ]. now apply HG1. }
    2: {
      cbn. do 3 eexists. split; [ econstructor | split; [ apply wpres_refl | split; [ eassumption | ] ] ].
      econstructor; [ reflexivity | exact HG | apply apply_hit_Func ]. }
    2: {
      cbn.
      destruct (IHHeval1 _ _ _ HG HS ltac:(assumption) Hnl ltac:(eapply wellformed_named_depth; eassumption) Hwfe ltac:(eassumption))
        as (v1 & W1 & h1 & Hev1 & Hp1 & Hww1 & Hrel1).
      destruct (IHHeval2 _ _ _ (env_rel_add _ _ _ _ _ _ (env_rel_wpres _ _ _ _ _ _ Hp1 HG) Hrel1)
                  (malfunction_env_rel_wpres _ _ _ _ _ Hp1 HS) ltac:(assumption)
                  (nolazy_env_add _ _ _ Hnl (eval_nolazy _ _ _ _ Hglob Heval1 ltac:(assumption) Hnl))
                  ltac:(eapply wellformed_named_depth; eassumption)
                  (wf_env_add _ _ _ _ Hwfe
                     (eval_wf _ _ _ _ Hwfg Heval1
                        ltac:(eapply wellformed_named_depth; eassumption) Hwfe)) ltac:(eassumption))
        as (v2 & W2 & h2 & Hev2 & Hp2 & Hww2 & Hrel2).
      do 3 eexists. split; [ | split; [ eapply wpres_trans; eassumption | split; [ eassumption | exact Hrel2 ] ] ].
      econstructor; [ exact Hev1 | econstructor; exact Hev2 ]. }
    5: {
      edestruct HS as (x & Hin & Hrel); [ eassumption | eassumption | eassumption | ].
      do 3 eexists. split; [ econstructor; exact Hin | split; [ apply wpres_refl | split; [ eassumption | exact Hrel ] ] ]. }
    6: {
      edestruct lookup_constructor_args_spec as (Eli & Elo & Ecd & Ec); [ eassumption | ].
      rewrite Elo.
      destruct (Hextr _ _ _ Eli) as [ Hwb Hml ].
      pose proof (Hml _ _ Ecd) as Hcb.
      edestruct (uci_correct Sigma' Gamma_ ind (map EAst.cstr_nargs (EAst.ind_ctors idecl))
                   c (@nil EWcbvEvalNamed.value) [] W h W h []) as (W' & h' & x & Hev & Hp & Hwwu & Hrel).
      - exact Hgo.
      - exact Elo.
      - exact Ec.
      - cbn; lia.
      - eapply wf_value_nth; [ | exact Elo ].
        eapply eval_wf;
          [ exact Hwfg
          | eapply eval_construct_block_empty; eassumption
          | cbn -[forallb]; repeat (apply andb_true_intro; split);
            try assumption; try reflexivity
          | exact Hwfe ].
      - now rewrite length_map.
      - cbn. abs_max_length; lia.
      - econstructor.
      - apply wpres_refl.
      - exact Hww.
      - econstructor.
      - constructor.
      - do 3 eexists. split; [ exact Hev | split; [ exact Hp | split; [ eassumption | exact Hrel ] ] ]. }
    5: {
      edestruct lookup_constructor_args_spec as (Eli & Elo & Ecd & Ec); [ eassumption | ].
      destruct (Hextr _ _ _ Eli) as [ Hwb Hml ].
      pose proof (Hml _ _ Ecd) as Hcb.
      assert (Hlen : List.length args' = List.length args).
      { pose proof a as a2. eapply EPrimitive.All2_Set_All2, All2_length in a2. now symmetry. }
      (* The arguments run left to right, each moving the world; [Forall2_acc]
         records the chain and [wpres] carries the earlier relations forward. *)
      assert (Hargs : exists xs Wn hn,
                Forall2_acc (SemanticsSpec.eval Sigma' Gamma_) h
                        (map (compile Sigma uci uei upi) args) hn xs /\
                wpres W h Wn hn /\
                wf_world Wn hn /\
                Forall2 (VR Wn hn) args' xs).
      { clear - a IHa HG HS Hnl Hs Hwfg Hwfe Hww H3.
        unfold is_true in Hs, H3. rewrite forallb_forall in Hs, H3.
        revert W h HG HS Hs H3 Hww. induction a; cbn; intros W h HG HS Hs H3 Hww.
        - exists [], W, h.
          split; [ constructor | split; [ apply wpres_refl | split; [ exact Hww | constructor ] ] ].
        - destruct IHa as [IH1 IH2].
          destruct (IH1 _ _ _ HG HS ltac:(apply Hs; now left) Hnl
                      ltac:(apply H3; now left) Hwfe Hww) as (v & W1 & h1 & Hv & Hp1 & Hww1 & Hrv).
          destruct (IHa0 IH2 W1 h1 (env_rel_wpres _ _ _ _ _ _ Hp1 HG)
                      (malfunction_env_rel_wpres _ _ _ _ _ Hp1 HS)
                      ltac:(intros q Hq; apply Hs; now right)
                      ltac:(intros q Hq; apply H3; now right) Hww1)
            as (xs & W2 & h2 & Hxs1 & Hp2 & Hww2 & Hxs2).
          exists (v :: xs), W2, h2.
          split; [ econstructor; eassumption | ].
          split; [ eapply wpres_trans; eassumption | ].
          split; [ exact Hww2 | ].
          constructor; [ destruct Hp2 as [_ Hp2']; now apply Hp2' | exact Hxs2 ]. }
      destruct Hargs as (xs & Wn & hn & Hxs1 & Hpn & Hwwn & Hxs2).
      destruct args as [ | a0 args0 ].
      - simp compile. rewrite Elo.
        edestruct (uci_correct Sigma' Gamma_ ind (map EAst.cstr_nargs (EAst.ind_ctors idecl))
                     c args' (@nil Malfunction.t) W h Wn hn xs) as (W' & h' & x & Hev & Hp & Hwwu & Hrel).
        + exact Hgo.
        + exact Elo.
        + exact Ec.
        + rewrite Hlen. exact l.
        + eapply wf_value_nth; [ | exact Elo ].
          eapply eval_wf;
            [ exact Hwfg
            | eapply eval_construct_block; eassumption
            | exact Hwfs0
            | exact Hwfe ].
        + now rewrite length_map.
        + rewrite Hlen. cbn. abs_max_length; lia.
        + exact Hxs1.
        + exact Hpn.
        + exact Hwwn.
        + exact Hxs2.
        + eapply eval_wf_args; eassumption.
        + do 3 eexists. split;
            [ exact Hev | split; [ eapply wpres_trans; eassumption | split; [ eassumption | exact Hrel ] ] ].
      - simp compile. rewrite Elo. rewrite MRList.map_InP_spec.
        edestruct (uci_correct Sigma' Gamma_ ind (map EAst.cstr_nargs (EAst.ind_ctors idecl))
                     c args' (map (compile Sigma uci uei upi) (a0 :: args0)) W h Wn hn xs)
          as (W' & h' & x & Hev & Hp & Hwwu & Hrel).
        + exact Hgo.
        + exact Elo.
        + exact Ec.
        + rewrite Hlen. exact l.
        + eapply wf_value_nth; [ | exact Elo ].
          eapply eval_wf;
            [ exact Hwfg
            | eapply eval_construct_block; eassumption
            | exact Hwfs0
            | exact Hwfe ].
        + now rewrite length_map.
        + rewrite Hlen. cbn in l |- *. abs_max_length; lia.
        + exact Hxs1.
        + exact Hpn.
        + exact Hwwn.
        + exact Hxs2.
        + eapply eval_wf_args; eassumption.
        + do 3 eexists. split;
            [ exact Hev | split; [ eapply wpres_trans; eassumption | split; [ eassumption | exact Hrel ] ] ]. }
    2: {
      destruct (IHHeval1 _ _ _ HG HS ltac:(assumption) Hnl ltac:(eapply wellformed_named_depth; eassumption) Hwfe ltac:(eassumption))
        as (xd & W1 & h1 & Hevd & Hp1 & Hww1 & Hreld).
      edestruct val_rel_hit as (num_args & Elo & Hhit); [ exact Hreld | ].
      specialize (Hhit W1 h1 (wlek_refl _ W1 h1)).
      unfold EGlobalEnv.constructor_isprop_pars_decl in e0.
      destruct (EGlobalEnv.lookup_constructor Sigma ind c) as [ [[mb ob] cb] | ] eqn:Elc;
        cbn in e0; [ | discriminate ].
      injection e0 as Hprop Hpars Hcb; subst.
      edestruct lookup_constructor_args_spec as (Eli & Elo' & Ecd & Ec); [ exact Elc | ].
      rewrite Elo' in Elo. injection Elo as <-.
      destruct (Hextr _ _ _ Eli) as [ Hwb Hml ].
      destruct brs as [ | br0 brs0 ]; [ destruct c; discriminate e1 | ].
      simp compile. cbn [fst].
      rewrite Elo'. rewrite MRList.map_InP_spec.
      (* the scrutinee is now bound first, so the eliminator sees a variable *)
      edestruct (Hhit Sigma' (Malfunction.Ident.Map.add discr_ident xd Gamma_)
                   (Malfunction.Mvar discr_ident)
                   (map (fun b => (rev_map (fun nm => mangle (BasicAst.string_of_name nm)) (fst b),
                                   compile Sigma uci uei upi (snd b))) (br0 :: brs0))
                   (map mangle (List.rev nms)) (compile Sigma uci uei upi (snd br)))
        as (ws & Hws & Hwslen & Hcont).
      - intros hx. eapply eval_Mvar.
        unfold Malfunction.Ident.Map.find, Malfunction.Ident.Map.add, Malfunction.Ident.eqb.
        change string with Malfunction.Ident.t in *.
        destruct (eqb_spec discr_ident discr_ident); congruence.
      - rewrite nth_error_map, e1. cbn. now rewrite (rev_map_mangle_string_of_name _ _ f4).
      - rewrite length_map, List.length_rev. rewrite e3. symmetry.
        eapply Forall2_length in f4. now rewrite <- f4.
      - apply NoDup_map_mangle. now apply NoDup_rev.
      - rewrite Ec. f_equal. congruence.
      - now rewrite length_map.
      - pose proof (Hml _ _ Ecd) as Hb. abs_max_length; lia.
      - destruct (IHHeval2 _ _ _ (env_rel_add_multiple _ _ _ _ _ _
                    (env_rel_add_discr _ _ _ xd (env_rel_wpres _ _ _ _ _ _ Hp1 HG)) Hws)
                    (malfunction_env_rel_wpres _ _ _ _ _ Hp1 HS)
                    ltac:(match goal with Hb : is_true (forallb _ (_ :: _)) |- _ =>
                            unfold is_true in Hb; rewrite forallb_forall in Hb;
                            apply nth_error_In in e1; now apply (Hb _ e1) end)
                    (nolazy_env_add_multiple _ _ _ Hnl
                       (nolazy_constr_args _ _ _
                          (eval_nolazy _ _ _ _ Hglob Heval1 ltac:(assumption) Hnl)))
                    ltac:(match goal with
                          | Hb : is_true (forallb (fun br =>
                                   EWellformed.wellformed _ _ (snd br)) _) |- _ =>
                              unfold is_true in Hb; rewrite forallb_forall in Hb;
                              apply nth_error_In in e1;
                              specialize (Hb _ e1); cbn in Hb;
                              eapply wellformed_named_depth; exact Hb
                          end)
                    (wf_env_add_multiple _ _ _ _ Hwfe
                       (wf_constr_args _ _ _ _
                          (eval_wf _ _ _ _ Hwfg Heval1
                             ltac:(eapply wellformed_named_depth; eassumption) Hwfe))) ltac:(eassumption))
          as (vres & W2 & h2 & Hevres & Hp2 & Hww2 & Hrelres).
        do 3 eexists. split;
          [ eapply eval_let_named; [ exact Hevd | eapply eval_let_body; exact (Hcont _ _ Hevres) ]
          | split; [ eapply wpres_trans; eassumption | split; [ eassumption | exact Hrelres ] ] ]. }
    4: { destruct p as [? []].
         1-2: match goal with Hp : EWcbvEval.eval_primitive _ _ _ |- _ =>
                inversion Hp; subst end;
              simp compile; do 3 eexists; split;
                [ econstructor | split; [ apply wpres_refl | split; [ eassumption | econstructor ] ] ].
         - do 3 eexists. split; [ | split; [ apply wpres_refl | split; [ eassumption | econstructor ] ] ].
           cbn. eapply uprim_strings; eassumption.
         - do 3 eexists. split; [ | split; [ apply wpres_refl | split; [ eassumption | econstructor ] ] ].
           cbn. eapply uprim_arrays; eassumption. }
    all: try (cbn in Hs; discriminate Hs).
    1: { destruct (IHHeval1 _ _ _ HG HS ltac:(assumption) Hnl ltac:(eapply wellformed_named_depth; eassumption) Hwfe ltac:(eassumption))
           as (vf & W1 & h1 & Hevf & Hp1 & Hww1 & Hrelf).
         destruct (IHHeval2 _ _ _ (env_rel_wpres _ _ _ _ _ _ Hp1 HG)
                     (malfunction_env_rel_wpres _ _ _ _ _ Hp1 HS)
                     ltac:(assumption) Hnl ltac:(eapply wellformed_named_depth; eassumption) Hwfe ltac:(eassumption))
           as (va & W2 & h2 & Heva & Hp2 & Hww2 & Hrela).
         pose proof (eval_nolazy _ _ _ _ Hglob Heval1 ltac:(assumption) Hnl) as Hcl. inversion Hcl as [ ? ? ? Hb Hе | | | ]; subst.
         apply val_rel_clos_inv in Hrelf as (Hfun & G & HGenv & Hhit).
         pose proof (wf_clos_inv _ _ _ _
           (eval_wf _ _ _ _ Hwfg Heval1
              ltac:(eapply wellformed_named_depth; eassumption) Hwfe)) as (Hbwf & Henvwf).
         destruct (IHHeval3 _ _ _ (env_rel_add _ _ _ _ _ _ (env_rel_wpres _ _ _ _ _ _ Hp2 HGenv) Hrela)
                     (malfunction_env_rel_wpres _ _ _ _ _ (wpres_trans _ _ _ _ _ _ Hp1 Hp2) HS)
                     Hb (nolazy_env_add _ _ _ Hе (eval_nolazy _ _ _ _ Hglob Heval2 ltac:(assumption) Hnl))
                     Hbwf
                     (wf_env_add _ _ _ _ Henvwf
                        (eval_wf _ _ _ _ Hwfg Heval2
                           ltac:(eapply wellformed_named_depth; eassumption) Hwfe)) ltac:(eassumption))
           as (vres & W3 & h3 & Hevres & Hp3 & Hww3 & Hrelres).
         do 3 eexists. split;
           [ | split; [ eapply wpres_trans; [ eapply wpres_trans; eassumption | eassumption ]
                      | split; [ eassumption | exact Hrelres ] ] ].
         eapply Hhit;
           [ apply compile_not_nil_mapply | exact Hevf | exact Heva | exact Hevres ]. }
    1: { destruct (IHHeval1 _ _ _ HG HS ltac:(assumption) Hnl ltac:(eapply wellformed_named_depth; eassumption) Hwfe ltac:(eassumption))
           as (vf & W1 & h1 & Hevf & Hp1 & Hww1 & Hrelf).
         destruct (IHHeval3 _ _ _ (env_rel_wpres _ _ _ _ _ _ Hp1 HG)
                     (malfunction_env_rel_wpres _ _ _ _ _ Hp1 HS)
                     ltac:(assumption) Hnl ltac:(eapply wellformed_named_depth; eassumption) Hwfe ltac:(eassumption))
           as (va & W2 & h2 & Heva & Hp2 & Hww2 & Hrela).
         pose proof (eval_nolazy _ _ _ _ Hglob Heval1 ltac:(assumption) Hnl) as Hrc.
         inversion Hrc as [ | | ? ? ? Hbod Henv | ]; subst.
         assert (Hfn : nolazy fn).
         { unfold is_true in Hbod. rewrite forallb_forall in Hbod.
           match goal with Hn : nth_error mfix _ = Some _ |- _ =>
             apply nth_error_In in Hn; specialize (Hbod _ Hn) end.
           cbn in Hbod. exact Hbod. }
         apply val_rel_recclos_inv in Hrelf as (Hfun & G & HGenv & Hhit).
         pose proof (wf_recclos_inv _ _ _ _
           (eval_wf _ _ _ _ Hwfg Heval1
              ltac:(eapply wellformed_named_depth; eassumption) Hwfe)) as (Hbodw & Henvw).
         destruct (IHHeval2 _ _ _ (env_rel_add _ _ _ _ _ _
                     (env_rel_add_self_compiled _ _ mfix Γ' G
                        (env_rel_wpres _ _ _ _ _ _ Hp2 HGenv) ltac:(assumption) ltac:(assumption))
                     Hrela)
                   (malfunction_env_rel_wpres _ _ _ _ _ (wpres_trans _ _ _ _ _ _ Hp1 Hp2) HS)
                   Hfn
                   (nolazy_env_add _ _ _
                      (nolazy_env_add_multiple _ _ _ Henv (nolazy_fix_env _ _ Hbod Henv))
                      (eval_nolazy _ _ _ _ Hglob Heval3 ltac:(assumption) Hnl))
                   ltac:(unfold is_true in Hbodw; rewrite forallb_forall in Hbodw;
                         apply nth_error_In in e0; specialize (Hbodw _ e0); cbn in Hbodw;
                         rtoProp; eapply wellformed_named_depth; eassumption)
                   (wf_env_add _ _ _ _
                      (wf_env_add_multiple _ _ _ _ Henvw (wf_fix_env _ _ _ Hbodw Henvw))
                      (eval_wf _ _ _ _ Hwfg Heval3
                         ltac:(eapply wellformed_named_depth; eassumption) Hwfe)) ltac:(eassumption))
           as (vres & W3 & h3 & Hevres & Hp3 & Hww3 & Hrelres).
         do 3 eexists. split;
           [ | split; [ eapply wpres_trans; [ eapply wpres_trans; eassumption | eassumption ]
                      | split; [ eassumption | exact Hrelres ] ] ].
         eapply Hhit;
           [ match goal with He : nth_error mfix _ = Some _ |- _ => exact He end
           | apply compile_not_nil_mapply | exact Hevf | exact Heva | exact Hevres ]. }
    1: { cbn. rewrite MRList.map_InP_spec.
         pose proof f6 as Hfn. pose proof n as Hnd. pose proof Hbodies as Hlam.
         assert (Hnms : map (fun d => BasicAst.string_of_name (EAst.dname d)) mfix = nms).
         { clear - Hfn. induction Hfn; cbn; [ reflexivity | ].
           f_equal; [ | assumption ].
           match goal with Hp : BasicAst.nNamed _ = _ |- _ => now rewrite <- Hp end. }
         assert (Hlen2 : List.length nms = List.length mfix).
         { symmetry. eapply Forall2_length. exact Hfn. }
         destruct (nth_error mfix idx) as [d | ] eqn:Hd;
           [ | exfalso; eapply nth_error_None in Hd; lia ].
         assert (Hfstb : map fst (map (fun d => (mangle (BasicAst.string_of_name (EAst.dname d)),
                            force_lambda (compile Sigma uci uei upi (EAst.dbody d)))) mfix)
                         = map mangle nms).
         { rewrite map_map. cbn. rewrite <- Hnms. now rewrite map_map. }
         assert (Hndb : NoDup (map fst (map (fun d => (mangle (BasicAst.string_of_name (EAst.dname d)),
                            force_lambda (compile Sigma uci uei upi (EAst.dbody d)))) mfix))).
         { rewrite Hfstb. now apply NoDup_map_mangle. }
         assert (Hfsts : map fst (map (fun d => (mangle (BasicAst.string_of_name (EAst.dname d)),
                            force_lambda (compile Sigma uci uei upi (EAst.dbody d)))) mfix)
                         = map (fun p => mangle (fst p))
                             (map2 (fun n d => (n, EAst.dbody d)) nms mfix)).
         { rewrite Hfstb. clear - Hlen2.
           induction nms in mfix, Hlen2 |- *; destruct mfix; cbn in *; try congruence.
           f_equal. now apply IHnms. }
         assert (Hsnds : RFunc_build (map snd (map (fun d => (mangle (BasicAst.string_of_name (EAst.dname d)),
                            force_lambda (compile Sigma uci uei upi (EAst.dbody d)))) mfix))
                         = map (fun '(_, b) =>
                                  match b with
                                  | EAst.tLambda na bd =>
                                      RFunc (mangle (BasicAst.string_of_name na),
                                             compile Sigma uci uei upi bd)
                                  | _ => Bad_recursive_value
                                  end) (map2 (fun n d => (n, EAst.dbody d)) nms mfix)).
         { assert (Hlam2 : forallb (fun d => EAst.isLambda (EAst.dbody d)) mfix = true)
             by exact Hlam.
           unfold RFunc_build. rewrite !map_map. cbn. clear - Hlen2 Hlam2.
           induction nms in mfix, Hlen2, Hlam2 |- *; destruct mfix as [ | dd mfix ]; cbn in *;
             try congruence.
           apply andb_true_iff in Hlam2 as [Hl1 Hl2].
           f_equal; [ | eapply IHnms; [ lia | exact Hl2 ] ].
           unfold force_lambda.
           destruct dd as [dna dbdy drarg]; cbn in *.
           destruct dbdy; cbn in Hl1; try discriminate.
           simp compile. cbn. reflexivity. }
         do 3 eexists. split; [ | split; [ apply wpres_refl | split; [ eassumption | ] ] ].
         - econstructor. econstructor. eapply eval_Mvar. reflexivity.
         - assert (Hb : nth idx (map (fun d => (mangle (BasicAst.string_of_name (EAst.dname d)),
                            force_lambda (compile Sigma uci uei upi (EAst.dbody d)))) mfix)
                            ("", Malfunction.Mstring "") =
                        (mangle (BasicAst.string_of_name (EAst.dname d)),
                         force_lambda (compile Sigma uci uei upi (EAst.dbody d)))).
           { eapply nth_of_nth_error. rewrite nth_error_map, Hd. reflexivity. }
           rewrite Hb. cbn [fst].
           erewrite find_add_self;
             [ | exact Hndb | rewrite nth_error_map, Hd; reflexivity ].
           eapply vr_recclos_alt; [ exact Hfsts | exact Hsnds | exact HG ]. }
    all: cbn in Hs; discriminate Hs.
  Qed.

  (* Same statement, but the three [nolazy] side conditions are discharged from
     the well-formedness hypotheses via the bridges above.  This is the form the
     pipeline actually uses. *)
  Lemma forward_sim_wf Sigma' s t Gamma Gamma' W h :
    (forall i mb ob, EGlobalEnv.lookup_inductive Sigma i = Some (mb, ob) ->
       List.length ob.(EAst.ind_ctors) < BinInt.Z.to_nat Malfunction.Int63.wB /\
       forall n b, nth_error ob.(EAst.ind_ctors) n = Some b ->
         b.(EAst.cstr_nargs) < int_to_nat PArray.max_length) ->
    env_rel (VR W h) Gamma Gamma' ->
    malfunction_env_rel Sigma' W h ->
    globals_ok Sigma' ->
    wf_globals Sigma ->
    EWellformed.wellformed (efl := mlf_named_flags) Sigma 0 s ->
    wf_env_val Sigma Gamma ->
    wf_world W h ->
    EWcbvEvalNamed.eval Sigma Gamma s t ->
    exists v W' h', SemanticsSpec.eval Sigma' Gamma' h (compile Sigma uci uei upi s) h' v
                 /\ wpres W h W' h' /\ wf_world W' h' /\ VR W' h' t v.
  Proof.
    intros Hextr HG HS Hgo Hwfg Hwfs Hwfe Hww Heval.
    eapply forward_sim; try eassumption.
    - now eapply wf_globals_nolazy.
    - eapply wellformed_nolazy; eassumption.
    - now eapply wf_env_val_nolazy.
  Qed.


End Correctness.
