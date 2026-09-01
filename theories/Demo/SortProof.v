From Stdlib Require Import String Ascii List Bool Permutation Sorted.
Import ListNotations.
Open Scope string_scope.

From Source Require Import Calculus.
From Demo Require Import SortProgram.

Definition talloc: typename -> cname -> list value -> Prop :=
  fun _ _ _ => True.

Definition b2v (b: bool): value :=
  VConstr "Bool" (if b then "True" else "False") [].
Arguments b2v : simpl never.

Definition v2b (v: value): bool :=
  match v with VConstr "Bool" "True" _ => true | _ => false end.
Arguments v2b : simpl never.

Definition c2v (a: ascii): value :=
  match a with
  | Ascii a0 a1 a2 a3 a4 a5 a6 a7 =>
      VConstr "Char" "MkChar"
        [b2v a0; b2v a1; b2v a2; b2v a3;
         b2v a4; b2v a5; b2v a6; b2v a7]
  end.

Definition v2c (v: value): option ascii :=
  match v with
  | VConstr "Char" "MkChar" [u0; u1; u2; u3; u4; u5; u6; u7] =>
      Some (Ascii (v2b u0) (v2b u1) (v2b u2) (v2b u3)
                  (v2b u4) (v2b u5) (v2b u6) (v2b u7))
  | _ => None
  end.

Fixpoint l2v (xs: list ascii): value :=
  match xs with
  | [] => VConstr "List" "Nil" []
  | x :: xs' => VConstr "List" "Cons" [c2v x; l2v xs']
  end.

Fixpoint v2l (v: value): option (list ascii) :=
  match v with
  | VConstr "List" "Nil" [] => Some []
  | VConstr "List" "Cons" [vh; vt] =>
      match v2c vh, v2l vt with
      | Some h, Some t => Some (h :: t)
      | _, _ => None
      end
  | _ => None
  end.

Lemma v2b_b2v: forall b, v2b (b2v b) = b.
Proof. destruct b; reflexivity. Qed.

Lemma v2c_c2v: forall a, v2c (c2v a) = Some a.
Proof. destruct a; simpl; rewrite !v2b_b2v; reflexivity. Qed.

Lemma v2l_l2v: forall xs, v2l (l2v xs) = Some xs.
Proof.
  induction xs as [| ? ? IH]; simpl; auto.
  rewrite v2c_c2v, IH; reflexivity. 
Qed.

Fixpoint lex (a b: list bool): bool :=
  match a, b with
  | x :: a', y :: b' =>
      if Bool.eqb x y then lex a' b' else negb x
  | _, _ => true
  end.

Definition bits_msb (a: ascii): list bool :=
  match a with
  | Ascii a0 a1 a2 a3 a4 a5 a6 a7 =>
      [a7; a6; a5; a4; a3; a2; a1; a0]
  end.

Definition ble (a b: ascii): bool := lex (bits_msb a) (bits_msb b).

Lemma lex_total: forall a b, lex a b = true \/ lex b a = true.
Proof.
  induction a as [|x a IH]; intros [|y b]; simpl; auto.
  destruct x, y; simpl; auto using IH.
Qed.

Lemma ble_total: forall a b, ble a b = true \/ ble b a = true.
Proof. intros; unfold ble; apply lex_total. Qed.

Fixpoint insert_m (x: ascii) (l: list ascii): list ascii :=
  match l with
  | [] => [x]
  | h :: t => if ble x h then x :: h :: t else h :: insert_m x t
  end.

Fixpoint sort_m (l: list ascii): list ascii :=
  match l with
  | [] => []
  | h :: t => insert_m h (sort_m t)
  end.

Definition le_rel (a b: ascii): Prop := ble a b = true.

Lemma insert_perm: forall x l, Permutation (x :: l) (insert_m x l).
Proof.
  intros x l; induction l as [|h t IH]; simpl.
  - apply Permutation_refl.
  - destruct (ble x h).
    + apply Permutation_refl.
    + apply Permutation_trans with (h :: x :: t).
      * apply perm_swap.
      * apply perm_skip, IH.
Qed.

Lemma sort_perm: forall l, Permutation l (sort_m l).
Proof.
  induction l as [|h t IH]; simpl.
  - apply Permutation_refl.
  - apply Permutation_trans with (h :: sort_m t).
    + apply perm_skip, IH.
    + apply insert_perm.
Qed.

Lemma insert_sorted: forall x l,
  Sorted le_rel l -> Sorted le_rel (insert_m x l).
Proof.
  intros x l; induction l as [|h t IH]; intros Hs; simpl.
  - repeat constructor.
  - destruct (ble x h) eqn:Exh.
    + constructor; [exact Hs | constructor; exact Exh].
    + inversion Hs as [|a0 l0 Hst Hhd]; subst.
      constructor.
      * apply IH; exact Hst.
      * destruct t as [|t0 t'].
        -- simpl. constructor.
           destruct (ble_total x h) as [Hxh|Hhx];
             [rewrite Exh in Hxh; discriminate | exact Hhx].
        -- simpl. destruct (ble x t0) eqn:Ext0.
           ++ constructor.
              destruct (ble_total x h) as [Hxh|Hhx];
                [rewrite Exh in Hxh; discriminate | exact Hhx].
           ++ constructor. inversion Hhd; subst; assumption.
Qed.

Lemma sort_sorted: forall l, Sorted le_rel (sort_m l).
Proof.
  induction l as [|h t IH]; simpl.
  - constructor.
  - apply insert_sorted; exact IH.
Qed.

Local Notation ev := (eval reg talloc (fun _ _ => True) program).
Local Notation eva := (eval_args reg talloc (fun _ _ => True) program).

Lemma eval_call': forall σ f xs body tlab args vs v,
  lookup_fun program f = Some (xs, body, tlab) ->
  eva σ args vs ->
  length xs = length vs ->
  Forall2 arg_type_check vs (map snd xs) ->
  ev (extend_env_list ENil (map fst xs) vs) body v ->
  ev σ (Call f args) v.
Proof. intros. eapply eval_call; eauto. Qed.

Lemma hc_false: has_constructor reg "Bool" "False" [].
Proof. eexists; split; [reflexivity | left; reflexivity]. Qed.
Lemma hc_true: has_constructor reg "Bool" "True" [].
Proof. eexists; split; [reflexivity | right; left; reflexivity]. Qed.
Lemma hc_nil: has_constructor reg "List" "Nil" [].
Proof. eexists; split; [reflexivity | left; reflexivity]. Qed.
Lemma hc_cons: has_constructor reg "List" "Cons" ["Char"; "List"].
Proof. eexists; split; [reflexivity | right; left; reflexivity]. Qed.

Lemma vht_bool: forall b, value_has_type (b2v b) "Bool".
Proof. intro; unfold b2v; constructor. Qed.
Lemma vht_char: forall a, value_has_type (c2v a) "Char".
Proof. destruct a; unfold c2v; constructor. Qed.
Lemma vht_list: forall xs, value_has_type (l2v xs) "List".
Proof. destruct xs; simpl; constructor. Qed.

Lemma ev_bFalse: forall σ, ev σ bFalse (b2v false).
Proof.
  intro; unfold bFalse.
  eapply eval_constr; [apply hc_false | exact I | constructor | constructor].
Qed.
Lemma ev_bTrue: forall σ, ev σ bTrue (b2v true).
Proof.
  intro; unfold bTrue.
  eapply eval_constr; [apply hc_true | exact I | constructor | constructor].
Qed.

Lemma eval_not: forall σ e b, ev σ e (b2v b) -> ev σ (Call "not" [e]) (b2v (negb b)).
Proof.
  intros σ e b He. eapply eval_call'.
  - reflexivity.
  - econstructor; [exact He | constructor].
  - reflexivity.
  - constructor; [apply vht_bool | constructor].
  - destruct b.
    + eapply eval_elim_hit;
        [apply eval_var; reflexivity | reflexivity | reflexivity | apply ev_bFalse].
    + eapply eval_elim_hit;
        [apply eval_var; reflexivity | reflexivity | reflexivity | apply ev_bTrue].
Qed.

Lemma eval_beq: forall σ ex ey bx byy,
  ev σ ex (b2v bx) -> ev σ ey (b2v byy) ->
  ev σ (Call "beq" [ex; ey]) (b2v (Bool.eqb bx byy)).
Proof.
  intros σ ex ey bx byy Hx Hy. eapply eval_call'.
  - reflexivity.
  - econstructor; [exact Hx | econstructor; [exact Hy | constructor]].
  - reflexivity.
  - constructor; [apply vht_bool | constructor; [apply vht_bool | constructor]].
  - destruct bx; destruct byy.
    + eapply eval_elim_hit;
        [apply eval_var; reflexivity | reflexivity | reflexivity
        | apply eval_var; reflexivity].
    + eapply eval_elim_hit;
        [apply eval_var; reflexivity | reflexivity | reflexivity
        | apply eval_var; reflexivity].
    + eapply eval_elim_hit;
        [apply eval_var; reflexivity | reflexivity | reflexivity
        | apply eval_not; apply eval_var; reflexivity].
    + eapply eval_elim_hit;
        [apply eval_var; reflexivity | reflexivity | reflexivity
        | apply eval_not; apply eval_var; reflexivity].
Qed.

Lemma char_step: forall σ ak bk kx ky D rec,
  lookup σ ak = Some (b2v kx) ->
  lookup σ bk = Some (b2v ky) ->
  ev σ D (b2v rec) ->
  ev σ (Elim "Bool" (Call "beq" [Var ak; Var bk])
          [MkBranch "True" [] D; MkBranch "False" [] (Call "not" [Var ak])] bFalse)
       (b2v (if Bool.eqb kx ky then rec else negb kx)).
Proof.
  intros σ ak bk kx ky D rec Hak Hbk HD.
  assert (Hbeq: ev σ (Call "beq" [Var ak; Var bk]) (b2v (Bool.eqb kx ky)))
    by (apply eval_beq; [apply eval_var; exact Hak | apply eval_var; exact Hbk]).
  destruct (Bool.eqb kx ky) eqn:E.
  - eapply eval_elim_hit; [exact Hbeq | reflexivity | reflexivity | exact HD].
  - eapply eval_elim_hit; [exact Hbeq | reflexivity | reflexivity | ].
    apply eval_not; apply eval_var; exact Hak.
Qed.

Lemma eval_char_le: forall σ ex ey ax ay,
  ev σ ex (c2v ax) -> ev σ ey (c2v ay) ->
  ev σ (Call "char_le" [ex; ey]) (b2v (ble ax ay)).
Proof.
  intros σ ex ey ax ay Hx Hy.
  destruct ax as [x0 x1 x2 x3 x4 x5 x6 x7].
  destruct ay as [y0 y1 y2 y3 y4 y5 y6 y7].
  eapply eval_call'.
  - reflexivity.
  - econstructor; [exact Hx | econstructor; [exact Hy | constructor]].
  - reflexivity.
  - constructor; [apply vht_char | constructor; [apply vht_char | constructor]].
  - eapply eval_elim_hit; [apply eval_var; reflexivity | reflexivity | reflexivity | ].
    eapply eval_elim_hit; [apply eval_var; reflexivity | reflexivity | reflexivity | ].
    change (ble (Ascii x0 x1 x2 x3 x4 x5 x6 x7) (Ascii y0 y1 y2 y3 y4 y5 y6 y7))
      with (lex [x7;x6;x5;x4;x3;x2;x1;x0] [y7;y6;y5;y4;y3;y2;y1;y0]).
    eapply char_step; [reflexivity | reflexivity | ].
    eapply char_step; [reflexivity | reflexivity | ].
    eapply char_step; [reflexivity | reflexivity | ].
    eapply char_step; [reflexivity | reflexivity | ].
    eapply char_step; [reflexivity | reflexivity | ].
    eapply char_step; [reflexivity | reflexivity | ].
    eapply char_step; [reflexivity | reflexivity | ].
    eapply char_step; [reflexivity | reflexivity | ].
    apply ev_bTrue.
Qed.

Lemma ev_nilE: forall σ, ev σ nilE (l2v []).
Proof.
  intro; unfold nilE.
  eapply eval_constr; [apply hc_nil | exact I | constructor | constructor].
Qed.

Lemma ev_consE: forall σ eh et ah xs',
  ev σ eh (c2v ah) -> ev σ et (l2v xs') -> ev σ (consE eh et) (l2v (ah :: xs')).
Proof.
  intros σ eh et ah xs' Hh Ht. unfold consE.
  eapply eval_constr.
  - apply hc_cons.
  - exact I.
  - econstructor; [exact Hh | econstructor; [exact Ht | constructor]].
  - constructor; [apply vht_char | constructor; [apply vht_list | constructor]].
Qed.

Lemma eval_insert: forall xs σ ex el ax,
  ev σ ex (c2v ax) -> ev σ el (l2v xs) ->
  ev σ (Call "insert" [ex; el]) (l2v (insert_m ax xs)).
Proof.
  induction xs as [|ax0 xs' IH]; intros σ ex el ax Hx Hl.
  - eapply eval_call'.
    + reflexivity.
    + econstructor; [exact Hx | econstructor; [exact Hl | constructor]].
    + reflexivity.
    + constructor; [apply vht_char | constructor; [apply vht_list | constructor]].
    + eapply eval_elim_hit; [apply eval_var; reflexivity | reflexivity | reflexivity | ].
      apply ev_consE; [apply eval_var; reflexivity | apply ev_nilE].
  - eapply eval_call'.
    + reflexivity.
    + econstructor; [exact Hx | econstructor; [exact Hl | constructor]].
    + reflexivity.
    + constructor; [apply vht_char | constructor; [apply vht_list | constructor]].
    + eapply eval_elim_hit; [apply eval_var; reflexivity | reflexivity | reflexivity | ].
      match goal with |- eval _ _ _ _ ?env _ _ =>
        pose proof (eval_char_le env (Var "x") (Var "h") ax ax0
                      ltac:(apply eval_var; reflexivity)
                      ltac:(apply eval_var; reflexivity)) as Hcle
      end.
      change (insert_m ax (ax0 :: xs'))
        with (if ble ax ax0 then ax :: ax0 :: xs' else ax0 :: insert_m ax xs').
      destruct (ble ax ax0) eqn:Eb.
      * eapply eval_elim_hit; [exact Hcle | reflexivity | reflexivity | ].
        apply ev_consE; [apply eval_var; reflexivity | ].
        apply ev_consE; [apply eval_var; reflexivity | apply eval_var; reflexivity].
      * eapply eval_elim_hit; [exact Hcle | reflexivity | reflexivity | ].
        apply ev_consE; [apply eval_var; reflexivity | ].
        apply IH; [apply eval_var; reflexivity | apply eval_var; reflexivity].
Qed.

Lemma eval_sort: forall xs σ el,
  ev σ el (l2v xs) -> ev σ (Call "sort" [el]) (l2v (sort_m xs)).
Proof.
  induction xs as [|ax0 xs' IH]; intros σ el Hl.
  - eapply eval_call'.
    + reflexivity.
    + econstructor; [exact Hl | constructor].
    + reflexivity.
    + constructor; [apply vht_list | constructor].
    + eapply eval_elim_hit; [apply eval_var; reflexivity | reflexivity | reflexivity | ].
      apply ev_nilE.
  - eapply eval_call'.
    + reflexivity.
    + econstructor; [exact Hl | constructor].
    + reflexivity.
    + constructor; [apply vht_list | constructor].
    + eapply eval_elim_hit; [apply eval_var; reflexivity | reflexivity | reflexivity | ].
      change (sort_m (ax0 :: xs')) with (insert_m ax0 (sort_m xs')).
      apply eval_insert.
      * apply eval_var; reflexivity.
      * apply IH; apply eval_var; reflexivity.
Qed.

Theorem f_sort_correct: forall xs σ el,
  ev σ el (l2v xs) ->
  exists ys, ev σ (Call "sort" [el]) (l2v ys)
             /\ Permutation xs ys /\ Sorted le_rel ys.
Proof.
  intros xs σ el Hl. exists (sort_m xs).
  split; [apply eval_sort; exact Hl | split; [apply sort_perm | apply sort_sorted]].
Qed.

Definition bE (b: bool): exp := if b then bTrue else bFalse.

Lemma ev_bE: forall σ b, ev σ (bE b) (b2v b).
Proof.
  intros σ b. destruct b; unfold bE, bTrue, bFalse, b2v.
  - eapply eval_constr; [apply hc_true | exact I | constructor | constructor].
  - eapply eval_constr; [apply hc_false | exact I | constructor | constructor].
Qed.

Lemma ev_charE: forall σ b0 b1 b2 b3 b4 b5 b6 b7,
  ev σ (charE (bE b0) (bE b1) (bE b2) (bE b3) (bE b4) (bE b5) (bE b6) (bE b7))
       (c2v (Ascii b0 b1 b2 b3 b4 b5 b6 b7)).
Proof.
  intros. unfold charE, c2v.
  eapply eval_constr;
    [ eexists; split; [reflexivity | left; reflexivity] | exact I | | ].
  - repeat (econstructor; [apply ev_bE|]). constructor.
  - repeat (constructor; [apply vht_bool|]). constructor.
Qed.

Definition main_input: list ascii :=
  [Ascii false true false false false false false false;
   Ascii true false false false false false false false;
   Ascii true true false false false false false false].

Lemma ev_main_list: forall σ,
  ev σ (Let "l"
          (consE (charE bFalse bTrue bFalse bFalse bFalse bFalse bFalse bFalse)
             (consE (charE bTrue bFalse bFalse bFalse bFalse bFalse bFalse bFalse)
                (consE (charE bTrue bTrue bFalse bFalse bFalse bFalse bFalse bFalse)
                   nilE)))
          (Call "print" [Call "sort" [Var "l"]]))
       (l2v (sort_m main_input)).
Proof.
  intro σ.
  eapply eval_let.
  - apply ev_consE with (ah := Ascii false true false false false false false false);
      [apply (ev_charE σ false true false false false false false false)|].
    apply ev_consE with (ah := Ascii true false false false false false false false);
      [apply (ev_charE σ true false false false false false false false)|].
    apply ev_consE with (ah := Ascii true true false false false false false false);
      [apply (ev_charE σ true true false false false false false false)|].
    apply ev_nilE.
  - eapply eval_call' with (xs := [("x", None)]).
    + reflexivity.
    + econstructor; [| constructor].
      apply eval_sort with (xs := main_input).
      apply eval_var. reflexivity.
    + reflexivity.
    + constructor; [exact I | constructor].
    + apply eval_var. reflexivity.
Qed.

Theorem main_sorted:
  ev ENil
    (Let "l"
       (consE (charE bFalse bTrue bFalse bFalse bFalse bFalse bFalse bFalse)
          (consE (charE bTrue bFalse bFalse bFalse bFalse bFalse bFalse bFalse)
             (consE (charE bTrue bTrue bFalse bFalse bFalse bFalse bFalse bFalse)
                nilE)))
       (Call "print" [Call "sort" [Var "l"]]))
    (l2v (sort_m main_input))
  /\ Permutation main_input (sort_m main_input)
  /\ Sorted le_rel (sort_m main_input).
Proof.
  split; [apply ev_main_list | split; [apply sort_perm | apply sort_sorted]].
Qed.

