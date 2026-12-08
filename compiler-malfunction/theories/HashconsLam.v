From Stdlib Require Import List Lia ZArith Bool.
Export ListNotations.

From MetaRocq.Utils Require Import bytestring All_Forall MRList ReflectEq.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq Require Import EWcbvEvalNamed.
From Malfunction Require Import utils_array SemanticsSpec Malfunction Compile
     CompileCorrect HeapFacts Mcase.

Open Scope bs.
Open Scope list_scope.

Arguments SemanticsSpec.eval {_ _}.

Definition hl_flags : Ident.t := "$hl_flags".
Definition hl_memo  : Ident.t := "$hl_memo".
Definition hl_next  : Ident.t := "$hl_next".

Definition hl_x0   : Ident.t := "$hl_x0".
Definition hl_x1   : Ident.t := "$hl_x1".
Definition hl_key  : Ident.t := "$hl_key".
Definition hl_nid  : Ident.t := "$hl_nid".
Definition hl_cell : Ident.t := "$hl_cell".

Definition hl_num (n : nat) : Malfunction.t := Mnum (numconst_Int (int_of_nat n)).
Definition hl_at (n : nat) : case := Intrange (int_of_nat n, int_of_nat n).

Definition hl_add (a b : Malfunction.t) : Malfunction.t :=
  Mnumop2 (embed_binary_arith_op Add, embed_inttype Int, a, b).
Definition hl_mul (a b : Malfunction.t) : Malfunction.t :=
  Mnumop2 (embed_binary_arith_op Mul, embed_inttype Int, a, b).
Definition hl_lt (a b : Malfunction.t) : Malfunction.t :=
  Mnumop2 (embed_binary_comparison Lt, embed_inttype Int, a, b).

Definition hl_payload (x : Malfunction.t) : Malfunction.t :=
  Mvecget (Array, x, hl_num 0).
Definition hl_fld (i : nat) (x : Malfunction.t) : Malfunction.t :=
  Mfield (int_of_nat i, hl_payload x).
Definition hl_id (x : Malfunction.t) : Malfunction.t := hl_fld 0 x.

Definition hl_plain (K tag : nat) (nms : list Ident.t) : Malfunction.t :=
  Mvecnew (Array, hl_num 1, Mblock (int_of_nat tag, hl_num K :: map Mvar nms)).

Definition hl_intern (tag : nat) (nms : list Ident.t) : Malfunction.t :=
  Mlet ([Named (hl_cell,
                Mvecnew (Array, hl_num 1,
                         Mblock (int_of_nat tag, Mvar hl_nid :: map Mvar nms)))],
    Mlet ([Unnamed (Mvecset (Array, Mglobal hl_memo,  Mvar hl_key, Mvar hl_cell));
           Unnamed (Mvecset (Array, Mglobal hl_flags, Mvar hl_key, hl_num 1));
           Unnamed (Mvecset (Array, Mglobal hl_next, hl_num 0,
                             hl_add (Mvar hl_nid) (hl_num 1)))],
          Mvar hl_cell)).

Definition hl_share (K tag : nat) (key : Malfunction.t) (nms : list Ident.t)
  : Malfunction.t :=
  Mlet ([Named (hl_key, key)],
    Mswitch
      (Mvecget (Array, Mglobal hl_flags, Mvar hl_key),
       [ ([hl_at 0],
          Mlet ([Named (hl_nid, Mvecget (Array, Mglobal hl_next, hl_num 0))],
            Mswitch (hl_lt (Mvar hl_nid) (hl_num K),
              [ ([hl_at 0], hl_plain K tag nms)
              ; ([hl_at 1], hl_intern tag nms) ])))
       ; ([hl_at 1], Mvecget (Array, Mglobal hl_memo, Mvar hl_key)) ])).

Definition hl_guard (c : Malfunction.t) (B K tag : nat) (nms : list Ident.t)
    (body : Malfunction.t) : Malfunction.t :=
  Mswitch (hl_lt c (hl_num B),
    [ ([hl_at 0], hl_plain K tag nms)
    ; ([hl_at 1], body) ]).

Definition hl_var_body (N K : nat) : Malfunction.t :=
  hl_guard (Mvar hl_x0) N K 0 [hl_x0] (hl_share K 0 (Mvar hl_x0) [hl_x0]).

Definition hl_lam_body (N K : nat) : Malfunction.t :=
  hl_guard (hl_id (Mvar hl_x0)) K K 1 [hl_x0]
    (hl_share K 1 (hl_add (hl_num N) (hl_id (Mvar hl_x0))) [hl_x0]).

Definition hl_app_key (N K : nat) : Malfunction.t :=
  hl_add (hl_num (N + K))
         (hl_add (hl_mul (hl_id (Mvar hl_x0)) (hl_num K)) (hl_id (Mvar hl_x1))).

Definition hl_app_body (N K : nat) : Malfunction.t :=
  hl_guard (hl_id (Mvar hl_x0)) K K 2 [hl_x0; hl_x1]
    (hl_guard (hl_id (Mvar hl_x1)) K K 2 [hl_x0; hl_x1]
       (hl_share K 2 (hl_app_key N K) [hl_x0; hl_x1])).

Definition hl_constr (N K : nat) (m : nat) (es : list Malfunction.t) : Malfunction.t :=
  match m, es with
  | 0, [e0] => Mapply (Mlambda ([hl_x0], hl_var_body N K), [e0])
  | 1, [e0] => Mapply (Mlambda ([hl_x0], hl_lam_body N K), [e0])
  | 2, [e0; e1] => Mapply (Mlambda ([hl_x0; hl_x1], hl_app_body N K), [e0; e1])
  | _, _ => Mstring "hl: bad constructor application"
  end.

Definition hl_br (discr : Malfunction.t) (nms : list Ident.t)
    (b : Malfunction.t) : Malfunction.t :=
  Mapply_ (Mlambda_ (nms, b), mapi (fun i _ => hl_fld (S i) discr) nms).

Definition hl_elim (discr : Malfunction.t)
    (brs : list (list Ident.t * Malfunction.t)) : Malfunction.t :=
  Mswitch (hl_payload discr,
           mapi (fun i '(nms, b) => ([Tag (int_of_nat i)], hl_br discr nms b)) brs).

Definition hl_uci (N K : nat) (mine : Kernames.inductive)
    (inner : Kernames.inductive -> list nat -> nat -> constr_impl)
    : Kernames.inductive -> list nat -> nat -> constr_impl :=
  fun i num_args m es => if i == mine then hl_constr N K m es else inner i num_args m es.

Definition hl_uei (mine : Kernames.inductive)
    (inner : Kernames.inductive -> list nat -> elim_impl)
    : Kernames.inductive -> list nat -> elim_impl :=
  fun i num_args => if i == mine then hl_elim else inner i num_args.

Definition hl_upi (mine : Kernames.inductive)
    (inner : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl)
    : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl := inner.

Lemma hl_constr_wf N K m es t' : hl_constr N K m es <> Malfunction.Mapply (t', []).
Proof.
  unfold hl_constr.
  destruct m as [ | [ | [ | m ] ] ], es as [ | e0 [ | e1 [ | e2 es ] ] ]; discriminate.
Qed.

Lemma hl_elim_wf discr brs t' : hl_elim discr brs <> Malfunction.Mapply (t', []).
Proof. unfold hl_elim. discriminate. Qed.

Lemma hl_uci_wf N K mine inner :
  (forall i num_args m es t', inner i num_args m es <> Malfunction.Mapply (t', [])) ->
  forall i num_args m es t', hl_uci N K mine inner i num_args m es <> Malfunction.Mapply (t', []).
Proof.
  intros Hin i num_args m es t'. unfold hl_uci.
  destruct (i == mine); [ apply hl_constr_wf | apply Hin ].
Qed.

Lemma hl_uei_wf mine inner :
  (forall i num_args discr brs t', inner i num_args discr brs <> Malfunction.Mapply (t', [])) ->
  forall i num_args discr brs t', hl_uei mine inner i num_args discr brs <> Malfunction.Mapply (t', []).
Proof.
  intros Hin i num_args discr brs t'. unfold hl_uei.
  destruct (i == mine); [ apply hl_elim_wf | apply Hin ].
Qed.

Lemma hl_small n : (n <= 8)%nat -> (Z.of_nat n < Malfunction.Int63.wB)%Z.
Proof. intros Hn. change Malfunction.Int63.wB with (2 ^ 63)%Z. lia. Qed.

Lemma hl_wb_62 n : (Z.of_nat n < 2 ^ 62)%Z -> (Z.of_nat n < Malfunction.Int63.wB)%Z.
Proof. intros Hn. change Malfunction.Int63.wB with (2 ^ 63)%Z. lia. Qed.

Opaque Malfunction.Int63.wB.
Opaque PArray.max_length.
Opaque Uint63.to_Z.

Definition hl_int `{Pointer} (n : nat) : SemanticsSpec.value :=
  value_Int (Int, Z.of_nat n).

Lemma hl_to_Z n :
  (Z.of_nat n < Malfunction.Int63.wB)%Z ->
  Int63.to_Z (int_of_nat n) = Z.of_nat n.
Proof.
  intros Hlt. unfold int_of_nat. rewrite Int63.of_Z_spec.
  apply Z.mod_small. split; [ apply Nat2Z.is_nonneg | exact Hlt ].
Qed.

Lemma hl_int_of_nat_inj (j k : nat) :
  (Z.of_nat j < Malfunction.Int63.wB)%Z -> (Z.of_nat k < Malfunction.Int63.wB)%Z ->
  int_of_nat j = int_of_nat k -> j = k.
Proof.
  intros Hj Hk Heq. apply Nat2Z.inj.
  rewrite <- (hl_to_Z j Hj), <- (hl_to_Z k Hk), Heq. reflexivity.
Qed.

Lemma hl_int_to_nat n :
  (Z.of_nat n < Malfunction.Int63.wB)%Z -> int_to_nat (int_of_nat n) = n.
Proof. intros Hn. unfold int_to_nat. rewrite (hl_to_Z n Hn). apply Nat2Z.id. Qed.

Lemma hl_truncate_small `{Pointer} (n : Z) :
  (0 <= n < 2 ^ 62)%Z -> truncate Int n = value_Int (Int, n).
Proof.
  intros [H0 H1]. unfold truncate. cbn [bitwidth].
  assert (Hland : Z.land n (Z.sub (Z.shiftl (Z.of_nat 1) 63) (Z.of_nat 1)) = n).
  { replace (Z.sub (Z.shiftl (Z.of_nat 1) 63) (Z.of_nat 1)) with (Z.ones 63)
      by (rewrite Z.ones_equiv, Z.shiftl_1_l; cbn; lia).
    rewrite Z.land_ones by lia. apply Z.mod_small. split; [ exact H0 | ].
    eapply Z.lt_trans; [ exact H1 | ]. cbn; lia. }
  rewrite Hland.
  replace (Z.ltb n (Z.shiftr (Z.shiftl (Z.of_nat 1) 63) 1)) with true; [ reflexivity | ].
  symmetry. apply Z.ltb_lt. rewrite Z.shiftr_div_pow2 by lia.
  rewrite Z.shiftl_1_l. cbn. lia.
Qed.

Section eval_helpers.
  Context `{Heap}.
  Variable globals : list (Ident.t * SemanticsSpec.value).

  Local Notation eval := (SemanticsSpec.eval globals).

  Lemma hl_find_add_other (L : Malfunction.Ident.Map.t) x y (v : SemanticsSpec.value) :
    x <> y -> Malfunction.Ident.Map.find x (Malfunction.Ident.Map.add y v L)
              = Malfunction.Ident.Map.find x L.
  Proof.
    intros Hne.
    unfold Malfunction.Ident.Map.find, Malfunction.Ident.Map.add, Malfunction.Ident.eqb.
    change String.t with Malfunction.Ident.t in *.
    destruct (eqb_spec x y) as [-> | _]; [ now destruct (Hne eq_refl) | reflexivity ].
  Qed.

  Lemma hl_find_add_same (L : Malfunction.Ident.Map.t) x (v : SemanticsSpec.value) :
    Malfunction.Ident.Map.find x (Malfunction.Ident.Map.add x v L) = v.
  Proof.
    unfold Malfunction.Ident.Map.find, Malfunction.Ident.Map.add, Malfunction.Ident.eqb.
    now rewrite eqb_refl.
  Qed.

  Lemma hl_var_eval L h x v :
    Malfunction.Ident.Map.find x L = v -> eval L h (Mvar x) h v.
  Proof. intros <-. econstructor. Qed.

  Definition hl_vars (L : Malfunction.Ident.Map.t) (nms : list Ident.t)
      (vs : list SemanticsSpec.value) : Prop :=
    Forall2 (fun nm v => Malfunction.Ident.Map.find nm L = v) nms vs.

  Lemma hl_vars_add L nms vs y v :
    ~ In y nms -> hl_vars L nms vs -> hl_vars (Malfunction.Ident.Map.add y v L) nms vs.
  Proof.
    intros Hni Hv. induction Hv as [ | nm w nms vs Hw Hv IH ]; constructor.
    - rewrite hl_find_add_other; [ exact Hw | ].
      intros ->. apply Hni. now left.
    - apply IH. intros Hin. apply Hni. now right.
  Qed.

  Lemma hl_vars_eval L h nms vs :
    hl_vars L nms vs -> Forall2_acc (eval L) h (map Mvar nms) h vs.
  Proof.
    induction 1 as [ | nm w nms vs Hw Hv IH ]; cbn; econstructor;
      [ eapply hl_var_eval; exact Hw | exact IH ].
  Qed.

  Lemma hl_vars_length L nms vs : hl_vars L nms vs -> List.length vs = List.length nms.
  Proof. induction 1; cbn; congruence. Qed.

  Lemma hl_num_eval L h n :
    (Z.of_nat n < Malfunction.Int63.wB)%Z -> eval L h (hl_num n) h (hl_int n).
  Proof.
    intros Hwb.
    eassert (Hev : eval L h (hl_num n) h _) by (unfold hl_num; eapply eval_num_int).
    revert Hev. rewrite (hl_to_Z n Hwb). exact (fun x => x).
  Qed.

  Lemma hl_get L h ve ptr arr ie n :
    eval L h ve h (Vec (Array, ptr)) ->
    deref h ptr arr ->
    eval L h ie h (hl_int n) ->
    (n < List.length arr)%nat ->
    eval L h (Mvecget (Array, ve, ie)) h (nth n arr (fail "")).
  Proof.
    intros Hin Hd Hie Hlt.
    assert (Hb : (Z.leb 0 (Z.of_nat n) && Z.ltb (Z.of_nat n) (Z.of_nat (List.length arr)))%bool
                 = true)
      by (apply andb_true_intro; split; [ apply Z.leb_le | apply Z.ltb_lt ]; lia).
    eassert (Hev : eval L h (Mvecget (Array, ve, ie)) h _).
    { eapply eval_vecget; [ exact Hin | exact Hie | exact Hd ]. }
    revert Hev. unfold hl_int. cbn [vector_type_eqb]. rewrite Hb, Nat2Z.id. exact (fun x => x).
  Qed.

  Lemma hl_set L h h' vec ptr arr ie ve n v :
    eval L h vec h (Vec (Array, ptr)) ->
    deref h ptr arr ->
    eval L h ie h (hl_int n) ->
    (n < List.length arr)%nat ->
    eval L h ve h v ->
    update h ptr (List.set arr n v) h' ->
    eval L h (Mvecset (Array, vec, ie, ve)) h' (value_Int (Int, 0%Z)).
  Proof.
    intros Hin Hd Hie Hlt Hve Hup.
    assert (Hb : (Z.leb 0 (Z.of_nat n) && Z.ltb (Z.of_nat n) (Z.of_nat (List.length arr)))%bool
                 = true)
      by (apply andb_true_intro; split; [ apply Z.leb_le | apply Z.ltb_lt ]; lia).
    eassert (Hev : eval L h (Mvecset (Array, vec, ie, ve)) _ _).
    { eapply eval_vecset;
        [ exact Hin | exact Hie | exact Hve | exact Hd | rewrite Nat2Z.id; exact Hup ]. }
    revert Hev. unfold hl_int. cbn [vector_type_eqb]. rewrite Hb. exact (fun x => x).
  Qed.

  Lemma hl_add_eval L h e1 e2 x y :
    eval L h e1 h (hl_int x) -> eval L h e2 h (hl_int y) ->
    (Z.of_nat (x + y) < 2 ^ 62)%Z ->
    eval L h (hl_add e1 e2) h (hl_int (x + y)).
  Proof.
    intros H1 H2 Hb.
    eassert (Hev : eval L h (hl_add e1 e2) h _)
      by (unfold hl_add; eapply eval_numop2; eassumption).
    revert Hev. unfold hl_int. cbn [as_ty inttype_eqb].
    rewrite <- Nat2Z.inj_add.
    rewrite hl_truncate_small by (split; [ apply Nat2Z.is_nonneg | exact Hb ]).
    exact (fun x => x).
  Qed.

  Lemma hl_mul_eval L h e1 e2 x y :
    eval L h e1 h (hl_int x) -> eval L h e2 h (hl_int y) ->
    (Z.of_nat (x * y) < 2 ^ 62)%Z ->
    eval L h (hl_mul e1 e2) h (hl_int (x * y)).
  Proof.
    intros H1 H2 Hb.
    eassert (Hev : eval L h (hl_mul e1 e2) h _)
      by (unfold hl_mul; eapply eval_numop2; eassumption).
    revert Hev. unfold hl_int. cbn [as_ty inttype_eqb].
    rewrite <- Nat2Z.inj_mul.
    rewrite hl_truncate_small by (split; [ apply Nat2Z.is_nonneg | exact Hb ]).
    exact (fun x => x).
  Qed.

  Lemma hl_lt_eval L h a b (m : Z) (n : nat) :
    eval L h a h (value_Int (Int, m)) -> eval L h b h (hl_int n) ->
    eval L h (hl_lt a b) h
      (value_Int (Int, if Z.ltb m (Z.of_nat n) then 1%Z else 0%Z)).
  Proof.
    intros Ha Hb. unfold hl_lt.
    eassert (Hev : eval L h (Mnumop2 (embed_binary_comparison Lt, embed_inttype Int, a, b)) h _)
      by (eapply eval_numop2; [ exact Ha | exact Hb ]).
    cbv beta iota delta [as_ty inttype_eqb binary_comparison_eqb comparison_eqb hl_int] in Hev.
    destruct (Z.ltb_spec m (Z.of_nat n)) as [Hlt | Hge].
    - replace (Z.compare m (Z.of_nat n)) with Datatypes.Lt in Hev
        by (symmetry; apply Z.compare_lt_iff; exact Hlt).
      exact Hev.
    - destruct (Z.compare_spec m (Z.of_nat n)); try lia; exact Hev.
  Qed.

  Lemma hl_match01 (b : bool) (e0 e1 : Malfunction.t) :
    find_match (value_Int (Int, if b then 1%Z else 0%Z))
               [([hl_at 0], e0); ([hl_at 1], e1)] = Some (if b then e1 else e0).
  Proof.
    cbn [find_match List.existsb cond hl_at].
    rewrite (hl_to_Z 0 (hl_small 0 ltac:(lia))), (hl_to_Z 1 (hl_small 1 ltac:(lia))).
    destruct b; reflexivity.
  Qed.

  Lemma hl_switch01 L h h' (b : bool) scr e0 e1 v :
    eval L h scr h (value_Int (Int, if b then 1%Z else 0%Z)) ->
    eval L h (if b then e1 else e0) h' v ->
    eval L h (Mswitch (scr, [([hl_at 0], e0); ([hl_at 1], e1)])) h' v.
  Proof.
    intros Hs He. eapply eval_switch; [ exact Hs | apply hl_match01 | exact He ].
  Qed.

  Lemma hl_switch_int L h h' (n : nat) scr e0 e1 v :
    n = 0 \/ n = 1 ->
    eval L h scr h (hl_int n) ->
    eval L h (match n with 0 => e0 | _ => e1 end) h' v ->
    eval L h (Mswitch (scr, [([hl_at 0], e0); ([hl_at 1], e1)])) h' v.
  Proof.
    intros [-> | ->] Hs He; [ apply (hl_switch01 L h h' false) | apply (hl_switch01 L h h' true) ];
      exact Hs || exact He.
  Qed.

  Definition hl_node (h : heap) (x : SemanticsSpec.value) (tag : Malfunction.Int63.int)
      (fs : list SemanticsSpec.value) : Prop :=
    exists p, x = Vec (Array, p) /\ deref h p [Block (tag, fs)].

  Lemma hl_payload_eval L h e x tag fs :
    eval L h e h x -> hl_node h x tag fs ->
    eval L h (hl_payload e) h (Block (tag, fs)).
  Proof.
    intros He (p & -> & Hd). unfold hl_payload.
    eapply (hl_get L h e p [Block (tag, fs)] (hl_num 0) 0);
      [ exact He | exact Hd | eapply hl_num_eval; apply hl_small; lia | cbn; lia ].
  Qed.

  Lemma hl_fld_eval L h e x tag fs i :
    eval L h e h x -> hl_node h x tag fs ->
    (i < List.length fs)%nat ->
    (List.length fs <= int_to_nat PArray.max_length)%nat ->
    (Z.of_nat i < Malfunction.Int63.wB)%Z ->
    eval L h (hl_fld i e) h (nth i fs (fail "")).
  Proof.
    intros He Hn Hi Hml Hwb.
    unfold hl_fld.
    eassert (Hev : eval L h (Mfield (int_of_nat i, hl_payload e)) h _).
    { eapply eval_field;
        [ eapply hl_payload_eval; eassumption | exact Hml
        | rewrite (hl_int_to_nat i Hwb); exact Hi ]. }
    revert Hev. rewrite (hl_int_to_nat i Hwb). exact (fun x => x).
  Qed.

End eval_helpers.

Ltac hl_var :=
  eapply hl_var_eval;
  repeat (first [ rewrite hl_find_add_same; reflexivity
                | rewrite hl_find_add_other by discriminate ]);
  try eassumption; try reflexivity.

Section paths.
  Context `{Heap}.
  Context (HF : HeapFacts).
  Variable globals : list (Ident.t * SemanticsSpec.value).
  Variable fptr mptr nptr : pointer.
  Hypothesis Hin_f : In (hl_flags, Vec (Array, fptr)) globals.
  Hypothesis Hin_m : In (hl_memo,  Vec (Array, mptr)) globals.
  Hypothesis Hin_n : In (hl_next,  Vec (Array, nptr)) globals.
  Hypothesis Hfm : fptr <> mptr.
  Hypothesis Hfn : fptr <> nptr.
  Hypothesis Hmn : mptr <> nptr.
  Hypothesis Hml : (3 < int_to_nat PArray.max_length)%nat.

  Local Notation eval := (SemanticsSpec.eval globals).

  Definition hl_fresh_names (nms : list Ident.t) : Prop :=
    ~ In hl_key nms /\ ~ In hl_nid nms /\ ~ In hl_cell nms.

  Lemma hl_plain_eval L h hA hB K tag nms vs c :
    hl_vars L nms vs -> (List.length nms <= 2)%nat ->
    (Z.of_nat K < Malfunction.Int63.wB)%Z -> (tag <= 8)%nat ->
    fresh h c hA -> update hA c [Block (int_of_nat tag, hl_int K :: vs)] hB ->
    eval L h (hl_plain K tag nms) hB (Vec (Array, c)).
  Proof.
    intros Hv Hlen HKwb Htag Hfr Hup.
    unfold hl_plain.
    eapply eval_vecnew_array.
    - eapply hl_num_eval; apply hl_small; repeat constructor.
    - apply Nat2Z.is_nonneg.
    - rewrite Nat2Z.id. eapply Nat.le_trans; [ | apply Nat.lt_le_incl; exact Hml ].
      repeat constructor.
    - eapply eval_block.
      + econstructor; [ eapply hl_num_eval; exact HKwb | eapply hl_vars_eval; exact Hv ].
      + cbn [List.length]. rewrite (hl_vars_length _ _ _ Hv).
        eapply Nat.le_lt_trans; [ | exact Hml ]. clear - Hlen; lia.
    - exact Hfr.
    - rewrite Nat2Z.id. exact Hup.
  Qed.

  Lemma hl_share_hit L h K tag ke nms key flags memo :
    deref h fptr flags -> deref h mptr memo ->
    eval L h ke h (hl_int key) ->
    (key < List.length flags)%nat -> (key < List.length memo)%nat ->
    nth key flags (fail "") = hl_int 1 ->
    eval L h (hl_share K tag ke nms) h (nth key memo (fail "")).
  Proof.
    intros Hdf Hdm Hk Hlf Hlm Hflag.
    unfold hl_share.
    eapply eval_let_named; [ exact Hk | ].
    eapply eval_let_body.
    eapply (hl_switch_int _ _ _ _ 1); [ now right | | ].
    - rewrite <- Hflag. eapply hl_get;
        [ eapply eval_global; exact Hin_f | exact Hdf | hl_var | exact Hlf ].
    - eapply hl_get;
        [ eapply eval_global; exact Hin_m | exact Hdm | hl_var | exact Hlm ].
  Qed.

  Lemma hl_share_full L h hA hB K tag ke nms vs key flags nid c :
    deref h fptr flags -> deref h nptr [hl_int nid] ->
    eval L h ke h (hl_int key) ->
    (key < List.length flags)%nat ->
    nth key flags (fail "") = hl_int 0 ->
    (K <= nid)%nat ->
    hl_vars L nms vs -> hl_fresh_names nms -> (List.length nms <= 2)%nat ->
    (Z.of_nat K < Malfunction.Int63.wB)%Z -> (tag <= 8)%nat ->
    fresh h c hA -> update hA c [Block (int_of_nat tag, hl_int K :: vs)] hB ->
    eval L h (hl_share K tag ke nms) hB (Vec (Array, c)).
  Proof.
    intros Hdf Hdn Hk Hlf Hflag HKn Hv (Hnk & Hnn & Hnc) Hlen HKwb Htag Hfr Hup.
    unfold hl_share.
    eapply eval_let_named; [ exact Hk | ].
    eapply eval_let_body.
    eapply (hl_switch_int _ _ _ _ 0); [ now left | | ].
    - rewrite <- Hflag. eapply hl_get;
        [ eapply eval_global; exact Hin_f | exact Hdf | hl_var | exact Hlf ].
    - eapply eval_let_named.
      { eapply hl_get with (arr := [hl_int nid]) (n := 0);
          [ eapply eval_global; exact Hin_n | exact Hdn
          | eapply hl_num_eval; apply hl_small; repeat constructor | cbn; repeat constructor ]. }
      cbn [nth]. eapply eval_let_body.
      eapply (hl_switch01 _ _ _ _ false).
      + replace 0%Z with (if Z.ltb (Z.of_nat nid) (Z.of_nat K) then 1%Z else 0%Z)
          by (destruct (Z.ltb_spec (Z.of_nat nid) (Z.of_nat K)) as [Hz | Hz]; [ clear - HKn Hz; lia | reflexivity ]).
        eapply hl_lt_eval; [ hl_var | eapply hl_num_eval; exact HKwb ].
      + eapply hl_plain_eval; [ | exact Hlen | exact HKwb | exact Htag | exact Hfr | exact Hup ].
        do 2 (eapply hl_vars_add; [ assumption | ]). exact Hv.
  Qed.

  Lemma hl_share_miss L h hA hB hC hD hE K tag ke nms vs key flags memo nid c :
    deref h fptr flags -> deref h mptr memo -> deref h nptr [hl_int nid] ->
    hf_alloc h fptr -> hf_alloc h mptr -> hf_alloc h nptr ->
    eval L h ke h (hl_int key) ->
    (key < List.length flags)%nat -> (key < List.length memo)%nat ->
    nth key flags (fail "") = hl_int 0 ->
    (nid < K)%nat -> (Z.of_nat (nid + 1) < 2 ^ 62)%Z ->
    hl_vars L nms vs -> hl_fresh_names nms -> (List.length nms <= 2)%nat ->
    (Z.of_nat K < Malfunction.Int63.wB)%Z -> (tag <= 8)%nat ->
    fresh h c hA ->
    update hA c [Block (int_of_nat tag, hl_int nid :: vs)] hB ->
    update hB mptr (List.set memo key (Vec (Array, c))) hC ->
    update hC fptr (List.set flags key (hl_int 1)) hD ->
    update hD nptr [hl_int (nid + 1)] hE ->
    eval L h (hl_share K tag ke nms) hE (Vec (Array, c)).
  Proof.
    intros Hdf Hdm Hdn Haf Ham Han Hk Hlf Hlm Hflag HnK Hn1 Hv (Hnk & Hnn & Hnc)
           Hlen HKwb Htag Hfr HuA HuB HuC HuD.
    pose proof (hf_fresh_new _ _ _ Hfr) as Hnew.
    assert (Hcf : c <> fptr) by (intros ->; exact (Hnew Haf)).
    assert (Hcm : c <> mptr) by (intros ->; exact (Hnew Ham)).
    assert (Hcn : c <> nptr) by (intros ->; exact (Hnew Han)).
    assert (HdmB : deref hB mptr memo)
      by (eapply hf_update_other; [ exact HuA | congruence | ];
          eapply hf_fresh_deref; eauto).
    assert (HdfC : deref hC fptr flags)
      by (eapply hf_update_other; [ exact HuB | congruence | ];
          eapply hf_update_other; [ exact HuA | congruence | ];
          eapply hf_fresh_deref; eauto).
    assert (HdnD : deref hD nptr [hl_int nid])
      by (eapply hf_update_other; [ exact HuC | congruence | ];
          eapply hf_update_other; [ exact HuB | congruence | ];
          eapply hf_update_other; [ exact HuA | congruence | ];
          eapply hf_fresh_deref; eauto).
    unfold hl_share.
    eapply eval_let_named; [ exact Hk | ].
    eapply eval_let_body.
    eapply (hl_switch_int _ _ _ _ 0); [ now left | | ].
    - rewrite <- Hflag. eapply hl_get;
        [ eapply eval_global; exact Hin_f | exact Hdf | hl_var | exact Hlf ].
    - eapply eval_let_named.
      { eapply hl_get with (arr := [hl_int nid]) (n := 0);
          [ eapply eval_global; exact Hin_n | exact Hdn
          | eapply hl_num_eval; apply hl_small; repeat constructor | cbn; repeat constructor ]. }
      cbn [nth]. eapply eval_let_body.
      eapply (hl_switch01 _ _ _ _ true).
      { replace 1%Z with (if Z.ltb (Z.of_nat nid) (Z.of_nat K) then 1%Z else 0%Z)
          by (destruct (Z.ltb_spec (Z.of_nat nid) (Z.of_nat K)) as [Hz | Hz]; [ reflexivity | clear - HnK Hz; lia ]).
        eapply hl_lt_eval; [ hl_var | eapply hl_num_eval; exact HKwb ]. }
      unfold hl_intern.
      eapply eval_let_named.
      { eapply eval_vecnew_array.
        - eapply hl_num_eval; apply hl_small; repeat constructor.
        - apply Nat2Z.is_nonneg.
        - rewrite Nat2Z.id. eapply Nat.le_trans; [ | apply Nat.lt_le_incl; exact Hml ].
          repeat constructor.
        - eapply eval_block.
          + econstructor; [ hl_var | ].
            eapply hl_vars_eval.
            do 2 (eapply hl_vars_add; [ assumption | ]). exact Hv.
          + cbn [List.length]. rewrite (hl_vars_length _ _ _ Hv).
            eapply Nat.le_lt_trans; [ | exact Hml ]. clear - Hlen; lia.
        - exact Hfr.
        - rewrite Nat2Z.id. exact HuA. }
      eapply eval_let_body.
      eapply eval_let_unnamed.
      { eapply hl_set; [ eapply eval_global; exact Hin_m | exact HdmB | hl_var
                       | exact Hlm | hl_var | exact HuB ]. }
      eapply eval_let_unnamed.
      { eapply hl_set; [ eapply eval_global; exact Hin_f | exact HdfC | hl_var
                       | exact Hlf | eapply hl_num_eval; apply hl_small; repeat constructor | exact HuC ]. }
      eapply eval_let_unnamed.
      { eapply hl_set with (arr := [hl_int nid]) (n := 0);
          [ eapply eval_global; exact Hin_n | exact HdnD
          | eapply hl_num_eval; apply hl_small; repeat constructor | cbn; repeat constructor
          | | exact HuD ].
        eapply hl_add_eval; [ hl_var | eapply hl_num_eval; apply hl_small; repeat constructor | exact Hn1 ]. }
      eapply eval_let_body. hl_var.
  Qed.

End paths.

Definition hl_backend : Type := unit.
Definition hl_vbackend : EWcbvEvalNamed.value -> hl_backend := fun _ => tt.

Definition hl_own `{Heap} (HF : HeapFacts) (W : world hl_backend) (p : pointer)
  : world hl_backend :=
  fun q => if hf_ptr_dec q p then Some tt else W q.

Lemma hl_own_here `{Heap} (HF : HeapFacts) W p : hl_own HF W p p = Some tt.
Proof. unfold hl_own. destruct (hf_ptr_dec p p); congruence. Qed.

Lemma hl_own_other `{Heap} (HF : HeapFacts) W p q :
  q <> p -> hl_own HF W p q = W q.
Proof. intros Hne. unfold hl_own. destruct (hf_ptr_dec q p); congruence. Qed.

Definition hl_node_at `{Heap} (W : world hl_backend) (h : heap) (p : pointer)
    (i : nat) (tag : Malfunction.Int63.int) (fs : list SemanticsSpec.value) : Prop :=
  W p = Some tt /\ deref h p [Block (tag, hl_int i :: fs)].

Definition hl_idd `{Heap} (W : world hl_backend) (h : heap) (p : pointer) (i : nat) : Prop :=
  exists t fs, hl_node_at W h p i t fs.

Lemma hl_node_at_mono `{Heap} W h W' h' p i t fs :
  wlek tt W h W' h' -> hl_node_at W h p i t fs -> hl_node_at W' h' p i t fs.
Proof. intros [Hx Hp] [Ho Hd]. split; [ now apply Hx | now apply Hp ]. Qed.

Lemma hl_idd_mono `{Heap} W h W' h' p i :
  wlek tt W h W' h' -> hl_idd W h p i -> hl_idd W' h' p i.
Proof. intros Hw (t & fs & Hn). exists t, fs. eapply hl_node_at_mono; eassumption. Qed.

Lemma hl_int_inj `{Pointer} i j : hl_int i = hl_int j -> i = j.
Proof. unfold hl_int. intros Heq. injection Heq. apply Nat2Z.inj. Qed.

Lemma hl_node_det `{Heap} (HF : HeapFacts) W h p i t fs j t' fs' :
  hl_node_at W h p i t fs -> hl_node_at W h p j t' fs' -> i = j /\ t = t' /\ fs = fs'.
Proof.
  intros [_ Hd] [_ Hd']. pose proof (hf_deref_det _ _ _ _ Hd Hd') as Heq.
  injection Heq as Ht Hi Hf. first [ apply hl_int_inj in Hi | apply Nat2Z.inj in Hi ]. auto.
Qed.

Section model.
  Context `{Heap}.
  Context (HF : HeapFacts).
  Variable mine : Kernames.inductive.
  Variable N K : nat.
  Variable fptr mptr nptr : pointer.

  Local Notation NK := (N + K + K * K).

  Inductive hl_den (W : world hl_backend) (h : heap)
    : SemanticsSpec.value -> EWcbvEvalNamed.value -> Prop :=
  | hld_var p i pv :
      hl_node_at W h p i (int_of_nat 0) [to_primitive pv] ->
      hl_den W h (Vec (Array, p)) (vConstruct mine 0 [vPrim pv])
  | hld_lam p i y0 v0 :
      hl_node_at W h p i (int_of_nat 1) [y0] ->
      hl_den W h y0 v0 ->
      hl_den W h (Vec (Array, p)) (vConstruct mine 1 [v0])
  | hld_app p i y0 y1 v0 v1 :
      hl_node_at W h p i (int_of_nat 2) [y0; y1] ->
      hl_den W h y0 v0 -> hl_den W h y1 v1 ->
      hl_den W h (Vec (Array, p)) (vConstruct mine 2 [v0; v1]).

  Lemma hl_den_mono W h W' h' x v :
    wlek tt W h W' h' -> hl_den W h x v -> hl_den W' h' x v.
  Proof.
    intros Hw Hd. induction Hd.
    - eapply hld_var. eapply hl_node_at_mono; eassumption.
    - eapply hld_lam; [ eapply hl_node_at_mono; eassumption | assumption ].
    - eapply hld_app; [ eapply hl_node_at_mono; eassumption | assumption | assumption ].
  Qed.

  Lemma hl_den_cell W h x v :
    hl_den W h x v -> exists p i t fs, x = Vec (Array, p) /\ hl_node_at W h p i t fs.
  Proof. intros Hd; destruct Hd; (do 4 eexists; split; [ reflexivity | eassumption ]). Qed.

  Lemma hl_den_same_cell W h p q i t fs v :
    hl_node_at W h p i t fs -> hl_node_at W h q i t fs ->
    hl_den W h (Vec (Array, p)) v -> hl_den W h (Vec (Array, q)) v.
  Proof.
    intros Hp Hq Hd. inversion Hd as [ p' i' pv Hn | p' i' y0 v0 Hn Hd0 | p' i' y0 y1 v0 v1 Hn Hd0 Hd1 ];
      subst; destruct (hl_node_det HF _ _ _ _ _ _ _ _ _ Hp Hn) as (-> & -> & ->).
    - eapply hld_var; exact Hq.
    - eapply hld_lam; [ exact Hq | exact Hd0 ].
    - eapply hld_app; [ exact Hq | exact Hd0 | exact Hd1 ].
  Qed.

  Definition hl_keyed (W : world hl_backend) (h : heap) (key : nat)
      (tag : Malfunction.Int63.int) (fs : list SemanticsSpec.value) : Prop :=
       (tag = int_of_nat 0 /\ exists n, fs = [hl_int n] /\ n < N /\ key = n)
    \/ (tag = int_of_nat 1 /\ exists p0 i0, fs = [Vec (Array, p0)]
          /\ hl_idd W h p0 i0 /\ i0 < K /\ key = N + i0)
    \/ (tag = int_of_nat 2 /\ exists p0 p1 i0 i1, fs = [Vec (Array, p0); Vec (Array, p1)]
          /\ hl_idd W h p0 i0 /\ hl_idd W h p1 i1 /\ i0 < K /\ i1 < K
          /\ key = N + K + (i0 * K + i1)).

  Lemma hl_keyed_mono W h W' h' key t fs :
    wlek tt W h W' h' -> hl_keyed W h key t fs -> hl_keyed W' h' key t fs.
  Proof.
    intros Hw [ Hk | [ (Ht & p0 & i0 & Hf & Hi & Hr) | (Ht & p0 & p1 & i0 & i1 & Hf & Hi0 & Hi1 & Hr) ] ].
    - now left.
    - right; left. split; [ exact Ht | ]. exists p0, i0.
      split; [ exact Hf | split; [ eapply hl_idd_mono; eassumption | exact Hr ] ].
    - right; right. split; [ exact Ht | ]. exists p0, p1, i0, i1.
      split; [ exact Hf | ].
      split; [ eapply hl_idd_mono; eassumption | ].
      split; [ eapply hl_idd_mono; eassumption | exact Hr ].
  Qed.

  Record hl_state (W : world hl_backend) (h : heap) (nxt : nat)
      (flags memo : list SemanticsSpec.value) : Prop := {
    hs_fown : W fptr = None;
    hs_mown : W mptr = None;
    hs_nown : W nptr = None;
    hs_fm : fptr <> mptr;
    hs_fn : fptr <> nptr;
    hs_mn : mptr <> nptr;
    hs_falloc : hf_alloc h fptr;
    hs_malloc : hf_alloc h mptr;
    hs_nalloc : hf_alloc h nptr;
    hs_flags : deref h fptr flags;
    hs_flen : List.length flags = NK;
    hs_memo : deref h mptr memo;
    hs_mlen : List.length memo = NK;
    hs_next : deref h nptr [hl_int nxt];
    hs_nxtK : nxt <= K;
    hs_owned : forall p, W p = Some tt -> hf_alloc h p;
    hs_der : forall p, W p = Some tt -> exists ws, deref h p ws;
    hs_ids : forall p i t fs, hl_node_at W h p i t fs -> i < nxt \/ i = K;
    hs_det : forall p q i t fs t' fs', i < K ->
               hl_node_at W h p i t fs -> hl_node_at W h q i t' fs' ->
               t = t' /\ fs = fs';
    hs_slots : forall key, key < NK ->
                 nth key flags (fail "") = hl_int 0
                 \/ (nth key flags (fail "") = hl_int 1
                     /\ exists q j t fs, nth key memo (fail "") = Vec (Array, q)
                          /\ hl_node_at W h q j t fs /\ hl_keyed W h key t fs)
  }.

  Definition hl_wf (W : world hl_backend) (h : heap) : Prop :=
    exists nxt flags memo, hl_state W h nxt flags memo.

  Lemma hl_step W h h' nxt flags memo c j tag fs nxt' flags' memo' :
    hl_state W h nxt flags memo ->
    ~ hf_alloc h c ->
    (forall q, hf_alloc h q -> hf_alloc h' q) -> hf_alloc h' c ->
    (forall p ws, p <> c -> p <> fptr -> p <> mptr -> p <> nptr ->
       deref h p ws -> deref h' p ws) ->
    deref h' c [Block (tag, hl_int j :: fs)] ->
    deref h' fptr flags' -> deref h' mptr memo' -> deref h' nptr [hl_int nxt'] ->
    (   (j = K /\ nxt' = nxt /\ flags' = flags /\ memo' = memo)
     \/ (j = nxt /\ nxt < K /\ nxt' = nxt + 1 /\
         exists key, key < NK /\ nth key flags (fail "") = hl_int 0
           /\ flags' = List.set flags key (hl_int 1)
           /\ memo' = List.set memo key (Vec (Array, c))
           /\ hl_keyed W h key tag fs)) ->
    hl_state (hl_own HF W c) h' nxt' flags' memo'
    /\ wlek tt W h (hl_own HF W c) h'
    /\ hl_node_at (hl_own HF W c) h' c j tag fs.
  Proof.
    intros Hs Hnew Halloc Hac Hkeep Hdc Hdf Hdm Hdn Hcase.
    assert (Hfree : W c = None).
    { destruct (W c) as [ [] | ] eqn:E; [ | reflexivity ].
      exfalso. exact (Hnew (hs_owned _ _ _ _ _ Hs _ E)). }
    assert (Hcf : c <> fptr) by (intros ->; exact (Hnew (hs_falloc _ _ _ _ _ Hs))).
    assert (Hcm : c <> mptr) by (intros ->; exact (Hnew (hs_malloc _ _ _ _ _ Hs))).
    assert (Hcn : c <> nptr) by (intros ->; exact (Hnew (hs_nalloc _ _ _ _ _ Hs))).
    assert (Hownc : forall p, W p = Some tt -> p <> c)
      by (intros p Hp ->; congruence).
    assert (Hfwd : forall p ws, W p = Some tt -> deref h p ws -> deref h' p ws).
    { intros p ws Hp Hd. apply Hkeep; [ now apply Hownc | | | | exact Hd ];
        intros ->; [ rewrite (hs_fown _ _ _ _ _ Hs) in Hp
                   | rewrite (hs_mown _ _ _ _ _ Hs) in Hp
                   | rewrite (hs_nown _ _ _ _ _ Hs) in Hp ]; discriminate. }
    assert (Hw : wlek tt W h (hl_own HF W c) h').
    { split; [ | exact Hfwd ].
      intros p k Hp. destruct k. rewrite hl_own_other; [ exact Hp | now apply Hownc ]. }
    assert (Hnc : hl_node_at (hl_own HF W c) h' c j tag fs)
      by (split; [ apply hl_own_here | exact Hdc ]).
    assert (Hinv : forall p i t f, hl_node_at (hl_own HF W c) h' p i t f ->
                     (p = c /\ i = j /\ t = tag /\ f = fs) \/ hl_node_at W h p i t f).
    { intros p i t f [Ho Hd].
      destruct (hf_ptr_dec p c) as [-> | Hne].
      - left. pose proof (hf_deref_det _ _ _ _ Hd Hdc) as Heq.
        injection Heq as Ht Hi Hf. first [ apply hl_int_inj in Hi | apply Nat2Z.inj in Hi ]. auto.
      - right. rewrite hl_own_other in Ho by exact Hne.
        destruct (hs_der _ _ _ _ _ Hs p Ho) as (ws & Hws).
        pose proof (hf_deref_det _ _ _ _ Hd (Hfwd _ _ Ho Hws)) as Heq. subst ws.
        split; [ exact Ho | exact Hws ]. }
    assert (Hnxt' : nxt <= nxt' /\ nxt' <= K /\ (j = K \/ (j = nxt /\ nxt < K /\ nxt' = nxt + 1))).
    { pose proof (hs_nxtK _ _ _ _ _ Hs).
      destruct Hcase as [ (-> & -> & _) | (-> & HnK & -> & _) ];
        [ split; [ lia | split; [ lia | now left ] ]
        | split; [ lia | split; [ lia | right; auto ] ] ]. }
    destruct Hnxt' as (Hle & HleK & Hj).
    split; [ | split; [ exact Hw | exact Hnc ] ].
    constructor.
    - rewrite hl_own_other by (now apply not_eq_sym). exact (hs_fown _ _ _ _ _ Hs).
    - rewrite hl_own_other by (now apply not_eq_sym). exact (hs_mown _ _ _ _ _ Hs).
    - rewrite hl_own_other by (now apply not_eq_sym). exact (hs_nown _ _ _ _ _ Hs).
    - exact (hs_fm _ _ _ _ _ Hs).
    - exact (hs_fn _ _ _ _ _ Hs).
    - exact (hs_mn _ _ _ _ _ Hs).
    - apply Halloc. exact (hs_falloc _ _ _ _ _ Hs).
    - apply Halloc. exact (hs_malloc _ _ _ _ _ Hs).
    - apply Halloc. exact (hs_nalloc _ _ _ _ _ Hs).
    - exact Hdf.
    - destruct Hcase as [ (_ & _ & -> & _) | (_ & _ & _ & key & _ & _ & -> & _) ];
        [ | rewrite List.length_set ]; exact (hs_flen _ _ _ _ _ Hs).
    - exact Hdm.
    - destruct Hcase as [ (_ & _ & _ & ->) | (_ & _ & _ & key & _ & _ & _ & -> & _) ];
        [ | rewrite List.length_set ]; exact (hs_mlen _ _ _ _ _ Hs).
    - exact Hdn.
    - exact HleK.
    - intros p Hp. destruct (hf_ptr_dec p c) as [-> | Hne]; [ exact Hac | ].
      rewrite hl_own_other in Hp by exact Hne. apply Halloc.
      exact (hs_owned _ _ _ _ _ Hs _ Hp).
    - intros p Hp. destruct (hf_ptr_dec p c) as [-> | Hne]; [ eexists; exact Hdc | ].
      rewrite hl_own_other in Hp by exact Hne.
      destruct (hs_der _ _ _ _ _ Hs _ Hp) as (ws & Hws).
      exists ws. exact (Hfwd _ _ Hp Hws).
    - intros p i t f Hn. destruct (Hinv _ _ _ _ Hn) as [ (_ & -> & _ & _) | Hold ].
      + destruct Hj as [ -> | (-> & _ & ->) ]; [ now right | left; lia ].
      + destruct (hs_ids _ _ _ _ _ Hs _ _ _ _ Hold) as [Hl | Hl]; [ left; lia | now right ].
    - intros p q i t f t' f' HiK Hp Hq.
      destruct (Hinv _ _ _ _ Hp) as [ (-> & -> & -> & ->) | Hpo ];
        destruct (Hinv _ _ _ _ Hq) as [ (-> & Hij & -> & ->) | Hqo ].
      + auto.
      + exfalso. destruct (hs_ids _ _ _ _ _ Hs _ _ _ _ Hqo) as [Hl | Hl];
          destruct Hj as [ -> | (-> & _ & _) ]; lia.
      + exfalso. destruct (hs_ids _ _ _ _ _ Hs _ _ _ _ Hpo) as [Hl | Hl];
          destruct Hj as [ -> | (-> & _ & _) ]; lia.
      + exact (hs_det _ _ _ _ _ Hs _ _ _ _ _ _ _ HiK Hpo Hqo).
    - intros key' Hk'.
      assert (Hold : forall key', key' < NK ->
                nth key' flags (fail "") = hl_int 0
                \/ (nth key' flags (fail "") = hl_int 1
                    /\ exists q j t fs, nth key' memo (fail "") = Vec (Array, q)
                         /\ hl_node_at (hl_own HF W c) h' q j t fs
                         /\ hl_keyed (hl_own HF W c) h' key' t fs)).
      { intros k Hk. destruct (hs_slots _ _ _ _ _ Hs k Hk)
          as [ Hz0 | (Hz1 & q & jq & tq & fq & Hq & Hnq & Hkq) ]; [ now left | right ].
        split; [ exact Hz1 | ]. exists q, jq, tq, fq.
        split; [ exact Hq | split ];
          [ eapply hl_node_at_mono; eassumption | eapply hl_keyed_mono; eassumption ]. }
      destruct Hcase as [ (_ & _ & -> & ->) | (_ & _ & _ & key & HkNK & Hf0 & -> & -> & Hkey) ].
      + exact (Hold _ Hk').
      + assert (HlfK : key < List.length flags) by (rewrite (hs_flen _ _ _ _ _ Hs); exact HkNK).
        assert (HlmK : key < List.length memo) by (rewrite (hs_mlen _ _ _ _ _ Hs); exact HkNK).
        destruct (Nat.eq_dec key' key) as [-> | Hne].
        * right. rewrite !List.nth_set_same by assumption.
          split; [ reflexivity | ]. exists c, j, tag, fs.
          split; [ reflexivity | split; [ exact Hnc | eapply hl_keyed_mono; eassumption ] ].
        * rewrite !List.nth_set_other by (now apply not_eq_sym). exact (Hold _ Hk').
  Qed.

End model.

Section build.
  Context `{Heap}.
  Context (HF : HeapFacts).
  Variable mine : Kernames.inductive.
  Variable N K : nat.
  Variable fptr mptr nptr : pointer.
  Variable globals : list (Ident.t * SemanticsSpec.value).
  Hypothesis Hin_f : In (hl_flags, Vec (Array, fptr)) globals.
  Hypothesis Hin_m : In (hl_memo,  Vec (Array, mptr)) globals.
  Hypothesis Hin_n : In (hl_next,  Vec (Array, nptr)) globals.
  Hypothesis Hroom : forall h : heapGen SemanticsSpec.value, hf_room h.
  Hypothesis HNK : (Z.of_nat (N + K + K * K) < 2 ^ 62)%Z.
  Hypothesis Hml : (3 < int_to_nat PArray.max_length)%nat.

  Local Notation NK := (N + K + K * K).
  Local Notation ST := (hl_state HF N K fptr mptr nptr).
  Local Notation WF := (hl_wf HF N K fptr mptr nptr).
  Local Notation DEN := (hl_den mine).
  Local Notation KEYED := (hl_keyed N K).
  Local Notation eval := (SemanticsSpec.eval globals).

  Lemma hl_K_wb : (Z.of_nat K < Malfunction.Int63.wB)%Z.
  Proof. apply hl_wb_62. eapply Z.le_lt_trans; [ | exact HNK ]. clear; lia. Qed.

  Lemma hl_plain_world W h nxt flags memo tag vs :
    ST W h nxt flags memo ->
    exists c hA hB, fresh h c hA
      /\ update hA c [Block (tag, hl_int K :: vs)] hB
      /\ ST (hl_own HF W c) hB nxt flags memo
      /\ wlek tt W h (hl_own HF W c) hB
      /\ hl_node_at (hl_own HF W c) hB c K tag vs.
  Proof.
    intros Hs.
    destruct (hf_fresh_exists h (Hroom h)) as (c & hA & Hfr).
    destruct (hf_update_exists hA c [Block (tag, hl_int K :: vs)]) as (hB & Hu).
    pose proof (hf_fresh_new _ _ _ Hfr) as Hnew.
    assert (Hkeep : forall p ws, p <> c -> deref h p ws -> deref hB p ws)
      by (intros p ws Hp Hd; eapply hf_update_other; [ exact Hu | exact Hp | ];
          eapply hf_fresh_deref; eauto).
    assert (Hcf : fptr <> c) by (intros Heq; apply Hnew; rewrite <- Heq; exact (hs_falloc _ _ _ _ _ _ _ _ _ _ _ Hs)).
    assert (Hcm : mptr <> c) by (intros Heq; apply Hnew; rewrite <- Heq; exact (hs_malloc _ _ _ _ _ _ _ _ _ _ _ Hs)).
    assert (Hcn : nptr <> c) by (intros Heq; apply Hnew; rewrite <- Heq; exact (hs_nalloc _ _ _ _ _ _ _ _ _ _ _ Hs)).
    destruct (hl_step HF N K fptr mptr nptr W h hB nxt flags memo c K tag vs nxt flags memo Hs Hnew)
      as (Hs' & Hw & Hn).
    - intros q Hq. eapply hf_update_alloc'; [ exact Hu | ]. eapply hf_fresh_alloc; eauto.
    - eapply hf_update_alloc; exact Hu.
    - intros p ws Hp _ _ _ Hd. now apply Hkeep.
    - eapply hf_update_same; exact Hu.
    - apply Hkeep; [ exact Hcf | exact (hs_flags _ _ _ _ _ _ _ _ _ _ _ Hs) ].
    - apply Hkeep; [ exact Hcm | exact (hs_memo _ _ _ _ _ _ _ _ _ _ _ Hs) ].
    - apply Hkeep; [ exact Hcn | exact (hs_next _ _ _ _ _ _ _ _ _ _ _ Hs) ].
    - left. auto.
    - exists c, hA, hB. auto.
  Qed.

  Lemma hl_intern_world W h nxt flags memo tag vs key :
    ST W h nxt flags memo -> nxt < K -> key < NK ->
    nth key flags (fail "") = hl_int 0 ->
    KEYED W h key tag vs ->
    exists c hA hB hC hD hE, fresh h c hA
      /\ update hA c [Block (tag, hl_int nxt :: vs)] hB
      /\ update hB mptr (List.set memo key (Vec (Array, c))) hC
      /\ update hC fptr (List.set flags key (hl_int 1)) hD
      /\ update hD nptr [hl_int (nxt + 1)] hE
      /\ ST (hl_own HF W c) hE (nxt + 1) (List.set flags key (hl_int 1))
              (List.set memo key (Vec (Array, c)))
      /\ wlek tt W h (hl_own HF W c) hE
      /\ hl_node_at (hl_own HF W c) hE c nxt tag vs.
  Proof.
    intros Hs HnK Hk Hf0 Hkey.
    pose proof (hs_fm _ _ _ _ _ _ _ _ _ _ _ Hs) as Hfm.
    pose proof (hs_fn _ _ _ _ _ _ _ _ _ _ _ Hs) as Hfn.
    pose proof (hs_mn _ _ _ _ _ _ _ _ _ _ _ Hs) as Hmn.
    destruct (hf_fresh_exists h (Hroom h)) as (c & hA & Hfr).
    destruct (hf_update_exists hA c [Block (tag, hl_int nxt :: vs)]) as (hB & HuA).
    destruct (hf_update_exists hB mptr (List.set memo key (Vec (Array, c)))) as (hC & HuB).
    destruct (hf_update_exists hC fptr (List.set flags key (hl_int 1))) as (hD & HuC).
    destruct (hf_update_exists hD nptr [hl_int (nxt + 1)]) as (hE & HuD).
    pose proof (hf_fresh_new _ _ _ Hfr) as Hnew.
    assert (Hcf : c <> fptr) by (intros Heq; apply Hnew; rewrite Heq; exact (hs_falloc _ _ _ _ _ _ _ _ _ _ _ Hs)).
    assert (Hcm : c <> mptr) by (intros Heq; apply Hnew; rewrite Heq; exact (hs_malloc _ _ _ _ _ _ _ _ _ _ _ Hs)).
    assert (Hcn : c <> nptr) by (intros Heq; apply Hnew; rewrite Heq; exact (hs_nalloc _ _ _ _ _ _ _ _ _ _ _ Hs)).
    destruct (hl_step HF N K fptr mptr nptr W h hE nxt flags memo c nxt tag vs (nxt + 1)
                (List.set flags key (hl_int 1)) (List.set memo key (Vec (Array, c))) Hs Hnew)
      as (Hs' & Hw & Hn).
    - intros q Hq. eapply hf_update_alloc'; [ exact HuD | ].
      eapply hf_update_alloc'; [ exact HuC | ].
      eapply hf_update_alloc'; [ exact HuB | ].
      eapply hf_update_alloc'; [ exact HuA | ].
      eapply hf_fresh_alloc; eauto.
    - eapply hf_update_alloc'; [ exact HuD | ].
      eapply hf_update_alloc'; [ exact HuC | ].
      eapply hf_update_alloc'; [ exact HuB | ].
      eapply hf_update_alloc; exact HuA.
    - intros p ws Hpc Hpf Hpm Hpn Hd.
      eapply hf_update_other; [ exact HuD | exact Hpn | ].
      eapply hf_update_other; [ exact HuC | exact Hpf | ].
      eapply hf_update_other; [ exact HuB | exact Hpm | ].
      eapply hf_update_other; [ exact HuA | exact Hpc | ].
      eapply hf_fresh_deref; eauto.
    - eapply hf_update_other; [ exact HuD | exact Hcn | ].
      eapply hf_update_other; [ exact HuC | exact Hcf | ].
      eapply hf_update_other; [ exact HuB | exact Hcm | ].
      eapply hf_update_same; exact HuA.
    - eapply hf_update_other; [ exact HuD | exact Hfn | ].
      eapply hf_update_same; exact HuC.
    - eapply hf_update_other; [ exact HuD | exact Hmn | ].
      eapply hf_update_other; [ exact HuC | now apply not_eq_sym | ].
      eapply hf_update_same; exact HuB.
    - eapply hf_update_same; exact HuD.
    - right. split; [ reflexivity | split; [ exact HnK | split; [ reflexivity | ] ] ].
      exists key. auto.
    - exists c, hA, hB, hC, hD, hE. auto 10.
  Qed.

  Lemma hl_plain_build L W h nxt flags memo tag nms vs v :
    ST W h nxt flags memo ->
    hl_vars L nms vs -> (List.length nms <= 2)%nat -> (tag <= 8)%nat ->
    (forall W' h' c, wlek tt W h W' h' ->
       hl_node_at W' h' c K (int_of_nat tag) vs -> DEN W' h' (Vec (Array, c)) v) ->
    exists W' h' x,
      eval L h (hl_plain K tag nms) h' x /\ wlek tt W h W' h' /\ WF W' h' /\ DEN W' h' x v.
  Proof.
    intros Hs Hv Hlen Htag Hmk.
    destruct (hl_plain_world W h nxt flags memo (int_of_nat tag) vs Hs)
      as (c & hA & hB & Hfr & Hu & Hs' & Hw & Hn).
    exists (hl_own HF W c), hB, (Vec (Array, c)).
    split; [ | split; [ exact Hw | split; [ do 3 eexists; exact Hs' | now apply Hmk ] ] ].
    eapply hl_plain_eval; [ exact Hml | exact Hv | exact Hlen | exact hl_K_wb | exact Htag
                          | exact Hfr | exact Hu ].
  Qed.

  Lemma hl_share_build L W h nxt flags memo tag ke nms vs key v :
    ST W h nxt flags memo ->
    hl_vars L nms vs -> hl_fresh_names nms -> (List.length nms <= 2)%nat -> (tag <= 8)%nat ->
    key < NK -> eval L h ke h (hl_int key) ->
    KEYED W h key (int_of_nat tag) vs ->
    (forall W' h' c j, wlek tt W h W' h' ->
       hl_node_at W' h' c j (int_of_nat tag) vs -> DEN W' h' (Vec (Array, c)) v) ->
    (forall q j t fs, hl_node_at W h q j t fs -> KEYED W h key t fs ->
       DEN W h (Vec (Array, q)) v) ->
    exists W' h' x,
      eval L h (hl_share K tag ke nms) h' x /\ wlek tt W h W' h' /\ WF W' h' /\ DEN W' h' x v.
  Proof.
    intros Hs Hv Hfn Hlen Htag Hk Hke Hkey Hmk Hhit.
    assert (Hlf : key < List.length flags) by (rewrite (hs_flen _ _ _ _ _ _ _ _ _ _ _ Hs); exact Hk).
    assert (Hlm : key < List.length memo) by (rewrite (hs_mlen _ _ _ _ _ _ _ _ _ _ _ Hs); exact Hk).
    destruct (hs_slots _ _ _ _ _ _ _ _ _ _ _ Hs key Hk)
      as [ Hf0 | (Hf1 & q & j & t & fs & Hq & Hnq & Hkq) ].
    - destruct (Nat.ltb_spec nxt K) as [HnK | HKn].
      + destruct (hl_intern_world W h nxt flags memo (int_of_nat tag) vs key Hs HnK Hk Hf0 Hkey)
          as (c & hA & hB & hC & hD & hE & Hfr & HuA & HuB & HuC & HuD & Hs' & Hw & Hn).
        exists (hl_own HF W c), hE, (Vec (Array, c)).
        split; [ | split; [ exact Hw | split; [ do 3 eexists; exact Hs' | eapply Hmk; eassumption ] ] ].
        assert (Hn1 : (Z.of_nat (nxt + 1) < 2 ^ 62)%Z)
          by (eapply Z.le_lt_trans; [ | exact HNK ]; clear - HnK; lia).
        eapply hl_share_miss with (flags := flags) (memo := memo) (nid := nxt) (vs := vs);
          try eassumption;
          solve [ exact (hs_fm _ _ _ _ _ _ _ _ _ _ _ Hs) | exact hl_K_wb
                | exact (hs_fn _ _ _ _ _ _ _ _ _ _ _ Hs) | exact (hs_mn _ _ _ _ _ _ _ _ _ _ _ Hs)
                | exact (hs_flags _ _ _ _ _ _ _ _ _ _ _ Hs) | exact (hs_memo _ _ _ _ _ _ _ _ _ _ _ Hs)
                | exact (hs_next _ _ _ _ _ _ _ _ _ _ _ Hs)
                | exact (hs_falloc _ _ _ _ _ _ _ _ _ _ _ Hs) | exact (hs_malloc _ _ _ _ _ _ _ _ _ _ _ Hs)
                | exact (hs_nalloc _ _ _ _ _ _ _ _ _ _ _ Hs) ].
      + destruct (hl_plain_world W h nxt flags memo (int_of_nat tag) vs Hs)
          as (c & hA & hB & Hfr & Hu & Hs' & Hw & Hn).
        exists (hl_own HF W c), hB, (Vec (Array, c)).
        split; [ | split; [ exact Hw | split; [ do 3 eexists; exact Hs' | eapply Hmk; eassumption ] ] ].
        eapply hl_share_full with (flags := flags) (nid := nxt) (vs := vs); try eassumption;
          solve [ exact hl_K_wb
                | exact (hs_flags _ _ _ _ _ _ _ _ _ _ _ Hs)
                | exact (hs_next _ _ _ _ _ _ _ _ _ _ _ Hs) ].
    - exists W, h, (Vec (Array, q)).
      split; [ | split; [ apply wlek_refl | split; [ do 3 eexists; exact Hs | eapply Hhit; eassumption ] ] ].
      rewrite <- Hq.
      eapply hl_share_hit with (flags := flags) (memo := memo); try eassumption;
        solve [ exact (hs_flags _ _ _ _ _ _ _ _ _ _ _ Hs) | exact (hs_memo _ _ _ _ _ _ _ _ _ _ _ Hs) ].
  Qed.

End build.

Lemma hl_fresh_x0 : hl_fresh_names [hl_x0].
Proof.
  unfold hl_fresh_names, hl_key, hl_nid, hl_cell, hl_x0.
  repeat split; intros Hin; repeat destruct Hin as [Hin | Hin]; discriminate || contradiction.
Qed.

Lemma hl_fresh_x01 : hl_fresh_names [hl_x0; hl_x1].
Proof.
  unfold hl_fresh_names, hl_key, hl_nid, hl_cell, hl_x0, hl_x1.
  repeat split; intros Hin; repeat destruct Hin as [Hin | Hin]; discriminate || contradiction.
Qed.

Lemma hl_x0_x1 : hl_x0 <> hl_x1.
Proof. unfold hl_x0, hl_x1. discriminate. Qed.

Lemma hl_key_inj (K i0 i1 j0 j1 : nat) :
  i1 < K -> j1 < K -> i0 * K + i1 = j0 * K + j1 -> i0 = j0 /\ i1 = j1.
Proof.
  intros Hi Hj Heq.
  assert (i0 = j0).
  { destruct (Nat.lt_trichotomy i0 j0) as [Hlt | [Heq0 | Hgt]]; [ | exact Heq0 | ].
    - exfalso. assert ((i0 + 1) * K <= j0 * K) by (apply Nat.mul_le_mono_r; lia). nia.
    - exfalso. assert ((j0 + 1) * K <= i0 * K) by (apply Nat.mul_le_mono_r; lia). nia. }
  split; [ assumption | nia ].
Qed.

Section enter.
  Context `{Heap}.
  Variable globals : list (Ident.t * SemanticsSpec.value).
  Local Notation eval := (SemanticsSpec.eval globals).

  Lemma hl_enter1 L h h1 h2 e0 y0 x body v :
    eval L h e0 h1 y0 ->
    eval (Malfunction.Ident.Map.add x y0 L) h1 body h2 v ->
    eval L h (Mapply (Mlambda ([x], body), [e0])) h2 v.
  Proof.
    intros He0 Hb. eapply eval_app_sing; [ eapply eval_lambda_sing | exact He0 | exact Hb ].
  Qed.

  Lemma hl_enter2 L h h1 h2 h3 e0 e1 y0 y1 x0 x1 body v :
    eval L h e0 h1 y0 -> eval L h1 e1 h2 y1 ->
    eval (Malfunction.Ident.Map.add x1 y1 (Malfunction.Ident.Map.add x0 y0 L)) h2 body h3 v ->
    eval L h (Mapply (Mlambda ([x0; x1], body), [e0; e1])) h3 v.
  Proof.
    intros He0 He1 Hb. eapply eval_app.
    eapply eval_app_sing; [ | exact He1 | exact Hb ].
    eapply eval_app_sing;
      [ eapply eval_lambda; cbn; lia | exact He0 | eapply eval_lambda_sing ].
  Qed.

  Lemma hl_guard_eval L h h' c B K tag nms body (z : Z) v :
    eval L h c h (value_Int (Int, z)) -> (Z.of_nat B < Malfunction.Int63.wB)%Z ->
    eval L h (if Z.ltb z (Z.of_nat B) then body else hl_plain K tag nms) h' v ->
    eval L h (hl_guard c B K tag nms body) h' v.
  Proof.
    intros Hc HB Hb. unfold hl_guard.
    eapply (hl_switch01 _ _ _ _ (Z.ltb z (Z.of_nat B))); [ | exact Hb ].
    eapply hl_lt_eval; [ exact Hc | eapply hl_num_eval; exact HB ].
  Qed.

  Lemma hl_id_eval L h x W r i t fs :
    Malfunction.Ident.Map.find x L = Vec (Array, r) ->
    hl_node_at W h r i t fs -> (List.length fs <= 2)%nat ->
    (3 < int_to_nat PArray.max_length)%nat ->
    eval L h (hl_id (Mvar x)) h (hl_int i).
  Proof.
    intros Hx [_ Hd] Hlen Hml.
    change (hl_int i) with (nth 0 (hl_int i :: fs) (fail "")).
    eapply hl_fld_eval.
    - eapply hl_var_eval; exact Hx.
    - exists r. split; [ reflexivity | exact Hd ].
    - cbn [List.length]. apply Nat.lt_0_succ.
    - cbn [List.length]. eapply Nat.le_trans; [ | apply Nat.lt_le_incl; exact Hml ].
      clear - Hlen. lia.
    - apply hl_small. repeat constructor.
  Qed.
End enter.

Section cons.
  Context `{Heap}.
  Context (HF : HeapFacts).
  Variable mine : Kernames.inductive.
  Variable N K : nat.
  Variable fptr mptr nptr : pointer.
  Variable globals : list (Ident.t * SemanticsSpec.value).
  Hypothesis Hin_f : In (hl_flags, Vec (Array, fptr)) globals.
  Hypothesis Hin_m : In (hl_memo,  Vec (Array, mptr)) globals.
  Hypothesis Hin_n : In (hl_next,  Vec (Array, nptr)) globals.
  Hypothesis Hroom : forall h : heapGen SemanticsSpec.value, hf_room h.
  Hypothesis HNK : (Z.of_nat (N + K + K * K) < 2 ^ 62)%Z.
  Hypothesis Hml : (3 < int_to_nat PArray.max_length)%nat.

  Local Notation NK := (N + K + K * K).
  Local Notation ST := (hl_state HF N K fptr mptr nptr).
  Local Notation WF := (hl_wf HF N K fptr mptr nptr).
  Local Notation DEN := (hl_den mine).
  Local Notation KEYED := (hl_keyed N K).
  Local Notation eval := (SemanticsSpec.eval globals).

  Lemma hl_N_wb : (Z.of_nat N < Malfunction.Int63.wB)%Z.
  Proof. apply hl_wb_62. eapply Z.le_lt_trans; [ | exact HNK ]. clear; lia. Qed.

  Lemma hl_NK_wb : (Z.of_nat (N + K) < Malfunction.Int63.wB)%Z.
  Proof. apply hl_wb_62. eapply Z.le_lt_trans; [ | exact HNK ]. clear; lia. Qed.

  Lemma hl_lt_NK n : n <= N + K + K * K -> (Z.of_nat n < 2 ^ 62)%Z.
  Proof. intros Hn. eapply Z.le_lt_trans; [ | exact HNK ]. clear - Hn; lia. Qed.

  Lemma hl_den_id W h nxt flags memo y v :
    ST W h nxt flags memo -> DEN W h y v ->
    exists r i t fs, y = Vec (Array, r) /\ hl_node_at W h r i t fs
                  /\ (List.length fs <= 2)%nat /\ i <= K.
  Proof.
    intros Hs Hd.
    assert (Hb : forall p i t fs, hl_node_at W h p i t fs -> i <= K).
    { intros p i t fs Hn.
      pose proof (hs_nxtK _ _ _ _ _ _ _ _ _ _ _ Hs) as HnK.
      destruct (hs_ids _ _ _ _ _ _ _ _ _ _ _ Hs _ _ _ _ Hn) as [Hl | Hl]; clear - Hl HnK; lia. }
    destruct Hd as [ p i pv Hn | p i y0 v0 Hn _ | p i y0 y1 v0 v1 Hn _ _ ];
      do 4 eexists; (split; [ reflexivity | split; [ exact Hn | split; [ cbn; repeat constructor | eapply Hb; exact Hn ] ] ]).
  Qed.

  Lemma hl_var_build L W h nxt flags memo pv (z : Z) :
    ST W h nxt flags memo ->
    to_primitive pv = value_Int (Int, z) -> (0 <= z)%Z ->
    Malfunction.Ident.Map.find hl_x0 L = value_Int (Int, z) ->
    exists W' h' x,
      eval L h (hl_var_body N K) h' x /\ wlek tt W h W' h' /\ WF W' h'
      /\ DEN W' h' x (vConstruct mine 0 [vPrim pv]).
  Proof.
    intros Hs Hpv Hz Hx.
    assert (Hv : hl_vars L [hl_x0] [value_Int (Int, z)]) by (constructor; [ exact Hx | constructor ]).
    unfold hl_var_body.
    destruct (Z.ltb_spec z (Z.of_nat N)) as [HzN | HzN].
    - set (n := Z.to_nat z).
      assert (Hzn : z = Z.of_nat n) by (unfold n; rewrite Z2Nat.id; [ reflexivity | exact Hz ]).
      assert (HnN : n < N) by (clear - Hzn HzN; lia).
      rewrite Hzn in Hv, Hpv, Hx.
      destruct (hl_share_build HF mine N K fptr mptr nptr globals Hin_f Hin_m Hin_n Hroom HNK Hml
                  L W h nxt flags memo 0 (Mvar hl_x0) [hl_x0] [hl_int n] n
                  (vConstruct mine 0 [vPrim pv]) Hs Hv hl_fresh_x0)
        as (W' & h' & x & Hev & Hw & Hwf & Hd).
      + cbn. repeat constructor.
      + repeat constructor.
      + clear - HnN; lia.
      + eapply hl_var_eval; exact Hx.
      + left. split; [ reflexivity | exists n; auto ].
      + intros W' h' c j _ Hn. eapply hld_var. rewrite Hpv. exact Hn.
      + intros q j t fs Hn
          [ (-> & n' & -> & _ & ->) | [ (_ & p0 & i0 & _ & _ & _ & Hk) | (_ & p0 & p1 & i0 & i1 & _ & _ & _ & _ & _ & Hk) ] ].
        * eapply hld_var. rewrite Hpv. exact Hn.
        * exfalso. clear - Hk HnN. lia.
        * exfalso. clear - Hk HnN. lia.
      + exists W', h', x. split; [ | auto ].
        eapply hl_guard_eval; [ eapply hl_var_eval; exact Hx | exact hl_N_wb | ].
        rewrite <- Hzn. destruct (Z.ltb_spec z (Z.of_nat N)) as [Hq | Hq]; [ exact Hev | clear - Hq HzN; lia ].
    - destruct (hl_plain_build HF mine N K fptr mptr nptr globals Hroom HNK Hml
                  L W h nxt flags memo 0 [hl_x0] [value_Int (Int, z)]
                  (vConstruct mine 0 [vPrim pv]) Hs Hv)
        as (W' & h' & x & Hev & Hw & Hwf & Hd).
      + cbn. repeat constructor.
      + repeat constructor.
      + intros W' h' c _ Hn. eapply hld_var. rewrite Hpv. exact Hn.
      + exists W', h', x. split; [ | auto ].
        eapply hl_guard_eval; [ eapply hl_var_eval; exact Hx | exact hl_N_wb | ].
        destruct (Z.ltb_spec z (Z.of_nat N)) as [Hq | Hq]; [ clear - Hq HzN; lia | exact Hev ].
  Qed.

  Lemma hl_child_same W h nxt flags memo r p i t fs v :
    ST W h nxt flags memo -> i < K ->
    hl_node_at W h r i t fs -> hl_idd W h p i -> DEN W h (Vec (Array, r)) v ->
    DEN W h (Vec (Array, p)) v.
  Proof.
    intros Hs HiK Hr (t' & fs' & Hp) Hd.
    destruct (hs_det _ _ _ _ _ _ _ _ _ _ _ Hs _ _ _ _ _ _ _ HiK Hr Hp) as [<- <-].
    eapply hl_den_same_cell; [ exact HF | exact Hr | exact Hp | exact Hd ].
  Qed.

  Lemma hl_lam_build L W h nxt flags memo y0 v0 :
    ST W h nxt flags memo -> DEN W h y0 v0 ->
    Malfunction.Ident.Map.find hl_x0 L = y0 ->
    exists W' h' x,
      eval L h (hl_lam_body N K) h' x /\ wlek tt W h W' h' /\ WF W' h'
      /\ DEN W' h' x (vConstruct mine 1 [v0]).
  Proof.
    intros Hs Hd0 Hx.
    destruct (hl_den_id _ _ _ _ _ _ _ Hs Hd0) as (r0 & i0 & t0 & f0 & -> & Hn0 & Hl0 & Hi0).
    assert (Hv : hl_vars L [hl_x0] [Vec (Array, r0)]) by (constructor; [ exact Hx | constructor ]).
    assert (Hid : eval L h (hl_id (Mvar hl_x0)) h (hl_int i0))
      by (eapply hl_id_eval; [ exact Hx | exact Hn0 | exact Hl0 | exact Hml ]).
    assert (Hmk : forall W' h' c j, wlek tt W h W' h' ->
               hl_node_at W' h' c j (int_of_nat 1) [Vec (Array, r0)] ->
               DEN W' h' (Vec (Array, c)) (vConstruct mine 1 [v0]))
      by (intros W' h' c j Hw Hn; eapply hld_lam; [ exact Hn | eapply hl_den_mono; eassumption ]).
    unfold hl_lam_body.
    destruct (Nat.ltb_spec i0 K) as [HiK | HiK].
    - destruct (hl_share_build HF mine N K fptr mptr nptr globals Hin_f Hin_m Hin_n Hroom HNK Hml
                  L W h nxt flags memo 1 (hl_add (hl_num N) (hl_id (Mvar hl_x0))) [hl_x0]
                  [Vec (Array, r0)] (N + i0) (vConstruct mine 1 [v0]) Hs Hv hl_fresh_x0)
        as (W' & h' & x & Hev & Hw & Hwf & Hd).
      + cbn. repeat constructor.
      + repeat constructor.
      + clear - HiK; lia.
      + eapply hl_add_eval; [ eapply hl_num_eval; exact hl_N_wb | exact Hid | ].
        apply hl_lt_NK. clear - HiK; lia.
      + right; left. split; [ reflexivity | ].
        exists r0, i0. split; [ reflexivity | ].
        split; [ exists t0, f0; exact Hn0 | split; [ exact HiK | reflexivity ] ].
      + exact Hmk.
      + intros q j t fs Hn
          [ (_ & n & _ & HnN & Hk) | [ (-> & p0 & i0' & -> & Hp0 & _ & Hk) | (_ & p0 & p1 & j0 & j1 & _ & _ & _ & _ & _ & Hk) ] ].
        * exfalso. clear - Hk HnN. lia.
        * assert (i0' = i0) as -> by (clear - Hk; lia).
          eapply hld_lam; [ exact Hn | ].
          eapply hl_child_same; [ exact Hs | exact HiK | exact Hn0 | exact Hp0 | exact Hd0 ].
        * exfalso. clear - Hk HiK. lia.
      + exists W', h', x. split; [ | auto ].
        eapply hl_guard_eval; [ exact Hid | exact (hl_K_wb N K HNK) | ].
        destruct (Z.ltb_spec (Z.of_nat i0) (Z.of_nat K)) as [Hq | Hq];
          [ exact Hev | clear - Hq HiK; lia ].
    - destruct (hl_plain_build HF mine N K fptr mptr nptr globals Hroom HNK Hml
                  L W h nxt flags memo 1 [hl_x0] [Vec (Array, r0)]
                  (vConstruct mine 1 [v0]) Hs Hv)
        as (W' & h' & x & Hev & Hw & Hwf & Hd).
      + cbn. repeat constructor.
      + repeat constructor.
      + intros W' h' c Hw Hn. eapply Hmk; eassumption.
      + exists W', h', x. split; [ | auto ].
        eapply hl_guard_eval; [ exact Hid | exact (hl_K_wb N K HNK) | ].
        destruct (Z.ltb_spec (Z.of_nat i0) (Z.of_nat K)) as [Hq | Hq];
          [ clear - Hq HiK; lia | exact Hev ].
  Qed.

  Lemma hl_app_build L W h nxt flags memo y0 y1 v0 v1 :
    ST W h nxt flags memo -> DEN W h y0 v0 -> DEN W h y1 v1 ->
    Malfunction.Ident.Map.find hl_x0 L = y0 ->
    Malfunction.Ident.Map.find hl_x1 L = y1 ->
    exists W' h' x,
      eval L h (hl_app_body N K) h' x /\ wlek tt W h W' h' /\ WF W' h'
      /\ DEN W' h' x (vConstruct mine 2 [v0; v1]).
  Proof.
    intros Hs Hd0 Hd1 Hx0 Hx1.
    destruct (hl_den_id _ _ _ _ _ _ _ Hs Hd0) as (r0 & i0 & t0 & f0 & -> & Hn0 & Hl0 & Hi0).
    destruct (hl_den_id _ _ _ _ _ _ _ Hs Hd1) as (r1 & i1 & t1 & f1 & -> & Hn1 & Hl1 & Hi1).
    assert (Hv : hl_vars L [hl_x0; hl_x1] [Vec (Array, r0); Vec (Array, r1)])
      by (constructor; [ exact Hx0 | constructor; [ exact Hx1 | constructor ] ]).
    assert (Hid0 : eval L h (hl_id (Mvar hl_x0)) h (hl_int i0))
      by (eapply hl_id_eval; [ exact Hx0 | exact Hn0 | exact Hl0 | exact Hml ]).
    assert (Hid1 : eval L h (hl_id (Mvar hl_x1)) h (hl_int i1))
      by (eapply hl_id_eval; [ exact Hx1 | exact Hn1 | exact Hl1 | exact Hml ]).
    assert (Hmk : forall W' h' c j, wlek tt W h W' h' ->
               hl_node_at W' h' c j (int_of_nat 2) [Vec (Array, r0); Vec (Array, r1)] ->
               DEN W' h' (Vec (Array, c)) (vConstruct mine 2 [v0; v1]))
      by (intros W' h' c j Hw Hn; eapply hld_app;
          [ exact Hn | eapply hl_den_mono; eassumption | eapply hl_den_mono; eassumption ]).
    assert (Hplain : exists W' h' x,
               eval L h (hl_plain K 2 [hl_x0; hl_x1]) h' x /\ wlek tt W h W' h' /\ WF W' h'
               /\ DEN W' h' x (vConstruct mine 2 [v0; v1])).
    { eapply (hl_plain_build HF mine N K fptr mptr nptr globals Hroom HNK Hml
                L W h nxt flags memo 2 [hl_x0; hl_x1]); [ exact Hs | exact Hv
                | cbn; repeat constructor | repeat constructor | ].
      intros W' h' c Hw Hn. eapply Hmk; eassumption. }
    unfold hl_app_body.
    destruct (Nat.ltb_spec i0 K) as [Hi0K | Hi0K];
      [ destruct (Nat.ltb_spec i1 K) as [Hi1K | Hi1K] | ].
    - assert (Hkey : i0 * K + i1 < K * K) by (clear - Hi0K Hi1K; nia).
      destruct (hl_share_build HF mine N K fptr mptr nptr globals Hin_f Hin_m Hin_n Hroom HNK Hml
                  L W h nxt flags memo 2 (hl_app_key N K) [hl_x0; hl_x1]
                  [Vec (Array, r0); Vec (Array, r1)] (N + K + (i0 * K + i1))
                  (vConstruct mine 2 [v0; v1]) Hs Hv hl_fresh_x01)
        as (W' & h' & x & Hev & Hw & Hwf & Hd).
      + cbn. repeat constructor.
      + repeat constructor.
      + clear - Hkey; lia.
      + unfold hl_app_key.
        eapply hl_add_eval; [ eapply hl_num_eval; exact hl_NK_wb | | ].
        * eapply hl_add_eval; [ eapply hl_mul_eval; [ exact Hid0 | eapply hl_num_eval; exact (hl_K_wb N K HNK) | ] | exact Hid1 | ].
          -- apply hl_lt_NK. clear - Hkey; lia.
          -- apply hl_lt_NK. clear - Hkey; lia.
        * apply hl_lt_NK. clear - Hkey; lia.
      + right; right. split; [ reflexivity | ].
        exists r0, r1, i0, i1. split; [ reflexivity | ].
        split; [ exists t0, f0; exact Hn0 | ].
        split; [ exists t1, f1; exact Hn1 | ].
        split; [ exact Hi0K | split; [ exact Hi1K | reflexivity ] ].
      + exact Hmk.
      + intros q j t fs Hn
          [ (_ & n & _ & HnN & Hk) | [ (_ & p0 & j0 & _ & _ & Hj0 & Hk) | (-> & p0 & p1 & j0 & j1 & -> & Hp0 & Hp1 & Hj0 & Hj1 & Hk) ] ].
        * exfalso. clear - Hk HnN. lia.
        * exfalso. clear - Hk Hj0. lia.
        * assert (Hk' : i0 * K + i1 = j0 * K + j1) by (clear - Hk; lia).
          destruct (hl_key_inj K i0 i1 j0 j1 Hi1K Hj1 Hk') as [<- <-].
          eapply hld_app; [ exact Hn | | ].
          -- eapply hl_child_same; [ exact Hs | exact Hi0K | exact Hn0 | exact Hp0 | exact Hd0 ].
          -- eapply hl_child_same; [ exact Hs | exact Hi1K | exact Hn1 | exact Hp1 | exact Hd1 ].
      + exists W', h', x. split; [ | auto ].
        eapply hl_guard_eval; [ exact Hid0 | exact (hl_K_wb N K HNK) | ].
        destruct (Z.ltb_spec (Z.of_nat i0) (Z.of_nat K)) as [Hq | Hq];
          [ | clear - Hq Hi0K; lia ].
        eapply hl_guard_eval; [ exact Hid1 | exact (hl_K_wb N K HNK) | ].
        destruct (Z.ltb_spec (Z.of_nat i1) (Z.of_nat K)) as [Hq' | Hq'];
          [ exact Hev | clear - Hq' Hi1K; lia ].
    - destruct Hplain as (W' & h' & x & Hev & Hrest).
      exists W', h', x. split; [ | exact Hrest ].
      eapply hl_guard_eval; [ exact Hid0 | exact (hl_K_wb N K HNK) | ].
      destruct (Z.ltb_spec (Z.of_nat i0) (Z.of_nat K)) as [Hq | Hq];
        [ | clear - Hq Hi0K; lia ].
      eapply hl_guard_eval; [ exact Hid1 | exact (hl_K_wb N K HNK) | ].
      destruct (Z.ltb_spec (Z.of_nat i1) (Z.of_nat K)) as [Hq' | Hq'];
        [ clear - Hq' Hi1K; lia | exact Hev ].
    - destruct Hplain as (W' & h' & x & Hev & Hrest).
      exists W', h', x. split; [ | exact Hrest ].
      eapply hl_guard_eval; [ exact Hid0 | exact (hl_K_wb N K HNK) | ].
      destruct (Z.ltb_spec (Z.of_nat i0) (Z.of_nat K)) as [Hq | Hq];
        [ clear - Hq Hi0K; lia | exact Hev ].
  Qed.

End cons.

Lemma hl_find_match `{Pointer}
    (F : list Ident.t -> Malfunction.t -> Malfunction.t)
    (brs : list (list Ident.t * Malfunction.t)) (m : nat)
    (nms : list Ident.t) (br : Malfunction.t) (k : nat)
    (fs : list SemanticsSpec.value) :
  nth_error brs m = Some (nms, br) ->
  (Z.of_nat (k + m) < Malfunction.Int63.wB)%Z ->
  find_match (Block (int_of_nat (k + m), fs))
             (mapi_rec (fun i '(nms0, b) => ([Tag (int_of_nat i)], F nms0 b)) brs k)
  = Some (F nms br).
Proof.
  revert m k. induction brs as [ | [nms0 b0] brs IH ]; intros m k Hnth Hwb.
  - destruct m; cbn in Hnth; discriminate.
  - destruct m as [ | m ]; cbn [mapi_rec find_match List.existsb].
    + cbn in Hnth. injection Hnth as <- <-.
      rewrite Nat.add_0_r. cbn [cond]. rewrite Uint63.eqb_refl. reflexivity.
    + cbn in Hnth. cbn [cond].
      replace (Int63.eqb (int_of_nat k) (int_of_nat (k + S m))) with false.
      2: { symmetry. destruct (Int63.eqb (int_of_nat k) (int_of_nat (k + S m))) eqn:E;
             [ | reflexivity ].
           exfalso. apply Uint63.eqb_spec in E.
           assert (k = k + S m) as Hc.
           { eapply hl_int_of_nat_inj; [ | exact Hwb | exact E ].
             eapply Z.le_lt_trans; [ | exact Hwb ].
             apply Nat2Z.inj_le. lia. }
           lia. }
      cbn [orb].
      replace (k + S m)%nat with (S k + m)%nat in * by lia.
      eapply IH; [ exact Hnth | exact Hwb ].
Qed.

Lemma Forall2_one {A B} (R : A -> B -> Prop) a bs :
  Forall2 R [a] bs -> exists b, bs = [b] /\ R a b.
Proof.
  intros HF. inversion HF as [ | x0 y0 l0 l0' H0 HF1 ]; subst.
  inversion HF1; subst. eauto.
Qed.

Lemma Forall2_two {A B} (R : A -> B -> Prop) a0 a1 bs :
  Forall2 R [a0; a1] bs -> exists b0 b1, bs = [b0; b1] /\ R a0 b0 /\ R a1 b1.
Proof.
  intros HF. inversion HF as [ | x0 y0 l0 l0' H0 HF1 ]; subst.
  inversion HF1 as [ | x1 y1 l1 l1' H1 HF2 ]; subst.
  inversion HF2; subst. eauto.
Qed.

Lemma Forall2_acc_one {X A B} (R : X -> A -> X -> B -> Prop) x es z b :
  Forall2_acc R x es z [b] -> exists e0, es = [e0] /\ R x e0 z b.
Proof.
  intros HF. inversion HF as [ | x0 y0 z0 a0 c0 l0 l0' H0 HF1 ]; subst.
  inversion HF1; subst. eauto.
Qed.

Lemma Forall2_acc_two {X A B} (R : X -> A -> X -> B -> Prop) x es z b0 b1 :
  Forall2_acc R x es z [b0; b1] ->
  exists e0 e1 y, es = [e0; e1] /\ R x e0 y b0 /\ R y e1 z b1.
Proof.
  intros HF. inversion HF as [ | x0 y0 z0 a0 c0 l0 l0' H0 HF1 ]; subst.
  inversion HF1 as [ | x1 y1 z1 a1 c1 l1 l1' H1 HF2 ]; subst.
  inversion HF2; subst. eauto 10.
Qed.

Section vr.
  Context `{Heap}.
  Variable N K : nat.
  Variable mine : Kernames.inductive.
  Variable Sigma : EAst.global_declarations.
  Variable num_args : list nat.
  Variable inner_uci : Kernames.inductive -> list nat -> nat -> constr_impl.
  Variable inner_uei : Kernames.inductive -> list nat -> elim_impl.
  Variable inner_upi : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl.
  Variable inv : world hl_backend -> heap -> EWcbvEvalNamed.value ->
                 SemanticsSpec.value -> Prop.
  Variable custom_rel : EWcbvEvalNamed.value -> SemanticsSpec.value -> Prop.

  Hypothesis Hlk : lookup_constructor_args Sigma mine = Some num_args.
  Hypothesis Hinv_mine : forall W h x v, hl_den mine W h x v -> inv W h v x.
  Hypothesis Hml : (3 < int_to_nat PArray.max_length)%nat.

  Local Notation UCI := (hl_uci N K mine inner_uci).
  Local Notation UEI := (hl_uei mine inner_uei).
  Local Notation UPI := (hl_upi mine inner_upi).
  Local Notation VR := (val_rel Sigma UCI UEI UPI hl_backend hl_vbackend inv custom_rel).

  Lemma hl_elim_eval globals locals h discr p i m brs nms br ws v h' :
    (forall hx, SemanticsSpec.eval globals locals hx discr hx (Vec (Array, p))) ->
    deref h p [Block (int_of_nat m, hl_int i :: ws)] ->
    m <= 2 -> List.length ws <= 2 ->
    nth_error brs m = Some (nms, br) ->
    List.length nms = List.length ws -> NoDup nms ->
    SemanticsSpec.eval globals (Mcase.add_multiple nms ws locals) h br h' v ->
    SemanticsSpec.eval globals locals h (hl_elim discr brs) h' v.
  Proof.
    intros Hdiscr Hd Hm Hlw Hnth Hlen Hdup Hbr.
    assert (Hnode : hl_node h (Vec (Array, p)) (int_of_nat m) (hl_int i :: ws))
      by (exists p; split; [ reflexivity | exact Hd ]).
    assert (Hfld : forall k, k < List.length ws ->
              SemanticsSpec.eval globals locals h (hl_fld (S k) discr) h (nth k ws (fail ""))).
    { intros k Hk. change (nth k ws (fail "")) with (nth (S k) (hl_int i :: ws) (fail "")).
      eapply hl_fld_eval; [ apply Hdiscr | exact Hnode | cbn; clear - Hk; lia | | ].
      - cbn [List.length]. eapply Nat.le_trans; [ | apply Nat.lt_le_incl; exact Hml ].
        clear - Hlw; lia.
      - apply hl_small. clear - Hk Hlw. lia. }
    unfold hl_elim. eapply eval_switch.
    - eapply hl_payload_eval; [ apply Hdiscr | exact Hnode ].
    - unfold mapi. eapply (hl_find_match (hl_br discr) brs m nms br 0); [ exact Hnth | ].
      apply hl_small. cbn. clear - Hm. lia.
    - unfold hl_br. eapply eval_apply_lambda;
        [ unfold mapi; rewrite mapi_rec_length; reflexivity | exact Hdup | | exact Hbr ].
      destruct ws as [ | w0 [ | w1 [ | w2 ws ] ] ];
        destruct nms as [ | n0 [ | n1 [ | n2 nms ] ] ]; cbn in Hlen, Hlw; try lia;
        cbn; repeat constructor;
        [ exact (Hfld 0 ltac:(cbn; lia))
        | exact (Hfld 0 ltac:(cbn; lia))
        | exact (Hfld 1 ltac:(cbn; lia)) ].
  Qed.

  Lemma hl_val_rel W h x v :
    hl_den mine W h x v ->
    forall W' h', wlek tt W h W' h' -> VR W' h' v x.
  Proof.
    intros Hd.
    induction Hd as [ p i pv Hn | p i y0 v0 Hn Hd0 IH0 | p i y0 y1 v0 v1 Hn Hd0 IH0 Hd1 IH1 ];
      intros W' h' Hw.
    - assert (Hd' : hl_den mine W' h' (Vec (Array, p)) (vConstruct mine 0 [vPrim pv]))
        by (eapply hld_var; eapply hl_node_at_mono; eassumption).
      econstructor; [ exact Hlk | | ].
      + intros W2 h2 Hw2. apply Hinv_mine. eapply hl_den_mono; [ exact Hw2 | exact Hd' ].
      + intros W2 h2 Hw2.
        intros globals locals discr brs nms br Hdiscr Hnth Hnms Hdup Hna Hwbn Hmlx.
        exists [to_primitive pv]. split; [ repeat constructor | split; [ reflexivity | ] ].
        intros h'' vv Hbr. unfold hl_uei. rewrite eqb_refl.
        eapply hl_elim_eval; [ exact Hdiscr | | | | exact Hnth | | exact Hdup | exact Hbr ].
        * exact (proj2 (hl_node_at_mono _ _ _ _ _ _ _ _ Hw2 (hl_node_at_mono _ _ _ _ _ _ _ _ Hw Hn))).
        * repeat constructor.
        * repeat constructor.
        * exact Hnms.
    - assert (Hd' : hl_den mine W' h' (Vec (Array, p)) (vConstruct mine 1 [v0]))
        by (eapply hl_den_mono; [ exact Hw | eapply hld_lam; eassumption ]).
      econstructor; [ exact Hlk | | ].
      + intros W2 h2 Hw2. apply Hinv_mine. eapply hl_den_mono; [ exact Hw2 | exact Hd' ].
      + intros W2 h2 Hw2.
        assert (Hwt : wlek tt W h W2 h2) by (eapply wlek_trans; eassumption).
        intros globals locals discr brs nms br Hdiscr Hnth Hnms Hdup Hna Hwbn Hmlx.
        exists [y0]. split; [ constructor; [ eapply IH0; exact Hwt | constructor ] | ].
        split; [ reflexivity | ].
        intros h'' vv Hbr. unfold hl_uei. rewrite eqb_refl.
        eapply hl_elim_eval; [ exact Hdiscr | | | | exact Hnth | | exact Hdup | exact Hbr ].
        * exact (proj2 (hl_node_at_mono _ _ _ _ _ _ _ _ Hwt Hn)).
        * repeat constructor.
        * repeat constructor.
        * exact Hnms.
    - assert (Hd' : hl_den mine W' h' (Vec (Array, p)) (vConstruct mine 2 [v0; v1]))
        by (eapply hl_den_mono; [ exact Hw | eapply hld_app; eassumption ]).
      econstructor; [ exact Hlk | | ].
      + intros W2 h2 Hw2. apply Hinv_mine. eapply hl_den_mono; [ exact Hw2 | exact Hd' ].
      + intros W2 h2 Hw2.
        assert (Hwt : wlek tt W h W2 h2) by (eapply wlek_trans; eassumption).
        intros globals locals discr brs nms br Hdiscr Hnth Hnms Hdup Hna Hwbn Hmlx.
        exists [y0; y1].
        split; [ constructor; [ eapply IH0; exact Hwt | constructor; [ eapply IH1; exact Hwt | constructor ] ] | ].
        split; [ reflexivity | ].
        intros h'' vv Hbr. unfold hl_uei. rewrite eqb_refl.
        eapply hl_elim_eval; [ exact Hdiscr | | | | exact Hnth | | exact Hdup | exact Hbr ].
        * exact (proj2 (hl_node_at_mono _ _ _ _ _ _ _ _ Hwt Hn)).
        * repeat constructor.
        * repeat constructor.
        * exact Hnms.
  Qed.
End vr.

Definition hl_globals_ok `{Heap} (fptr mptr nptr : pointer)
    (globals : list (Ident.t * SemanticsSpec.value)) : Prop :=
     In (hl_flags, Vec (Array, fptr)) globals
  /\ In (hl_memo,  Vec (Array, mptr)) globals
  /\ In (hl_next,  Vec (Array, nptr)) globals.

Section correct.
  Context `{Heap}.
  Context (HF : HeapFacts).
  Variable mine : Kernames.inductive.
  Variable N K : nat.
  Variable fptr mptr nptr : pointer.
  Variable Sigma : EAst.global_declarations.
  Variable num_args : list nat.
  Variable inner_uci : Kernames.inductive -> list nat -> nat -> constr_impl.
  Variable inner_uei : Kernames.inductive -> list nat -> elim_impl.
  Variable inner_upi : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl.
  Variable inv : world hl_backend -> heap -> EWcbvEvalNamed.value ->
                 SemanticsSpec.value -> Prop.
  Variable custom_rel : EWcbvEvalNamed.value -> SemanticsSpec.value -> Prop.

  Local Notation UCI := (hl_uci N K mine inner_uci).
  Local Notation UEI := (hl_uei mine inner_uei).
  Local Notation UPI := (hl_upi mine inner_upi).
  Local Notation VR := (val_rel Sigma UCI UEI UPI hl_backend hl_vbackend inv custom_rel).
  Local Notation WP := (wpres Sigma UCI UEI UPI hl_backend hl_vbackend inv custom_rel).
  Local Notation WF := (hl_wf HF N K fptr mptr nptr).
  Local Notation GOK := (hl_globals_ok fptr mptr nptr).

  Hypothesis Hlk : lookup_constructor_args Sigma mine = Some num_args.
  Hypothesis Hna0 : nth_error num_args 0 = Some 1.
  Hypothesis Hna1 : nth_error num_args 1 = Some 1.
  Hypothesis Hna2 : nth_error num_args 2 = Some 2.
  Hypothesis Hnalen : List.length num_args = 3.
  Hypothesis Hinv_mine : forall W h x m args,
    inv W h (vConstruct mine m args) x <-> hl_den mine W h x (vConstruct mine m args).
  Hypothesis Hml : (3 < int_to_nat PArray.max_length)%nat.
  Hypothesis HNK : (Z.of_nat (N + K + K * K) < 2 ^ 62)%Z.
  Hypothesis Hroom : forall h : heapGen SemanticsSpec.value, hf_room h.

  Hypothesis Hvar_typed : forall a,
    wf_value Sigma (vConstruct mine 0 [a]) ->
    exists z, a = vPrim (existT _ Primitive.primInt (EPrimitive.primIntModel z)).
  Hypothesis Hnode_typed : forall m args,
    m <> 0 -> wf_value Sigma (vConstruct mine m args) ->
    Forall (fun a => exists m' args', a = vConstruct mine m' args') args.

  Lemma hl_vr W h x v : hl_den mine W h x v -> VR W h v x.
  Proof.
    intros Hd.
    assert (Hin : forall W0 h0 x0 v0, hl_den mine W0 h0 x0 v0 -> inv W0 h0 v0 x0)
      by (intros W0 h0 x0 v0 Hd0; destruct Hd0; apply Hinv_mine;
          econstructor; eassumption).
    exact (hl_val_rel N K mine Sigma num_args inner_uci inner_uei inner_upi inv custom_rel Hlk
             Hin Hml W h x v Hd W h (wlek_refl tt W h)).
  Qed.

  Lemma hl_vr_inv W h v x :
    (exists m a, v = vConstruct mine m a) -> VR W h v x -> hl_den mine W h x v.
  Proof.
    intros [m [a ->]] Hr. inversion Hr; subst. apply Hinv_mine.
    match goal with
    | Hg : forall W2 h2, wlek _ _ _ _ _ -> inv _ _ _ _ |- _ =>
        apply Hg; apply wlek_refl
    end.
  Qed.

  Lemma hl_wpres W h W' h' : wlek tt W h W' h' -> WP W h W' h'.
  Proof.
    intros Hw. eapply wpres_step with (k := tt).
    - intros [] []. now left.
    - exact (proj1 Hw).
    - intros k0 Hne. destruct k0. congruence.
    - intros i m args x _ Hi W2 h2 H2. apply Hi. eapply wlek_trans; eassumption.
    - intros i na m args x _ Hh W2 h2 H2. apply Hh. eapply wlek_trans; eassumption.
  Qed.

  Lemma hl_uci_correct_mine globals locals m args es W h Wn hn xs :
    GOK globals ->
    nth_error num_args m = Some (List.length args) ->
    Forall2_acc (SemanticsSpec.eval globals locals) h es hn xs ->
    WP W h Wn hn -> WF Wn hn ->
    Forall2 (VR Wn hn) args xs ->
    Forall (wf_value Sigma) args ->
    exists W' h' x,
      SemanticsSpec.eval globals locals h (hl_constr N K m es) h' x /\
      WP Wn hn W' h' /\ WF W' h' /\ VR W' h' (vConstruct mine m args) x.
  Proof.
    intros (Hgf & Hgm & Hgn) Hfull Hacc Hwp (nxt & flags & memo & Hs) Hrel Hwfargs.
    assert (Hwfc : wf_value Sigma (vConstruct mine m args))
      by (econstructor; [ exact Hlk | exact Hfull | exact Hwfargs ]).
    assert (Hfin : forall W' h' x v,
               wlek tt Wn hn W' h' -> WF W' h' -> hl_den mine W' h' x v ->
               WP Wn hn W' h' /\ WF W' h' /\ VR W' h' v x)
      by (intros W' h' x v Hw Hwf Hd; split; [ now apply hl_wpres
                                              | split; [ exact Hwf | now apply hl_vr ] ]).
    destruct m as [ | [ | [ | m ] ] ].
    - rewrite Hna0 in Hfull. injection Hfull as Hlen.
      destruct args as [ | a [ | ] ]; cbn in Hlen; try discriminate.
      destruct (Forall2_one _ _ _ Hrel) as (xa & -> & Hra).
      destruct (Forall2_acc_one _ _ _ _ _ Hacc) as (e0 & -> & He0).
      destruct (Hvar_typed a Hwfc) as (z & ->).
      inversion Hra; subst.
      destruct (hl_var_build HF mine N K fptr mptr nptr globals Hgf Hgm Hgn Hroom HNK Hml
                  (Malfunction.Ident.Map.add hl_x0
                     (value_Int (Int, Malfunction.Int63.to_Z z)) locals)
                  Wn hn nxt flags memo (existT _ Primitive.primInt (EPrimitive.primIntModel z))
                  (Malfunction.Int63.to_Z z) Hs eq_refl
                  (proj1 (Uint63.to_Z_bounded z)) (hl_find_add_same _ _ _))
        as (W' & h' & x & Hev & Hw & Hwf & Hd).
      exists W', h', x. split; [ | now apply Hfin ].
      eapply hl_enter1; [ exact He0 | exact Hev ].
    - rewrite Hna1 in Hfull. injection Hfull as Hlen.
      destruct args as [ | a [ | ] ]; cbn in Hlen; try discriminate.
      destruct (Forall2_one _ _ _ Hrel) as (xa & -> & Hra).
      destruct (Forall2_acc_one _ _ _ _ _ Hacc) as (e0 & -> & He0).
      pose proof (Hnode_typed 1 [a] ltac:(discriminate) Hwfc) as Hty.
      inversion Hty as [ | a0 l0 Hta _ ]; subst.
      pose proof (hl_vr_inv _ _ _ _ Hta Hra) as Hda.
      destruct (hl_lam_build HF mine N K fptr mptr nptr globals Hgf Hgm Hgn Hroom HNK Hml
                  (Malfunction.Ident.Map.add hl_x0 xa locals)
                  Wn hn nxt flags memo xa a Hs Hda (hl_find_add_same _ _ _))
        as (W' & h' & x & Hev & Hw & Hwf & Hd).
      exists W', h', x. split; [ | now apply Hfin ].
      eapply hl_enter1; [ exact He0 | exact Hev ].
    - rewrite Hna2 in Hfull. injection Hfull as Hlen.
      destruct args as [ | a0 [ | a1 [ | ] ] ]; cbn in Hlen; try discriminate.
      destruct (Forall2_two _ _ _ _ Hrel) as (x0 & x1 & -> & Hr0 & Hr1).
      destruct (Forall2_acc_two _ _ _ _ _ _ Hacc) as (e0 & e1 & h1 & -> & He0 & He1).
      pose proof (Hnode_typed 2 [a0; a1] ltac:(discriminate) Hwfc) as Hty.
      inversion Hty as [ | b0 l0 Ht0 Hty1 ]; subst.
      inversion Hty1 as [ | b1 l1 Ht1 _ ]; subst.
      pose proof (hl_vr_inv _ _ _ _ Ht0 Hr0) as Hd0.
      pose proof (hl_vr_inv _ _ _ _ Ht1 Hr1) as Hd1.
      destruct (hl_app_build HF mine N K fptr mptr nptr globals Hgf Hgm Hgn Hroom HNK Hml
                  (Malfunction.Ident.Map.add hl_x1 x1
                     (Malfunction.Ident.Map.add hl_x0 x0 locals))
                  Wn hn nxt flags memo x0 x1 a0 a1 Hs Hd0 Hd1
                  ltac:(rewrite hl_find_add_other by (apply hl_x0_x1);
                        apply hl_find_add_same)
                  (hl_find_add_same _ _ _))
        as (W' & h' & x & Hev & Hw & Hwf & Hd).
      exists W', h', x. split; [ | now apply Hfin ].
      eapply hl_enter2; [ exact He0 | exact He1 | exact Hev ].
    - exfalso.
      assert (Hnone : nth_error num_args (S (S (S m))) = None)
        by (apply nth_error_None; rewrite Hnalen; clear; lia).
      rewrite Hnone in Hfull. discriminate.
  Qed.

  Hypothesis inner_uci_correct :
    forall globals locals i num_args' m args es W h Wn hn xs cn,
      i <> mine ->
      GOK globals ->
      lookup_constructor_args Sigma i = Some num_args' ->
      nth_error num_args' m = Some cn ->
      (List.length args <= cn)%nat ->
      nth_error num_args' m = Some (List.length args) ->
      (List.length num_args' < BinInt.Z.to_nat Malfunction.Int63.wB)%nat ->
      (List.length args < int_to_nat PArray.max_length)%nat ->
      Forall2_acc (SemanticsSpec.eval globals locals) h es hn xs ->
      WP W h Wn hn -> WF Wn hn ->
      Forall2 (VR Wn hn) args xs ->
      Forall (wf_value Sigma) args ->
      exists W' h' x,
        SemanticsSpec.eval globals locals h (inner_uci i num_args' m es) h' x /\
        WP Wn hn W' h' /\ WF W' h' /\ VR W' h' (vConstruct i m args) x.

  Lemma hl_uci_correct :
    forall globals locals i num_args' m args es W h Wn hn xs cn,
      GOK globals ->
      lookup_constructor_args Sigma i = Some num_args' ->
      nth_error num_args' m = Some cn ->
      (List.length args <= cn)%nat ->
      nth_error num_args' m = Some (List.length args) ->
      (List.length num_args' < BinInt.Z.to_nat Malfunction.Int63.wB)%nat ->
      (List.length args < int_to_nat PArray.max_length)%nat ->
      Forall2_acc (SemanticsSpec.eval globals locals) h es hn xs ->
      WP W h Wn hn -> WF Wn hn ->
      Forall2 (VR Wn hn) args xs ->
      Forall (wf_value Sigma) args ->
      exists W' h' x,
        SemanticsSpec.eval globals locals h (UCI i num_args' m es) h' x /\
        WP Wn hn W' h' /\ WF W' h' /\ VR W' h' (vConstruct i m args) x.
  Proof.
    intros globals locals i num_args' m args es W h Wn hn xs cn
           Hgo Hlk' Hcn Hcnle Hfull Hwb Hmlen Hes Hp Hww Hrel Hwfargs.
    unfold hl_uci.
    destruct (eqb_spec i mine) as [-> | Hne].
    - rewrite Hlk in Hlk'. injection Hlk' as <-.
      exact (hl_uci_correct_mine globals locals m args es W h Wn hn xs
               Hgo Hfull Hes Hp Hww Hrel Hwfargs).
    - exact (inner_uci_correct globals locals i num_args' m args es W h Wn hn xs cn
               Hne Hgo Hlk' Hcn Hcnle Hfull Hwb Hmlen Hes Hp Hww Hrel Hwfargs).
  Qed.

End correct.
