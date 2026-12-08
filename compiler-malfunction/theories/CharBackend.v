From Stdlib Require Import List Lia ZArith Bool.
Export ListNotations.

From MetaRocq.Utils Require Import bytestring All_Forall MRList ReflectEq.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq Require Import EWcbvEvalNamed.
From Malfunction Require Import utils_array SemanticsSpec Malfunction Compile
     CompileCorrect Mcase HashconsLam.

Open Scope bs.
Open Scope list_scope.

Arguments SemanticsSpec.eval {_ _}.

Definition ch_div (a b : Malfunction.t) : Malfunction.t :=
  Mnumop2 (embed_binary_arith_op Div, embed_inttype Int, a, b).
Definition ch_mod (a b : Malfunction.t) : Malfunction.t :=
  Mnumop2 (embed_binary_arith_op Mod, embed_inttype Int, a, b).

Fixpoint ch_pack (es : list Malfunction.t) : Malfunction.t :=
  match es with
  | [] => hl_num 0
  | e :: es => hl_add e (hl_mul (hl_num 2) (ch_pack es))
  end.

Definition ch_bit (i : nat) (d : Malfunction.t) : Malfunction.t :=
  ch_mod (ch_div d (hl_num (2 ^ i))) (hl_num 2).

Definition ch_bool_elim (discr : Malfunction.t)
    (brs : list (list Ident.t * Malfunction.t)) : Malfunction.t :=
  Mswitch (discr, mapi (fun i '(_, b) => ([hl_at (1 - i)], b)) brs).

Definition ch_ascii_elim (discr : Malfunction.t)
    (brs : list (list Ident.t * Malfunction.t)) : Malfunction.t :=
  match brs with
  | (nm :: nms, b) :: _ =>
      Mapply (Mlambda (nm :: nms, b), mapi (fun i _ => ch_bit i discr) (nm :: nms))
  | _ => Mstring "ch: bad ascii match"
  end.

Definition ch_uci (bl asc : Kernames.inductive)
    (inner : Kernames.inductive -> list nat -> nat -> constr_impl)
    : Kernames.inductive -> list nat -> nat -> constr_impl :=
  fun i num_args m es =>
    if i == bl then hl_num (1 - m)
    else if i == asc then ch_pack es
    else inner i num_args m es.

Definition ch_uei (bl asc : Kernames.inductive)
    (inner : Kernames.inductive -> list nat -> elim_impl)
    : Kernames.inductive -> list nat -> elim_impl :=
  fun i num_args =>
    if i == bl then ch_bool_elim
    else if i == asc then ch_ascii_elim
    else inner i num_args.

Definition ch_upi (bl asc : Kernames.inductive)
    (inner : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl)
    : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl := inner.

Lemma ch_uci_wf bl asc inner :
  (forall i num_args m es t', inner i num_args m es <> Malfunction.Mapply (t', [])) ->
  forall i num_args m es t', ch_uci bl asc inner i num_args m es <> Malfunction.Mapply (t', []).
Proof.
  intros Hin i num_args m es t'. unfold ch_uci.
  destruct (i == bl); [ discriminate | ].
  destruct (i == asc); [ destruct es; discriminate | apply Hin ].
Qed.

Lemma ch_uei_wf bl asc inner :
  (forall i num_args discr brs t', inner i num_args discr brs <> Malfunction.Mapply (t', [])) ->
  forall i num_args discr brs t',
    ch_uei bl asc inner i num_args discr brs <> Malfunction.Mapply (t', []).
Proof.
  intros Hin i num_args discr brs t'. unfold ch_uei.
  destruct (i == bl); [ unfold ch_bool_elim; discriminate | ].
  destruct (i == asc); [ | apply Hin ].
  unfold ch_ascii_elim. destruct brs as [ | [ [ | nm nms ] b ] brs ]; discriminate.
Qed.

Fixpoint ch_code (bs : list nat) : nat :=
  match bs with
  | [] => 0
  | b :: bs => b + 2 * ch_code bs
  end.

Definition ch_bits (ms : list nat) : list nat := map (fun m => 1 - m) ms.

Lemma ch_code_bound bs :
  Forall (fun b => b <= 1) bs -> ch_code bs < 2 ^ List.length bs.
Proof.
  induction 1 as [ | b bs Hb Hbs IH ]; cbn; lia.
Qed.

Lemma ch_code_bit bs i :
  Forall (fun b => b <= 1) bs ->
  (ch_code bs / 2 ^ i) mod 2 = nth i bs 0.
Proof.
  intros Hbs. revert i.
  induction Hbs as [ | b bs Hb Hbs IH ]; intros i.
  - cbn. rewrite Nat.Div0.div_0_l. destruct i; reflexivity.
  - destruct i as [ | i ].
    + cbn [Nat.pow ch_code nth]. rewrite Nat.div_1_r.
      replace (b + 2 * ch_code bs) with (b + ch_code bs * 2) by lia.
      rewrite Nat.Div0.mod_add. apply Nat.mod_small. lia.
    + cbn [ch_code nth]. rewrite Nat.pow_succ_r', <- Nat.Div0.div_div.
      replace (b + 2 * ch_code bs) with (b + ch_code bs * 2) by lia.
      rewrite Nat.div_add by lia.
      rewrite (Nat.div_small b 2) by lia. cbn [Nat.add]. apply IH.
Qed.

Lemma ch_bits_le ms : Forall (fun b => b <= 1) (ch_bits ms).
Proof. induction ms; cbn; constructor; [ lia | assumption ]. Qed.

Opaque Malfunction.Int63.wB.
Opaque PArray.max_length.

Lemma ch_wB_256 n : n < 256 -> (Z.of_nat n < Malfunction.Int63.wB)%Z.
Proof.
  intros Hn. Transparent Malfunction.Int63.wB. change Malfunction.Int63.wB with (2 ^ 63)%Z.
  Opaque Malfunction.Int63.wB. lia.
Qed.

Lemma ch_62_256 n : n < 256 -> (0 <= Z.of_nat n < 2 ^ 62)%Z.
Proof. intros Hn. lia. Qed.

Section evals.
  Context `{Heap}.
  Variable globals : list (Ident.t * SemanticsSpec.value).
  Local Notation eval := (SemanticsSpec.eval globals).

  Lemma ch_pack_eval L es h h' bs :
    Forall2_acc (eval L) h es h' (map hl_int bs) ->
    Forall (fun b => b <= 1) bs -> List.length bs <= 8 ->
    eval L h (ch_pack es) h' (hl_int (ch_code bs)).
  Proof.
    revert es h. induction bs as [ | b bs IH ]; intros es h Hacc Hbs Hlen.
    - inversion Hacc; subst. cbn. eapply hl_num_eval. apply ch_wB_256. lia.
    - inversion Hacc as [ | x y z e0 v0 es' vs' He0 Hrest ]; subst.
      inversion Hbs as [ | b' bs' Hb Hbs' ]; subst.
      cbn in Hlen.
      pose proof (ch_code_bound bs Hbs') as Hbd.
      assert (Hp : 2 ^ List.length bs <= 128)
        by (replace 128 with (2 ^ 7) by reflexivity; apply Nat.pow_le_mono_r; lia).
      cbn [ch_pack ch_code].
      eassert (Hev : eval L h (hl_add e0 (hl_mul (hl_num 2) (ch_pack es'))) h' _).
      { unfold hl_add. eapply eval_numop2; [ exact He0 | ].
        unfold hl_mul. eapply eval_numop2;
          [ eapply hl_num_eval; apply ch_wB_256; lia
          | eapply IH; [ exact Hrest | exact Hbs' | lia ] ]. }
      revert Hev. unfold hl_int. cbn [as_ty inttype_eqb].
      rewrite <- Nat2Z.inj_mul.
      rewrite (hl_truncate_small (Z.of_nat (2 * ch_code bs))) by (apply ch_62_256; lia).
      cbn [as_ty inttype_eqb].
      rewrite <- Nat2Z.inj_add.
      rewrite (hl_truncate_small (Z.of_nat (b + 2 * ch_code bs))) by (apply ch_62_256; lia).
      exact (fun x => x).
  Qed.

  Lemma ch_bit_eval L h d bs i :
    (forall hx, eval L hx d hx (hl_int (ch_code bs))) ->
    Forall (fun b => b <= 1) bs -> List.length bs <= 8 -> i < 8 ->
    eval L h (ch_bit i d) h (hl_int (nth i bs 0)).
  Proof.
    intros Hd Hbs Hlen Hi.
    pose proof (ch_code_bound bs Hbs) as Hbd.
    assert (Hp : 2 ^ List.length bs <= 256)
      by (replace 256 with (2 ^ 8) by reflexivity; apply Nat.pow_le_mono_r; lia).
    assert (Hpi : 2 ^ i <= 128)
      by (replace 128 with (2 ^ 7) by reflexivity; apply Nat.pow_le_mono_r; lia).
    assert (Hpi0 : 2 ^ i <> 0) by (apply Nat.pow_nonzero; lia).
    eassert (Hev : eval L h (ch_bit i d) h _).
    { unfold ch_bit, ch_mod. eapply eval_numop2;
        [ unfold ch_div; eapply eval_numop2;
          [ apply Hd | eapply hl_num_eval; apply ch_wB_256; lia ]
        | eapply hl_num_eval; apply ch_wB_256; lia ]. }
    revert Hev. unfold hl_int. cbn [as_ty inttype_eqb].
    rewrite <- Nat2Z.inj_div.
    assert (Hq : ch_code bs / 2 ^ i < 256)
      by (assert (ch_code bs / 2 ^ i <= ch_code bs)
            by (apply (Nat.div_le_upper_bound _ _ _ Hpi0); nia); lia).
    rewrite (hl_truncate_small (Z.of_nat (ch_code bs / 2 ^ i))) by (apply ch_62_256; exact Hq).
    cbn [as_ty inttype_eqb].
    rewrite Z.rem_mod_nonneg by lia. rewrite <- Nat2Z.inj_mod.
    rewrite (hl_truncate_small (Z.of_nat ((ch_code bs / 2 ^ i) mod 2)))
      by (apply ch_62_256; pose proof (Nat.mod_upper_bound (ch_code bs / 2 ^ i) 2); lia).
    rewrite ch_code_bit by exact Hbs. exact (fun x => x).
  Qed.
End evals.

Inductive ch_rep `{Pointer} (bl asc : Kernames.inductive)
  : EWcbvEvalNamed.value -> SemanticsSpec.value -> Prop :=
| chr_bool m :
    m <= 1 -> ch_rep bl asc (vConstruct bl m []) (hl_int (1 - m))
| chr_ascii ms :
    List.length ms = 8 -> Forall (fun m => m <= 1) ms ->
    ch_rep bl asc (vConstruct asc 0 (map (fun m => vConstruct bl m []) ms))
                  (hl_int (ch_code (ch_bits ms))).

Section correct.
  Context `{Heap}.
  Variable bl asc : Kernames.inductive.
  Variable Sigma : EAst.global_declarations.
  Variable inner_uci : Kernames.inductive -> list nat -> nat -> constr_impl.
  Variable inner_uei : Kernames.inductive -> list nat -> elim_impl.
  Variable inner_upi : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl.
  Variable backend : Type.
  Variable vbackend : EWcbvEvalNamed.value -> backend.
  Variable inv : world backend -> heap -> EWcbvEvalNamed.value ->
                 SemanticsSpec.value -> Prop.
  Variable custom_rel : EWcbvEvalNamed.value -> SemanticsSpec.value -> Prop.
  Variable wf_world : world backend -> heap -> Prop.
  Variable globals_ok : list (Ident.t * SemanticsSpec.value) -> Prop.

  Local Notation UCI := (ch_uci bl asc inner_uci).
  Local Notation UEI := (ch_uei bl asc inner_uei).
  Local Notation UPI := (ch_upi bl asc inner_upi).
  Local Notation VR := (val_rel Sigma UCI UEI UPI backend vbackend inv custom_rel).
  Local Notation WP := (wpres Sigma UCI UEI UPI backend vbackend inv custom_rel).

  Hypothesis Hbl : lookup_constructor_args Sigma bl = Some [0; 0].
  Hypothesis Hasc : lookup_constructor_args Sigma asc = Some [8].
  Hypothesis Hne : bl <> asc.
  Hypothesis Hinv : forall W h i m args x, i = bl \/ i = asc ->
    inv W h (vConstruct i m args) x <-> ch_rep bl asc (vConstruct i m args) x.
  Hypothesis Hasc_typed : forall args,
    wf_value Sigma (vConstruct asc 0 args) ->
    Forall (fun a => exists m a', a = vConstruct bl m a') args.

  Lemma ch_uei_bl n : UEI bl n = ch_bool_elim.
  Proof. unfold ch_uei. now rewrite eqb_refl. Qed.

  Lemma ch_uei_asc n : UEI asc n = ch_ascii_elim.
  Proof.
    unfold ch_uei. destruct (eqb_spec asc bl) as [E | _]; [ now destruct (Hne (eq_sym E)) | ].
    now rewrite eqb_refl.
  Qed.

  Lemma ch_bool_vr W h m : m <= 1 -> VR W h (vConstruct bl m []) (hl_int (1 - m)).
  Proof.
    intros Hm. econstructor; [ exact Hbl | | ].
    - intros W' h' _. apply Hinv; [ now left | constructor; exact Hm ].
    - intros W' h' _ globals locals discr brs nms br Hdiscr Hnth Hnms Hdup Hna Hwbn Hmlx.
      exists []. split; [ constructor | split; [ reflexivity | ] ].
      intros h'' v Hbr. rewrite ch_uei_bl. unfold ch_bool_elim.
      destruct nms; [ | discriminate ].
      eapply eval_switch; [ apply Hdiscr | | exact Hbr ].
      destruct m as [ | [ | m ] ]; [ | | exfalso; clear - Hm; lia ];
        destruct brs as [ | [n0 b0] [ | [n1 b1] brs ] ]; cbn in Hnth; try discriminate;
        injection Hnth as Hn0 Hb0; subst;
        cbn [mapi mapi_rec find_match List.existsb cond hl_at hl_int Nat.sub];
        rewrite ?(hl_to_Z 0 (hl_small 0 ltac:(clear; lia))), ?(hl_to_Z 1 (hl_small 1 ltac:(clear; lia)));
        reflexivity.
  Qed.

  Lemma ch_ascii_vr W h ms :
    List.length ms = 8 -> Forall (fun m => m <= 1) ms ->
    VR W h (vConstruct asc 0 (map (fun m => vConstruct bl m []) ms))
           (hl_int (ch_code (ch_bits ms))).
  Proof.
    intros Hlen Hms. econstructor; [ exact Hasc | | ].
    - intros W' h' _. apply Hinv; [ now right | constructor; assumption ].
    - intros W' h' _ globals locals discr brs nms br Hdiscr Hnth Hnms Hdup Hna Hwbn Hmlx.
      exists (map hl_int (ch_bits ms)).
      split; [ | split; [ unfold ch_bits; rewrite !length_map; reflexivity | ] ].
      { clear - Hms Hbl Hinv. induction Hms as [ | m ms Hm Hms IH ]; cbn; constructor;
          [ apply ch_bool_vr; exact Hm | exact IH ]. }
      intros h'' v Hbr. rewrite ch_uei_asc. unfold ch_ascii_elim.
      destruct brs as [ | [n0 b0] brs ]; cbn in Hnth; [ discriminate | ].
      injection Hnth as Hn0 Hb0. subst n0 b0.
      rewrite length_map in Hnms.
      destruct nms as [ | nm nms ]; [ rewrite Hlen in Hnms; discriminate | ].
      change (Mapply (Mlambda (nm :: nms, br), mapi (fun i _ => ch_bit i discr) (nm :: nms)))
        with (Mapply_ (Mlambda_ (nm :: nms, br), mapi (fun i _ => ch_bit i discr) (nm :: nms))).
      eapply eval_apply_lambda; [ unfold mapi; rewrite mapi_rec_length; reflexivity
                                | exact Hdup | | exact Hbr ].
      pose proof (ch_bits_le ms) as Hbs.
      assert (Hlb : List.length (ch_bits ms) <= 8)
        by (unfold ch_bits; rewrite length_map, Hlen; apply le_n).
      assert (Hbit : forall i, i < 8 ->
                SemanticsSpec.eval globals locals h' (ch_bit i discr) h'
                  (hl_int (nth i (ch_bits ms) 0)))
        by (intros i Hi; eapply ch_bit_eval; [ exact Hdiscr | exact Hbs | exact Hlb | exact Hi ]).
      rewrite Hlen in Hnms.
      destruct ms as [ | m0 [ | m1 [ | m2 [ | m3 [ | m4 [ | m5 [ | m6 [ | m7 [ | ] ] ] ] ] ] ] ] ];
        cbn in Hlen; try discriminate.
      do 8 (destruct nms as [ | ? nms ]; cbn in Hnms; try discriminate).
      cbn [mapi mapi_rec map ch_bits].
      do 8 (apply Forall2_cons; [ match goal with |- context [ ch_bit ?i _ ] =>
                                     exact (Hbit i ltac:(clear; lia)) end | ]).
      apply Forall2_nil.
  Qed.

  Lemma ch_vr_inv W h m args x :
    VR W h (vConstruct bl m args) x -> ch_rep bl asc (vConstruct bl m args) x.
  Proof.
    intros Hr. inversion Hr; subst. apply (Hinv W h bl m args x (or_introl eq_refl)).
    match goal with
    | Hg : forall W2 h2, wlek _ _ _ _ _ -> inv _ _ _ _ |- _ => apply Hg; apply wlek_refl
    end.
  Qed.

  Lemma ch_args_bits W h args xs :
    Forall (fun a => exists m a', a = vConstruct bl m a') args ->
    Forall2 (VR W h) args xs ->
    exists ms, args = map (fun m => vConstruct bl m []) ms
            /\ xs = map hl_int (ch_bits ms) /\ Forall (fun m => m <= 1) ms.
  Proof.
    intros Hty Hrel. induction Hrel as [ | a x args xs Hr Hrel IH ].
    - exists []. auto.
    - inversion Hty as [ | a0 l0 (m & a' & ->) Hty' ]; subst.
      pose proof (ch_vr_inv _ _ _ _ _ Hr) as Hrep.
      inversion Hrep as [ m' Hm' | ]; subst.
      2: { exfalso. congruence. }
      destruct (IH Hty') as (ms & -> & -> & Hms).
      exists (m :: ms). cbn. auto.
  Qed.

  Lemma ch_uci_correct_mine globals locals i num_args m args es h Wn hn xs :
    i = bl \/ i = asc ->
    lookup_constructor_args Sigma i = Some num_args ->
    nth_error num_args m = Some (List.length args) ->
    Forall2_acc (SemanticsSpec.eval globals locals) h es hn xs ->
    wf_world Wn hn ->
    Forall2 (VR Wn hn) args xs ->
    Forall (wf_value Sigma) args ->
    exists W' h' x,
      SemanticsSpec.eval globals locals h (UCI i num_args m es) h' x /\
      WP Wn hn W' h' /\ wf_world W' h' /\ VR W' h' (vConstruct i m args) x.
  Proof.
    intros [-> | ->] Hlk Hfull Hacc Hww Hrel Hwfargs.
    - rewrite Hbl in Hlk. injection Hlk as <-.
      assert (Hm : m <= 1 /\ args = []).
      { destruct m as [ | [ | m ] ]; cbn in Hfull;
          [ | | destruct m; discriminate ];
          injection Hfull as Hl; (split; [ lia | destruct args; [ reflexivity | discriminate ] ]). }
      destruct Hm as [Hm ->].
      inversion Hrel; subst. inversion Hacc; subst.
      exists Wn, hn, (hl_int (1 - m)).
      split; [ | split; [ apply wpres_refl | split; [ exact Hww | apply ch_bool_vr; exact Hm ] ] ].
      unfold ch_uci. rewrite eqb_refl. eapply hl_num_eval. apply ch_wB_256. lia.
    - rewrite Hasc in Hlk. injection Hlk as <-.
      assert (Hm : m = 0 /\ List.length args = 8).
      { destruct m as [ | m ]; cbn in Hfull; [ | destruct m; discriminate ].
        injection Hfull as Hl. auto. }
      destruct Hm as [-> Hlen].
      assert (Hwfc : wf_value Sigma (vConstruct asc 0 args))
        by (econstructor; [ exact Hasc | rewrite Hlen; reflexivity | exact Hwfargs ]).
      destruct (ch_args_bits _ _ _ _ (Hasc_typed _ Hwfc) Hrel) as (ms & -> & -> & Hms).
      rewrite length_map in Hlen.
      exists Wn, hn, (hl_int (ch_code (ch_bits ms))).
      split; [ | split; [ apply wpres_refl | split; [ exact Hww | apply ch_ascii_vr; assumption ] ] ].
      unfold ch_uci. destruct (eqb_spec asc bl) as [E | _]; [ now destruct (Hne (eq_sym E)) | ].
      rewrite eqb_refl.
      eapply ch_pack_eval; [ exact Hacc | apply ch_bits_le | ].
      unfold ch_bits. rewrite length_map, Hlen. lia.
  Qed.

  Hypothesis inner_uci_correct :
    forall globals locals i num_args m args es W h Wn hn xs cn,
      i <> bl -> i <> asc ->
      globals_ok globals ->
      lookup_constructor_args Sigma i = Some num_args ->
      nth_error num_args m = Some cn ->
      (List.length args <= cn)%nat ->
      nth_error num_args m = Some (List.length args) ->
      (List.length num_args < BinInt.Z.to_nat Malfunction.Int63.wB)%nat ->
      (List.length args < int_to_nat PArray.max_length)%nat ->
      Forall2_acc (SemanticsSpec.eval globals locals) h es hn xs ->
      WP W h Wn hn -> wf_world Wn hn ->
      Forall2 (VR Wn hn) args xs ->
      Forall (wf_value Sigma) args ->
      exists W' h' x,
        SemanticsSpec.eval globals locals h (inner_uci i num_args m es) h' x /\
        WP Wn hn W' h' /\ wf_world W' h' /\ VR W' h' (vConstruct i m args) x.

  Lemma ch_uci_correct :
    forall globals locals i num_args m args es W h Wn hn xs cn,
      globals_ok globals ->
      lookup_constructor_args Sigma i = Some num_args ->
      nth_error num_args m = Some cn ->
      (List.length args <= cn)%nat ->
      nth_error num_args m = Some (List.length args) ->
      (List.length num_args < BinInt.Z.to_nat Malfunction.Int63.wB)%nat ->
      (List.length args < int_to_nat PArray.max_length)%nat ->
      Forall2_acc (SemanticsSpec.eval globals locals) h es hn xs ->
      WP W h Wn hn -> wf_world Wn hn ->
      Forall2 (VR Wn hn) args xs ->
      Forall (wf_value Sigma) args ->
      exists W' h' x,
        SemanticsSpec.eval globals locals h (UCI i num_args m es) h' x /\
        WP Wn hn W' h' /\ wf_world W' h' /\ VR W' h' (vConstruct i m args) x.
  Proof.
    intros globals locals i num_args m args es W h Wn hn xs cn
           Hgo Hlk Hcn Hcnle Hfull Hwb Hmlen Hes Hp Hww Hrel Hwfargs.
    destruct (eqb_spec i bl) as [-> | Hnb].
    - eapply ch_uci_correct_mine; eauto.
    - destruct (eqb_spec i asc) as [-> | Hna].
      + eapply ch_uci_correct_mine; eauto.
      + unfold ch_uci.
        destruct (eqb_spec i bl) as [E | _]; [ now destruct (Hnb E) | ].
        destruct (eqb_spec i asc) as [E | _]; [ now destruct (Hna E) | ].
        exact (inner_uci_correct globals locals i num_args m args es W h Wn hn xs cn
                 Hnb Hna Hgo Hlk Hcn Hcnle Hfull Hwb Hmlen Hes Hp Hww Hrel Hwfargs).
  Qed.

End correct.
