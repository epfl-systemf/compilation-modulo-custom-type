From Stdlib Require Import String Ascii List ZArith Lia.
From compcert Require Import Coqlib Maps Integers AST Ctypes Cop Values Memory Memdata Globalenvs Events Clight Clightdefs ClightBigstep.
Import ListNotations.
From Demo Require Import Char_Le SortProof PrintVerif.
From Demo Require Import print_clightgen.
Import print_clightgen.
From Compiler Require Import LowerClight LowerClightDefault LowerClightChar.

Definition tag_repr (m: mem) (b: block) (ofs k: Z) : Prop :=
  Mem.loadbytes m b ofs 8 = Some (inj_bytes (encode_int 8 k)).

Lemma proj_inj_bytes: forall bl, proj_bytes (inj_bytes bl) = Some bl.
Proof. induction bl; simpl; [reflexivity| rewrite IHbl; reflexivity]. Qed.

Lemma tagrepr_load64: forall m b ofs k,
  tag_repr m b ofs k -> (8 | ofs)%Z -> (0 <= k < two_p 64)%Z ->
  Mem.load Mint64 m b ofs = Some (Vlong (Int64.repr k)).
Proof.
  intros m b ofs k Htr Hal Hk. unfold tag_repr in Htr.
  erewrite Mem.loadbytes_load with (chunk := Mint64); [| exact Htr | exact Hal].
  unfold decode_val. rewrite proj_inj_bytes. rewrite decode_encode_int.
  change (two_p (Z.of_nat 8 * 8)) with (two_p 64).
  rewrite (Zmod_small k (two_p 64)) by lia. reflexivity.
Qed.

Lemma tagrepr_load8_01: forall m b ofs k,
  tag_repr m b ofs k -> (k = 0 \/ k = 1)%Z ->
  Mem.load Mint8signed m b ofs = Some (Vint (Int.repr k)).
Proof.
  intros m b ofs k Htr Hk. unfold tag_repr in Htr.
  replace 8%Z with (1 + 7)%Z in Htr by lia.
  apply Mem.loadbytes_split in Htr as [b1 [b2 [Hb1 [Hb2 Heq]]]]; [|lia|lia].
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hb1) as Hl1. cbn in Hl1.
  erewrite Mem.loadbytes_load with (chunk := Mint8signed);
    [| exact Hb1 | apply Z.divide_1_l].
  f_equal.
  destruct Hk as [->| ->]; vm_compute in Heq;
    (destruct b1 as [|x [|y b1']]; try discriminate Hl1);
    injection Heq as Hx _; subst x; reflexivity.
Qed.

(* the i-th (low-first) bit of an ascii, as 0/1 *)
Definition abit (a: ascii) (i: nat) : Z :=
  match a with
  | Ascii a0 a1 a2 a3 a4 a5 a6 a7 =>
      Z.b2z (nth i (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: nil) false)
  end.

Fixpoint psum (a: ascii) (k: nat) : Z :=
  match k with
  | O => 0
  | S k' => psum a k' + abit a k' * 2 ^ Z.of_nat k'
  end.

Lemma abit_01: forall a i, abit a i = 0 \/ abit a i = 1.
Proof. intros [a0 a1 a2 a3 a4 a5 a6 a7] i. unfold abit. destruct (nth _ _ _); [right|left]; reflexivity. Qed.

Lemma psum_nonneg: forall a k, (0 <= psum a k)%Z.
Proof.
  intros a; induction k as [|k IH]; cbn [psum]; [lia|].
  pose proof (abit_01 a k) as Hb. assert (0 <= 2 ^ Z.of_nat k)%Z by (apply Z.pow_nonneg; lia). nia.
Qed.

Lemma psum_bound: forall a k, (psum a k < 2 ^ Z.of_nat k)%Z.
Proof.
  intros a; induction k as [|k IH]; cbn [psum]; [lia|].
  pose proof (abit_01 a k) as Hb.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  assert (0 <= 2 ^ Z.of_nat k)%Z by (apply Z.pow_nonneg; lia). nia.
Qed.

Lemma psum_charval: forall a, psum a 8 = LowerClightChar.charval SP.reg (c2v a).
Proof.
  intros [a0 a1 a2 a3 a4 a5 a6 a7].
  destruct a0, a1, a2, a3, a4, a5, a6, a7; vm_compute; reflexivity.
Qed.

Lemma int_add_repr: forall a b, Int.add (Int.repr a) (Int.repr b) = Int.repr (a + b).
Proof.
  intros a b. unfold Int.add. apply Int.eqm_samerepr.
  apply Int.eqm_add; apply Int.eqm_sym, Int.eqm_unsigned_repr.
Qed.

Lemma ptrofs_add_repr: forall a b, Ptrofs.add (Ptrofs.repr a) (Ptrofs.repr b) = Ptrofs.repr (a + b).
Proof.
  intros a b. unfold Ptrofs.add. apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_add; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
Qed.

Lemma imax: Int.max_unsigned = 4294967295%Z. Proof. reflexivity. Qed.
Lemma imaxs: Int.max_signed = 2147483647%Z. Proof. reflexivity. Qed.
Lemma imins: Int.min_signed = (-2147483648)%Z. Proof. reflexivity. Qed.
Lemma pmax: Ptrofs.max_unsigned = 18446744073709551615%Z. Proof. reflexivity. Qed.

Lemma shl_small: forall a k,
  (0 <= a < 2)%Z -> (0 <= k < 32)%Z ->
  Int.shl (Int.repr a) (Int.repr k) = Int.repr (a * 2 ^ k).
Proof.
  intros a k Ha Hk. unfold Int.shl.
  rewrite (Int.unsigned_repr a) by (rewrite imax; lia).
  rewrite (Int.unsigned_repr k) by (rewrite imax; lia).
  rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.

Lemma ztb_high: forall k j, (0 <= j)%Z -> (0 <= k < 2 ^ j)%Z -> Z.testbit k j = false.
Proof.
  intros k j Hj Hk. apply Z.testbit_false; [lia|].
  rewrite Z.div_small by lia. reflexivity.
Qed.

Lemma zero_ext8_small: forall m, (0 <= m < 256)%Z -> Int.zero_ext 8 (Int.repr m) = Int.repr m.
Proof.
  intros m Hm. apply Int.same_bits_eq. intros i Hi.
  assert (Hzw: Int.zwordsize = 32) by reflexivity.
  rewrite Int.bits_zero_ext by lia.
  destruct (zlt i 8) as [Hlt|Hge]; [reflexivity|].
  rewrite Int.testbit_repr by lia. symmetry. apply ztb_high; [lia|].
  assert (256 <= 2 ^ i)%Z.
  { change 256%Z with (2 ^ 8)%Z. apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma sem_add_field_uchar: forall (cenv: composite_env) (m: mem) b ob k,
  (0 <= k <= Int.max_signed)%Z ->
  sem_binary_operation cenv Oadd (Vptr b ob) (tptr (tptr tvoid)) (Vint (Int.repr k)) tuchar m
  = Some (Vptr b (Ptrofs.add ob (Ptrofs.repr (8 * k)))).
Proof.
  intros cenv m b ob k Hk.
  unfold sem_binary_operation, sem_add, sem_add_ptr_int.
  replace (classify_add (tptr (tptr tvoid)) tuchar) with (add_case_pi (tptr tvoid) Signed) by reflexivity.
  cbv beta iota zeta. do 3 f_equal.
  replace (sizeof cenv (tptr tvoid)) with 8%Z by reflexivity.
  unfold ptrofs_of_int, Ptrofs.of_ints.
  rewrite Int.signed_repr by (pose proof imins; pose proof imaxs; lia).
  unfold Ptrofs.mul. apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_mult; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
Qed.

Lemma eval_field_addr: forall g le m cb k,
  le ! _c = Some (Vptr cb Ptrofs.zero) ->
  le ! _i = Some (Vint (Int.repr (Z.of_nat k))) ->
  (k < 8)%nat ->
  eval_expr g empty_env le m
    (Ebinop Oadd (Ebinop Oadd (Ecast (Etempvar _c (tptr tvoid)) (tptr (tptr tvoid)))
       (Econst_int (Int.repr 1) tint) (tptr (tptr tvoid))) (Etempvar _i tuchar) (tptr (tptr tvoid)))
    (Vptr cb (Ptrofs.repr (8 * (Z.of_nat k + 1)))).
Proof.
  intros g le m cb k Hc Hi Hk. pose proof (Nat2Z.is_nonneg k) as Hnn.
  eapply eval_Ebinop.
  - eapply eval_Ebinop.
    + eapply eval_Ecast; [eapply eval_Etempvar; exact Hc | reflexivity].
    + apply eval_Econst_int.
    + cbn [typeof]. apply PrintVerif.sem_add_field; lia.
  - eapply eval_Etempvar; exact Hi.
  - cbn [typeof].
    rewrite (sem_add_field_uchar g m cb (Ptrofs.repr (8 * 1)) (Z.of_nat k))
      by (rewrite imaxs; lia).
    do 2 f_equal. rewrite ptrofs_add_repr. f_equal. lia.
Qed.

Lemma eval_field_k: forall g le m cb k v,
  le ! _c = Some (Vptr cb Ptrofs.zero) ->
  le ! _i = Some (Vint (Int.repr (Z.of_nat k))) ->
  (k < 8)%nat ->
  Mem.load Mptr m cb (8 * (Z.of_nat k + 1)) = Some v ->
  eval_expr g empty_env le m
    (Ederef (Ebinop Oadd (Ebinop Oadd (Ecast (Etempvar _c (tptr tvoid)) (tptr (tptr tvoid)))
       (Econst_int (Int.repr 1) tint) (tptr (tptr tvoid))) (Etempvar _i tuchar) (tptr (tptr tvoid))) (tptr tvoid)) v.
Proof.
  intros g le m cb k v Hc Hi Hk Hload. pose proof (Nat2Z.is_nonneg k) as Hnn.
  eapply eval_Elvalue.
  - eapply eval_Ederef. apply (eval_field_addr g le m cb k Hc Hi Hk).
  - eapply deref_loc_value; [reflexivity|].
    unfold Mem.loadv. rewrite Ptrofs.unsigned_repr by (rewrite pmax; lia). exact Hload.
Qed.

Lemma eval_bool_byte: forall g le m bb k,
  le ! _b = Some (Vptr bb Ptrofs.zero) ->
  Mem.load Mint8signed m bb 0 = Some (Vint (Int.repr k)) ->
  eval_expr g empty_env le m (Ederef (Ecast (Etempvar _b (tptr tvoid)) (tptr tschar)) tschar)
    (Vint (Int.repr k)).
Proof.
  intros g le m bb k Hb Hld. eapply eval_Elvalue.
  - eapply eval_Ederef. eapply eval_Ecast; [eapply eval_Etempvar; exact Hb | reflexivity].
  - eapply deref_loc_value; [reflexivity|]. unfold Mem.loadv. rewrite Ptrofs.unsigned_zero. exact Hld.
Qed.

(* ---- arithmetic / cast helpers for the decode loop ---- *)

Lemma sem_shl_repr: forall (cenv: composite_env) (m: mem) a k',
  (0 <= a < 2)%Z -> (0 <= k' < 32)%Z ->
  sem_binary_operation cenv Oshl (Vint (Int.repr a)) tuchar (Vint (Int.repr k')) tuchar m
  = Some (Vint (Int.repr (a * 2 ^ k'))).
Proof.
  intros cenv m a k' Ha Hk'. unfold sem_binary_operation, sem_shl, sem_shift.
  cbn [classify_shift typeconv]. cbv beta iota zeta.
  assert (Hlt: Int.ltu (Int.repr k') Int.iwordsize = true).
  { unfold Int.ltu. rewrite Int.unsigned_repr by (rewrite imax; lia).
    change (Int.unsigned Int.iwordsize) with 32%Z. apply zlt_true. lia. }
  rewrite Hlt. rewrite shl_small by lia. reflexivity.
Qed.

Lemma sem_add_ui: forall (cenv: composite_env) (m: mem) x y,
  sem_binary_operation cenv Oadd (Vint (Int.repr x)) tuchar (Vint (Int.repr y)) tint m
  = Some (Vint (Int.repr (x + y))).
Proof.
  intros cenv m x y.
  replace (Int.repr (x + y)) with (Int.add (Int.repr x) (Int.repr y))
    by (rewrite int_add_repr; reflexivity).
  reflexivity.
Qed.

Lemma sc_int_uchar: forall (mm: mem) n,
  sem_cast (Vint n) tint tuchar mm = Some (Vint (Int.zero_ext 8 n)).
Proof. reflexivity. Qed.

Lemma sc_ss: forall (mm: mem) x, (x = 0 \/ x = 1)%Z ->
  sem_cast (Vint (Int.repr x)) tschar tschar mm = Some (Vint (Int.repr x)).
Proof. intros mm x [->| ->]; reflexivity. Qed.

Lemma sc_su: forall (mm: mem) x, (x = 0 \/ x = 1)%Z ->
  sem_cast (Vint (Int.repr x)) tschar tuchar mm = Some (Vint (Int.repr x)).
Proof. intros mm x [->| ->]; reflexivity. Qed.

Lemma psum_lt_256: forall a k, (k <= 8)%nat -> (0 <= psum a k < 256)%Z.
Proof.
  intros a k Hk. pose proof (psum_nonneg a k). pose proof (psum_bound a k).
  assert (2 ^ Z.of_nat k <= 2 ^ 8)%Z by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 8)%Z with 256%Z in *. lia.
Qed.

Lemma eval_t_cast: forall g le m x,
  (x = 0 \/ x = 1)%Z ->
  le ! _t'1 = Some (Vint (Int.repr x)) ->
  eval_expr g empty_env le m
    (Ecast (Ecast (Etempvar _t'1 tschar) tschar) tuchar) (Vint (Int.repr x)).
Proof.
  intros g le m x Hx Ht1. eapply eval_Ecast.
  - eapply eval_Ecast; [eapply eval_Etempvar; exact Ht1 | cbn [typeof]; apply sc_ss; exact Hx].
  - cbn [typeof]. apply sc_su; exact Hx.
Qed.

Lemma eval_byte_acc: forall g le m a k,
  le ! _byte = Some (Vint (Int.repr (psum a k))) ->
  le ! _t = Some (Vint (Int.repr (abit a k))) ->
  le ! _i = Some (Vint (Int.repr (Z.of_nat k))) ->
  (k < 8)%nat ->
  eval_expr g empty_env le m
    (Ecast (Ebinop Oadd (Etempvar _byte tuchar)
       (Ebinop Oshl (Etempvar _t tuchar) (Etempvar _i tuchar) tint) tint) tuchar)
    (Vint (Int.repr (psum a (S k)))).
Proof.
  intros g le m a k Hby Ht Hi Hk.
  pose proof (abit_01 a k) as Ha. pose proof (Nat2Z.is_nonneg k) as Hnn.
  assert (Hsk: psum a (S k) = psum a k + abit a k * 2 ^ Z.of_nat k) by reflexivity.
  eapply eval_Ecast.
  - eapply eval_Ebinop.
    + eapply eval_Etempvar; exact Hby.
    + eapply eval_Ebinop.
      * eapply eval_Etempvar; exact Ht.
      * eapply eval_Etempvar; exact Hi.
      * cbn [typeof]. apply sem_shl_repr; lia.
    + cbn [typeof]. apply sem_add_ui.
  - cbn [typeof]. rewrite <- Hsk. rewrite sc_int_uchar.
    rewrite zero_ext8_small by (apply psum_lt_256; lia). reflexivity.
Qed.

Lemma eval_i_incr: forall g le m k,
  (k < 8)%nat ->
  le ! _i = Some (Vint (Int.repr (Z.of_nat k))) ->
  eval_expr g empty_env le m
    (Ecast (Ebinop Oadd (Etempvar _i tuchar) (Econst_int (Int.repr 1) tint) tint) tuchar)
    (Vint (Int.repr (Z.of_nat (S k)))).
Proof.
  intros g le m k Hk Hi. pose proof (Nat2Z.is_nonneg k) as Hnn.
  eapply eval_Ecast.
  - eapply eval_Ebinop.
    + eapply eval_Etempvar; exact Hi.
    + apply eval_Econst_int.
    + cbn [typeof]. apply sem_add_ui.
  - cbn [typeof]. rewrite sc_int_uchar.
    rewrite Nat2Z.inj_succ. replace (Z.of_nat k + 1)%Z with (Z.succ (Z.of_nat k)) by lia.
    rewrite zero_ext8_small by lia. reflexivity.
Qed.

Lemma sem_lt_uchar: forall (cenv: composite_env) (m: mem) k',
  sem_binary_operation cenv Olt (Vint (Int.repr k')) tuchar (Vint (Int.repr 8)) tint m
  = Some (Val.of_bool (Int.lt (Int.repr k') (Int.repr 8))).
Proof. reflexivity. Qed.

Lemma intlt_true: forall k, (k < 8)%nat -> Int.lt (Int.repr (Z.of_nat k)) (Int.repr 8) = true.
Proof.
  intros k Hk. pose proof (Nat2Z.is_nonneg k). unfold Int.lt.
  rewrite !Int.signed_repr by (pose proof imins; pose proof imaxs; lia).
  destruct (zlt (Z.of_nat k) 8); [reflexivity | lia].
Qed.

Lemma intlt_false8: Int.lt (Int.repr (Z.of_nat 8)) (Int.repr 8) = false.
Proof.
  unfold Int.lt. rewrite !Int.signed_repr by (pose proof imins; pose proof imaxs; cbn; lia).
  destruct (zlt (Z.of_nat 8) 8); [cbn in *; lia | reflexivity].
Qed.

(* ------------------------------------------------------------------ *)
(* Axiomatic "%d" printf for the Default backend's byte-printing       *)
(* print_char, in the spirit of CompCert's extcall_malloc_sem.        *)
(* ------------------------------------------------------------------ *)

Definition printf_int_sig : signature :=
  signature_of_type (tptr tschar :: tint :: nil) tint cc_default.

Axiom printf_int_spec: forall (ge: genv) vfmt n m,
  external_call (EF_external "printf" printf_int_sig) ge [vfmt; Vint n] m
    (Event_syscall "printf" (EVint n :: nil) (EVint Int.zero) :: nil)
    (Vint Int.zero) m.

Definition dchar_event (a: ascii) : event :=
  Event_syscall "printf"
    (EVint (Int.repr (LowerClightChar.charval SP.reg (c2v a))) :: nil)
    (EVint Int.zero).

(* print_char exactly as clightgen emits it, except printf is typed as *)
(* a fixed 2-argument function (vararg calls are not steppable).       *)
Definition print_char_default_fn : function := {|
  fn_return := tptr tvoid;
  fn_callconv := cc_default;
  fn_params := (_c, tptr tvoid) :: nil;
  fn_vars := nil;
  fn_temps := (_tag, tulong) :: (_byte, tuchar) :: (_i, tuchar) ::
              (_b, tptr tvoid) :: (_t, tuchar) :: (_t'2, tptr tvoid) ::
              (_t'1, tschar) :: nil;
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'2 (Ederef (Ecast (Etempvar _c (tptr tvoid)) (tptr (tptr tvoid))) (tptr tvoid)))
    (Sset _tag (Ecast (Etempvar _t'2 (tptr tvoid)) tulong)))
  (Ssequence
    (Sifthenelse (Ebinop Oeq (Etempvar _tag tulong) (Econst_int (Int.repr 2) tint) tint)
      (Ssequence
        (Sset _byte (Ecast (Econst_int (Int.repr 0) tint) tuchar))
        (Ssequence
          (Ssequence
            (Sset _i (Ecast (Econst_int (Int.repr 0) tint) tuchar))
            (Sloop
              (Ssequence
                (Sifthenelse (Ebinop Olt (Etempvar _i tuchar) (Econst_int (Int.repr 8) tint) tint)
                  Sskip Sbreak)
                (Ssequence
                  (Sset _b (Ederef (Ebinop Oadd (Ebinop Oadd
                    (Ecast (Etempvar _c (tptr tvoid)) (tptr (tptr tvoid)))
                    (Econst_int (Int.repr 1) tint) (tptr (tptr tvoid)))
                    (Etempvar _i tuchar) (tptr (tptr tvoid))) (tptr tvoid)))
                  (Ssequence
                    (Ssequence
                      (Sset _t'1 (Ederef (Ecast (Etempvar _b (tptr tvoid)) (tptr tschar)) tschar))
                      (Sset _t (Ecast (Ecast (Etempvar _t'1 tschar) tschar) tuchar)))
                    (Sset _byte (Ecast (Ebinop Oadd (Etempvar _byte tuchar)
                      (Ebinop Oshl (Etempvar _t tuchar) (Etempvar _i tuchar) tint) tint) tuchar)))))
              (Sset _i (Ecast (Ebinop Oadd (Etempvar _i tuchar)
                (Econst_int (Int.repr 1) tint) tint) tuchar))))
          (Scall None
            (Evar _printf (Tfunction (tptr tschar :: tint :: nil) tint cc_default))
            ((Evar ___stringlit_1 (tarray tschar 3)) :: (Etempvar _byte tuchar) :: nil))))
      Sskip)
    (Sreturn (Some (Etempvar _c (tptr tvoid))))))
|}.

Definition dbody : statement :=
  Ssequence
    (Sifthenelse (Ebinop Olt (Etempvar _i tuchar) (Econst_int (Int.repr 8) tint) tint)
      Sskip Sbreak)
    (Ssequence
      (Sset _b (Ederef (Ebinop Oadd (Ebinop Oadd
        (Ecast (Etempvar _c (tptr tvoid)) (tptr (tptr tvoid)))
        (Econst_int (Int.repr 1) tint) (tptr (tptr tvoid)))
        (Etempvar _i tuchar) (tptr (tptr tvoid))) (tptr tvoid)))
      (Ssequence
        (Ssequence
          (Sset _t'1 (Ederef (Ecast (Etempvar _b (tptr tvoid)) (tptr tschar)) tschar))
          (Sset _t (Ecast (Ecast (Etempvar _t'1 tschar) tschar) tuchar)))
        (Sset _byte (Ecast (Ebinop Oadd (Etempvar _byte tuchar)
          (Ebinop Oshl (Etempvar _t tuchar) (Etempvar _i tuchar) tint) tint) tuchar)))).

Definition dincr : statement :=
  Sset _i (Ecast (Ebinop Oadd (Etempvar _i tuchar) (Econst_int (Int.repr 1) tint) tint) tuchar).

Definition boxed_char (m: mem) (cb: block) (a: ascii) : Prop :=
  Mem.load Mptr m cb 0 = Some (Vlong (Int64.repr 2)) /\
  exists fb: nat -> block,
    (forall i, (i < 8)%nat -> Mem.load Mptr m cb (8 * (Z.of_nat i + 1)) = Some (Vptr (fb i) Ptrofs.zero)) /\
    (forall i, (i < 8)%nat -> tag_repr m (fb i) 0 (abit a i)).

Lemma exec_seqE0: forall (g: genv) le m s1 le1 m1 s2 le2 m2 out,
  Clight2.exec_stmt g empty_env le m s1 E0 le1 m1 Out_normal ->
  Clight2.exec_stmt g empty_env le1 m1 s2 E0 le2 m2 out ->
  Clight2.exec_stmt g empty_env le m (Ssequence s1 s2) E0 le2 m2 out.
Proof. intros. change E0 with (E0 ** E0). eapply exec_Sseq_1; eauto. Qed.

Lemma decode_loop_aux: forall f (g: genv) cb fb a m le k,
  (k + f = 8)%nat ->
  (forall i, (i < 8)%nat -> Mem.load Mptr m cb (8 * (Z.of_nat i + 1)) = Some (Vptr (fb i) Ptrofs.zero)) ->
  (forall i, (i < 8)%nat -> tag_repr m (fb i) 0 (abit a i)) ->
  le ! _c = Some (Vptr cb Ptrofs.zero) ->
  le ! _byte = Some (Vint (Int.repr (psum a k))) ->
  le ! _i = Some (Vint (Int.repr (Z.of_nat k))) ->
  exists le',
    Clight2.exec_stmt g empty_env le m (Sloop dbody dincr) E0 le' m Out_normal /\
    le' ! _byte = Some (Vint (Int.repr (psum a 8))) /\ le' ! _c = le ! _c.
Proof.
  induction f as [|f IH]; intros g cb fb a m le k Hkf Hfld Hbool Hc Hby Hi.
  - assert (Hk: k = 8%nat) by lia. subst k.
    exists le. split; [| split; [exact Hby | reflexivity]].
    eapply exec_Sloop_stop1; [| constructor].
    eapply exec_Sseq_2; [| discriminate].
    eapply exec_Sifthenelse.
    + eapply eval_Ebinop;
        [eapply eval_Etempvar; exact Hi | apply eval_Econst_int | cbn [typeof]; apply sem_lt_uchar].
    + cbn [typeof]. rewrite intlt_false8. apply PrintVerif.bool_val_ofbool.
    + apply exec_Sbreak.
  - assert (Hk8: (k < 8)%nat) by lia.
    pose proof (Hfld k Hk8) as Hfk.
    pose proof (tagrepr_load8_01 m (fb k) 0 (abit a k) (Hbool k Hk8) (abit_01 a k)) as Hbyteld.
    pose (le5 := PTree.set _i (Vint (Int.repr (Z.of_nat (S k))))
                  (PTree.set _byte (Vint (Int.repr (psum a (S k))))
                    (PTree.set _t (Vint (Int.repr (abit a k)))
                      (PTree.set _t'1 (Vint (Int.repr (abit a k)))
                        (PTree.set _b (Vptr (fb k) Ptrofs.zero) le))))).
    destruct (IH g cb fb a m le5 (S k) ltac:(lia) Hfld Hbool
                ltac:(unfold le5; rewrite !PTree.gso by discriminate; exact Hc)
                ltac:(unfold le5; rewrite PTree.gso by discriminate; apply PTree.gss)
                ltac:(unfold le5; apply PTree.gss)) as [le' [Hloop' [Hby' Hc']]].
    exists le'. split; [| split; [exact Hby'|]].
    2:{ rewrite Hc'. unfold le5. rewrite !PTree.gso by discriminate. reflexivity. }
    change E0 with (E0 ** E0 ** E0).
    eapply exec_Sloop_loop.
    + eapply exec_seqE0.
      * eapply exec_Sifthenelse.
        -- eapply eval_Ebinop;
             [eapply eval_Etempvar; exact Hi | apply eval_Econst_int | cbn [typeof]; apply sem_lt_uchar].
        -- cbn [typeof]. rewrite intlt_true by exact Hk8. apply PrintVerif.bool_val_ofbool.
        -- apply exec_Sskip.
      * eapply exec_seqE0.
        -- eapply exec_Sset. eapply eval_field_k; [exact Hc | exact Hi | exact Hk8 | exact Hfk].
        -- eapply exec_seqE0.
           ++ eapply exec_seqE0.
              ** eapply exec_Sset. eapply eval_bool_byte; [apply PTree.gss | exact Hbyteld].
              ** eapply exec_Sset. eapply eval_t_cast; [apply abit_01 | apply PTree.gss].
           ++ eapply exec_Sset. eapply eval_byte_acc.
              ** rewrite !PTree.gso by discriminate. exact Hby.
              ** apply PTree.gss.
              ** rewrite !PTree.gso by discriminate. exact Hi.
              ** exact Hk8.
    + constructor.
    + eapply exec_Sset. eapply eval_i_incr;
        [exact Hk8 | rewrite !PTree.gso by discriminate; exact Hi].
    + exact Hloop'.
Qed.

Lemma decode_loop: forall (g: genv) cb fb a m le,
  (forall i, (i < 8)%nat -> Mem.load Mptr m cb (8 * (Z.of_nat i + 1)) = Some (Vptr (fb i) Ptrofs.zero)) ->
  (forall i, (i < 8)%nat -> tag_repr m (fb i) 0 (abit a i)) ->
  le ! _c = Some (Vptr cb Ptrofs.zero) ->
  le ! _byte = Some (Vint (Int.repr 0)) ->
  le ! _i = Some (Vint (Int.repr 0)) ->
  exists le',
    Clight2.exec_stmt g empty_env le m (Sloop dbody dincr) E0 le' m Out_normal /\
    le' ! _byte = Some (Vint (Int.repr (psum a 8))) /\ le' ! _c = le ! _c.
Proof.
  intros g cb fb a m le Hfld Hbool Hc Hby Hi.
  apply (decode_loop_aux 8 g cb fb a m le 0); try assumption; reflexivity.
Qed.

Lemma sem_eq_tag2: forall (cenv: composite_env) (m: mem),
  sem_binary_operation cenv Oeq (Vlong (Int64.repr 2)) tulong (Vint (Int.repr 2)) tint m
  = Some (Val.of_bool true).
Proof. reflexivity. Qed.

Theorem print_char_default_correct: forall (g: genv) bpf bstr m cb a,
  Genv.find_symbol g _printf = Some bpf ->
  Genv.find_funct_ptr g bpf =
    Some (External (EF_external "printf" printf_int_sig) (tptr tschar :: tint :: nil) tint cc_default) ->
  Genv.find_symbol g ___stringlit_1 = Some bstr ->
  boxed_char m cb a ->
  Clight2.eval_funcall g m (Internal print_char_default_fn) [Vptr cb Ptrofs.zero]
    (dchar_event a :: nil) m (Vptr cb Ptrofs.zero).
Proof.
  intros g bpf bstr m cb a Hpf_sym Hpf_fun Hstr [Htag [fb [Hfld Hbool]]].
  pose (le0 := PTree.set _c (Vptr cb Ptrofs.zero) (create_undef_temps (fn_temps print_char_default_fn))).
  pose (le4 := PTree.set _i (Vint (Int.repr 0))
                (PTree.set _byte (Vint (Int.repr 0))
                  (PTree.set _tag (Vlong (Int64.repr 2))
                    (PTree.set _t'2 (Vlong (Int64.repr 2)) le0)))).
  destruct (decode_loop g cb fb a m le4 Hfld Hbool
              ltac:(unfold le4, le0; rewrite !PTree.gso by discriminate; apply PTree.gss)
              ltac:(unfold le4; rewrite PTree.gso by discriminate; apply PTree.gss)
              ltac:(unfold le4; apply PTree.gss)) as [le' [Hloop [Hbyte' Hc']]].
  rewrite psum_charval in Hbyte'.
  assert (Hcl: le' ! _c = Some (Vptr cb Ptrofs.zero)).
  { rewrite Hc'. unfold le4, le0. rewrite !PTree.gso by discriminate. apply PTree.gss. }
  eapply eval_funcall_internal.
  - eapply function_entry2_intro.
    + cbn. constructor.
    + cbn. apply list_norepet_cons; [cbn; intros []| apply list_norepet_nil].
    + cbn. unfold list_disjoint. intros x y Hx Hy. cbn in Hx, Hy.
      destruct Hx as [<-|[]].
      destruct Hy as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; discriminate.
    + cbn. constructor.
    + cbn. reflexivity.
  - cbn [fn_body print_char_default_fn].
    change (dchar_event a :: nil) with (E0 ** (dchar_event a :: nil)).
    eapply exec_Sseq_1.
    { eapply exec_seqE0.
      - eapply exec_Sset.
        eapply eval_Elvalue.
        + eapply eval_Ederef. eapply eval_Ecast; [eapply eval_Etempvar; apply PTree.gss | reflexivity].
        + eapply deref_loc_value; [reflexivity|]. unfold Mem.loadv. rewrite Ptrofs.unsigned_zero. exact Htag.
      - eapply exec_Sset.
        eapply eval_Ecast; [eapply eval_Etempvar; apply PTree.gss | cbn [typeof]; apply Char_Le.sc_tvalp_tulong]. }
    change (dchar_event a :: nil) with ((dchar_event a :: nil) ** E0).
    eapply exec_Sseq_1.
    { eapply exec_Sifthenelse.
      + eapply eval_Ebinop;
          [eapply eval_Etempvar; apply PTree.gss
          | apply eval_Econst_int | cbn [typeof]; apply sem_eq_tag2].
      + cbn [typeof]. apply PrintVerif.bool_val_ofbool.
      + change (dchar_event a :: nil) with (E0 ** (dchar_event a :: nil)).
        eapply exec_Sseq_1.
        { eapply exec_Sset. eapply eval_Ecast; [apply eval_Econst_int | cbn [typeof]; reflexivity]. }
        change (dchar_event a :: nil) with (E0 ** (dchar_event a :: nil)).
        eapply exec_Sseq_1.
        { eapply exec_seqE0.
          - eapply exec_Sset. eapply eval_Ecast; [apply eval_Econst_int | cbn [typeof]; reflexivity].
          - fold le0. fold le4. exact Hloop. }
        eapply exec_Scall.
        * reflexivity.
        * eapply eval_Elvalue;
            [apply eval_Evar_global; [reflexivity | exact Hpf_sym] | eapply deref_loc_reference; reflexivity].
        * eapply eval_Econs.
          -- eapply eval_Elvalue;
               [apply eval_Evar_global; [reflexivity | exact Hstr] | eapply deref_loc_reference; reflexivity].
          -- reflexivity.
          -- eapply eval_Econs; [eapply eval_Etempvar; exact Hbyte' | reflexivity | apply eval_Enil].
        * unfold Genv.find_funct. rewrite pred_dec_true by reflexivity. exact Hpf_fun.
        * reflexivity.
        * eapply eval_funcall_external. apply printf_int_spec. }
    eapply exec_Sreturn_some. eapply eval_Etempvar. exact Hcl.
  - cbn [outcome_result_value fn_return print_char_default_fn typeof].
    split; [discriminate | reflexivity].
  - reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The Default backend's list traversal `print` (same AST as the Char  *)
(* backend's, but over the all-boxed representation, calling the byte-  *)
(* decoding print_char on boxed chars).                                *)
(* ------------------------------------------------------------------ *)

Inductive dlist (m: mem) : block -> list ascii -> Prop :=
| dlist_nil: forall lb,
    Mem.load Mptr m lb 0 = Some (Vlong (Int64.repr 3)) -> dlist m lb []
| dlist_cons: forall lb a xs cb tb,
    Mem.load Mptr m lb 0 = Some (Vlong (Int64.repr 4)) ->
    Mem.load Mptr m lb (LowerClightDefault.foff 0) = Some (Vptr cb Ptrofs.zero) ->
    boxed_char m cb a ->
    Mem.load Mptr m lb (LowerClightDefault.foff 1) = Some (Vptr tb Ptrofs.zero) ->
    dlist m tb xs ->
    dlist m lb (a :: xs).

Definition dchar_trace (xs: list ascii) : trace := map dchar_event xs.

Lemma dlist_tag: forall m lb xs,
  dlist m lb xs -> Mem.load Mptr m lb 0 = Some (Vlong (Int64.repr (PrintVerif.list_tagZ xs))).
Proof. intros m lb xs Hd; destruct Hd; assumption. Qed.

Lemma sc_ptr_ptr: forall (mm: mem) b o,
  sem_cast (Vptr b o) (tptr tvoid) (tptr tvoid) mm = Some (Vptr b o).
Proof. reflexivity. Qed.

Lemma dprint_loop_correct: forall xs (g: genv) bpf bstr bpc lb m le,
  Genv.find_symbol g _printf = Some bpf ->
  Genv.find_funct_ptr g bpf =
    Some (External (EF_external "printf" printf_int_sig) (tptr tschar :: tint :: nil) tint cc_default) ->
  Genv.find_symbol g ___stringlit_1 = Some bstr ->
  Genv.find_symbol g _print_char = Some bpc ->
  Genv.find_funct_ptr g bpc = Some (Internal print_char_default_fn) ->
  dlist m lb xs ->
  le ! _tl = Some (Vptr lb Ptrofs.zero) ->
  le ! _tag = Some (Vlong (Int64.repr (PrintVerif.list_tagZ xs))) ->
  exists le',
    Clight2.exec_stmt g empty_env le m
      (Sloop (Ssequence (Sifthenelse PrintVerif.print_cond Sskip Sbreak) PrintVerif.print_loop_body) Sskip)
      (dchar_trace xs) le' m Out_normal /\ le' ! _l = le ! _l.
Proof.
  induction xs as [|a xs' IH]; intros g bpf bstr bpc lb m le
    Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun Hd Htl Htag.
  - exists le. split; [| reflexivity]. eapply exec_Sloop_stop1; [| constructor].
    eapply exec_Sseq_2; [| discriminate].
    eapply exec_Sifthenelse.
    + unfold PrintVerif.print_cond. eapply eval_Ebinop;
        [eapply eval_Etempvar; exact Htag | apply eval_Econst_int | cbn [typeof]; apply PrintVerif.sb_eq_tag].
    + cbn [typeof].
      replace (Int64.cmpu Ceq (Int64.repr (PrintVerif.list_tagZ [])) (Int64.repr 4)) with false
        by reflexivity.
      apply PrintVerif.bool_val_ofbool.
    + apply exec_Sbreak.
  - inversion Hd as [|lb0 a0 xs0 cb tb Htag0 Hhd Hbc Htl0 Hrt]; subst.
    pose proof (dlist_tag _ _ _ Hrt) as Httag.
    destruct (IH g bpf bstr bpc tb m
       (PTree.set _tag (Vlong (Int64.repr (PrintVerif.list_tagZ xs')))
         (PTree.set _t'1 (Vlong (Int64.repr (PrintVerif.list_tagZ xs')))
           (PTree.set _tl (Vptr tb Ptrofs.zero)
             (PTree.set _hd (Vptr cb Ptrofs.zero) le))))
       Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun Hrt
       ltac:(rewrite PTree.gso by discriminate; rewrite PTree.gso by discriminate; apply PTree.gss)
       ltac:(apply PTree.gss)) as [le' [Hloop' Hl']].
    exists le'. split.
    2:{ rewrite Hl'. rewrite !PTree.gso by discriminate. reflexivity. }
    change (dchar_trace (a :: xs'))
      with ((dchar_event a :: nil) ** E0 ** dchar_trace xs').
    eapply exec_Sloop_loop; [| constructor | apply exec_Sskip | exact Hloop'].
    change (dchar_event a :: nil) with (E0 ** (dchar_event a :: nil)).
    eapply exec_Sseq_1.
    + eapply exec_Sifthenelse.
      * unfold PrintVerif.print_cond. eapply eval_Ebinop;
          [eapply eval_Etempvar; exact Htag | apply eval_Econst_int | cbn [typeof]; apply PrintVerif.sb_eq_tag].
      * cbn [typeof].
        replace (Int64.cmpu Ceq (Int64.repr (PrintVerif.list_tagZ (a :: xs'))) (Int64.repr 4)) with true
          by reflexivity.
        apply PrintVerif.bool_val_ofbool.
      * apply exec_Sskip.
    + unfold PrintVerif.print_loop_body.
      change (dchar_event a :: nil) with (E0 ** (dchar_event a :: nil)).
      eapply exec_Sseq_1.
      { eapply exec_Sset. eapply PrintVerif.eval_deref_field; [exact Htl | exact Hhd | lia]. }
      change (dchar_event a :: nil) with (E0 ** (dchar_event a :: nil)).
      eapply exec_Sseq_1.
      { eapply exec_Sset. eapply PrintVerif.eval_deref_field;
          [rewrite PTree.gso by discriminate; exact Htl | exact Htl0 | lia]. }
      change (dchar_event a :: nil) with ((dchar_event a :: nil) ** E0).
      eapply exec_Sseq_1.
      { eapply exec_Scall.
        - reflexivity.
        - eapply eval_Elvalue;
            [apply eval_Evar_global; [reflexivity | exact Hpc_sym] | eapply deref_loc_reference; reflexivity].
        - eapply eval_Econs; [eapply eval_Etempvar; rewrite !PTree.gso by discriminate; apply PTree.gss
                             | apply sc_ptr_ptr | apply eval_Enil].
        - unfold Genv.find_funct. rewrite pred_dec_true by reflexivity. exact Hpc_fun.
        - reflexivity.
        - eapply print_char_default_correct; eassumption. }
      change E0 with (E0 ** E0).
      eapply exec_Sseq_1.
      { eapply exec_Sset. eapply PrintVerif.eval_deref0; [apply PTree.gss | exact Httag]. }
      eapply exec_Sset. eapply eval_Ecast;
        [eapply eval_Etempvar; apply PTree.gss | apply Char_Le.sc_tvalp_tulong].
Qed.

Lemma dprint_tail: forall xs (g: genv) bpf bstr bpc lb m le,
  Genv.find_symbol g _printf = Some bpf ->
  Genv.find_funct_ptr g bpf =
    Some (External (EF_external "printf" printf_int_sig) (tptr tschar :: tint :: nil) tint cc_default) ->
  Genv.find_symbol g ___stringlit_1 = Some bstr ->
  Genv.find_symbol g _print_char = Some bpc ->
  Genv.find_funct_ptr g bpc = Some (Internal print_char_default_fn) ->
  dlist m lb xs ->
  le ! _tl = Some (Vptr lb Ptrofs.zero) ->
  le ! _tag = Some (Vlong (Int64.repr (PrintVerif.list_tagZ xs))) ->
  le ! _l = Some (Vptr lb Ptrofs.zero) ->
  exists le',
    Clight2.exec_stmt g empty_env le m
      (Ssequence
        (Sloop (Ssequence (Sifthenelse PrintVerif.print_cond Sskip Sbreak) PrintVerif.print_loop_body) Sskip)
        (Sreturn (Some (Etempvar _l (tptr tvoid)))))
      (dchar_trace xs) le' m (Out_return (Some (Vptr lb Ptrofs.zero, tptr tvoid))).
Proof.
  intros xs g bpf bstr bpc lb m le Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun Hd Htl Htag Hl.
  destruct (dprint_loop_correct xs g bpf bstr bpc lb m le
              Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun Hd Htl Htag) as [le3 [Hwhile Hl3]].
  exists le3.
  rewrite <- (E0_right (dchar_trace xs)).
  eapply exec_Sseq_1; [exact Hwhile|].
  eapply exec_Sreturn_some. eapply eval_Etempvar. rewrite Hl3. exact Hl.
Qed.

Theorem dprint_correct: forall (g: genv) bpf bstr bpc lb m xs,
  Genv.find_symbol g _printf = Some bpf ->
  Genv.find_funct_ptr g bpf =
    Some (External (EF_external "printf" printf_int_sig) (tptr tschar :: tint :: nil) tint cc_default) ->
  Genv.find_symbol g ___stringlit_1 = Some bstr ->
  Genv.find_symbol g _print_char = Some bpc ->
  Genv.find_funct_ptr g bpc = Some (Internal print_char_default_fn) ->
  dlist m lb xs ->
  Clight2.eval_funcall g m (Internal f_print) [Vptr lb Ptrofs.zero]
    (dchar_trace xs) m (Vptr lb Ptrofs.zero).
Proof.
  intros g bpf bstr bpc lb m xs Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun Hd.
  pose proof (dlist_tag _ _ _ Hd) as Htag0.
  destruct (dprint_tail xs g bpf bstr bpc lb m
    (PTree.set _tl (Vptr lb Ptrofs.zero)
      (PTree.set _tag (Vlong (Int64.repr (PrintVerif.list_tagZ xs)))
        (PTree.set _t'2 (Vlong (Int64.repr (PrintVerif.list_tagZ xs)))
          (PTree.set _l (Vptr lb Ptrofs.zero)
            (create_undef_temps (fn_temps f_print))))))
    Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun Hd
    ltac:(apply PTree.gss)
    ltac:(rewrite PTree.gso by discriminate; apply PTree.gss)
    ltac:(rewrite !PTree.gso by discriminate; apply PTree.gss)) as [le' Htail].
  eapply eval_funcall_internal.
  - eapply function_entry2_intro.
    + cbn. constructor.
    + cbn. apply list_norepet_cons; [cbn; intros []| apply list_norepet_nil].
    + cbn. unfold list_disjoint. intros x y Hx Hy. cbn in Hx, Hy.
      destruct Hx as [<-|[]].
      destruct Hy as [<-|[<-|[<-|[<-|[<-|[]]]]]]; discriminate.
    + cbn. constructor.
    + cbn. reflexivity.
  - cbn [fn_body f_print].
    change (dchar_trace xs) with (E0 ** dchar_trace xs).
    eapply exec_Sseq_1.
    { change E0 with (E0 ** E0).
      eapply exec_Sseq_1.
      { eapply exec_Sset. eapply PrintVerif.eval_deref0; [apply PTree.gss | exact Htag0]. }
      eapply exec_Sset. eapply eval_Ecast;
        [eapply eval_Etempvar; apply PTree.gss | apply Char_Le.sc_tvalp_tulong]. }
    change (dchar_trace xs) with (E0 ** dchar_trace xs).
    eapply exec_Sseq_1.
    { eapply exec_Sset. eapply eval_Etempvar.
      rewrite !PTree.gso by discriminate. apply PTree.gss. }
    exact Htail.
  - cbn [outcome_result_value fn_return f_print typeof].
    split; [discriminate | reflexivity].
  - reflexivity.
Qed.

Definition dprint_defs : list (ident * globdef (Ctypes.fundef function) type) :=
  (_print, Gfun (Internal f_print)) ::
  (_print_char, Gfun (Internal print_char_default_fn)) ::
  (_printf, Gfun (External (EF_external "printf" printf_int_sig)
                    (tptr tschar :: tint :: nil) tint cc_default)) ::
  (___stringlit_1, Gvar v___stringlit_1) :: nil.

Definition dprint_prog : Clight.program :=
  ltac:(let v := eval vm_compute in
          (Ctypes.make_program nil dprint_defs (map fst dprint_defs) _print) in
        match v with Errors.OK ?p => exact p | _ => fail 1 "dprint_prog did not build" end).

Definition dprint_ge : genv := Clight.globalenv dprint_prog.

Theorem dprint_program_correct: forall m lb xs,
  dlist m lb xs ->
  Clight2.eval_funcall dprint_ge m (Internal f_print)
    [Vptr lb Ptrofs.zero] (dchar_trace xs) m (Vptr lb Ptrofs.zero).
Proof.
  intros m lb xs Hd.
  assert (Hpf: exists bpf, Genv.find_symbol dprint_ge _printf = Some bpf /\
            Genv.find_funct_ptr dprint_ge bpf =
              Some (External (EF_external "printf" printf_int_sig)
                      (tptr tschar :: tint :: nil) tint cc_default))
    by (eexists; split; vm_compute; reflexivity).
  assert (Hpc: exists bpc, Genv.find_symbol dprint_ge _print_char = Some bpc /\
            Genv.find_funct_ptr dprint_ge bpc = Some (Internal print_char_default_fn))
    by (eexists; split; vm_compute; reflexivity).
  assert (Hstr: exists bstr, Genv.find_symbol dprint_ge ___stringlit_1 = Some bstr)
    by (eexists; vm_compute; reflexivity).
  destruct Hpf as [bpf [Hpf_sym Hpf_fun]].
  destruct Hpc as [bpc [Hpc_sym Hpc_fun]].
  destruct Hstr as [bstr Hstr].
  apply (dprint_correct dprint_ge bpf bstr bpc lb m xs
           Hpf_sym Hpf_fun Hstr Hpc_sym Hpc_fun Hd).
Qed.
