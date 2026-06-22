From compcert Require Import Coqlib AST Integers Values Memory Events Globalenvs Smallstep.
From compcert Require Import Asm.

From Stdlib Require Import ZArith Lia.

Set Bullet Behavior "Strict Subproofs".

Definition state := Asm.state.

Definition step (p: program): state -> trace -> state -> Prop :=
  Asm.step (Genv.globalenv p).

Definition pc_of (s: state): val :=
  match s with State rs _ => rs PC end.

Lemma find_instr_neg: forall c k,
    k < 0 ->
    find_instr k c = None.
Proof.
  induction c; simpl; intros; auto.
  destruct zeq; try apply IHc; lia.
Qed.

Lemma find_instr_cons_pos: forall i c k,
    0 <= k -> find_instr (k + 1) (i :: c) = find_instr k c.
Proof.
  intros; simpl.
  destruct zeq; try lia.
  now replace (k + 1 - 1) with k by lia.
Qed.

Lemma label_pos_pointwise: forall lbl c1 c2,
    (forall k, option_map (is_label lbl) (find_instr k c1)
          = option_map (is_label lbl) (find_instr k c2)) ->
    forall pos, label_pos lbl pos c1 = label_pos lbl pos c2.
Proof.
  induction c1 as [| i1 c1]; intros.
  - destruct c2; auto.
    specialize (H 0); inv H.
  - destruct c2 as [| i2 c2]; simpl.
    + specialize (H 0); simpl in H; discriminate.
    + assert (HE: is_label lbl i1 = is_label lbl i2).
      { specialize (H 0); simpl in H; congruence. }
      rewrite HE. destruct (is_label lbl i2).
      * reflexivity.
      * apply IHc1. intro k. destruct (Z_lt_le_dec k 0) as [Hk|Hk].
        -- rewrite (find_instr_neg c1 k Hk), (find_instr_neg c2 k Hk); reflexivity.
        -- specialize (H (k + 1)).
           rewrite (find_instr_cons_pos i1 c1 k Hk),
             (find_instr_cons_pos i2 c2 k Hk) in H.
           exact H.
Qed.

Definition labels_of_instr (i: instruction): list label :=
  match i with
  | Pb lbl => lbl :: nil
  | Pbc _ lbl => lbl :: nil
  | Pcbnz _ _ lbl => lbl :: nil
  | Pcbz _ _ lbl => lbl :: nil
  | Ptbnz _ _ _ lbl => lbl :: nil
  | Ptbz _ _ _ lbl => lbl :: nil
  | Pbtbl _ tbl => tbl
  | _ => nil
  end.

Lemma goto_label_eq: forall (fn1 fn2: function) lbl rs m,
    label_pos lbl 0 (fn_code fn1) = label_pos lbl 0 (fn_code fn2) ->
    goto_label fn1 lbl rs m = goto_label fn2 lbl rs m.
Proof. intros. unfold goto_label. rewrite H. reflexivity. Qed.

Section PatchedSection.
  (** Patched section *)

  Context (p: program).
  Context (b: block).
  Context (lo hi: Z).

  Hypothesis lo_hi: lo < hi.

  Variant relative_location :=
    Outside | Inside | AtStart | AtEnd.

  Variant in_patched_section: relative_location -> state -> Prop :=
    | outside_block: forall rs m b' ofs,
        rs PC = Vptr b' ofs ->
        b' <> b ->
        in_patched_section Outside (State rs m)
    | outside_nonptr: forall rs m,
        (forall b' ofs, rs PC <> Vptr b' ofs) ->
        in_patched_section Outside (State rs m)
    | inside_outside: forall rs m ofs,
        rs PC = Vptr b ofs ->
        (Ptrofs.unsigned ofs < lo \/ hi < Ptrofs.unsigned ofs) ->
        in_patched_section Outside (State rs m)
    | inside_patch: forall rs m ofs,
        rs PC = Vptr b ofs ->
        lo < Ptrofs.unsigned ofs < hi ->
        in_patched_section Inside (State rs m)
    | inside_at_start: forall rs m ofs,
        rs PC = Vptr b ofs ->
        Ptrofs.unsigned ofs = lo ->
        in_patched_section AtStart (State rs m)
    | inside_at_end: forall rs m ofs,
        rs PC = Vptr b ofs ->
        Ptrofs.unsigned ofs = hi ->
        in_patched_section AtEnd (State rs m).

  Lemma in_patched_section_dec: forall s,
    (* {l | unique (fun l => in_patched_section l s) l}. *)
    exists! l, in_patched_section l s.
  Proof using lo_hi.
    intros [rs m].
    destruct (rs PC) as [ | | | | | b' ofs] eqn:EPC;
      try (exists Outside; split;
             [ eapply outside_nonptr; rewrite EPC; congruence
             | intros l' H'; inversion H'; subst;
               try (rewrite EPC in *; congruence) ]).
    destruct (eq_block b' b) as [->|NE].
    2:{ exists Outside; split.
        - eapply outside_block; eauto.
        - intros l' H'; inversion H'; subst;
            rewrite EPC in *; try congruence. }
    destruct (Z.eq_dec (Ptrofs.unsigned ofs) lo) as [E|NEl].
    { exists AtStart; split.
      - eapply inside_at_start; eauto.
      - intros l' H'; inversion H'; subst; rewrite EPC in *;
          try congruence;
          match goal with H: Vptr _ _ = Vptr _ _ |- _ => inversion H; subst end; lia. }
    destruct (Z.eq_dec (Ptrofs.unsigned ofs) hi) as [E|NEh].
    { exists AtEnd; split.
      - eapply inside_at_end; eauto.
      - intros l' H'; inversion H'; subst; rewrite EPC in *;
          try congruence;
          match goal with H: Vptr _ _ = Vptr _ _ |- _ => inversion H; subst end; lia. }
    destruct (Z_lt_le_dec (Ptrofs.unsigned ofs) lo) as [LT|GE].
    { exists Outside; split.
      - eapply inside_outside; eauto.
      - intros l' H'; inversion H'; subst; rewrite EPC in *;
          try congruence;
          match goal with H: Vptr _ _ = Vptr _ _ |- _ => inversion H; subst end; lia. }
    destruct (Z_lt_le_dec hi (Ptrofs.unsigned ofs)) as [GT|LE].
    { exists Outside; split.
      - eapply inside_outside; eauto.
      - intros l' H'; inversion H'; subst; rewrite EPC in *;
          try congruence;
          match goal with H: Vptr _ _ = Vptr _ _ |- _ => inversion H; subst end; lia. }
    { exists Inside; split.
      - eapply inside_patch; eauto; lia.
      - intros l' H'; inversion H'; subst; rewrite EPC in *;
          try congruence;
          match goal with H: Vptr _ _ = Vptr _ _ |- _ => inversion H; subst end; lia. }
  Qed.

  Variant step_within: state -> trace -> state -> Prop :=
    | step_within_cons: forall s1 t s2,
        in_patched_section Inside s1 ->
        step p s1 t s2 ->
        step_within s1 t s2.

  Inductive sem_within: state -> trace -> state -> Prop :=
  | sem_within_refl: forall s,
      sem_within s E0 s
  | sem_within_step: forall s1 t1 s2 t2 s3,
      step_within s1 t1 s2 ->
      sem_within s2 t2 s3 ->
      sem_within s1 (t1 ** t2) s3.

  Variant step_patch: state -> trace -> state -> Prop :=
    | step_patch_cons: forall s1 t1 s2 t2 s3,
        in_patched_section AtStart s1 ->
        step p s1 t1 s2 ->
        sem_within s2 t2 s3 ->
        in_patched_section AtEnd s3 ->
        step_patch s1 (t1 ** t2) s3.

  Lemma step_patch_initial (s1: state) t (s2: state):
    step_patch s1 t s2 ->
    in_patched_section AtStart s1.
  Proof. intros H; destruct H; auto. Qed.

  Lemma step_patch_final (s1: state) t (s2: state):
    step_patch s1 t s2 ->
    in_patched_section AtEnd s2.
  Proof. intros H; destruct H; auto. Qed.

  Variant pstep: state -> trace -> state -> Prop :=
    | pstep_outside: forall s1 t s2,
        in_patched_section Outside s1 ->
        step p s1 t s2 ->
        pstep s1 t s2
    | pstep_inside: forall s1 t s2,
        step_patch s1 t s2 ->
        pstep s1 t s2.

End PatchedSection.

Section Simulation.
  (** Generic simulation *)

  Context (p p': program).
  Context (b: block).
  Context (lo hi: Z).
  Context (R: state -> state -> Prop).

  Hypothesis R_pc:
    forall s s', R s s' -> pc_of s = pc_of s'.

  (* Importantly, the simulation relation must be preserved
     by identical steps. *)
  Hypothesis R_step_outside:
    forall s1 s1' t s2,
      R s1 s1' ->
      in_patched_section b lo hi Outside s1 ->
      step p s1 t s2 ->
      exists s2', step p' s1' t s2' /\ R s2 s2'.

  Hypothesis R_step_patch:
    forall s1 s1' t s2,
      R s1 s1' ->
      step_patch p b lo hi s1 t s2 ->
      exists s2', step_patch p' b lo hi s1' t s2' /\ R s2 s2'.

  Lemma in_patched_section_pc: forall l s s',
      pc_of s = pc_of s' ->
      in_patched_section b lo hi l s ->
      in_patched_section b lo hi l s'.
  Proof.
    intros l [rs m] [rs' m'] HPC HIN. simpl in HPC. inv HIN.
    - eapply outside_block; [ rewrite <- HPC; eassumption | eauto ].
    - eapply outside_nonptr; intros bb ofs; rewrite <- HPC; eauto.
    - eapply inside_outside; [ rewrite <- HPC; eassumption | eauto ].
    - eapply inside_patch; [ rewrite <- HPC; eassumption | eauto ].
    - eapply inside_at_start; [ rewrite <- HPC; eassumption | eauto ].
    - eapply inside_at_end; [ rewrite <- HPC; eassumption | eauto ].
  Qed.

  Theorem psim:
    forall s1 t s2,
      pstep p b lo hi s1 t s2 ->
      forall s1', R s1 s1' ->
             exists s2', pstep p' b lo hi s1' t s2' /\ R s2 s2'.
  Proof.
    intros s1 t s2 STEP s1' HR. inv STEP.
    - destruct (R_step_outside _ _ _ _ HR H H0) as (s2' & ST & HR').
      exists s2'; split; auto.
      apply pstep_outside; auto.
      eapply in_patched_section_pc; [ apply R_pc; exact HR | exact H ].
    - destruct (R_step_patch _ _ _ _ HR H) as (s2' & SP & HR').
      exists s2'; split; auto. apply pstep_inside; auto.
  Qed.

End Simulation.

Section Patch.
  (** Definition of a patch *)

  Context (p p': program).
  Context (b: block).

  Record patch :=
    { base_address: Z;
      length_patched_section: Z;
      patch_length: Z;

      pf: function;
      pf': function;

      f_def: Genv.find_funct_ptr (Genv.globalenv p) b = Some (Internal pf);
      f_def': Genv.find_funct_ptr (Genv.globalenv p') b = Some (Internal pf');

      step_patch_preserved: forall s1 t s2,
        step_patch p b base_address (base_address + length_patched_section) s1 t s2 ->
        step_patch p' b base_address (base_address + length_patched_section) s1 t s2;

      code_preserved: forall (ofs: Z),
        (ofs < base_address \/ base_address + length_patched_section < ofs) ->
        find_instr ofs (fn_code pf) = find_instr ofs (fn_code pf');
    }.

End Patch.

Arguments base_address {_ _ _}.
Arguments length_patched_section {_ _ _}.
Arguments patch_length {_ _ _}.
Arguments pf {_ _ _}.
Arguments pf' {_ _ _}.
Arguments f_def {_ _ _}.
Arguments f_def' {_ _ _}.
Arguments step_patch_preserved {_ _ _}.
Arguments code_preserved {_ _ _}.

Section Rewriter.
  (** Specializing to the case where the relation is equality *)

  Context (p p': program).
  Context (b: block).
  Context (pc: patch p p' b).

  Notation ge := (Genv.globalenv p).
  Notation ge' := (Genv.globalenv p').
  Notation lo := (base_address pc).
  Notation hi := (base_address pc + length_patched_section pc).

  Hypothesis senv_equiv: Senv.equiv ge ge'.
  Hypothesis symbol_low_pres: forall id ofs, symbol_low ge id ofs = symbol_low ge' id ofs.
  Hypothesis symbol_high_pres: forall id ofs, symbol_high ge id ofs = symbol_high ge' id ofs.
  Hypothesis find_funct_ptr_pres: forall b' fd,
      b' <> b ->
      Genv.find_funct_ptr ge b' = Some fd ->
      Genv.find_funct_ptr ge' b' = Some fd.

  Hypothesis outside_labels_preserved: forall ofs i lbl,
      (ofs < lo \/ hi < ofs) ->
      find_instr ofs (fn_code (pf pc)) = Some i ->
      In lbl (labels_of_instr i) ->
      label_pos lbl 0 (fn_code (pf pc)) = label_pos lbl 0 (fn_code (pf' pc)).

  Lemma find_symbol_pres: forall id,
      Genv.find_symbol ge' id = Genv.find_symbol ge id.
  Proof. destruct senv_equiv as [FS _]. exact FS. Qed.

  Lemma symbol_address_pres: forall id ofs,
      Genv.symbol_address ge id ofs = Genv.symbol_address ge' id ofs.
  Proof.
    intros. unfold Genv.symbol_address. rewrite find_symbol_pres. reflexivity.
  Qed.

  Lemma eval_addressing_pres: forall a rs,
      eval_addressing ge a rs = eval_addressing ge' a rs.
  Proof.
    intros. destruct a; cbn [eval_addressing]; auto.
    rewrite symbol_low_pres. reflexivity.
  Qed.

  Lemma exec_load_pres: forall chunk transf a r rs m,
      exec_load ge chunk transf a r rs m = exec_load ge' chunk transf a r rs m.
  Proof.
    intros. unfold exec_load. rewrite eval_addressing_pres. reflexivity.
  Qed.

  Lemma exec_store_pres: forall chunk a v rs m,
      exec_store ge chunk a v rs m = exec_store ge' chunk a v rs m.
  Proof.
    intros. unfold exec_store. rewrite eval_addressing_pres. reflexivity.
  Qed.

  Lemma exec_instr_pres: forall (fn1 fn2: function) i rs m,
      (forall l, In l (labels_of_instr i) ->
            label_pos l 0 (fn_code fn1) = label_pos l 0 (fn_code fn2)) ->
      exec_instr ge fn1 i rs m = exec_instr ge' fn2 i rs m.
  Proof.
    intros fn1 fn2 i rs m HL.
    assert (GL: forall lbl r mm, In lbl (labels_of_instr i) ->
                            goto_label fn1 lbl r mm = goto_label fn2 lbl r mm).
    { intros lbl r mm Hin. apply goto_label_eq. apply HL. exact Hin. }
    destruct i;
      repeat match goal with
        | s : isize |- _ => destruct s
        | s : fsize |- _ => destruct s
        end;
      cbn [exec_instr];
      repeat first
        [ reflexivity
        | (apply GL; cbn [labels_of_instr];
           first [ now (auto with datatypes)
                 | match goal with
                   | H : list_nth_z _ _ = Some _ |- _ => eapply list_nth_z_in; exact H
                   end ])
        | rewrite exec_load_pres
        | rewrite exec_store_pres
        | rewrite symbol_address_pres
        | rewrite symbol_high_pres
        | rewrite symbol_low_pres
        | progress (cbv beta iota)
        | match goal with
          | |- context [eval_testcond ?c ?r] => destruct (eval_testcond c r) as [[]|]
          | |- context [eval_testzero ?s ?v ?mm] => destruct (eval_testzero s v mm) as [[]|]
          | |- context [eval_testbit ?s ?v ?nn] => destruct (eval_testbit s v nn) as [[]|]
          | |- context [list_nth_z ?t ?nn] => destruct (list_nth_z t nn) eqn:?
          | |- context [Pregmap.set (IR X16) Vundef ?rr ?reg] =>
              destruct (Pregmap.set (IR X16) Vundef rr reg)
          end ].
  Qed.

  Variant match_states: state -> state -> Prop :=
    | match_states_intro: forall s, match_states s s.

  Lemma outside_bound: forall rs m ofs,
      in_patched_section b lo hi Outside (State rs m) ->
      rs PC = Vptr b ofs ->
      Ptrofs.unsigned ofs < lo \/ hi < Ptrofs.unsigned ofs.
  Proof.
    intros rs m ofs OUT HPC.
    inversion OUT; subst.
    - exfalso; congruence.
    - exfalso; match goal with Hn : forall _ _, _ <> _ |- _ => eapply Hn; exact HPC end.
    - match goal with
      | Hb : (Ptrofs.unsigned ?o < lo \/ hi < Ptrofs.unsigned ?o) |- _ =>
          replace ofs with o by congruence; exact Hb
      end.
  Qed.

  Lemma step_preserved: forall s t s2,
      in_patched_section b lo hi Outside s ->
      step p s t s2 ->
      step p' s t s2.
  Proof.
    intros s t s2 OUT STEP. unfold step in *. inv STEP.
    - rename b0 into b1, f into f0.
      destruct (eq_block b1 b) as [->|NE].
      + rewrite (f_def pc) in H0; inv H0.
        set (BND := outside_bound rs m ofs OUT H).
        eapply exec_step_internal with (f := pf' pc).
        * exact H.
        * exact (f_def' pc).
        * rewrite <- (code_preserved pc _ BND). exact H1.
        * rewrite <- (exec_instr_pres (pf pc) (pf' pc) i rs m
                       (fun l Hin => outside_labels_preserved (Ptrofs.unsigned ofs) i l BND H1 Hin)).
          exact H2.
      + eapply exec_step_internal with (f := f0).
        * exact H.
        * apply (find_funct_ptr_pres b1 (Internal f0) NE H0).
        * exact H1.
        * rewrite <- (exec_instr_pres f0 f0 i rs m (fun l _ => eq_refl)). exact H2.
    - rename b0 into b1, f into f0.
      destruct (eq_block b1 b) as [->|NE].
      + rewrite (f_def pc) in H0; inv H0.
        set (BND := outside_bound rs m ofs OUT H).
        eapply exec_step_builtin with (f := pf' pc).
        * exact H.
        * exact (f_def' pc).
        * rewrite <- (code_preserved pc _ BND). exact H1.
        * eapply eval_builtin_args_preserved; [ exact find_symbol_pres | exact H2 ].
        * eapply external_call_symbols_preserved; [ exact senv_equiv | exact H3 ].
        * reflexivity.
      + eapply exec_step_builtin with (f := f0).
        * exact H.
        * apply (find_funct_ptr_pres b1 (Internal f0) NE H0).
        * exact H1.
        * eapply eval_builtin_args_preserved; [ exact find_symbol_pres | exact H2 ].
        * eapply external_call_symbols_preserved; [ exact senv_equiv | exact H3 ].
        * reflexivity.
    - rename b0 into b1.
      destruct (eq_block b1 b) as [->|NE].
      + rewrite (f_def pc) in H0; inv H0.
      + eapply exec_step_external.
        * exact H.
        * apply (find_funct_ptr_pres b1 (External ef) NE H0).
        * eapply external_call_symbols_preserved; [ exact senv_equiv | exact H1 ].
        * exact H2.
        * reflexivity.
  Qed.

  Theorem patch_correct_pstep:
    forall s1 t s2,
      pstep p b lo hi s1 t s2 ->
      forall s1',
        match_states s1 s1' ->
        exists s2', pstep p' b lo hi s1' t s2' /\ match_states s2 s2'.
  Proof.
    apply (psim p p' b lo hi match_states).
    - intros s s' HR; inv HR; reflexivity.
    - intros s1 s1' t s2 HR OUT STEP. inv HR.
      exists s2; split; [ eapply step_preserved; eauto | constructor ].
    - intros s1 s1' t s2 HR SP. inv HR.
      exists s2; split; [ apply (step_patch_preserved pc); exact SP | constructor ].
  Qed.

End Rewriter.

Print Assumptions psim.
Print Assumptions patch_correct_pstep.

Lemma label_pos_pres_external:
  forall (p p': program) (b: block) (pc: patch p p' b) (lbl: label),
    (forall ofs: Z,
        base_address pc <= ofs <=
          base_address pc + length_patched_section pc ->
        exists i1 i2: instruction,
          find_instr ofs (fn_code (pf pc)) = Some i1 /\
            find_instr ofs (fn_code (pf' pc)) = Some i2 /\
            is_label lbl i1 = false /\ is_label lbl i2 = false) ->
    label_pos lbl 0 (fn_code (pf pc)) = label_pos lbl 0 (fn_code (pf' pc)).
Proof.
  intros p p' b pc lbl HS.
  apply label_pos_pointwise. intro k. 
  destruct (Z_lt_le_dec k (base_address pc)) as [Hlo|Hlo].
  - rewrite (code_preserved pc k (or_introl Hlo)). reflexivity.
  - destruct (Z_lt_le_dec (base_address pc + length_patched_section pc) k) as [Hhi|Hhi].
    + rewrite (code_preserved pc k (or_intror Hhi)). reflexivity.
    + destruct (HS k (conj Hlo Hhi)) as (i1 & i2 & E1 & E2 & N1 & N2).
      rewrite E1, E2; simpl. rewrite N1, N2. reflexivity.
Qed.
