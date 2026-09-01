From Stdlib Require Import String ZArith List Lia.
Import ListNotations.

From Source Require Import Calculus.
From compcert Require Import Coqlib Maps Integers Values Memory AST Ctypes Cop.
From compcert Require Import Clight ClightBigstep Events Globalenvs Errors.
From Compiler Require Import LowerClight LowerClightCorrect LowerClightWF LowerClightDefault.
From Compiler Require Import LowerClightChar ArrayCopy.

Module S := Calculus.

Open Scope Z_scope.
Open Scope string_scope.

Definition cl (z: Z) : expr := Econst_long (Int64.repr z) tulong.
Definition tptr : type := Tpointer tvalp noattr.

Definition ccuci (reg: S.type_registry)
  (inner_uci: S.typename -> S.cname -> constr_impl)
  (t: S.typename) (c: S.cname) : constr_impl :=
  fun exs =>
    if String.eqb t "List" then
      if String.eqb c "Nil" then
        match exs with
        | [] => p <- gensym tvalp ;;
                ret (Ssequence
                       (Scall (Some p) (Evar _malloc ty_malloc) [cl 16])
                       (Ssequence (Sassign (ArrayCopy.aslot p (cl 0)) (cl 0))
                                  (Sassign (ArrayCopy.aslot p (cl 1)) (cl 0))),
                     Etempvar p tvalp)
        | _ => fail (msg "ccuci: Nil takes no arguments")
        end
      else if String.eqb c "Cons" then
        match exs with
        | [he; te] =>
            tp <- gensym tvalp ;; hp <- gensym tvalp ;; lp <- gensym tulong ;;
            wc <- gensym tulong ;;
            np <- gensym tvalp ;; dp <- gensym tvalp ;; sp <- gensym tvalp ;;
            ix <- gensym tulong ;;
            ret (Ssequence (Sset tp te)
                 (Ssequence (Sset hp he)
                 (Ssequence (Sset lp (ArrayCopy.aslot tp (cl 1)))
                 (Ssequence (Sset wc (Ebinop Omul (cl 2)
                                (Ebinop Oadd (Etempvar lp tulong) (cl 1) tulong) tulong))
                 (Ssequence
                    (Scall (Some np) (Evar _malloc ty_malloc)
                       [Ebinop Omul (cl 16) (Ebinop Oadd (Etempvar lp tulong) (cl 2) tulong) tulong])
                 (Ssequence (Sassign (ArrayCopy.aslot np (cl 0)) (Etempvar hp tvalp))
                 (Ssequence (Sassign (ArrayCopy.aslot np (cl 1))
                              (Ebinop Oadd (Etempvar lp tulong) (cl 1) tulong))
                 (Ssequence (Sset dp (Ebinop Oadd (Etempvar np tptr) (cl 2) tptr))
                 (Ssequence (Sset sp (Etempvar tp tptr))
                 (Ssequence (Sset ix (cl 0))
                            (ArrayCopy.copy_loop dp sp ix wc)))))))))),
                 Etempvar np tvalp)
        | _ => fail (msg "ccuci: Cons expects two arguments")
        end
      else fail (msg "ccuci: unknown List constructor")
    else inner_uci t c exs.

Definition ccuei (reg: S.type_registry)
  (inner_uei: S.typename -> elim_impl)
  (t: S.typename) : elim_impl :=
  fun scrut_e lbrs default_body =>
    if String.eqb t "List" then
      sv  <- gensym tvalp ;;
      lv  <- gensym tulong ;;
      res <- gensym tvalp ;;
      let dflt := Ssequence (fst default_body) (Sset res (snd default_body)) in
      let nil_arm :=
        match find_lbr lbrs "Nil" with
        | Some (_, (sn, en)) => Ssequence sn (Sset res en)
        | None => dflt
        end in
      let cons_arm :=
        match find_lbr lbrs "Cons" with
        | Some ((_, hid) :: (_, tid) :: _, (sc, ec)) =>
            Ssequence (Sset hid (ArrayCopy.aslot sv (cl 0)))
              (Ssequence (Sset tid (Ebinop Oadd (Etempvar sv tptr) (cl 2) tptr))
                 (Ssequence sc (Sset res ec)))
        | _ => dflt
        end in
      ret (Ssequence (Sset sv scrut_e)
             (Ssequence (Sset lv (ArrayCopy.aslot sv (cl 1)))
                (Sifthenelse (Ebinop Oeq (Etempvar lv tulong) (cl 0) tint)
                   nil_arm cons_arm)),
           Etempvar res tvalp)
    else inner_uei t scrut_e lbrs default_body.

Lemma ccuci_fresh: forall reg inner_uci,
    (forall t c exs, trail_fresh (inner_uci t c exs)) ->
    forall t c exs, trail_fresh (ccuci reg inner_uci t c exs).
Proof.
  intros reg inner_uci Hinner t c exs. unfold ccuci.
  destruct (String.eqb t "List"); [|apply Hinner].
  destruct (String.eqb c "Nil").
  - destruct exs; [|apply trail_fresh_fail].
    apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros p. apply trail_fresh_ret.
  - destruct (String.eqb c "Cons"); [|apply trail_fresh_fail].
    destruct exs as [|he [|te [|? ?]]]; try apply trail_fresh_fail.
    repeat (apply trail_fresh_bind; [apply trail_fresh_gensym|]; intros ?).
    apply trail_fresh_ret.
Qed.

Lemma ccuei_fresh: forall reg inner_uei,
    (forall t se lbrs def, trail_fresh (inner_uei t se lbrs def)) ->
    forall t se lbrs def, trail_fresh (ccuei reg inner_uei t se lbrs def).
Proof.
  intros reg inner_uei Hinner t se lbrs def. unfold ccuei.
  destruct (String.eqb t "List"); [|apply Hinner].
  apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros sv.
  apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros lv.
  apply trail_fresh_bind; [apply trail_fresh_gensym|]. intros res.
  apply trail_fresh_ret.
Qed.

Lemma ccuci_typeof: forall reg inner_uci,
    (forall t c exs s re g g', mon_ok (inner_uci t c exs g) (s, re) g' -> typeof re = tvalp) ->
    forall t c exs s re g g', mon_ok (ccuci reg inner_uci t c exs g) (s, re) g' -> typeof re = tvalp.
Proof.
  intros reg inner_uci Hinner t c exs s re g g' Hm. unfold ccuci in Hm.
  destruct (String.eqb t "List"); [|eapply Hinner; exact Hm].
  destruct (String.eqb c "Nil").
  - destruct exs; [|monadInv Hm]. monadInv Hm; monadInv Hm. reflexivity.
  - destruct (String.eqb c "Cons"); [|monadInv Hm].
    destruct exs as [|he [|te [|? ?]]]; try monadInv Hm.
    repeat (apply bind_inv in Hm as [? [? [? Hm]]]).
    apply ret_inv in Hm as [Hm _]. injection Hm as _ Hm. subst re. reflexivity.
Qed.

Lemma ccuei_typeof: forall reg inner_uei,
    (forall t se lbrs def s re g g',
        mon_ok (inner_uei t se lbrs def g) (s, re) g' -> typeof re = tvalp) ->
    forall t se lbrs def s re g g',
      mon_ok (ccuei reg inner_uei t se lbrs def g) (s, re) g' -> typeof re = tvalp.
Proof.
  intros reg inner_uei Hinner t se lbrs def s re g g' Hm. unfold ccuei in Hm.
  destruct (String.eqb t "List"); [|eapply Hinner; exact Hm].
  do 3 (monadInv Hm; monadInv EQ). monadInv Hm. reflexivity.
Qed.

Section ArrayBackend.

  Variable reg: S.type_registry.
  Variable fenv: S.var -> option (ident * nat).
  Variable Phi: S.fundefs.
  Variable ge: genv.
  Hypothesis Hptr64: Archi.ptr64 = true.

  Notation load_result_tvalp := (LowerClightCorrect.load_result_tvalp Hptr64).
  Notation sizeof_tvalp := (LowerClightCorrect.sizeof_tvalp ge Hptr64).
  Notation slot_sem := (LowerClightCorrect.slot_sem ge Hptr64).
  Notation slot_addr := (LowerClightCorrect.slot_addr ge Hptr64).
  Notation sem_cast_tulong_tvalp := (LowerClightCorrect.sem_cast_tulong_tvalp Hptr64).
  Notation store_fields_correct := (LowerClightDefault.store_fields_correct ge Hptr64).
  Hypothesis malloc_link:
    exists b, Genv.find_symbol ge _malloc = Some b /\
      Genv.find_funct ge (Vptr b Ptrofs.zero)
        = Some (Ctypes.External EF_malloc [tulong] tvoidptr cc_default).
  Variable elt: S.typename.
  Hypothesis List_reg:
    S.lookup_type reg "List" = Some [("Nil", []); ("Cons", [elt; "List"])].
  Hypothesis tags_lt: forall t c, (Z.of_nat (tag reg t c) < Int64.modulus)%Z.

  Fixpoint list_elems (v: S.value) : option (list S.value) :=
    match v with
    | S.VConstr t c args =>
        if String.eqb t "List" then
          if String.eqb c "Nil" then match args with [] => Some [] | _ => None end
          else if String.eqb c "Cons" then
            match args with
            | h :: t' :: [] =>
                match list_elems t' with Some es => Some (h :: es) | None => None end
            | _ => None
            end
          else None
        else None
    | _ => None
    end.

  Notation slot_at := (LowerClightDefault.slot_at).

  Variable backend: Type.
  Variable karr: backend.
  Variable vbackend: S.value -> backend.
  Variable wf_extra: (block -> option backend) -> mem -> Prop.
  Hypothesis vbackend_karr: forall c vs, vbackend (S.VConstr "List" c vs) = karr.
  Notation world := (block -> option backend).
  Notation wlekA := (LowerClightCorrect.wlek backend karr).

  Lemma awle_load: forall (W: world) m W' m' b ch ofs w,
      wlekA W m W' m' -> W b = Some karr ->
      Mem.load ch m b ofs = Some w -> Mem.load ch m' b ofs = Some w.
  Proof.
    intros W m W' m' b ch ofs w [_ Hu] Hb Hl.
    eapply Mem.load_unchanged_on; [exact Hu | | exact Hl].
    intros i _. simpl. exact Hb.
  Qed.

  Definition array_inv (W: world) (m: mem) (v: S.value) (x: val): Prop :=
    exists b q es,
      W b = Some karr /\
      list_elems v = Some es /\
      x = Vptr b (Ptrofs.repr q) /\
      (0 <= q)%Z /\
      (q + 16 * (Z.of_nat (Datatypes.length es) + 1) <= Ptrofs.max_unsigned)%Z /\
      Mem.load Mptr m b (q + 16 * Z.of_nat (Datatypes.length es))
        = Some (Vlong (Int64.repr 0)) /\
      (forall k, (k <= Datatypes.length es)%nat ->
         Mem.load Mint64 m b (q + 16 * Z.of_nat k + 8)
         = Some (Vlong (Int64.repr (Z.of_nat (Datatypes.length es - k))))) /\
      (forall j, (0 <= j < 2 * (Z.of_nat (Datatypes.length es) + 1))%Z ->
         exists w, Mem.load Mptr m b (q + 8 * j) = Some w /\ val_casted w tvalp).

  Lemma array_inv_incr: forall (W: world) m v x,
      array_inv W m v x ->
      forall W' m', wlekA W m W' m' -> array_inv W' m' v x.
  Proof.
    intros W m v x (b & q & es & Hown & Hle & -> & Hq0 & Hfit & Hterm & Hlen & Hwds) W' m' Hw.
    assert (Hld: forall ch ofs w0,
               Mem.load ch m b ofs = Some w0 -> Mem.load ch m' b ofs = Some w0)
      by (intros; eapply awle_load; eassumption).
    exists b, q, es.
    split; [destruct Hw as [Hx _]; apply Hx; exact Hown|].
    split; [exact Hle|]. split; [reflexivity|]. split; [exact Hq0|]. split; [exact Hfit|].
    split; [apply Hld; exact Hterm|].
    split; [intros k Hk; apply Hld; apply Hlen; exact Hk|].
    intros j Hj. destruct (Hwds j Hj) as (w0 & Hw0 & Hwc).
    exists w0. split; [apply Hld; exact Hw0 | exact Hwc].
  Qed.

  Variable inner_uci: S.typename -> S.cname -> constr_impl.
  Variable inner_uei: S.typename -> elim_impl.
  Variable inner_inv: world -> mem -> S.value -> val -> Prop.

  Variable uei_top: S.typename -> elim_impl.
  Hypothesis uei_top_list: uei_top "List" = ccuei reg inner_uei "List".
  Hypothesis uei_top_default:
    forall t, t <> "List" -> uei_top t = inner_uei t.

  Variable inv_top: world -> mem -> S.value -> val -> Prop.
  Hypothesis inv_top_list: forall W m c vs x,
      inv_top W m (S.VConstr "List" c vs) x <-> array_inv W m (S.VConstr "List" c vs) x.
  Hypothesis inv_top_default:
    forall W m t c vs x, t <> "List" ->
      inner_inv W m (S.VConstr t c vs) x ->
      inv_top W m (S.VConstr t c vs) x.

  Variable uti: thunk_impl.
  Variable uai: apply_impl.

  Notation grel := (LowerClightCorrect.val_rel reg fenv ge uei_top uai backend vbackend inv_top).
  Notation wleW := (LowerClightCorrect.wle backend).
  Notation wfW := (LowerClightCorrect.wf_world backend wf_extra).

  Hypothesis wf_extra_stable: forall W m W' m',
      wf_extra W m -> wleW W m W' m' -> wf_extra W' m'.

  Lemma wfW_step: forall W m W' m',
      (forall b, W' b <> None -> Plt b (Mem.nextblock m')) ->
      wfW W m -> wleW W m W' m' -> wfW W' m'.
  Proof. intros. eapply LowerClightCorrect.wf_world_step; eassumption. Qed.

  Lemma wfW_blocks: forall W m, wfW W m -> forall b, W b <> None -> Plt b (Mem.nextblock m).
  Proof. intros W m H. eapply LowerClightCorrect.wf_world_blocks; exact H. Qed.
  Notation wpresW := (LowerClightCorrect.wpres reg fenv ge uei_top uai backend vbackend inv_top).

  Inductive caelems (W: world) (m: mem) (b: block): Z -> list S.value -> list val -> Prop :=
  | cae_nil: forall q,
      Mem.load Mptr m b q = Some (Vlong (Int64.repr 0)) ->
      Mem.load Mint64 m b (q + 8) = Some (Vlong (Int64.repr 0)) ->
      caelems W m b q [] []
  | cae_cons: forall q e es x xs,
      Mem.load Mptr m b q = Some x ->
      Mem.load Mint64 m b (q + 8)
        = Some (Vlong (Int64.repr (Z.of_nat (S (Datatypes.length es))))) ->
      grel W m e x ->
      caelems W m b (q + 16) es xs ->
      caelems W m b q (e :: es) (x :: xs).

  Lemma caelems_incr: forall (W: world) m b q es xs,
      caelems W m b q es xs -> W b = Some karr ->
      forall W' m', LowerClightCorrect.wle backend W m W' m' -> caelems W' m' b q es xs.
  Proof.
    induction 1; intros Hbn W' m' Hw;
      pose proof (LowerClightCorrect.wle_wlek backend karr _ _ _ _ Hw) as Hwk.
    - apply cae_nil; eapply awle_load; eassumption.
    - eapply cae_cons.
      + eapply awle_load; eassumption.
      + eapply awle_load; eassumption.
      + eapply LowerClightCorrect.val_rel_incr; eassumption.
      + auto.
  Qed.

  Definition list_at (W: world) (m: mem) (v: S.value) (x: val): Prop :=
    exists b q es xs,
      W b = Some karr /\
      list_elems v = Some es /\
      x = Vptr b (Ptrofs.repr q) /\
      (0 <= q)%Z /\
      (q + 16 * (Z.of_nat (Datatypes.length es) + 1) <= Ptrofs.max_unsigned)%Z /\
      caelems W m b q es xs.

  Lemma list_at_incr: forall (W: world) m v x,
      list_at W m v x ->
      forall W' m', LowerClightCorrect.wle backend W m W' m' -> list_at W' m' v x.
  Proof.
    intros W m v x (b & q & es & xs & Hown & Hle & -> & Hq0 & Hfit & Hae) W' m' Hw.
    exists b, q, es, xs.
    split; [destruct Hw as [Hx _]; apply Hx; exact Hown|].
    split; [exact Hle|]. split; [reflexivity|]. split; [exact Hq0|]. split; [exact Hfit|].
    eapply caelems_incr; [exact Hae | exact Hown | exact Hw].
  Qed.

  Lemma exec_malloc_n: forall le m r se nbytes,
      eval_expr ge empty_env le m se (Vlong (Int64.repr nbytes)) ->
      typeof se = tulong ->
      (0 <= nbytes <= Ptrofs.max_unsigned)%Z ->
      exists b m',
        Clight2.exec_stmt ge empty_env le m
          (Scall (Some r) (Evar _malloc ty_malloc) [se]) E0
          (PTree.set r (Vptr b Ptrofs.zero) le) m' Out_normal /\
        mem_incr m m' /\ Ple (Mem.nextblock m) b /\
        Mem.range_perm m' b 0 nbytes Cur Freeable /\
        Mem.nextblock m' = Pos.succ (Mem.nextblock m) /\
        Mem.unchanged_on (fun b0 _ => b0 <> b) m m' /\
        Plt b (Mem.nextblock m').
  Proof.
    intros le m r se nbytes Hse Hty Hnb.
    destruct malloc_link as [bm [Hsym Hfunct]].
    set (sz := Ptrofs.repr nbytes).
    assert (HVp: Vptrofs sz = Vlong (Int64.repr nbytes)).
    { unfold Vptrofs; rewrite Hptr64. unfold sz, Ptrofs.to_int64.
      rewrite (Ptrofs.unsigned_repr nbytes) by exact Hnb. reflexivity. }
    assert (Hszun: Ptrofs.unsigned sz = nbytes)
      by (unfold sz; apply Ptrofs.unsigned_repr; exact Hnb).
    destruct (Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned sz)) as [m1 b] eqn:Halloc.
    assert (Hva: Mem.valid_access m1 Mptr b (- size_chunk Mptr) Writable).
    { eapply Mem.valid_access_implies;
        [ eapply Mem.valid_access_alloc_same;
            [ exact Halloc | lia
            | pose proof (Ptrofs.unsigned_range sz); lia
            | apply Z.divide_opp_r; apply align_size_chunk_divides ]
        | constructor ]. }
    destruct (Mem.valid_access_store m1 Mptr b (- size_chunk Mptr) (Vptrofs sz) Hva) as [m2 Hstore].
    pose proof (Mem.alloc_result _ _ _ _ _ Halloc) as Hbr.
    exists b, m2. split; [|split;[|split;[|split;[|split;[|split]]]]].
    - eapply exec_Scall with (vres := Vptr b Ptrofs.zero).
      + reflexivity.
      + eapply eval_Elvalue;
          [ apply eval_Evar_global; [apply PTree.gempty | exact Hsym]
          | apply deref_loc_reference; reflexivity ].
      + eapply eval_Econs; [ exact Hse | rewrite Hty; simpl; reflexivity | apply eval_Enil ].
      + exact Hfunct.
      + reflexivity.
      + eapply eval_funcall_external. rewrite <- HVp.
        eapply extcall_malloc_sem_intro; [exact Halloc | exact Hstore].
    - apply (LowerClightCorrect.mem_incr_store_fresh Mptr m1 b (- size_chunk Mptr) (Vptrofs sz) m2 m).
      + eapply LowerClightCorrect.mem_incr_alloc; exact Halloc.
      + rewrite Hbr; apply Ple_refl.
      + exact Hstore.
    - rewrite Hbr; apply Ple_refl.
    - intros ofs Hofs. eapply Mem.perm_store_1; [exact Hstore|].
      eapply Mem.perm_alloc_2; [exact Halloc|]. rewrite Hszun.
      pose proof (size_chunk_pos Mptr). lia.
    - erewrite Mem.nextblock_store by exact Hstore.
      erewrite Mem.nextblock_alloc by exact Halloc. reflexivity.
    - eapply Mem.unchanged_on_trans.
      + eapply Mem.alloc_unchanged_on; exact Halloc.
      + eapply Mem.store_unchanged_on; [exact Hstore|].
        intros i _ Hc. apply Hc. reflexivity.
    - erewrite Mem.nextblock_store by exact Hstore.
      eapply Mem.valid_new_block; exact Halloc.
  Qed.

  Lemma aexec_seq: forall le m s1 le1 m1 s2 le2 m2 out,
      Clight2.exec_stmt ge empty_env le m s1 E0 le1 m1 Out_normal ->
      Clight2.exec_stmt ge empty_env le1 m1 s2 E0 le2 m2 out ->
      Clight2.exec_stmt ge empty_env le m (Ssequence s1 s2) E0 le2 m2 out.
  Proof.
    intros. replace E0 with (E0 ** E0) by reflexivity. eapply exec_Sseq_1; eauto.
  Qed.

  Lemma asem_add: forall (mm: mem) a b,
      sem_binary_operation ge Oadd (Vlong a) tulong (Vlong b) tulong mm
      = Some (Vlong (Int64.add a b)).
  Proof. intros; reflexivity. Qed.

  Lemma asem_mul: forall (mm: mem) a b,
      sem_binary_operation ge Omul (Vlong a) tulong (Vlong b) tulong mm
      = Some (Vlong (Int64.mul a b)).
  Proof. intros; reflexivity. Qed.

  Lemma sem_add_repr: forall (mm: mem) a b,
      sem_binary_operation ge Oadd (Vlong (Int64.repr a)) tulong (Vlong (Int64.repr b)) tulong mm
      = Some (Vlong (Int64.repr (a + b))).
  Proof.
    intros mm a b.
    change (Some (Vlong (Int64.add (Int64.repr a) (Int64.repr b)))
            = Some (Vlong (Int64.repr (a + b)))).
    rewrite add_repr64. reflexivity.
  Qed.

  Lemma sem_mul_repr: forall (mm: mem) a b,
      sem_binary_operation ge Omul (Vlong (Int64.repr a)) tulong (Vlong (Int64.repr b)) tulong mm
      = Some (Vlong (Int64.repr (a * b))).
  Proof.
    intros mm a b.
    change (Some (Vlong (Int64.mul (Int64.repr a) (Int64.repr b)))
            = Some (Vlong (Int64.repr (a * b)))).
    rewrite mul_repr64. reflexivity.
  Qed.

  Lemma eval_ptr_add: forall le m p b ob n,
      le ! p = Some (Vptr b ob) ->
      (0 <= n <= Int64.max_unsigned)%Z ->
      eval_expr ge empty_env le m (Ebinop Oadd (Etempvar p tptr) (cl n) tptr)
                (Vptr b (Ptrofs.add ob (Ptrofs.repr (8 * n)))).
  Proof.
    intros le m p b ob n Hp Hn.
    eapply eval_Ebinop.
    - apply eval_Etempvar; exact Hp.
    - unfold cl; apply eval_Econst_long.
    - apply (ArrayCopy.sem_add_tvalp_repr ge Hptr64). exact Hn.
  Qed.

  Lemma aload_slot: forall le m p b ob n v,
      le ! p = Some (Vptr b ob) ->
      (0 <= n <= Int64.max_unsigned)%Z ->
      Mem.load Mptr m b (Ptrofs.unsigned (Ptrofs.add ob (Ptrofs.repr (8 * n)))) = Some v ->
      eval_expr ge empty_env le m (ArrayCopy.aslot p (cl n)) v.
  Proof.
    intros le m p b ob n v Hp Hn Hload.
    eapply eval_Elvalue.
    - apply (aslot_addr ge Hptr64 p (cl n) b ob n le m Hp
              ltac:(unfold cl; apply eval_Econst_long) ltac:(reflexivity) Hn).
    - eapply deref_loc_value; [reflexivity|]. unfold Mem.loadv. exact Hload.
  Qed.

  Lemma store_slot: forall le m p b k ve vv,
      le ! p = Some (Vptr b Ptrofs.zero) ->
      eval_expr ge empty_env le m ve vv ->
      sem_cast vv (typeof ve) tvalp m = Some vv ->
      val_casted vv tvalp ->
      (0 <= k)%Z ->
      (8 * k + 8 <= Ptrofs.max_unsigned)%Z ->
      Mem.valid_access m Mptr b (8 * k) Writable ->
      exists m',
        Clight2.exec_stmt ge empty_env le m (Sassign (ArrayCopy.aslot p (cl k)) ve) E0 le m' Out_normal /\
        Mem.load Mptr m' b (8 * k) = Some vv /\
        (forall ch bb o, bb <> b \/ (o + size_chunk ch <= 8 * k)%Z \/ (8 * k + 8 <= o)%Z ->
            Mem.load ch m' bb o = Mem.load ch m bb o) /\
        (forall bb o0 kk pp, Mem.perm m bb o0 kk pp -> Mem.perm m' bb o0 kk pp) /\
        Mem.nextblock m' = Mem.nextblock m /\
        Mem.unchanged_on (fun b0 _ => b0 <> b) m m'.
  Proof.
    intros le m p b k ve vv Hp Hve Hcast Hvc Hk0 Hkb Hva.
    assert (HPM: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIM: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (Hsz: size_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    assert (Hk: (0 <= k <= Int64.max_unsigned)%Z) by lia.
    destruct (Mem.valid_access_store m Mptr b (8*k) vv Hva) as [m' Hstore].
    exists m'. split; [|split;[|split;[|split;[|split]]]].
    - eapply exec_Sassign.
      + apply (aslot_addr ge Hptr64 p (cl k) b Ptrofs.zero k le m Hp
                ltac:(unfold cl; apply eval_Econst_long) ltac:(reflexivity) Hk).
      + exact Hve.
      + exact Hcast.
      + eapply assign_loc_value; [reflexivity|].
        unfold Mem.storev. rewrite Ptrofs.add_zero_l, (Ptrofs.unsigned_repr (8*k)) by lia.
        exact Hstore.
    - rewrite (Mem.load_store_same _ _ _ _ _ _ Hstore). f_equal.
      exact (ArrayCopy.load_result_tvalp Hptr64 vv Hvc).
    - intros ch bb o Ho. eapply Mem.load_store_other; [exact Hstore|].
      rewrite Hsz. destruct Ho as [Hb|[Hlo|Hhi]];
        [left; exact Hb | right; left; lia | right; right; lia].
    - intros bb o0 kk pp Hperm. eapply Mem.perm_store_1; [exact Hstore | exact Hperm].
    - eapply Mem.nextblock_store; exact Hstore.
    - eapply Mem.store_unchanged_on; [exact Hstore|].
      intros i _ Hc. apply Hc. reflexivity.
  Qed.

  Lemma list_ctor: forall c at0,
      S.has_constructor reg "List" c at0 ->
      (c = "Nil" /\ at0 = []) \/ (c = "Cons" /\ at0 = [elt; "List"]).
  Proof.
    intros c at0 [cs [Hlk Hin]]. rewrite List_reg in Hlk. injection Hlk as Hcs; subst cs.
    simpl in Hin. destruct Hin as [E|[E|F]]; [| |contradiction].
    - injection E as Et Eat. left; split; symmetry; assumption.
    - injection E as Et Eat. right; split; symmetry; assumption.
  Qed.

  Lemma caelems_len: forall W m b q es xs,
      caelems W m b q es xs ->
      forall i, (i <= Datatypes.length es)%nat ->
      Mem.load Mint64 m b (q + 16 * Z.of_nat i + 8)
        = Some (Vlong (Int64.repr (Z.of_nat (Datatypes.length es - i)))).
  Proof.
    intros W m b q es xs Hae.
    induction Hae as [q0 Hd Hl | q0 e es0 x xs0 Hld Hln Har Hae IH]; intros i Hi.
    - simpl in Hi. assert (i = 0)%nat by lia; subst i.
      replace (q0 + 16 * Z.of_nat 0 + 8)%Z with (q0 + 8)%Z by lia. exact Hl.
    - destruct i as [|i'].
      + replace (q0 + 16 * Z.of_nat 0 + 8)%Z with (q0 + 8)%Z by lia. exact Hln.
      + replace (q0 + 16 * Z.of_nat (S i') + 8)%Z with (q0 + 16 + 16 * Z.of_nat i' + 8)%Z
          by (rewrite Nat2Z.inj_succ; lia).
        simpl in Hi |- *. apply IH. lia.
  Qed.

  Lemma caelems_shift: forall (W: world) es xs m (W': world) m' tb nb tq nq,
      caelems W m tb tq es xs ->
      LowerClightCorrect.wle backend W m W' m' ->
      (forall i, (i <= Datatypes.length es)%nat ->
          Mem.load Mptr m' nb (nq + 16 * Z.of_nat i) = Mem.load Mptr m tb (tq + 16 * Z.of_nat i)) ->
      (forall i, (i <= Datatypes.length es)%nat ->
          Mem.load Mint64 m' nb (nq + 16 * Z.of_nat i + 8)
          = Mem.load Mint64 m tb (tq + 16 * Z.of_nat i + 8)) ->
      caelems W' m' nb nq es xs.
  Proof.
    induction es as [|e es IH]; intros xs m W' m' tb nb tq nq Hae Hincr Hd Hl.
    - inversion Hae; subst. apply cae_nil.
      + replace nq with (nq + 16 * Z.of_nat 0)%Z by lia.
        rewrite (Hd 0%nat ltac:(simpl; lia)).
        replace (tq + 16 * Z.of_nat 0)%Z with tq by lia.
        match goal with H: Mem.load Mptr m tb tq = _ |- _ => exact H end.
      + replace (nq + 8)%Z with (nq + 16 * Z.of_nat 0 + 8)%Z by lia.
        rewrite (Hl 0%nat ltac:(simpl; lia)).
        replace (tq + 16 * Z.of_nat 0 + 8)%Z with (tq + 8)%Z by lia.
        match goal with H: Mem.load Mint64 m tb (tq + 8) = _ |- _ => exact H end.
    - inversion Hae as [|q0 e0 es0 x0 xs0 Hld Hln Har Hae']; subst.
      eapply cae_cons.
      + replace nq with (nq + 16 * Z.of_nat 0)%Z by lia.
        rewrite (Hd 0%nat ltac:(simpl; lia)).
        replace (tq + 16 * Z.of_nat 0)%Z with tq by lia. exact Hld.
      + replace (nq + 8)%Z with (nq + 16 * Z.of_nat 0 + 8)%Z by lia.
        rewrite (Hl 0%nat ltac:(simpl; lia)).
        replace (tq + 16 * Z.of_nat 0 + 8)%Z with (tq + 8)%Z by lia. exact Hln.
      + eapply LowerClightCorrect.val_rel_incr; [exact Har | exact Hincr].
      + eapply (IH xs0 m W' m' tb nb (tq + 16)%Z (nq + 16)%Z Hae' Hincr).
        * intros i Hi.
          replace (nq + 16 + 16 * Z.of_nat i)%Z with (nq + 16 * Z.of_nat (S i))%Z
            by (rewrite Nat2Z.inj_succ; lia).
          replace (tq + 16 + 16 * Z.of_nat i)%Z with (tq + 16 * Z.of_nat (S i))%Z
            by (rewrite Nat2Z.inj_succ; lia).
          apply Hd. simpl; lia.
        * intros i Hi.
          replace (nq + 16 + 16 * Z.of_nat i + 8)%Z with (nq + 16 * Z.of_nat (S i) + 8)%Z
            by (rewrite Nat2Z.inj_succ; lia).
          replace (tq + 16 + 16 * Z.of_nat i + 8)%Z with (tq + 16 * Z.of_nat (S i) + 8)%Z
            by (rewrite Nat2Z.inj_succ; lia).
          apply Hl. simpl; lia.
  Qed.

  Lemma caelems_words: forall W m b q es xs,
      caelems W m b q es xs ->
      forall j, (0 <= j < 2 * (Z.of_nat (Datatypes.length es) + 1))%Z ->
      exists v, Mem.load Mptr m b (q + 8 * j) = Some v /\ val_casted v tvalp.
  Proof.
    assert (HMint: Mptr = Mint64) by (unfold Mptr; rewrite Hptr64; reflexivity).
    intros W m b q es xs Hae.
    induction Hae as [q0 Hd Hl | q0 e es0 x xs0 Hd Hln Har Hae IH]; intros j Hj.
    - simpl in Hj.
      assert (Hj01: (j = 0 \/ j = 1)%Z) by lia; destruct Hj01 as [ -> | -> ].
      + exists (Vlong (Int64.repr 0)). replace (q0 + 8 * 0)%Z with q0 by lia.
        split; [exact Hd | apply val_casted_long_ptr; exact Hptr64].
      + exists (Vlong (Int64.repr 0)). replace (q0 + 8 * 1)%Z with (q0 + 8)%Z by lia.
        rewrite HMint. split; [exact Hl | apply val_casted_long_ptr; exact Hptr64].
    - destruct (Z.lt_ge_cases j 2) as [Hj2|Hj2].
      + assert (Hj01: (j = 0 \/ j = 1)%Z) by lia; destruct Hj01 as [ -> | -> ].
        * exists x. replace (q0 + 8 * 0)%Z with q0 by lia.
          split; [exact Hd | eapply LowerClightCorrect.val_rel_casted; exact Har].
        * exists (Vlong (Int64.repr (Z.of_nat (S (Datatypes.length es0))))).
          replace (q0 + 8 * 1)%Z with (q0 + 8)%Z by lia. rewrite HMint.
          split; [exact Hln | apply val_casted_long_ptr; exact Hptr64].
      + destruct (IH (j - 2)%Z
          ltac:(change (Datatypes.length (e :: es0)) with (S (Datatypes.length es0)) in Hj;
                rewrite Nat2Z.inj_succ in Hj; lia))
          as [v [Hlv Hvc]].
        exists v. replace (q0 + 8 * j)%Z with (q0 + 16 + 8 * (j - 2))%Z by lia.
        split; [exact Hlv | exact Hvc].
  Qed.

  Lemma caelems_term: forall W m b q es xs,
      caelems W m b q es xs ->
      Mem.load Mptr m b (q + 16 * Z.of_nat (Datatypes.length es)) = Some (Vlong (Int64.repr 0)).
  Proof.
    induction 1 as [q0 Hd Hl | q0 e es0 x xs0 Hd Hln Har Hae IH].
    - replace (q0 + 16 * Z.of_nat (Datatypes.length (@nil S.value)))%Z with q0
        by (simpl; lia). exact Hd.
    - replace (q0 + 16 * Z.of_nat (Datatypes.length (e :: es0)))%Z
        with (q0 + 16 + 16 * Z.of_nat (Datatypes.length es0))%Z
        by (change (Datatypes.length (e :: es0)) with (S (Datatypes.length es0));
            rewrite Nat2Z.inj_succ; lia).
      exact IH.
  Qed.

  Lemma list_elems_inv: forall v es,
      list_elems v = Some es ->
      (v = S.VConstr "List" "Nil" [] /\ es = []) \/
      (exists h t es', v = S.VConstr "List" "Cons" [h; t] /\ es = h :: es' /\
                       list_elems t = Some es').
  Proof.
    intros v es H. destruct v as [t c args|]; simpl in H; [|discriminate].
    destruct (String.eqb t "List") eqn:Et; [|discriminate].
    apply String.eqb_eq in Et; subst t.
    destruct (String.eqb c "Nil") eqn:Ec.
    - apply String.eqb_eq in Ec; subst c.
      destruct args as [|a args']; [|discriminate].
      injection H as H; subst es. left; split; reflexivity.
    - destruct (String.eqb c "Cons") eqn:Ec2; [|discriminate].
      apply String.eqb_eq in Ec2; subst c.
      destruct args as [|h [|t' [|? ?]]]; try discriminate.
      destruct (list_elems t') as [es'|] eqn:Et'; [|discriminate].
      injection H as H; subst es.
      right. exists h, t', es'.
      split; [reflexivity | split; [reflexivity | exact Et']].
  Qed.

  Lemma list_at_array_inv: forall W m v x,
      list_at W m v x -> array_inv W m v x.
  Proof.
    intros W m v x (b & q & es & xs & Hown & Hle & -> & Hq0 & Hfit & Hae).
    exists b, q, es.
    split; [exact Hown|].
    split; [exact Hle|]. split; [reflexivity|]. split; [exact Hq0|]. split; [exact Hfit|].
    split; [exact (caelems_term W m b q es xs Hae)|].
    split.
    - intros k Hk. exact (caelems_len W m b q es xs Hae k Hk).
    - intros j Hj. exact (caelems_words W m b q es xs Hae j Hj).
  Qed.

  Definition array_alloc_ok (t: S.typename) (c: S.cname) (vs: list S.value) : Prop :=
    forall es, list_elems (S.VConstr t c vs) = Some es ->
      (16 * (Z.of_nat (Datatypes.length es) + 1) + 16 <= Ptrofs.max_unsigned)%Z.

  Lemma uci_nil_correct:
    forall (W: world) g s re g' le m,
      mon_ok (ccuci reg inner_uci "List" "Nil" [] g) (s, re) g' ->
      wfW W m ->
      exists le' (W': world) m' x,
        Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
        LowerClightCorrect.wle backend W m W' m' /\
        wfW W' m' /\
        eval_expr ge empty_env le' m' re x /\
        list_at W' m' (S.VConstr "List" "Nil" []) x /\
        Ple (gen_next g) (gen_next g') /\
        (forall j, Plt j (gen_next g) -> le' ! j = le ! j) /\
        (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros W g s re g' le m Hmon Hwfw.
    pose proof (wfW_blocks W m Hwfw) as Hwf0.
    assert (HPM: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIM: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HMint: Mptr = Mint64) by (unfold Mptr; rewrite Hptr64; reflexivity).
    assert (Hsz: size_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    unfold ccuci in Hmon.
    apply bind_inv in Hmon as [p [g1 [Hgen Hret]]].
    apply gensym_inv in Hgen as [Hp Hg1]; subst p g1.
    apply ret_inv in Hret as [Hsre Hg']. injection Hsre as Hs Hre; subst s re g'.
    destruct (exec_malloc_n le m (gen_next g) (cl 16) 16)
      as [nb [m1 [Hmal [Hincr1 [Hple1 [Hperm1 [Hnb1 [Hunmal Hnbv]]]]]]]];
      [ unfold cl; apply eval_Econst_long | reflexivity | lia |].
    set (le1 := PTree.set (gen_next g) (Vptr nb Ptrofs.zero) le) in *.
    assert (Hp1: le1 ! (gen_next g) = Some (Vptr nb Ptrofs.zero)) by apply PTree.gss.
    assert (Hva0: Mem.valid_access m1 Mptr nb (8 * 0) Writable).
    { split; [|rewrite HMint; simpl; apply Z.divide_0_r].
      intros ofs Hofs. eapply Mem.perm_implies; [apply Hperm1|constructor].
      rewrite HMint in Hofs; simpl in Hofs. lia. }
    destruct (store_slot le1 m1 (gen_next g) nb 0 (cl 0) (Vlong (Int64.repr 0)) Hp1
                ltac:(unfold cl; apply eval_Econst_long)
                ltac:(unfold cl, sem_cast, tvalp, tulong; simpl; rewrite Hptr64; reflexivity)
                ltac:(apply val_casted_long_ptr; exact Hptr64) ltac:(lia) ltac:(lia) Hva0)
      as [m2 [Hst0 [Hld0 [Hpres0 [Hperm0 [Hnb2 Hun0]]]]]].
    assert (Hva1: Mem.valid_access m2 Mptr nb (8 * 1) Writable).
    { split; [|rewrite HMint; simpl; exists 1%Z; lia].
      intros ofs Hofs. apply Hperm0. eapply Mem.perm_implies; [apply Hperm1|constructor].
      rewrite HMint in Hofs; simpl in Hofs. lia. }
    destruct (store_slot le1 m2 (gen_next g) nb 1 (cl 0) (Vlong (Int64.repr 0)) Hp1
                ltac:(unfold cl; apply eval_Econst_long)
                ltac:(unfold cl, sem_cast, tvalp, tulong; simpl; rewrite Hptr64; reflexivity)
                ltac:(apply val_casted_long_ptr; exact Hptr64) ltac:(lia) ltac:(lia) Hva1)
      as [m3 [Hst1 [Hld1 [Hpres1 [Hperm1' [Hnb3 Hun1]]]]]].
    replace (8 * 0)%Z with 0%Z in Hld0 by lia.
    replace (8 * 1)%Z with 8%Z in Hld1 by lia.
    assert (HWnb: W nb = None).
    { destruct (W nb) eqn:E; [|reflexivity].
      exfalso. pose proof (Hwf0 nb ltac:(congruence)) as Hlt.
      unfold Plt, Ple in *. lia. }
    set (W' := fun b' => if eq_block b' nb then Some karr else W b') in *.
    assert (Hwext: wext W W').
    { intros b0 k0 Hb0. unfold W'. destruct (eq_block b0 nb); [congruence|exact Hb0]. }
    assert (Hun: Mem.unchanged_on (fun b0 _ => W b0 <> None) m m3).
    { eapply Mem.unchanged_on_implies with (P := fun b0 _ => b0 <> nb).
      - eapply Mem.unchanged_on_trans; [exact Hunmal|].
        eapply Mem.unchanged_on_trans; [exact Hun0 | exact Hun1].
      - intros b0 ofs Hb0 _. congruence. }
    exists le1, W', m3, (Vptr nb Ptrofs.zero).
    split; [eapply aexec_seq; [exact Hmal | eapply aexec_seq; [exact Hst0 | exact Hst1]]|].
    split; [split; [exact Hwext | exact Hun]|].
    split.
    { eapply wfW_step; [| exact Hwfw | split; [exact Hwext | exact Hun] ].
      intros b0 Hb0. unfold W' in Hb0. destruct (eq_block b0 nb).
      - subst b0. rewrite Hnb3, Hnb2. exact Hnbv.
      - pose proof (Hwf0 b0 Hb0) as Hlt.
        pose proof (Mem.unchanged_on_nextblock _ _ _ Hun) as Hn.
        unfold Plt, Ple in *. lia. }
    split; [apply eval_Etempvar; exact Hp1|].
    split.
    { exists nb, 0%Z, (@nil S.value), (@nil val).
      split; [unfold W'; destruct (eq_block nb nb); congruence|].
      split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [simpl; lia|].
      apply cae_nil.
      - replace (0 + 0)%Z with 0%Z by lia.
        erewrite Hpres1; [exact Hld0 | right; left; rewrite Hsz; simpl; lia].
      - rewrite <- HMint. replace (0 + 8)%Z with 8%Z by lia. exact Hld1. }
    split; [apply Ple_succ|].
    split; [intros j Hj; unfold le1; rewrite PTree.gso; [reflexivity | unfold Plt in Hj; lia]|].
    exists (gen_next g). split; [reflexivity | apply Plt_succ].
  Qed.

  Lemma uci_cons_correct:
    forall (W: world) he te hv tv hx tx g s re g' le m,
      mon_ok (ccuci reg inner_uci "List" "Cons" [he; te] g) (s, re) g' ->
      typeof he = tvalp ->
      (forall le2 m2, (forall j, Plt j (gen_next g) -> le2 ! j = le ! j) -> mem_incr m m2 ->
          eval_expr ge empty_env le2 m2 he hx) ->
      typeof te = tvalp ->
      (forall le2 m2, (forall j, Plt j (gen_next g) -> le2 ! j = le ! j) -> mem_incr m m2 ->
          eval_expr ge empty_env le2 m2 te tx) ->
      grel W m hv hx ->
      list_at W m tv tx ->
      S.value_has_type hv elt ->
      S.value_has_type tv "List" ->
      array_alloc_ok "List" "Cons" [hv; tv] ->
      wfW W m ->
      exists le' (W': world) m' x,
        Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
        LowerClightCorrect.wle backend W m W' m' /\
        wfW W' m' /\
        eval_expr ge empty_env le' m' re x /\
        list_at W' m' (S.VConstr "List" "Cons" [hv; tv]) x /\
        Ple (gen_next g) (gen_next g') /\
        (forall j, Plt j (gen_next g) -> le' ! j = le ! j) /\
        (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros W he te hv tv hx tx g s re g' le m Hmon Htyhe Hhe Htyte Hte Hhvr Htvr Hhvt Htvt Halloc Hwfw.
    pose proof (wfW_blocks W m Hwfw) as Hwf0.
    assert (HPM: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIM: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HMint: Mptr = Mint64) by (unfold Mptr; rewrite Hptr64; reflexivity).
    assert (Hszc: size_chunk Mptr = 8%Z) by (unfold Mptr; rewrite Hptr64; reflexivity).
    destruct Htvr as (tb & tq & es_t & xs_t & Hownt & Hlit & Htx & Htq0 & Htfit & Haetb).
    rewrite Htx in *.
    assert (Hhxcast: val_casted hx tvalp)
      by (eapply LowerClightCorrect.val_rel_casted; exact Hhvr).
    set (Lt := Datatypes.length es_t) in *.
    assert (Hes: list_elems (S.VConstr "List" "Cons" [hv; tv]) = Some (hv :: es_t))
      by (simpl; rewrite Hlit; reflexivity).
    pose proof (Halloc (hv :: es_t) Hes) as Hbound.
    change (Datatypes.length (hv :: es_t)) with (S (Datatypes.length es_t)) in Hbound.
    rewrite Nat2Z.inj_succ in Hbound. fold Lt in Hbound.
    set (L := Z.of_nat Lt) in *.
    assert (HL0: (0 <= L)%Z) by (apply Nat2Z.is_nonneg).
    assert (HLb: (16 * L + 48 <= Ptrofs.max_unsigned)%Z) by lia.
    fold Lt in Htfit; fold L in Htfit.
    assert (Hlen0: Mem.load Mptr m tb (tq + 8) = Some (Vlong (Int64.repr L))).
    { rewrite HMint. pose proof (caelems_len W m tb tq es_t xs_t Haetb 0%nat ltac:(lia)) as Hl0.
      replace (tq + 16 * Z.of_nat 0 + 8)%Z with (tq + 8)%Z in Hl0 by lia.
      fold Lt in Hl0. rewrite Nat.sub_0_r in Hl0. fold L in Hl0. exact Hl0. }
    unfold ccuci in Hmon.
    apply bind_inv in Hmon as [tp [g1 [Etp Hmon]]].
    apply bind_inv in Hmon as [hp [g2 [Ehp Hmon]]].
    apply bind_inv in Hmon as [lp [g3 [Elp Hmon]]].
    apply bind_inv in Hmon as [wc [g4 [Ewc Hmon]]].
    apply bind_inv in Hmon as [np [g5 [Enp Hmon]]].
    apply bind_inv in Hmon as [dp [g6 [Edp Hmon]]].
    apply bind_inv in Hmon as [sp [g7 [Esp Hmon]]].
    apply bind_inv in Hmon as [ix [g8 [Eix Hmon]]].
    apply ret_inv in Hmon as [Hsre Hg'].
    apply gensym_inv in Etp as [Etpv Eg1].
    apply gensym_inv in Ehp as [Ehpv Eg2].
    apply gensym_inv in Elp as [Elpv Eg3].
    apply gensym_inv in Ewc as [Ewcv Eg4].
    apply gensym_inv in Enp as [Enpv Eg5].
    apply gensym_inv in Edp as [Edpv Eg6].
    apply gensym_inv in Esp as [Espv Eg7].
    apply gensym_inv in Eix as [Eixv Eg8].
    subst g1 g2 g3 g4 g5 g6 g7 g8.
    rewrite ?gen_next_mk in Ehpv, Elpv, Ewcv, Enpv, Edpv, Espv, Eixv, Hg'.
    injection Hsre as Hs Hre. subst s re.
    assert (Hord: Ple (gen_next g) tp /\ Plt tp hp /\ Plt hp lp /\ Plt lp wc /\ Plt wc np /\
                  Plt np dp /\ Plt dp sp /\ Plt sp ix /\ Plt ix (gen_next g')).
    { subst tp hp lp wc np dp sp ix. rewrite Hg'. rewrite ?gen_next_mk.
      unfold Plt, Ple; repeat split; lia. }
    destruct Hord as (Og & Othp & Ohlp & Olwc & Ownp & Ondp & Odsp & Ospix & Oixg').
    assert (Htbnb: forall nb, Ple (Mem.nextblock m) nb -> tb <> nb).
    { intros nb0 Hnb0 Heq; subst nb0.
      pose proof (caelems_len W m tb tq es_t xs_t Haetb 0%nat ltac:(lia)) as Hl0.
      apply Mem.load_valid_access in Hl0. destruct Hl0 as [Hr _].
      specialize (Hr (tq + 16 * Z.of_nat 0 + 8)%Z ltac:(simpl; lia)).
      apply Mem.perm_valid_block in Hr. unfold Mem.valid_block, Plt, Ple in *. lia. }
    set (le1 := PTree.set tp (Vptr tb (Ptrofs.repr tq)) le) in *.
    set (le2 := PTree.set hp hx le1) in *.
    set (le3 := PTree.set lp (Vlong (Int64.repr L)) le2) in *.
    set (le4 := PTree.set wc (Vlong (Int64.repr (2 * (L + 1)))) le3) in *.
    assert (Hle1tp: le1 ! tp = Some (Vptr tb (Ptrofs.repr tq))) by apply PTree.gss.
    assert (Hle3lp: le3 ! lp = Some (Vlong (Int64.repr L))) by apply PTree.gss.
    assert (Hle4lp: le4 ! lp = Some (Vlong (Int64.repr L))).
    { unfold le4. rewrite PTree.gso by (unfold Plt, Ple in *; lia). exact Hle3lp. }
    assert (Hmalloc_eval: eval_expr ge empty_env le4 m
              (Ebinop Omul (cl 16) (Ebinop Oadd (Etempvar lp tulong) (cl 2) tulong) tulong)
              (Vlong (Int64.repr (16 * (L + 2))))).
    { eapply eval_Ebinop.
      - unfold cl; apply eval_Econst_long.
      - eapply eval_Ebinop;
          [ apply eval_Etempvar; exact Hle4lp
          | unfold cl; apply eval_Econst_long
          | apply sem_add_repr ].
      - apply sem_mul_repr. }
    destruct (exec_malloc_n le4 m np
                (Ebinop Omul (cl 16) (Ebinop Oadd (Etempvar lp tulong) (cl 2) tulong) tulong)
                (16 * (L + 2)))
      as [nb [m1 [Hmal [Hincr1 [Hplenb [Hperm1 [Hnb1 [Hunmal Hnbv]]]]]]]];
      [ exact Hmalloc_eval | reflexivity | lia |].
    pose proof (Htbnb nb Hplenb) as Hne.
    set (le5 := PTree.set np (Vptr nb Ptrofs.zero) le4) in *.
    assert (Hle5np: le5 ! np = Some (Vptr nb Ptrofs.zero)) by apply PTree.gss.
    assert (Hle5hp: le5 ! hp = Some hx).
    { unfold le5, le4, le3, le2. rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia). apply PTree.gss. }
    assert (Hle5lp: le5 ! lp = Some (Vlong (Int64.repr L))).
    { unfold le5. rewrite PTree.gso by (unfold Plt, Ple in *; lia). exact Hle4lp. }
    assert (Hle5tp: le5 ! tp = Some (Vptr tb (Ptrofs.repr tq))).
    { unfold le5, le4, le3, le2, le1. rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia). apply PTree.gss. }
    assert (Hva0: Mem.valid_access m1 Mptr nb (8 * 0) Writable).
    { split; [|rewrite HMint; simpl; apply Z.divide_0_r].
      intros ofs Hofs. eapply Mem.perm_implies; [apply Hperm1|constructor].
      rewrite HMint in Hofs; simpl in Hofs. lia. }
    destruct (store_slot le5 m1 np nb 0 (Etempvar hp tvalp) hx Hle5np
                ltac:(apply eval_Etempvar; exact Hle5hp)
                ltac:(exact (ArrayCopy.sem_cast_tvalp_self Hptr64 hx m1 Hhxcast))
                Hhxcast ltac:(lia) ltac:(lia) Hva0)
      as [m2 [Hst0 [Hld0 [Hpres0 [Hperm0 [Hnb2 Hun0]]]]]].
    assert (Hva1: Mem.valid_access m2 Mptr nb (8 * 1) Writable).
    { split; [|rewrite HMint; simpl; exists 1%Z; lia].
      intros ofs Hofs. apply Hperm0. eapply Mem.perm_implies; [apply Hperm1|constructor].
      rewrite HMint in Hofs; simpl in Hofs. lia. }
    destruct (store_slot le5 m2 np nb 1
                (Ebinop Oadd (Etempvar lp tulong) (cl 1) tulong) (Vlong (Int64.repr (L + 1))) Hle5np
                ltac:(eapply eval_Ebinop;
                       [ apply eval_Etempvar; exact Hle5lp
                       | unfold cl; apply eval_Econst_long
                       | apply sem_add_repr ])
                ltac:(unfold cl, sem_cast, tvalp, tulong; simpl; rewrite Hptr64; reflexivity)
                ltac:(apply val_casted_long_ptr; exact Hptr64) ltac:(lia) ltac:(lia) Hva1)
      as [m3 [Hst1 [Hld1 [Hpres1 [Hperm1' [Hnb3 Hun1]]]]]].
    set (le6 := PTree.set dp (Vptr nb (Ptrofs.repr 16)) le5) in *.
    set (le7 := PTree.set sp (Vptr tb (Ptrofs.repr tq)) le6) in *.
    set (le8 := PTree.set ix (Vlong (Int64.repr 0)) le7) in *.
    assert (Hle8ix: le8 ! ix = Some (Vlong (Int64.repr 0))) by apply PTree.gss.
    assert (Hle8wc: le8 ! wc = Some (Vlong (Int64.repr (0 + Z.of_nat (2 * (Lt + 1)))))).
    { replace (0 + Z.of_nat (2 * (Lt + 1)))%Z with (2 * (L + 1))%Z
        by (rewrite Nat2Z.inj_mul, Nat2Z.inj_add; fold L; lia).
      unfold le8, le7, le6, le5. rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia). unfold le4. apply PTree.gss. }
    assert (Hle8dp: le8 ! dp = Some (Vptr nb (Ptrofs.repr 16))).
    { unfold le8, le7, le6. rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia). apply PTree.gss. }
    assert (Hle8sp: le8 ! sp = Some (Vptr tb (Ptrofs.repr tq))).
    { unfold le8, le7. rewrite PTree.gso by (unfold Plt, Ple in *; lia). apply PTree.gss. }
    assert (Hperm3: Mem.range_perm m3 nb (16 + 8 * 0)
              (16 + 8 * (0 + Z.of_nat (2 * (Lt + 1)))) Cur Writable).
    { intros ofs Hofs. apply Hperm1'. apply Hperm0.
      eapply Mem.perm_implies; [apply Hperm1|constructor].
      rewrite Nat2Z.inj_mul, Nat2Z.inj_add in Hofs. fold L in Hofs. lia. }
    assert (Hsrc3: forall j, (0 <= j < 0 + Z.of_nat (2 * (Lt + 1)))%Z ->
        exists v, Mem.load Mptr m3 tb (tq + 8 * j) = Some v /\ val_casted v tvalp).
    { intros j Hj.
      assert (Hjw: (0 <= j < 2 * (Z.of_nat Lt + 1))%Z)
        by (rewrite Nat2Z.inj_mul, Nat2Z.inj_add in Hj; lia).
      destruct (caelems_words W m tb tq es_t xs_t Haetb j Hjw) as [v [Hlv Hvc]].
      exists v. split; [|exact Hvc].
      rewrite (Hpres1 Mptr tb (tq + 8 * j) (or_introl Hne)).
      rewrite (Hpres0 Mptr tb (tq + 8 * j) (or_introl Hne)).
      apply Hincr1; exact Hlv. }
    destruct (ArrayCopy.copy_loop_correct ge Hptr64 (2 * (Lt + 1))%nat dp sp ix wc nb tb 16 tq
                (not_eq_sym Hne) ltac:(unfold Plt,Ple in *; lia) ltac:(unfold Plt,Ple in *; lia)
                ltac:(unfold Plt,Ple in *; lia) ltac:(lia) ltac:(lia) ltac:(exists 2%Z; lia)
                0 le8 m3 Hle8ix Hle8wc Hle8dp Hle8sp ltac:(lia)
                ltac:(rewrite Nat2Z.inj_mul, Nat2Z.inj_add; fold L; lia)
                ltac:(rewrite Nat2Z.inj_mul, Nat2Z.inj_add; fold L; lia)
                Hperm3 Hsrc3)
      as (le' & m4 & Hcopy & Hcopyld & Hpresb & Hpresd & Hframe & Hnbm4 & Huncopy).
    assert (HWnb: W nb = None).
    { destruct (W nb) eqn:E; [|reflexivity].
      exfalso. pose proof (Hwf0 nb ltac:(congruence)) as Hlt.
      unfold Plt, Ple in *. lia. }
    set (W' := fun b' => if eq_block b' nb then Some karr else W b') in *.
    assert (Hwext: wext W W').
    { intros b0 k0 Hb0. unfold W'. destruct (eq_block b0 nb); [congruence|exact Hb0]. }
    assert (Hun: Mem.unchanged_on (fun b0 _ => W b0 <> None) m m4).
    { eapply Mem.unchanged_on_implies with (P := fun b0 _ => b0 <> nb).
      - eapply Mem.unchanged_on_trans; [exact Hunmal|].
        eapply Mem.unchanged_on_trans; [exact Hun0|].
        eapply Mem.unchanged_on_trans; [exact Hun1 | exact Huncopy].
      - intros b0 ofs Hb0 _. congruence. }
    exists le', W', m4, (Vptr nb Ptrofs.zero).
    assert (Hincr_m4: mem_incr m m4).
    { intros ch bb o v Hl.
      assert (Hbbnb: bb <> nb).
      { intro; subst bb. apply Mem.load_valid_access in Hl. destruct Hl as [Hr _].
        specialize (Hr o ltac:(pose proof (size_chunk_pos ch); lia)).
        apply Mem.perm_valid_block in Hr. unfold Mem.valid_block, Plt, Ple in *. lia. }
      rewrite (Hpresb bb o ch Hbbnb).
      rewrite (Hpres1 ch bb o (or_introl Hbbnb)).
      rewrite (Hpres0 ch bb o (or_introl Hbbnb)). apply Hincr1; exact Hl. }
    assert (Hword: forall jj, (0 <= jj < 2 * (L + 1))%Z ->
              Mem.load Mptr m4 nb (16 + 8 * jj) = Mem.load Mptr m tb (tq + 8 * jj)).
    { intros jj Hjj.
      destruct (caelems_words W m tb tq es_t xs_t Haetb jj ltac:(fold L; lia)) as [v [Hv _]].
      rewrite (Hcopyld jj
        ltac:(rewrite Nat2Z.inj_mul, Nat2Z.inj_add; fold L; lia)).
      rewrite (Hpres1 Mptr tb (tq + 8 * jj) (or_introl Hne)).
      rewrite (Hpres0 Mptr tb (tq + 8 * jj) (or_introl Hne)).
      rewrite Hv. apply Hincr1. exact Hv. }
    assert (HiL: forall i, (i <= Lt)%nat -> (Z.of_nat i <= L)%Z)
      by (intros i Hi; unfold L; apply Nat2Z.inj_le; lia).
    assert (Hcopyld': forall i, (i <= Lt)%nat ->
              Mem.load Mptr m4 nb (16 + 16 * Z.of_nat i) = Mem.load Mptr m tb (tq + 16 * Z.of_nat i)
              /\ Mem.load Mptr m4 nb (16 + 16 * Z.of_nat i + 8) = Mem.load Mptr m tb (tq + 16 * Z.of_nat i + 8)).
    { intros i Hi. pose proof (HiL i Hi) as HiL'. split.
      - replace (16 + 16 * Z.of_nat i)%Z with (16 + 8 * (2 * Z.of_nat i))%Z by lia.
        replace (tq + 16 * Z.of_nat i)%Z with (tq + 8 * (2 * Z.of_nat i))%Z by lia.
        apply Hword; lia.
      - replace (16 + 16 * Z.of_nat i + 8)%Z with (16 + 8 * (2 * Z.of_nat i + 1))%Z by lia.
        replace (tq + 16 * Z.of_nat i + 8)%Z with (tq + 8 * (2 * Z.of_nat i + 1))%Z by lia.
        apply Hword; lia. }
    replace (8 * 0)%Z with 0%Z in Hld0 by lia.
    replace (8 * 1)%Z with 8%Z in Hld1 by lia.
    assert (Hhd: Mem.load Mptr m4 nb 0 = Some hx).
    { erewrite Hpresd.
      - erewrite Hpres1; [exact Hld0 | right; left; rewrite Hszc; simpl; lia].
      - left; rewrite Hszc; simpl; lia. }
    assert (Hln: Mem.load Mint64 m4 nb 8 = Some (Vlong (Int64.repr (Z.of_nat (S Lt))))).
    { replace (Z.of_nat (S Lt)) with (L + 1)%Z by (rewrite Nat2Z.inj_succ; fold L; lia).
      rewrite <- HMint. erewrite Hpresd; [exact Hld1 | left; rewrite Hszc; simpl; lia]. }
    split.
    { eapply aexec_seq; [apply exec_Sset; apply (Hte le m (fun j _ => eq_refl) (mem_incr_refl m))|].
      eapply aexec_seq.
      { apply exec_Sset. apply Hhe.
        - intros j Hj. unfold le1. rewrite PTree.gso by (unfold Plt, Ple in *; lia). reflexivity.
        - apply mem_incr_refl. }
      eapply aexec_seq.
      { apply exec_Sset.
        apply (aload_slot le2 m tp tb (Ptrofs.repr tq) 1 (Vlong (Int64.repr L))).
        - unfold le2. rewrite PTree.gso by (unfold Plt, Ple in *; lia). exact Hle1tp.
        - lia.
        - rewrite ArrayCopy.ptrofs_add_repr.
          rewrite (Ptrofs.unsigned_repr (tq + 8 * 1)) by lia.
          replace (tq + 8 * 1)%Z with (tq + 8)%Z by lia. exact Hlen0. }
      eapply aexec_seq.
      { apply exec_Sset. eapply eval_Ebinop.
        - unfold cl; apply eval_Econst_long.
        - eapply eval_Ebinop;
            [ apply eval_Etempvar; unfold le3; apply PTree.gss
            | unfold cl; apply eval_Econst_long
            | apply sem_add_repr ].
        - apply sem_mul_repr. }
      eapply aexec_seq; [exact Hmal|].
      eapply aexec_seq; [exact Hst0|].
      eapply aexec_seq; [exact Hst1|].
      eapply aexec_seq.
      { apply exec_Sset. apply (eval_ptr_add le5 m3 np nb Ptrofs.zero 2 Hle5np ltac:(lia)). }
      eapply aexec_seq.
      { apply exec_Sset. apply eval_Etempvar.
        unfold le6. rewrite PTree.gso by (unfold Plt, Ple in *; lia). exact Hle5tp. }
      eapply aexec_seq.
      { apply exec_Sset. unfold cl; apply eval_Econst_long. }
      replace (Ptrofs.add Ptrofs.zero (Ptrofs.repr (8 * 2))) with (Ptrofs.repr 16) in *
        by (rewrite Ptrofs.add_zero_l; f_equal; lia).
      exact Hcopy. }
    assert (Hstep: LowerClightCorrect.wle backend W m W' m4)
      by (split; [exact Hwext | exact Hun]).
    split; [exact Hstep|].
    split.
    { eapply wfW_step; [| exact Hwfw | split; [exact Hwext | exact Hun] ].
      intros b0 Hb0. unfold W' in Hb0. destruct (eq_block b0 nb).
      - subst b0. rewrite Hnbm4, Hnb3, Hnb2. exact Hnbv.
      - pose proof (Hwf0 b0 Hb0) as Hlt.
        pose proof (Mem.unchanged_on_nextblock _ _ _ Hun) as Hn.
        unfold Plt, Ple in *. lia. }
    split.
    { apply eval_Etempvar. rewrite (Hframe np ltac:(unfold Plt,Ple in *; lia)).
      unfold le8, le7, le6. rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia).
      rewrite PTree.gso by (unfold Plt, Ple in *; lia). exact Hle5np. }
    split.
    { exists nb, 0%Z, (hv :: es_t), (hx :: xs_t).
      split; [unfold W'; destruct (eq_block nb nb); congruence|].
      split; [exact Hes|]. split; [reflexivity|]. split; [lia|].
      split;
        [ change (Datatypes.length (hv :: es_t)) with (S (Datatypes.length es_t));
          fold Lt; fold L; lia |].
      eapply cae_cons with (x := hx).
      - replace (0 + 0)%Z with 0%Z by lia. exact Hhd.
      - replace (0 + 8)%Z with 8%Z by lia. exact Hln.
      - eapply LowerClightCorrect.val_rel_incr; [exact Hhvr | exact Hstep].
      - replace (0 + 16)%Z with 16%Z by lia.
        eapply (caelems_shift W es_t xs_t m W' m4 tb nb tq 16 Haetb Hstep).
        + intros i Hi. fold Lt in Hi. exact (proj1 (Hcopyld' i Hi)).
        + intros i Hi. fold Lt in Hi.
          rewrite <- HMint. exact (proj2 (Hcopyld' i Hi)). }
    split; [unfold Ple, Plt in *; lia|].
    split.
    { intros j Hj. rewrite (Hframe j ltac:(unfold Plt, Ple in *; lia)).
      unfold le8, le7, le6, le5, le4, le3, le2, le1.
      repeat (rewrite PTree.gso by (unfold Plt, Ple in *; lia)). reflexivity. }
    exists np. split; [reflexivity | unfold Plt, Ple in *; lia].
  Qed.

  Lemma int64_eq_repr: forall a b,
      (0 <= a <= Int64.max_unsigned)%Z -> (0 <= b <= Int64.max_unsigned)%Z ->
      Int64.eq (Int64.repr a) (Int64.repr b) = Z.eqb a b.
  Proof.
    intros a b Ha Hb. unfold Int64.eq.
    rewrite !Int64.unsigned_repr by assumption.
    destruct (zeq a b); symmetry; [apply Z.eqb_eq | apply Z.eqb_neq]; lia.
  Qed.

  Lemma sem_eq_repr0: forall (m: mem) N,
      (0 <= N <= Int64.max_unsigned)%Z ->
      sem_binary_operation ge Oeq (Vlong (Int64.repr N)) tulong (Vlong (Int64.repr 0)) tulong m
      = Some (Vint (if Z.eqb N 0 then Int.one else Int.zero)).
  Proof.
    intros m N HN.
    change (Some (Val.of_bool (Int64.eq (Int64.repr N) (Int64.repr 0)))
            = Some (Vint (if Z.eqb N 0 then Int.one else Int.zero))).
    rewrite (int64_eq_repr N 0) by lia.
    unfold Val.of_bool. destruct (Z.eqb N 0); reflexivity.
  Qed.

  Lemma cond_eq: forall le m i N,
      le ! i = Some (Vlong (Int64.repr N)) ->
      (0 <= N <= Int64.max_unsigned)%Z ->
      eval_expr ge empty_env le m (Ebinop Oeq (Etempvar i tulong) (cl 0) tint)
                (Vint (if Z.eqb N 0 then Int.one else Int.zero)) /\
      bool_val (Vint (if Z.eqb N 0 then Int.one else Int.zero)) tint m = Some (Z.eqb N 0).
  Proof.
    intros le m i N Hi HN. split.
    - eapply eval_Ebinop.
      + apply eval_Etempvar; exact Hi.
      + unfold cl; apply eval_Econst_long.
      + apply sem_eq_repr0. exact HN.
    - destruct (Z.eqb N 0); reflexivity.
  Qed.

  Lemma eval_aslot_inv: forall le m p b ob n w,
      le ! p = Some (Vptr b ob) ->
      (0 <= n <= Int64.max_unsigned)%Z ->
      eval_expr ge empty_env le m (ArrayCopy.aslot p (cl n)) w ->
      Mem.load Mptr m b (Ptrofs.unsigned (Ptrofs.add ob (Ptrofs.repr (8 * n)))) = Some w.
  Proof.
    intros le m p b ob n w Hp Hn Hev.
    unfold ArrayCopy.aslot in Hev.
    inversion Hev; subst;
      match goal with
      | Hlv: eval_lvalue _ _ _ _ (Ederef _ _) _ _ _, Hd: deref_loc _ _ _ _ _ _ |- _ =>
          rename Hlv into HLV; rename Hd into Hderef
      end.
    inversion HLV; subst;
      match goal with Hea: eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => rename Hea into HEA end.
    destruct (LowerClightCorrect.eval_binop_inv ge _ _ _ _ _ _ _ _ HEA)
      as (u1 & u2 & Hu1 & Hu2 & Hsem).
    apply (LowerClightCorrect.eval_Etempvar_inv ge) in Hu1.
    rewrite Hp in Hu1. injection Hu1 as Hu1. subst u1.
    inversion Hu2; subst;
      [| match goal with Hl: eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end].
    change (typeof (Etempvar p (Tpointer tvalp noattr))) with (Tpointer tvalp noattr) in Hsem.
    change (typeof (cl n)) with tulong in Hsem.
    rewrite (ArrayCopy.sem_add_tvalp_repr ge Hptr64 m b ob n Hn) in Hsem.
    injection Hsem as Hsem1 Hsem2. subst.
    exact (LowerClightDefault.deref_tvalp_inv _ _ _ _ _ Hderef).
  Qed.

  Lemma list_at_grel: forall es (W: world) m v x,
      list_elems v = Some es -> list_at W m v x -> grel W m v x.
  Proof.
    assert (HPM: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HIM: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HMint: Mptr = Mint64) by (unfold Mptr; rewrite Hptr64; reflexivity).
    induction es as [|e es IH]; intros W m v x Hle Hla;
      pose proof (list_at_array_inv W m v x Hla) as HAI.
    - destruct (list_elems_inv v [] Hle) as [[Hv _] | (h & t & es' & _ & Hbad & _)];
        [|discriminate Hbad].
      subst v.
      destruct Hla as (b & q & es0 & xs0 & Hown & Hle0 & Hx & Hq0 & Hfit & Hae).
      injection Hle0 as Hle0. subst es0. subst x.
      inversion Hae as [q1 Hd Hl|]; subst.
      eapply LowerClightCorrect.vr_constr with (ws := @nil val).
      + apply val_casted_ptr_ptr.
      + rewrite vbackend_karr; intros W' m' Hincr. apply inv_top_list.
        eapply array_inv_incr; [exact HAI | exact Hincr].
      + constructor.
      + rewrite vbackend_karr; intros W' m' Hincr.
        intros nbody scrut_e lbrs pre post binds sb eb sd def_e g sbody res_e g' le
               Hmon Hev Hsplit Hpre Hlenb Hbnd Hnd Hplt Hnb.
        pose proof (find_lbr_hit reg "List" lbrs pre post "Nil"
                      binds (sb, eb) Hsplit Hpre) as Hfind.
        apply length_zero_iff_nil in Hlenb. subst binds.
        rewrite uei_top_list in Hmon. unfold ccuei in Hmon.
        apply bind_inv in Hmon as [sv [g1 [Esv Hmon]]]. apply gensym_inv in Esv as [Hsv Hg1].
        apply bind_inv in Hmon as [lv [g2 [Elv Hmon]]]. apply gensym_inv in Elv as [Hlv Hg2].
        apply bind_inv in Hmon as [rs [g3 [Ers Hmon]]]. apply gensym_inv in Ers as [Hrs Hg3].
        apply ret_inv in Hmon as [Hsre Hg']. injection Hsre as Hsb Hre. subst sbody res_e.
        subst sv lv rs g1 g2 g3.
        rewrite ?gen_next_mk in Hg' |- *. rewrite Hfind.
        set (N := gen_next g) in *.
        set (le1 := PTree.set N (Vptr b (Ptrofs.repr q)) le) in *.
        set (le2 := PTree.set (Pos.succ N) (Vlong (Int64.repr 0)) le1) in *.
        assert (Hle1sv: le1 ! N = Some (Vptr b (Ptrofs.repr q))) by apply PTree.gss.
        assert (Hle2lv: le2 ! (Pos.succ N) = Some (Vlong (Int64.repr 0))) by apply PTree.gss.
        assert (Hframe2: forall j, Plt j N -> le2 ! j = le ! j).
        { intros j Hj. unfold le2. rewrite PTree.gso by (unfold N, Plt in *; lia).
          unfold le1. rewrite PTree.gso by (unfold N, Plt in *; lia). reflexivity. }
        assert (Hex1: Clight2.exec_stmt ge empty_env le m' (Sset N scrut_e) E0 le1 m' Out_normal)
          by (apply exec_Sset; exact Hev).
        assert (Hex2: Clight2.exec_stmt ge empty_env le1 m'
                  (Sset (Pos.succ N) (ArrayCopy.aslot N (cl 1))) E0 le2 m' Out_normal).
        { apply exec_Sset.
          apply (aload_slot le1 m' N b (Ptrofs.repr q) 1 (Vlong (Int64.repr 0)));
            [exact Hle1sv | lia |].
          rewrite ArrayCopy.ptrofs_add_repr.
          rewrite (Ptrofs.unsigned_repr (q + 8 * 1)) by (simpl in Hfit; lia).
          replace (q + 8 * 1)%Z with (q + 8)%Z by lia. rewrite HMint.
          eapply awle_load; [exact Hincr | exact Hown | exact Hl]. }
        exists le2.
        split; [constructor|].
        split; [intros j _ Hj; apply Hframe2; exact Hj|].
        intros le' m'' x' Hexec Hev' Hfr.
        exists (PTree.set (Pos.succ (Pos.succ N)) x' le').
        split.
        { eapply aexec_seq; [exact Hex1|]. eapply aexec_seq; [exact Hex2|].
          eapply exec_Sifthenelse.
          - apply (proj1 (cond_eq le2 m' (Pos.succ N) 0 Hle2lv ltac:(lia))).
          - apply (proj2 (cond_eq le2 m' (Pos.succ N) 0 Hle2lv ltac:(lia))).
          - eapply aexec_seq; [exact Hexec|]. apply exec_Sset; exact Hev'. }
        split; [apply eval_Etempvar; apply PTree.gss|].
        intros j _ Hj.
        assert (HjN: Plt j N) by (unfold N, Plt, Ple in *; lia).
        rewrite PTree.gso by (unfold N, Plt in *; lia).
        rewrite (Hfr j Hj). apply Hframe2; exact HjN.
      + rewrite vbackend_karr; intros W' m' Hincr.
        intros nbody scrut_e lbrs sd def_e g sbody res_e g' le Hmon Hev Halldist Hnb.
        pose proof (find_lbr_miss reg "List" lbrs "Nil" Halldist) as Hfind.
        rewrite uei_top_list in Hmon. unfold ccuei in Hmon.
        apply bind_inv in Hmon as [sv [g1 [Esv Hmon]]]. apply gensym_inv in Esv as [Hsv Hg1].
        apply bind_inv in Hmon as [lv [g2 [Elv Hmon]]]. apply gensym_inv in Elv as [Hlv Hg2].
        apply bind_inv in Hmon as [rs [g3 [Ers Hmon]]]. apply gensym_inv in Ers as [Hrs Hg3].
        apply ret_inv in Hmon as [Hsre Hg']. injection Hsre as Hsb Hre. subst sbody res_e.
        subst sv lv rs g1 g2 g3.
        rewrite ?gen_next_mk in Hg' |- *. rewrite Hfind.
        set (N := gen_next g) in *.
        set (le1 := PTree.set N (Vptr b (Ptrofs.repr q)) le) in *.
        set (le2 := PTree.set (Pos.succ N) (Vlong (Int64.repr 0)) le1) in *.
        assert (Hle1sv: le1 ! N = Some (Vptr b (Ptrofs.repr q))) by apply PTree.gss.
        assert (Hle2lv: le2 ! (Pos.succ N) = Some (Vlong (Int64.repr 0))) by apply PTree.gss.
        assert (Hframe2: forall j, Plt j N -> le2 ! j = le ! j).
        { intros j Hj. unfold le2. rewrite PTree.gso by (unfold N, Plt in *; lia).
          unfold le1. rewrite PTree.gso by (unfold N, Plt in *; lia). reflexivity. }
        assert (Hex1: Clight2.exec_stmt ge empty_env le m' (Sset N scrut_e) E0 le1 m' Out_normal)
          by (apply exec_Sset; exact Hev).
        assert (Hex2: Clight2.exec_stmt ge empty_env le1 m'
                  (Sset (Pos.succ N) (ArrayCopy.aslot N (cl 1))) E0 le2 m' Out_normal).
        { apply exec_Sset.
          apply (aload_slot le1 m' N b (Ptrofs.repr q) 1 (Vlong (Int64.repr 0)));
            [exact Hle1sv | lia |].
          rewrite ArrayCopy.ptrofs_add_repr.
          rewrite (Ptrofs.unsigned_repr (q + 8 * 1)) by (simpl in Hfit; lia).
          replace (q + 8 * 1)%Z with (q + 8)%Z by lia. rewrite HMint.
          eapply awle_load; [exact Hincr | exact Hown | exact Hl]. }
        exists le2.
        split; [intros j Hj; apply Hframe2; exact Hj|].
        intros le' m'' x' Hexec Hev' Hfr.
        exists (PTree.set (Pos.succ (Pos.succ N)) x' le').
        split.
        { eapply aexec_seq; [exact Hex1|]. eapply aexec_seq; [exact Hex2|].
          eapply exec_Sifthenelse.
          - apply (proj1 (cond_eq le2 m' (Pos.succ N) 0 Hle2lv ltac:(lia))).
          - apply (proj2 (cond_eq le2 m' (Pos.succ N) 0 Hle2lv ltac:(lia))).
          - eapply aexec_seq; [exact Hexec|]. apply exec_Sset; exact Hev'. }
        split; [apply eval_Etempvar; apply PTree.gss|].
        intros j Hj.
        assert (HjN: Plt j N) by (unfold N, Plt, Ple in *; lia).
        rewrite PTree.gso by (unfold N, Plt in *; lia).
        rewrite (Hfr j Hj). apply Hframe2; exact HjN.
    - destruct (list_elems_inv v (e :: es) Hle)
        as [[_ Hbad] | (h & t & es' & Hv & Hees & Het)]; [discriminate Hbad|].
      injection Hees as Hhe Hese. subst h es'. subst v.
      destruct Hla as (b & q & es0 & xs0 & Hown & Hle0 & Hx & Hq0 & Hfit & Hae).
      rewrite Hle in Hle0. injection Hle0 as Hle0. subst es0. subst x.
      inversion Hae as [|q1 e1 es1 hx xs1 Hhd Hln Hgh Haet]; subst.
      set (LEN := Z.of_nat (S (Datatypes.length es))) in *.
      assert (HLEN: (0 <= LEN <= Int64.max_unsigned)%Z).
      { unfold LEN. change (Datatypes.length (e :: es)) with (S (Datatypes.length es)) in Hfit.
        rewrite Nat2Z.inj_succ in Hfit |- *. lia. }
      assert (Hqfit: (q + 16 <= Ptrofs.max_unsigned)%Z).
      { change (Datatypes.length (e :: es)) with (S (Datatypes.length es)) in Hfit.
        rewrite Nat2Z.inj_succ in Hfit. lia. }
      assert (Htla: list_at W m t (Vptr b (Ptrofs.repr (q + 16)))).
      { exists b, (q + 16)%Z, es, xs1.
        split; [exact Hown|].
        split; [exact Het|]. split; [reflexivity|]. split; [lia|].
        split; [| exact Haet].
        change (Datatypes.length (e :: es)) with (S (Datatypes.length es)) in Hfit.
        rewrite Nat2Z.inj_succ in Hfit. lia. }
      pose proof (IH W m t (Vptr b (Ptrofs.repr (q + 16))) Het Htla) as Hgt.
      eapply LowerClightCorrect.vr_constr
        with (ws := [hx; Vptr b (Ptrofs.repr (q + 16))]).
      + apply val_casted_ptr_ptr.
      + rewrite vbackend_karr; intros W' m' Hincr. apply inv_top_list.
        eapply array_inv_incr; [exact HAI | exact Hincr].
      + constructor; [exact Hgh|]. constructor; [exact Hgt|]. constructor.
      + rewrite vbackend_karr; intros W' m' Hincr.
        intros nbody scrut_e lbrs pre post binds sb eb sd def_e g sbody res_e g' le
               Hmon Hev Hsplit Hpre Hlenb Hbnd Hnd Hplt Hnb.
        pose proof (find_lbr_hit reg "List" lbrs pre post "Cons"
                      binds (sb, eb) Hsplit Hpre) as Hfind.
        destruct binds as [|[xh hid] [|[xt tid] [|? ?]]]; try (simpl in Hlenb; discriminate).
        simpl in Hnd, Hplt.
        rewrite uei_top_list in Hmon. unfold ccuei in Hmon.
        apply bind_inv in Hmon as [sv [g1 [Esv Hmon]]]. apply gensym_inv in Esv as [Hsv Hg1].
        apply bind_inv in Hmon as [lv [g2 [Elv Hmon]]]. apply gensym_inv in Elv as [Hlv Hg2].
        apply bind_inv in Hmon as [rs [g3 [Ers Hmon]]]. apply gensym_inv in Ers as [Hrs Hg3].
        apply ret_inv in Hmon as [Hsre Hg']. injection Hsre as Hsb Hre. subst sbody res_e.
        subst sv lv rs g1 g2 g3.
        rewrite ?gen_next_mk in Hg' |- *. rewrite Hfind.
        set (N := gen_next g) in *.
        set (le1 := PTree.set N (Vptr b (Ptrofs.repr q)) le) in *.
        set (le2 := PTree.set (Pos.succ N) (Vlong (Int64.repr LEN)) le1) in *.
        assert (Hids: hid <> N /\ hid <> Pos.succ N /\ tid <> N /\ tid <> Pos.succ N
                      /\ hid <> tid).
        { pose proof (Hplt hid ltac:(simpl; auto)) as H1.
          pose proof (Hplt tid ltac:(simpl; auto)) as H2.
          inversion Hnd as [|? ? Hnin ?]; subst.
          unfold N, Plt in *. repeat split; try lia.
          intro Hc; subst tid; apply Hnin; left; reflexivity. }
        destruct Hids as (Ohn & Ohsn & Otn & Otsn & Oht).
        assert (Hle1sv: le1 ! N = Some (Vptr b (Ptrofs.repr q))) by apply PTree.gss.
        assert (Hle2sv: le2 ! N = Some (Vptr b (Ptrofs.repr q)))
          by (unfold le2; rewrite PTree.gso by (unfold N; lia); exact Hle1sv).
        assert (Hle2lv: le2 ! (Pos.succ N) = Some (Vlong (Int64.repr LEN))) by apply PTree.gss.
        set (le3 := PTree.set hid hx le2) in *.
        set (le4 := PTree.set tid (Vptr b (Ptrofs.repr (q + 16))) le3) in *.
        assert (Hle4hid: le4 ! hid = Some hx)
          by (unfold le4; rewrite PTree.gso by exact Oht;
              unfold le3; apply PTree.gss).
        assert (Hle4tid: le4 ! tid = Some (Vptr b (Ptrofs.repr (q + 16))))
          by (unfold le4; apply PTree.gss).
        assert (Hle3sv: le3 ! N = Some (Vptr b (Ptrofs.repr q)))
          by (unfold le3; rewrite PTree.gso by (apply not_eq_sym; exact Ohn); exact Hle2sv).
        assert (Hframe4: forall j, ~ In j [hid; tid] -> Plt j N -> le4 ! j = le ! j).
        { intros j Hjn Hj. unfold le4, le3, le2, le1.
          rewrite PTree.gso by (intro; subst; apply Hjn; right; left; reflexivity).
          rewrite PTree.gso by (intro; subst; apply Hjn; left; reflexivity).
          rewrite PTree.gso by (unfold N, Plt in *; lia).
          rewrite PTree.gso by (unfold N, Plt in *; lia). reflexivity. }
        assert (Hex1: Clight2.exec_stmt ge empty_env le m' (Sset N scrut_e) E0 le1 m' Out_normal)
          by (apply exec_Sset; exact Hev).
        assert (Hex2: Clight2.exec_stmt ge empty_env le1 m'
                  (Sset (Pos.succ N) (ArrayCopy.aslot N (cl 1))) E0 le2 m' Out_normal).
        { apply exec_Sset.
          apply (aload_slot le1 m' N b (Ptrofs.repr q) 1 (Vlong (Int64.repr LEN)));
            [exact Hle1sv | lia |].
          rewrite ArrayCopy.ptrofs_add_repr.
          rewrite (Ptrofs.unsigned_repr (q + 8 * 1)) by lia.
          replace (q + 8 * 1)%Z with (q + 8)%Z by lia. rewrite HMint.
          eapply awle_load; [exact Hincr | exact Hown | exact Hln]. }
        exists le4.
        split.
        { constructor; [exact Hle4hid|]. constructor; [exact Hle4tid|]. constructor. }
        split; [exact Hframe4|].
        intros le' m'' x' Hexec Hev' Hfr.
        exists (PTree.set (Pos.succ (Pos.succ N)) x' le').
        split.
        { eapply aexec_seq; [exact Hex1|]. eapply aexec_seq; [exact Hex2|].
          eapply exec_Sifthenelse.
          - apply (proj1 (cond_eq le2 m' (Pos.succ N) LEN Hle2lv HLEN)).
          - apply (proj2 (cond_eq le2 m' (Pos.succ N) LEN Hle2lv HLEN)).
          - replace (Z.eqb LEN 0) with false
              by (symmetry; apply Z.eqb_neq; unfold LEN; rewrite Nat2Z.inj_succ; lia).
            eapply aexec_seq.
            { apply exec_Sset.
              apply (aload_slot le2 m' N b (Ptrofs.repr q) 0 hx); [exact Hle2sv | lia |].
              rewrite ArrayCopy.ptrofs_add_repr.
              rewrite (Ptrofs.unsigned_repr (q + 8 * 0)) by lia.
              replace (q + 8 * 0)%Z with q by lia.
              eapply awle_load; [exact Hincr | exact Hown | exact Hhd]. }
            eapply aexec_seq.
            { apply exec_Sset.
              pose proof (eval_ptr_add le3 m' N b (Ptrofs.repr q) 2 Hle3sv ltac:(lia)) as Hpa.
              rewrite ArrayCopy.ptrofs_add_repr in Hpa.
              replace (q + 8 * 2)%Z with (q + 16)%Z in Hpa by lia.
              exact Hpa. }
            eapply aexec_seq; [exact Hexec|]. apply exec_Sset; exact Hev'. }
        split; [apply eval_Etempvar; apply PTree.gss|].
        intros j Hjn Hj.
        assert (HjN: Plt j N) by (unfold N, Plt, Ple in *; lia).
        rewrite PTree.gso by (unfold N, Plt in *; lia).
        rewrite (Hfr j Hj). apply Hframe4; [exact Hjn | exact HjN].
      + rewrite vbackend_karr; intros W' m' Hincr.
        intros nbody scrut_e lbrs sd def_e g sbody res_e g' le Hmon Hev Halldist Hnb.
        pose proof (find_lbr_miss reg "List" lbrs "Cons" Halldist) as Hfind.
        rewrite uei_top_list in Hmon. unfold ccuei in Hmon.
        apply bind_inv in Hmon as [sv [g1 [Esv Hmon]]]. apply gensym_inv in Esv as [Hsv Hg1].
        apply bind_inv in Hmon as [lv [g2 [Elv Hmon]]]. apply gensym_inv in Elv as [Hlv Hg2].
        apply bind_inv in Hmon as [rs [g3 [Ers Hmon]]]. apply gensym_inv in Ers as [Hrs Hg3].
        apply ret_inv in Hmon as [Hsre Hg']. injection Hsre as Hsb Hre. subst sbody res_e.
        subst sv lv rs g1 g2 g3.
        rewrite ?gen_next_mk in Hg' |- *. rewrite Hfind.
        set (N := gen_next g) in *.
        set (le1 := PTree.set N (Vptr b (Ptrofs.repr q)) le) in *.
        set (le2 := PTree.set (Pos.succ N) (Vlong (Int64.repr LEN)) le1) in *.
        assert (Hle1sv: le1 ! N = Some (Vptr b (Ptrofs.repr q))) by apply PTree.gss.
        assert (Hle2lv: le2 ! (Pos.succ N) = Some (Vlong (Int64.repr LEN))) by apply PTree.gss.
        assert (Hframe2: forall j, Plt j N -> le2 ! j = le ! j).
        { intros j Hj. unfold le2. rewrite PTree.gso by (unfold N, Plt in *; lia).
          unfold le1. rewrite PTree.gso by (unfold N, Plt in *; lia). reflexivity. }
        assert (Hex1: Clight2.exec_stmt ge empty_env le m' (Sset N scrut_e) E0 le1 m' Out_normal)
          by (apply exec_Sset; exact Hev).
        assert (Hex2: Clight2.exec_stmt ge empty_env le1 m'
                  (Sset (Pos.succ N) (ArrayCopy.aslot N (cl 1))) E0 le2 m' Out_normal).
        { apply exec_Sset.
          apply (aload_slot le1 m' N b (Ptrofs.repr q) 1 (Vlong (Int64.repr LEN)));
            [exact Hle1sv | lia |].
          rewrite ArrayCopy.ptrofs_add_repr.
          rewrite (Ptrofs.unsigned_repr (q + 8 * 1)) by lia.
          replace (q + 8 * 1)%Z with (q + 8)%Z by lia. rewrite HMint.
          eapply awle_load; [exact Hincr | exact Hown | exact Hln]. }
        exists le2.
        split; [intros j Hj; apply Hframe2; exact Hj|].
        intros le' m'' x' Hexec Hev' Hfr.
        exists (PTree.set (Pos.succ (Pos.succ N)) x' le').
        split.
        { eapply aexec_seq; [exact Hex1|]. eapply aexec_seq; [exact Hex2|].
          eapply exec_Sifthenelse.
          - apply (proj1 (cond_eq le2 m' (Pos.succ N) LEN Hle2lv HLEN)).
          - apply (proj2 (cond_eq le2 m' (Pos.succ N) LEN Hle2lv HLEN)).
          - replace (Z.eqb LEN 0) with false
              by (symmetry; apply Z.eqb_neq; unfold LEN; rewrite Nat2Z.inj_succ; lia).
            eapply aexec_seq; [exact Hexec|]. apply exec_Sset; exact Hev'. }
        split; [apply eval_Etempvar; apply PTree.gss|].
        intros j Hj.
        assert (HjN: Plt j N) by (unfold N, Plt, Ple in *; lia).
        rewrite PTree.gso by (unfold N, Plt in *; lia).
        rewrite (Hfr j Hj). apply Hframe2; exact HjN.
  Qed.

  Lemma eval_ptr_add_inv: forall le m p b ob n w,
      le ! p = Some (Vptr b ob) ->
      (0 <= n <= Int64.max_unsigned)%Z ->
      eval_expr ge empty_env le m (Ebinop Oadd (Etempvar p tptr) (cl n) tptr) w ->
      w = Vptr b (Ptrofs.add ob (Ptrofs.repr (8 * n))).
  Proof.
    intros le m p b ob n w Hp Hn Hev.
    destruct (LowerClightCorrect.eval_binop_inv ge _ _ _ _ _ _ _ _ Hev)
      as (u1 & u2 & Hu1 & Hu2 & Hsem).
    apply (LowerClightCorrect.eval_Etempvar_inv ge) in Hu1.
    rewrite Hp in Hu1. injection Hu1 as Hu1. subst u1.
    inversion Hu2; subst;
      [| match goal with Hl: eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end].
    change (typeof (Etempvar p tptr)) with (Tpointer tvalp noattr) in Hsem.
    change (typeof (cl n)) with tulong in Hsem.
    rewrite (ArrayCopy.sem_add_tvalp_repr ge Hptr64 m b ob n Hn) in Hsem.
    injection Hsem as Hsem. symmetry; exact Hsem.
  Qed.

  Notation exec_seq_inv := (LowerClightCorrect.exec_seq_inv ge).
  Notation exec_set_inv := (LowerClightCorrect.exec_set_inv ge).
  Notation exec_skip_inv := (LowerClightCorrect.exec_skip_inv ge).
  Notation exec_ite_inv := (LowerClightCorrect.exec_ite_inv ge).

  Lemma probe_cons: forall W m h t b q eb,
      (0 <= q)%Z -> (q + 16 <= Ptrofs.max_unsigned)%Z ->
      grel W m (S.VConstr "List" "Cons" [h; t]) (Vptr b (Ptrofs.repr q)) ->
      exists w0 w1 le0,
        grel W m h w0 /\ grel W m t w1 /\
        le0 ! 2%positive = Some w0 /\ le0 ! 3%positive = Some w1 /\
        (forall x', eval_expr ge empty_env le0 m eb x' ->
           exists wh le3,
             Mem.load Mptr m b q = Some wh /\
             le3 ! 2%positive = Some wh /\
             le3 ! 3%positive = Some (Vptr b (Ptrofs.repr (q + 16))) /\
             eval_expr ge empty_env le3 m eb x').
  Proof.
    intros W m h t b q eb Hq0 Hqb GREL.
    assert (HIM: Int64.max_unsigned = 18446744073709551615%Z) by reflexivity.
    assert (HPM: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    set (psc := Etempvar 1%positive tvalp) in *.
    set (pbad := Etempvar 7%positive tvalp) in *.
    set (pbinds := [("h"%string, 2%positive); ("t"%string, 3%positive)]) in *.
    set (plbrs := [("Cons"%string, pbinds, (Sskip, eb))]) in *.
    set (pg := mkgenerator 4%positive (@nil (ident * type))) in *.
    set (ple := PTree.set 1%positive (Vptr b (Ptrofs.repr q)) (PTree.empty val)) in *.
    set (pcons := Ssequence (Sset 2%positive (ArrayCopy.aslot 4%positive (cl 0)))
                    (Ssequence (Sset 3%positive
                       (Ebinop Oadd (Etempvar 4%positive tptr) (cl 2) tptr))
                       (Ssequence Sskip (Sset 6%positive eb)))) in *.
    set (psbody := Ssequence (Sset 4%positive psc)
                     (Ssequence (Sset 5%positive (ArrayCopy.aslot 4%positive (cl 1)))
                        (Sifthenelse (Ebinop Oeq (Etempvar 5%positive tulong) (cl 0) tint)
                           (Ssequence Sskip (Sset 6%positive pbad))
                           pcons))) in *.
    assert (Hmon: mon_ok (uei_top "List" psc plbrs (Sskip, pbad) pg)
                    (psbody, Etempvar 6%positive tvalp)
                    (mkgenerator 7%positive
                       [(6%positive, tvalp); (5%positive, tulong); (4%positive, tvalp)])).
    { rewrite uei_top_list. unfold ccuei. eexists. reflexivity. }
    assert (Hev: eval_expr ge empty_env ple m psc (Vptr b (Ptrofs.repr q)))
      by (apply eval_Etempvar; apply PTree.gss).
    destruct (LowerClightCorrect.val_rel_hit reg fenv ge uei_top uai backend vbackend inv_top
                W m "List" "Cons" [h; t] (Vptr b (Ptrofs.repr q)) GREL) as (ws & Hws & HIT0).
    pose proof (HIT0 W m (LowerClightCorrect.wlek_nil backend _ W m)) as HIT.
    destruct (HIT 4%positive psc plbrs [] [] pbinds Sskip eb Sskip pbad pg psbody
                (Etempvar 6%positive tvalp) _ ple Hmon Hev eq_refl (Forall_nil _)
                eq_refl ltac:(simpl; unfold Int.max_signed; simpl; lia)
                ltac:(simpl; repeat constructor; simpl; intuition discriminate)
                ltac:(intros i Hi; simpl in Hi; unfold pg, Plt;
                      destruct Hi as [<-|[<-|F]]; [simpl; lia | simpl; lia | contradiction])
                (Ple_refl _))
      as (le0 & Hbind & Hfr0 & Hsim).
    inversion Hws as [|h0 w0 t0 ws1 Hgh Hws1]; subst.
    inversion Hws1 as [|t1 w1 ? ws2 Hgt Hws2]; subst.
    inversion Hws2; subst.
    inversion Hbind as [|bd0 u0 bds0 us0 Hb0 Hbind1]; subst.
    inversion Hbind1 as [|bd1 u1 bds1 us1 Hb1 Hbind2]; subst.
    simpl in Hb0, Hb1.
    exists w0, w1, le0.
    split; [exact Hgh|]. split; [exact Hgt|].
    split; [exact Hb0|]. split; [exact Hb1|].
    intros x' Hevx.
    destruct (Hsim le0 m x' ltac:(apply exec_Sskip) Hevx
                ltac:(apply LowerClightCorrect.le_incr_refl))
      as (le'' & Hexec & Hevres & _).
    destruct (exec_seq_inv _ _ _ _ _ _ _ Hexec) as (leA & mA & HexA & HrestA).
    destruct (exec_set_inv _ _ _ _ _ _ _ HexA) as (v0 & Hev0 & HleA & HmA).
    subst leA mA.
    apply (LowerClightCorrect.eval_Etempvar_inv ge) in Hev0.
    unfold ple in Hev0. rewrite PTree.gss in Hev0. injection Hev0 as Hev0. subst v0.
    destruct (exec_seq_inv _ _ _ _ _ _ _ HrestA) as (leB & mB & HexB & Hite).
    destruct (exec_set_inv _ _ _ _ _ _ _ HexB) as (v1 & Hev1 & HleB & HmB).
    subst leB mB.
    destruct (exec_ite_inv _ _ _ _ _ _ _ _ _ Hite) as (vc & bb & Hevc & Hbv & Harm).
    destruct bb.
    - exfalso.
      destruct (exec_seq_inv _ _ _ _ _ _ _ Harm) as (leC & mC & HskC & HsetC).
      destruct (exec_skip_inv _ _ _ _ _ HskC) as [HC1 HC2]. subst leC mC.
      destruct (exec_set_inv _ _ _ _ _ _ _ HsetC) as (vb & Hevb & _ & _).
      apply (LowerClightCorrect.eval_Etempvar_inv ge) in Hevb.
      rewrite PTree.gso in Hevb by discriminate.
      rewrite PTree.gso in Hevb by discriminate.
      unfold ple in Hevb. rewrite PTree.gso in Hevb by discriminate.
      rewrite PTree.gempty in Hevb. discriminate Hevb.
    - destruct (exec_seq_inv _ _ _ _ _ _ _ Harm) as (leD & mD & HsetH & HrestD).
      destruct (exec_set_inv _ _ _ _ _ _ _ HsetH) as (wh & Hevh & HleD & HmD).
      subst leD mD.
      assert (Hp4: (PTree.set 5%positive v1
                      (PTree.set 4%positive (Vptr b (Ptrofs.repr q)) ple)) ! 4%positive
                   = Some (Vptr b (Ptrofs.repr q)))
        by (rewrite PTree.gso by discriminate; apply PTree.gss).
      pose proof (eval_aslot_inv _ m 4%positive b (Ptrofs.repr q) 0 wh Hp4
                    ltac:(lia) Hevh) as Hload.
      rewrite ArrayCopy.ptrofs_add_repr in Hload.
      replace (q + 8 * 0)%Z with q in Hload by lia.
      rewrite (Ptrofs.unsigned_repr q) in Hload by lia.
      destruct (exec_seq_inv _ _ _ _ _ _ _ HrestD) as (leE & mE & HsetT & HrestE).
      destruct (exec_set_inv _ _ _ _ _ _ _ HsetT) as (wt & Hevt & HleE & HmE).
      subst leE mE.
      assert (Hp4': (PTree.set 2%positive wh
                       (PTree.set 5%positive v1
                          (PTree.set 4%positive (Vptr b (Ptrofs.repr q)) ple))) ! 4%positive
                    = Some (Vptr b (Ptrofs.repr q)))
        by (rewrite PTree.gso by discriminate; exact Hp4).
      pose proof (eval_ptr_add_inv _ m 4%positive b (Ptrofs.repr q) 2 wt Hp4'
                    ltac:(lia) Hevt) as Hwt.
      rewrite ArrayCopy.ptrofs_add_repr in Hwt.
      replace (q + 8 * 2)%Z with (q + 16)%Z in Hwt by lia.
      subst wt.
      destruct (exec_seq_inv _ _ _ _ _ _ _ HrestE) as (leF & mF & HskF & HsetR).
      destruct (exec_skip_inv _ _ _ _ _ HskF) as [HF1 HF2]. subst leF mF.
      destruct (exec_set_inv _ _ _ _ _ _ _ HsetR) as (vr & Hevr & HleR & HmR).
      subst le''.
      apply (LowerClightCorrect.eval_Etempvar_inv ge) in Hevres.
      rewrite PTree.gss in Hevres. injection Hevres as Hevres. subst vr.
      exists wh, (PTree.set 3%positive (Vptr b (Ptrofs.repr (q + 16)))
                    (PTree.set 2%positive wh
                       (PTree.set 5%positive v1
                          (PTree.set 4%positive (Vptr b (Ptrofs.repr q)) ple)))).
      split; [exact Hload|].
      split; [rewrite PTree.gso by discriminate; apply PTree.gss|].
      split; [apply PTree.gss|].
      exact Hevr.
  Qed.

  Lemma grel_list_inv: forall es (W: world) m v x,
      list_elems v = Some es -> grel W m v x -> list_at W m v x.
  Proof.
    assert (HPM: Ptrofs.max_unsigned = 18446744073709551615%Z) by reflexivity.
    induction es as [|e es IH]; intros W m v x Hle GREL.
    - destruct (list_elems_inv v [] Hle) as [[Hv _] | (h & t & es' & _ & Hbad & _)];
        [|discriminate Hbad].
      subst v.
      destruct (proj1 (inv_top_list W m "Nil" [] x)
                  (LowerClightCorrect.val_rel_open reg fenv ge uei_top uai backend vbackend inv_top W m _ _ _ x GREL))
        as (b & q & es0 & Hown & Hle0 & Hx & Hq0 & Hfit & Hterm & Hlen & _).
      injection Hle0 as Hle0. subst es0. subst x.
      exists b, q, (@nil S.value), (@nil val).
      split; [exact Hown|].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact Hq0|].
      split; [exact Hfit|].
      apply cae_nil.
      + replace (q + 16 * Z.of_nat (Datatypes.length (@nil S.value)))%Z with q in Hterm
          by (simpl; lia). exact Hterm.
      + pose proof (Hlen 0%nat ltac:(simpl; lia)) as H0.
        replace (q + 16 * Z.of_nat 0 + 8)%Z with (q + 8)%Z in H0 by lia.
        replace (Datatypes.length (@nil S.value) - 0)%nat with 0%nat in H0 by (simpl; lia).
        exact H0.
    - destruct (list_elems_inv v (e :: es) Hle)
        as [[_ Hbad] | (h & t & es' & Hv & Hees & Het)]; [discriminate Hbad|].
      injection Hees as Hhe Hese. subst h es'. subst v.
      destruct (proj1 (inv_top_list W m "Cons" [e; t] x)
                  (LowerClightCorrect.val_rel_open reg fenv ge uei_top uai backend vbackend inv_top W m _ _ _ x GREL))
        as (b & q & es0 & Hown & Hle0 & Hx & Hq0 & Hfit & Hterm & Hlen & Hwds).
      rewrite Hle in Hle0. injection Hle0 as Hle0. subst es0. subst x.
      change (Datatypes.length (e :: es)) with (S (Datatypes.length es)) in Hfit.
      rewrite Nat2Z.inj_succ in Hfit.
      assert (Hqb: (q + 16 <= Ptrofs.max_unsigned)%Z) by lia.
      destruct (probe_cons W m e t b q (Etempvar 2%positive tvalp) Hq0 Hqb GREL)
        as (w0 & w1 & le0 & Hgh & Hgt & Hb0 & Hb1 & Hbridge).
      destruct (Hbridge w0 ltac:(apply eval_Etempvar; exact Hb0))
        as (wh & le3 & Hload & Hle32 & _ & Hevr).
      apply (LowerClightCorrect.eval_Etempvar_inv ge) in Hevr.
      rewrite Hle32 in Hevr. injection Hevr as Hevr. subst wh.
      destruct (probe_cons W m e t b q (Etempvar 3%positive tvalp) Hq0 Hqb GREL)
        as (u0 & u1 & le0' & Hgh' & Hgt' & Hb0' & Hb1' & Hbridge').
      destruct (Hbridge' u1 ltac:(apply eval_Etempvar; exact Hb1'))
        as (wh' & le3' & _ & _ & Hle33 & Hevr').
      apply (LowerClightCorrect.eval_Etempvar_inv ge) in Hevr'.
      rewrite Hle33 in Hevr'. injection Hevr' as Hevr'. subst u1.
      destruct (IH W m t (Vptr b (Ptrofs.repr (q + 16))) Het Hgt')
        as (b' & q' & es1 & xs1 & Hown1 & Hle1 & Hx1 & Hq1 & Hfit1 & Hae1).
      rewrite Het in Hle1. injection Hle1 as Hle1. subst es1.
      injection Hx1 as Hxb Hxq. subst b'.
      assert (Hqq: q' = (q + 16)%Z).
      { change (Ptrofs.unsigned (Ptrofs.repr (q + 16)) = Ptrofs.unsigned (Ptrofs.repr q'))
          in Hxq.
        rewrite !Ptrofs.unsigned_repr in Hxq by lia. symmetry; exact Hxq. }
      subst q'.
      exists b, q, (e :: es), (w0 :: xs1).
      split; [exact Hown|].
      split; [exact Hle|]. split; [reflexivity|]. split; [exact Hq0|].
      split; [change (Datatypes.length (e :: es)) with (S (Datatypes.length es));
              rewrite Nat2Z.inj_succ; lia|].
      eapply cae_cons.
      + exact Hload.
      + pose proof (Hlen 0%nat ltac:(simpl; lia)) as H0.
        replace (q + 16 * Z.of_nat 0 + 8)%Z with (q + 8)%Z in H0 by lia.
        change (Datatypes.length (e :: es) - 0)%nat with (S (Datatypes.length es)) in H0.
        exact H0.
      + exact Hgh.
      + exact Hae1.
  Qed.

  Variable alloc_ok: S.typename -> S.cname -> list S.value -> Prop.
  Variable alloc_ok_thunk: S.var -> list S.value -> Prop.
  Hypothesis alloc_ok_list: forall c vs,
      alloc_ok "List" c vs -> array_alloc_ok "List" c vs.

  Hypothesis inner_res_shape: forall t scrut_e lbrs def g sbody res_e g',
      mon_ok (inner_uei t scrut_e lbrs def g) (sbody, res_e) g' ->
      exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g').

  Hypothesis inner_uci_correct:
    forall t c exs g s re g',
      t <> "List" ->
      mon_ok (inner_uci t c exs g) (s, re) g' ->
      (Z.of_nat (Datatypes.length exs) <= Int.max_signed)%Z ->
      forall le (W: world) m vs xs,
        wfW W m ->
        Forall2 (fun e x => typeof e = tvalp /\
                   forall le2 m2, LowerClightCorrect.le_incr (gen_next g) le le2 ->
                                  mem_incr m m2 -> eval_expr ge empty_env le2 m2 e x) exs xs ->
        Forall2 (grel W m) vs xs ->
        forall argtypes,
          S.has_constructor reg t c argtypes ->
          Forall2 S.value_has_type vs argtypes ->
          Forall (S.wf_value reg) vs ->
          alloc_ok t c vs ->
        exists le' (W': world) m' x,
          Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
          wpresW W m W' m' /\
          wfW W' m' /\
          eval_expr ge empty_env le' m' re x /\
          grel W' m' (S.VConstr t c vs) x /\
          Ple (gen_next g) (gen_next g') /\
          LowerClightCorrect.le_incr (gen_next g) le le' /\
          (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).

  Lemma uci_correct:
    forall t c exs g s re g',
      mon_ok (ccuci reg inner_uci t c exs g) (s, re) g' ->
      (Z.of_nat (Datatypes.length exs) <= Int.max_signed)%Z ->
      forall le (W: world) m vs xs,
        wfW W m ->
        Forall2 (fun e x => typeof e = tvalp /\
                   forall le2 m2, LowerClightCorrect.le_incr (gen_next g) le le2 ->
                                  mem_incr m m2 -> eval_expr ge empty_env le2 m2 e x) exs xs ->
        Forall2 (grel W m) vs xs ->
        forall argtypes,
          S.has_constructor reg t c argtypes ->
          Forall2 S.value_has_type vs argtypes ->
          Forall (S.wf_value reg) vs ->
          alloc_ok t c vs ->
        exists le' (W': world) m' x,
          Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
          wpresW W m W' m' /\
          wfW W' m' /\
          eval_expr ge empty_env le' m' re x /\
          grel W' m' (S.VConstr t c vs) x /\
          Ple (gen_next g) (gen_next g') /\
          LowerClightCorrect.le_incr (gen_next g) le le' /\
          (exists ri, re = Etempvar ri tvalp /\ Plt ri (gen_next g')).
  Proof.
    intros t c exs g s re g' Hmon Hsmall le W m vs xs Hwf0 Hflds Hvr argtypes Hhc Hwt Hwf Halloc.
    destruct (String.eqb t "List") eqn:EList.
    - apply String.eqb_eq in EList; subst t.
      destruct (list_ctor c argtypes Hhc) as [[Ec Eat]|[Ec Eat]]; subst c argtypes.
      + inversion Hwt; subst. inversion Hvr; subst. inversion Hflds; subst.
        destruct (uci_nil_correct W g s re g' le m Hmon Hwf0)
          as (le' & W' & m' & x & Hexec & Hincr & Hwf' & Hev & Hla & Hple & Hfr & Hri).
        exists le', W', m', x.
        split; [exact Hexec|].
        split; [apply LowerClightCorrect.wle_wpres; exact Hincr|].
        split; [exact Hwf'|].
        split; [exact Hev|].
        split; [eapply list_at_grel; [reflexivity | exact Hla]|].
        split; [exact Hple|]. split; [exact Hfr|]. exact Hri.
      + inversion Hwt as [|hv ? vs1 ? Hhvt Hwt2]; subst.
        inversion Hwt2 as [|tv ? vs2 ? Htvt Hwt3]; subst.
        inversion Hwt3; subst.
        inversion Hvr as [|hv3 hx xs1 ? Hhvr Hvr2]; subst.
        inversion Hvr2 as [|tv3 tx xs2 ? Htvr Hvr3]; subst.
        inversion Hvr3; subst.
        inversion Hflds as [|he hx2 es1 ? Hhe_ Hflds2]; subst.
        inversion Hflds2 as [|te tx2 es2 ? Hte_ Hflds3]; subst.
        inversion Hflds3; subst.
        destruct Hhe_ as [Htyhe Hhe]. destruct Hte_ as [Htyte Hte].
        inversion Htvt as [tt0 tc0 targs0 Hvht |]; subst.
        destruct (proj1 (inv_top_list W m tc0 targs0 tx)
                    (LowerClightCorrect.val_rel_open reg fenv ge uei_top uai backend vbackend inv_top
                       W m _ _ _ tx Htvr))
          as (bt & qt & est & _ & Hest & _).
        pose proof (grel_list_inv est W m _ tx Hest Htvr) as Htla.
        destruct (uci_cons_correct W he te hv (S.VConstr "List" tc0 targs0) hx tx
                    g s re g' le m Hmon Htyhe Hhe Htyte Hte Hhvr Htla Hhvt Htvt
                    (alloc_ok_list "Cons" _ Halloc) Hwf0)
          as (le' & W' & m' & x & Hexec & Hincr & Hwf' & Hev & Hla & Hple & Hfr & Hri).
        exists le', W', m', x.
        split; [exact Hexec|].
        split; [apply LowerClightCorrect.wle_wpres; exact Hincr|].
        split; [exact Hwf'|].
        split; [exact Hev|].
        split.
        { destruct Hla as (bb & qq & ess & xss & Hoo & Hless & Hrest).
          eapply list_at_grel;
            [exact Hless
            | exists bb, qq, ess, xss; split; [exact Hoo | split; [exact Hless | exact Hrest]]]. }
        split; [exact Hple|]. split; [exact Hfr|]. exact Hri.
    - assert (HtL: t <> "List") by (apply String.eqb_neq; exact EList).
      unfold ccuci in Hmon. rewrite EList in Hmon.
      exact (inner_uci_correct t c exs g s re g' HtL Hmon Hsmall le W m vs xs Hwf0
               Hflds Hvr argtypes Hhc Hwt Hwf Halloc).
  Qed.

  Lemma cuei_res_shape: forall t scrut_e lbrs def g sbody res_e g',
      mon_ok (uei_top t scrut_e lbrs def g) (sbody, res_e) g' ->
      exists ri, res_e = Etempvar ri tvalp /\ Plt ri (gen_next g').
  Proof.
    intros t scrut_e lbrs def g sbody res_e g' Hmon.
    destruct (String.eqb t "List") eqn:EL.
    - apply String.eqb_eq in EL; subst t.
      rewrite uei_top_list in Hmon. unfold ccuei in Hmon.
      apply bind_inv in Hmon as [sv [g1 [Esv Hmon]]]. apply gensym_inv in Esv as [Hsv Hg1].
      apply bind_inv in Hmon as [lv [g2 [Elv Hmon]]]. apply gensym_inv in Elv as [Hlv Hg2].
      apply bind_inv in Hmon as [rs [g3 [Ers Hmon]]]. apply gensym_inv in Ers as [Hrs Hg3].
      apply ret_inv in Hmon as [Hsre Hg']. injection Hsre as Hsb Hre. subst res_e.
      subst sv lv rs g1 g2 g3.
      rewrite ?gen_next_mk in Hg'. rewrite Hg'. rewrite ?gen_next_mk.
      eexists; split; [reflexivity|]. unfold Plt; lia.
    - rewrite uei_top_default in Hmon by (apply String.eqb_neq; exact EL).
      eapply inner_res_shape; exact Hmon.
  Qed.

  Hypothesis constrs_small:
    forall t c ats, S.has_constructor reg t c ats ->
      (Z.of_nat (Datatypes.length ats) <= Int.max_signed)%Z.

  Variable custom_funs: list (S.var * custom_impl).

  Hypothesis fenv_arity:
    forall f fid n xs body tlab,
      fenv f = Some (fid, n) ->
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      n = Datatypes.length xs.

  Hypothesis fun_compiled:
    forall f fid n xs body tlab,
      fenv f = Some (fid, n) ->
      find (fun '(id, _) => String.eqb id f) custom_funs = None ->
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      exists bfid fn params rho s e g0 g1 g2,
        Genv.find_symbol ge fid = Some bfid /\
          Genv.find_funct ge (Vptr bfid Ptrofs.zero) = Some (Ctypes.Internal fn) /\
        fn_params fn = params /\
        fn_vars fn = [] /\
        fn_return fn = tvalp /\
        type_of_function fn = ty_fn_n (Datatypes.length xs) /\
        list_norepet (var_names (fn_params fn)) /\
        list_disjoint (var_names (fn_params fn)) (var_names (fn_temps fn)) /\
        fn_body fn = Ssequence s (Sreturn (Some e)) /\
        mon_ok (bind_params xs g0) (params, rho) g1 /\
        mon_ok (lower_exp fenv (ccuci reg inner_uci) uei_top uti uai rho body g1) (s, e) g2 /\
        typeof e = tvalp.

  Hypothesis Phi_wf:
    forall f xs body tlab,
      S.lookup_fun Phi f = Some (xs, body, tlab) -> exp_wf reg body.

  Hypothesis forward_sim_funcall_custom:
    forall f fid n fd xs body tlab vs v (W: world) m vals,
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      find (fun '(id, _) => String.eqb id f) custom_funs = Some (f, fd) ->
      fenv f = Some (fid, n) ->
      Datatypes.length xs = Datatypes.length vs ->
      S.eval reg alloc_ok alloc_ok_thunk Phi (S.extend_env_list S.ENil (map fst xs) vs) body v ->
      Forall (S.wf_value reg) vs ->
      Forall2 (grel W m) vs vals ->
      wfW W m ->
      exists (W': world) m' vres,
        has_call ge fid (ty_fn_n (Datatypes.length xs)) vals m m' vres /\
          wpresW W m W' m' /\
          wfW W' m' /\
          grel W' m' v vres.

  Hypothesis funs_small:
    forall f xs body tlab,
      S.lookup_fun Phi f = Some (xs, body, tlab) ->
      (Z.of_nat (Datatypes.length xs) + 1 <= Int.max_signed)%Z.

  Hypothesis uai_res_shape:
    forall k_e exs g sp pe g',
      mon_ok (uai k_e exs g) (sp, pe) g' ->
      exists ri, pe = Etempvar ri tvalp /\ Plt ri (gen_next g').

  Hypothesis uti_correct:
    forall f exs g s te g',
      mon_ok (uti f exs g) (s, te) g' ->
      (Z.of_nat (Datatypes.length exs) + 1 <= Int.max_signed)%Z ->
      forall le (W: world) m vs xs,
        wfW W m ->
        Forall2 (fun e x => typeof e = tvalp /\
                   forall le2 m2, le_incr (gen_next g) le le2 ->
                                  mem_incr m m2 -> eval_expr ge empty_env le2 m2 e x) exs xs ->
        Forall2 (grel W m) vs xs ->
        forall params body tlab,
          S.lookup_fun Phi f = Some (params, body, tlab) ->
          (Datatypes.length vs <= Datatypes.length params)%nat ->
          Forall (S.wf_value reg) vs ->
          alloc_ok_thunk f vs ->
          exists le' (W': world) m' x,
            Clight2.exec_stmt ge empty_env le m s E0 le' m' Out_normal /\
            wpresW W m W' m' /\
            wfW W' m' /\
            eval_expr ge empty_env le' m' te x /\
            grel W' m' (S.VThunk f vs) x /\
            Ple (gen_next g) (gen_next g') /\
            le_incr (gen_next g) le le' /\
            (exists ri, te = Etempvar ri tvalp /\ Plt ri (gen_next g')).

  Definition forward_sim_array :=
    LowerClightCorrect.forward_sim reg fenv Phi ge alloc_ok alloc_ok_thunk (ccuci reg inner_uci) uei_top uti uai
      backend vbackend wf_extra inv_top
      custom_funs constrs_small uci_correct funs_small uti_correct cuei_res_shape uai_res_shape
      fenv_arity fun_compiled forward_sim_funcall_custom Phi_wf.

End ArrayBackend.
