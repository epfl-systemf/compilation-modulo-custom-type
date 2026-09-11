(** * Hash-consing [u = B of bool | Pair of (u * u)]

    Stage 3.  The shape is stage 2's, with one difference that changes the
    character of the problem: the leaf constructor now carries a payload, and
    that payload is a [bool] -- a type this layer does **not** own.

    So the layer has to know something about a representation it did not
    choose.  It gets that the same way [Hashcons.v] gets [inv_mine]: as a
    pinning hypothesis about [inv] at the inner backend's type, discharged by
    whoever instantiates the stack.  That is the composition point between two
    layers with different representations, and it is what stage 3 adds over
    stage 2.

    The interning itself does not change.  [B false] and [B true] are two
    *pre-allocated* nodes, exactly like stage 2's [Done] -- there are only two
    of them, so they need neither the memo nor the counter -- and [Pair] reuses
    stage 2's protocol unchanged. *)

From Stdlib Require Import List Lia ZArith Bool.
Export ListNotations.

From MetaRocq.Utils Require Import bytestring All_Forall MRList ReflectEq.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq Require Import EWcbvEvalNamed.
From Malfunction Require Import utils_array SemanticsSpec Malfunction Compile
     CompileCorrect HeapFacts Hashcons HashconsRec Mcase.

Open Scope bs.
Open Scope list_scope.

Arguments SemanticsSpec.eval {_ _}.

Opaque Malfunction.Int63.wB.
Opaque PArray.max_length.

(** ** The leaf table

    The layer never learns *which* value represents [false] and which [true].
    The payload is used as an **opaque index**: it is stored in the node and
    used to address the leaf table, and never compared against a literal.  What
    the layer needs of the inner representation is therefore only

      - that it is an integer in a known bounded range (so it can index), and
      - that it is **injective** (so an id still determines a value).

    Both are properties of the inner backend, not knowledge of it. *)

Definition hb_lflags : Ident.t := "$hb_lflags".
Definition hb_lvals  : Ident.t := "$hb_lvals".
Definition hb_lx     : Ident.t := "$hb_lx".

(* Allocate a leaf without interning it: sentinel id, no table traffic.  The
   fallback when the shared id counter has run out, exactly as for [Pair]. *)
Definition hb_alloc_leaf (K : nat) : Malfunction.t :=
  Mvecnew (Array, hc_num 1,
           Mblock (int_of_nat 0, [hc_num K; Mvar hb_lx])).

Definition hb_intern_leaf : Malfunction.t :=
  Mlet ([Named (hr_cell,
                Mvecnew (Array, hc_num 1,
                         Mblock (int_of_nat 0, [Mvar hr_nid; Mvar hb_lx])))],
    Mlet ([Unnamed (Mvecset (Array, Mglobal hb_lvals,  Mvar hb_lx, Mvar hr_cell));
           Unnamed (Mvecset (Array, Mglobal hb_lflags, Mvar hb_lx, hc_num 1));
           Unnamed (Mvecset (Array, Mglobal hr_next, hc_num 0,
                             hr_add (Mvar hr_nid) (hc_num 1)))],
          Mvar hr_cell)).

(* Intern a leaf: the enumeration protocol of [Hashcons.v], with the slot
   addressed by the payload. *)
Definition hb_constr_b (K : nat) (e0 : Malfunction.t) : Malfunction.t :=
  Mapply (Mlambda ([hb_lx],
    Mswitch
      (Mvecget (Array, Mglobal hb_lflags, Mvar hb_lx),
       [ ([hc_at 0],
          Mlet ([Named (hr_nid, Mvecget (Array, Mglobal hr_next, hc_num 0))],
            Mswitch (hr_lt (Mvar hr_nid) (hc_num K),
              [ ([hc_at 0], hb_alloc_leaf K)
              ; ([hc_at 1], hb_intern_leaf) ])))
       ; ([hc_at 1], Mvecget (Array, Mglobal hb_lvals, Mvar hb_lx)) ])),
   [e0]).

Definition hb_constr (K : nat) (m : nat) (es : list Malfunction.t) : Malfunction.t :=
  match m, es with
  | 0, [e0] => hb_constr_b K e0
  | _, [e0; e1] => hr_constr_pair K e0 e1
  | _, _ => Mstring "hb: bad constructor application"
  end.

(* Both constructors store their payload in the node's own block, so the
   eliminator reads fields the same way for a leaf and for a pair. *)
Definition hb_br (discr : Malfunction.t) (nms : list Ident.t)
    (b : Malfunction.t) : Malfunction.t :=
  match nms with
  | [] => b
  | [_] => Mapply_ (Mlambda_ (nms, b), [ hr_fld 1 discr ])
  | _   => Mapply_ (Mlambda_ (nms, b), [ hr_fld 1 discr ; hr_fld 2 discr ])
  end.

Definition hb_elim (discr : Malfunction.t)
    (brs : list (list Ident.t * Malfunction.t)) : Malfunction.t :=
  Mswitch (hr_payload discr,
           mapi (fun i '(nms, b) => ([Tag (int_of_nat i)], hb_br discr nms b)) brs).

Lemma hb_constr_wf K m es t' : hb_constr K m es <> Malfunction.Mapply (t', []).
Proof.
  unfold hb_constr. destruct m, es as [ | e0 [ | e1 [ | ] ] ];
    try discriminate; try apply hr_constr_wf.
Qed.

Lemma hb_elim_wf discr brs t' : hb_elim discr brs <> Malfunction.Mapply (t', []).
Proof. unfold hb_elim. discriminate. Qed.

(** ** The graph invariant

    [R] is the inner backend's relation on leaf values.  The layer stores
    whatever [R] produced and requires nothing of its shape -- only, for
    [hb_denotes_det], that [R] is injective. *)

Inductive hb_denotes `{Heap} (mine : Kernames.inductive)
    (R : EWcbvEvalNamed.value -> SemanticsSpec.value -> Prop)
    (W : world hr_backend) (h : heap)
  : SemanticsSpec.value -> EWcbvEvalNamed.value -> Prop :=
| hbd_leaf p i vb xb :
    W p = Some tt ->
    R vb xb ->
    deref h p [Block (int_of_nat 0, [hr_int i; xb])] ->
    hb_denotes mine R W h (Vec (Array, p)) (vConstruct mine 0 [vb])
| hbd_pair p i y0 y1 v0 v1 :
    W p = Some tt ->
    deref h p [Block (int_of_nat 1, [hr_int i; y0; y1])] ->
    hb_denotes mine R W h y0 v0 ->
    hb_denotes mine R W h y1 v1 ->
    hb_denotes mine R W h (Vec (Array, p)) (vConstruct mine 1 [v0; v1]).

Lemma hb_denotes_wlek `{Heap} mine R (W W' : world hr_backend) (h h' : heap)
    (x : SemanticsSpec.value) (v : EWcbvEvalNamed.value) :
  wlek tt W h W' h' -> hb_denotes mine R W h x v -> hb_denotes mine R W' h' x v.
Proof.
  intros [Hx Hp] Hd. induction Hd.
  - eapply hbd_leaf; [ now apply Hx | eassumption | now apply Hp ].
  - eapply hbd_pair; [ now apply Hx | now apply Hp | assumption | assumption ].
Qed.

Lemma hb_denotes_shape `{Heap} mine R W h y w :
  hb_denotes mine R W h y w -> exists p, y = Vec (Array, p).
Proof. intros Hd; inversion Hd; subst; eexists; reflexivity. Qed.

Lemma hb_denotes_cases `{Heap} mine R W h p v :
  hb_denotes mine R W h (Vec (Array, p)) v ->
  (exists i vb xb, v = vConstruct mine 0 [vb] /\ W p = Some tt /\ R vb xb
            /\ deref h p [Block (int_of_nat 0, [hr_int i; xb])])
  \/ (exists i y0 y1 v0 v1, v = vConstruct mine 1 [v0; v1] /\ W p = Some tt
            /\ deref h p [Block (int_of_nat 1, [hr_int i; y0; y1])]
            /\ hb_denotes mine R W h y0 v0 /\ hb_denotes mine R W h y1 v1).
Proof. intros Hd; inversion Hd; subst; [ left | right ]; eauto 10. Qed.

(* A cell denotes at most one value.  The leaf case is where the assumption on
   the inner backend is actually used -- and it is *injectivity*, nothing more:
   the cell pins the stored payload, and injectivity turns that into the value. *)
Lemma hb_denotes_det `{Heap} (HF : HeapFacts) mine R W h x v v' :
  (forall vb vb' xb, R vb xb -> R vb' xb -> vb = vb') ->
  hb_denotes mine R W h x v -> hb_denotes mine R W h x v' -> v = v'.
Proof.
  intros Rinj Hd. revert v'.
  induction Hd as [ p i vb xb Hown HR Hdr
                  | p i y0 y1 v0 v1 Hown Hdr Hd0 IH0 Hd1 IH1 ];
    intros v' Hd';
    destruct (hb_denotes_cases _ _ _ _ _ _ Hd')
      as [ (j & wb & zb & -> & Hoq & HRq & Hdq)
         | (j & z0 & z1 & w0 & w1 & -> & Hoq & Hdq & Hq0 & Hq1) ].
  - pose proof (hf_deref_det _ _ _ _ Hdr Hdq) as Heq.
    injection Heq as Hi Hx. subst zb.
    now rewrite (Rinj _ _ _ HR HRq).
  - exfalso. pose proof (hf_deref_det _ _ _ _ Hdr Hdq) as Heq. discriminate Heq.
  - exfalso. pose proof (hf_deref_det _ _ _ _ Hdr Hdq) as Heq. discriminate Heq.
  - pose proof (hf_deref_det _ _ _ _ Hdr Hdq) as Heq.
    injection Heq as Hi Hz0 Hz1. subst z0 z1.
    f_equal. f_equal; [ eapply IH0; exact Hq0 | f_equal; eapply IH1; exact Hq1 ].
Qed.

(* A node in the graph always has a readable id. *)
Lemma hb_denotes_node_id `{Heap} mine R W h x v :
  (3 <= int_to_nat PArray.max_length)%nat ->
  hb_denotes mine R W h x v -> exists i, hr_node_id h x i.
Proof.
  intros Hml Hd.
  destruct Hd as [ p i vb xb Hown HR Hdr | p i y0 y1 v0 v1 Hown Hdr _ _ ].
  - exists i, 0, [hr_int i; xb].
    split; [ eexists; split; [ reflexivity | exact Hdr ] | ].
    cbn. split; [ repeat constructor | ].
    split; [ eapply Nat.le_trans; [ | exact Hml ]; repeat constructor
           | reflexivity ].
  - exists i, 1, [hr_int i; y0; y1].
    split; [ eexists; split; [ reflexivity | exact Hdr ] | ].
    cbn. split; [ repeat constructor | ].
    split; [ exact Hml | reflexivity ].
Qed.

(* Read a denotation as the cell it is rooted at, at the id the caller names. *)
Lemma hb_denotes_cell `{Heap} (HF : HeapFacts) mine R W h y w j :
  hb_denotes mine R W h y w -> hr_node_id h y j ->
  exists p tag fs, y = Vec (Array, p) /\ hr_node_at W h p j tag fs.
Proof.
  intros Hdy Hjy.
  destruct (hb_denotes_shape _ _ _ _ _ _ Hdy) as [p ->].
  destruct (hb_denotes_cases _ _ _ _ _ _ Hdy)
    as [ (k & vb & xb & -> & Hown & HR & Hdr)
       | (k & z0 & z1 & w0 & w1 & -> & Hown & Hdr & _ & _) ];
    [ exists p, (int_of_nat 0), [xb] | exists p, (int_of_nat 1), [z0; z1] ];
    (split; [ reflexivity | split; [ exact Hown | ] ];
     destruct Hjy as (t & f & (p' & Hxp & Hdp) & _ & _ & Hn0);
     injection Hxp as <-;
     pose proof (hf_deref_det _ _ _ _ Hdr Hdp) as Heq;
     injection Heq as Ht Hf; rewrite <- Hf in Hn0; cbn [nth] in Hn0;
     unfold hr_int; rewrite <- Hn0; exact Hdr).
Qed.

(* Two cells holding the same block denote the same value. *)
Lemma hb_denotes_same_cell `{Heap} (HF : HeapFacts) mine R W h p q i tag fs v :
  hr_node_at W h p i tag fs -> hr_node_at W h q i tag fs ->
  hb_denotes mine R W h (Vec (Array, p)) v ->
  hb_denotes mine R W h (Vec (Array, q)) v.
Proof.
  intros [Hop Hdp] [Hoq Hdq] Hd.
  destruct (hb_denotes_cases _ _ _ _ _ _ Hd)
    as [ (k & vb & xb & -> & Ho & HR & Hdr)
       | (k & z0 & z1 & w0 & w1 & -> & Ho & Hdr & Hq0 & Hq1) ];
    pose proof (hf_deref_det _ _ _ _ Hdr Hdp) as Heq;
    injection Heq as Ht Hk Hfs;
    rewrite <- Ht, <- Hfs in Hdq; unfold hr_int in Hdq; rewrite <- Hk in Hdq.
  - eapply hbd_leaf; [ exact Hoq | exact HR | exact Hdq ].
  - eapply hbd_pair; [ exact Hoq | exact Hdq | exact Hq0 | exact Hq1 ].
Qed.


(** ** Building a [Pair]: stage 2's assembly, over stage 3's relation

    Every world-level lemma it uses is stated over *cells* and mentions neither
    a denotation relation nor any layer-specific data, so all of it is reused
    verbatim.  Only the denotation work differs. *)

Section hb_pair_build.
  Context `{Heap}.
  Context (HF : HeapFacts).
  Variable mine : Kernames.inductive.
  Variable R : EWcbvEvalNamed.value -> SemanticsSpec.value -> Prop.
  Variable K : nat.
  Variable hptr mptr nptr dptr : pointer.
  Variable Leaf : world hr_backend -> heap -> Prop.
  Hypothesis Leaf_step :
    forall (W : world hr_backend) (h h' : heap) (c : pointer),
      W c = None -> ~ hf_alloc h c ->
      W hptr = None -> W mptr = None -> W nptr = None ->
      (forall q, hf_alloc h q -> hf_alloc h' q) ->
      (forall p ws, p <> c -> p <> hptr -> p <> mptr -> p <> nptr ->
         deref h p ws -> deref h' p ws) ->
      Leaf W h -> Leaf (hr_own HF W c) h'.
  Variable globals : list (Ident.t * SemanticsSpec.value).

  Hypothesis Hgo : hr_tables_ok hptr mptr nptr globals.
  Hypothesis Hroom : forall h : heapGen SemanticsSpec.value, hf_room h.
  Hypothesis HKwb : (Z.of_nat K < Malfunction.Int63.wB)%Z.
  Hypothesis HKK : (Z.of_nat (K * K) < 2 ^ 62)%Z.
  Hypothesis Hml : (3 < int_to_nat PArray.max_length)%nat.

  Local Notation WF := (hr_wf_world HF K hptr mptr nptr Leaf).

  Lemma hb_pair_build (locals : Malfunction.Ident.Map.t)
      (Wn : world hr_backend) (hn : heap)
      (y0 y1 : SemanticsSpec.value) (v0 v1 : EWcbvEvalNamed.value) :
    WF Wn hn ->
    hb_denotes mine R Wn hn y0 v0 -> hb_denotes mine R Wn hn y1 v1 ->
    Malfunction.Ident.Map.find hr_x0 locals = y0 ->
    Malfunction.Ident.Map.find hr_x1 locals = y1 ->
    exists W' h' x,
      SemanticsSpec.eval globals locals hn (hr_pair_body K) h' x /\
      wlek tt Wn hn W' h' /\ WF W' h' /\
      hb_denotes mine R W' h' x (vConstruct mine 1 [v0; v1]).
  Proof.
    intros Hwf Hd0 Hd1 He0 He1.
    destruct Hgo as (Hgh & Hgm & Hgn).
    assert (Hml3 : (3 <= int_to_nat PArray.max_length)%nat)
      by (apply Nat.lt_le_incl; exact Hml).
    assert (Hx0 : SemanticsSpec.eval globals locals hn (Mvar hr_x0) hn y0)
      by (eapply eval_Mvar; symmetry; exact He0).
    assert (Hx1 : SemanticsSpec.eval globals locals hn (Mvar hr_x1) hn y1)
      by (eapply eval_Mvar; symmetry; exact He1).
    destruct (hb_denotes_node_id _ _ _ _ _ _ Hml3 Hd0) as [i0 Hi0].
    destruct (hb_denotes_node_id _ _ _ _ _ _ Hml3 Hd1) as [i1 Hi1].
    (* the children, as cells *)
    destruct (hb_denotes_cell HF mine R Wn hn _ _ _ Hd0 Hi0)
      as (r0 & u0 & g0 & Hy0 & Hcr0).
    destruct (hb_denotes_cell HF mine R Wn hn _ _ _ Hd1 Hi1)
      as (r1 & u1 & g1 & Hy1 & Hcr1).
    (* the un-memoised fallback, used by three of four paths *)
    destruct (hr_plain_world HF K hptr mptr nptr Leaf Leaf_step Hroom Wn hn y0 y1 Hwf)
      as (cp & hAp & hBp & Hfrp & HuAp & Hwlekp & Hwfp & Hcellp).
    assert (Hevp : SemanticsSpec.eval globals locals hn (hr_alloc_plain K 1) hBp
                     (Vec (Array, cp)))
      by (eapply hr_plain_eval with (x0 := y0) (x1 := y1) (tag := 1);
          [ exact Hx0 | exact Hx1 | exact HKwb | exact hc_wb_1
          | exact Hml | exact Hfrp | exact HuAp ]).
    assert (Hdenp : hb_denotes mine R (hr_own HF Wn cp) hBp (Vec (Array, cp))
                      (vConstruct mine 1 [v0; v1])).
    { eapply hbd_pair;
        [ exact (proj1 Hcellp) | exact (proj2 Hcellp)
        | eapply hb_denotes_wlek; [ exact Hwlekp | exact Hd0 ]
        | eapply hb_denotes_wlek; [ exact Hwlekp | exact Hd1 ] ]. }
    destruct (Nat.ltb_spec i0 K) as [Hi0K | Hi0K];
      [ destruct (Nat.ltb_spec i1 K) as [Hi1K | Hi1K] | ].
    - (* both ids in range: consult the memo *)
      pose proof Hwf as Hwf0.
      destruct Hwf as (nfr & flags & memo & nxtc & Hhn & Hmn & Hnn & Hhm & Hhp & Hmp & Hah & Ham & Han & Hdh & Llh & Hdm & Llm & Hdn & Lln & Hn0 & HnxK & HLeaf & Hdet & Hlt & Hmemo & Hflg & Hoal & Hder).
      assert (HkeyKK : i0 * K + i1 < K * K) by (clear - Hi0K Hi1K; nia).
      assert (HbM : (Z.of_nat (i0 * K) < 2 ^ 62)%Z)
        by (eapply Z.le_lt_trans; [ | exact HKK ];
            apply (proj1 (Nat2Z.inj_le _ _)); clear - HkeyKK; nia).
      assert (HbK : (Z.of_nat (i0 * K + i1) < 2 ^ 62)%Z)
        by (eapply Z.le_lt_trans; [ | exact HKK ];
            apply (proj1 (Nat2Z.inj_le _ _)); clear - HkeyKK; nia).
      assert (Hlthk : i0 * K + i1 < List.length flags)
        by (rewrite Llh; exact HkeyKK).
      assert (Hltmk : i0 * K + i1 < List.length memo)
        by (rewrite Llm; exact HkeyKK).
      assert (Hltn : 0 < List.length nxtc)
        by (rewrite Lln; repeat constructor).
      destruct (Hflg _ HkeyKK) as [Hmiss | Hhit].
      + destruct (Nat.ltb_spec nfr K) as [HnfrK | HnfrK].
        * (* room left: intern *)
          assert (Hnfr1 : (Z.of_nat (nfr + 1) < 2 ^ 62)%Z)
            by (eapply Z.le_lt_trans; [ | exact HKK ];
                apply (proj1 (Nat2Z.inj_le _ _)); clear - HnfrK HkeyKK; nia).
          destruct (hf_fresh_exists hn (Hroom hn)) as (cptr & hA & Hfr).
          destruct (hf_update_exists hA cptr
                      [Block (int_of_nat 1,
                              [hr_int nfr; Vec (Array, r0); Vec (Array, r1)])])
            as (hB & HuA).
          destruct (hf_update_exists hB mptr
                      (List.set memo (i0 * K + i1) (Vec (Array, cptr)))) as (hC & HuB).
          destruct (hf_update_exists hC hptr
                      (List.set flags (i0 * K + i1) (hr_int 1))) as (hD & HuC).
          destruct (hf_update_exists hD nptr
                      (List.set nxtc 0 (hr_int (nfr + 1)))) as (hE & HuD).
          destruct (hr_intern_world HF K hptr mptr nptr Leaf Leaf_step Wn hn r0 r1 i0 i1 nfr
                      u0 u1 g0 g1 flags memo nxtc cptr hA hB hC hD hE
                      Hwf0 Hcr0 Hcr1 Hi0K Hi1K HnfrK Hdh Hdm Hdn Hn0
                      Hfr HuA HuB HuC HuD) as (Hwlek & Hwf' & Hcnew).
          exists (hr_own HF Wn cptr), hE, (Vec (Array, cptr)).
          split; [ | split; [ exact Hwlek | split; [ exact Hwf' | ] ] ].
          -- eapply hr_body_step; [ exact He0 | exact He1 | exact Hi0 | exact Hi1
                                  | exact HKwb | ].
             rewrite (proj2 (Nat.ltb_lt _ _) Hi0K),
                     (proj2 (Nat.ltb_lt _ _) Hi1K); cbn [andb].
             rewrite <- Hy0, <- Hy1 in HuA.
             eapply hr_pair_miss with (hptr := hptr) (mptr := mptr) (nptr := nptr)
               (x0 := y0) (x1 := y1) (a := i0) (b := i1) (nid := nfr)
               (has := flags) (memo := memo) (nxt := nxtc) (cptr := cptr)
               (hA := hA) (hB := hB) (hC := hC) (hD := hD).
             all: solve [ assumption | now apply not_eq_sym | exact Hnfr1 ].
          -- eapply hbd_pair;
               [ exact (proj1 Hcnew) | exact (proj2 Hcnew)
               | rewrite <- Hy0; eapply hb_denotes_wlek; [ exact Hwlek | exact Hd0 ]
               | rewrite <- Hy1; eapply hb_denotes_wlek; [ exact Hwlek | exact Hd1 ] ].
        * (* counter exhausted: fall back *)
          exists (hr_own HF Wn cp), hBp, (Vec (Array, cp)).
          split; [ | split; [ exact Hwlekp | split; [ exact Hwfp | exact Hdenp ] ] ].
          eapply hr_body_step; [ exact He0 | exact He1 | exact Hi0 | exact Hi1
                               | exact HKwb | ].
          rewrite (proj2 (Nat.ltb_lt _ _) Hi0K),
                  (proj2 (Nat.ltb_lt _ _) Hi1K); cbn [andb].
          eapply hr_pair_full with (hptr := hptr) (nptr := nptr)
            (x0 := y0) (x1 := y1) (a := i0) (b := i1) (nid := nfr)
            (has := flags) (nxt := nxtc) (cptr := cp) (hA := hAp).
          all: solve [ assumption | now apply not_eq_sym ].
      + (* the slot is taken: reuse the memoised node *)
        destruct (Hmemo _ HkeyKK Hhit)
          as (j0 & j1 & q0 & q1 & q & j & w0 & gq0 & w1 & gq1 &
              Hq0 & Hq1 & Hj0 & Hj1 & Hk & Hslot & Hcq).
        destruct (hr_key_inj K i0 i1 j0 j1 Hi1K Hj1 Hk) as [<- <-].
        (* my children and the memo's carry the same ids, so by the invariant
           they hold the same block, and the denotation moves across *)
        destruct (Hdet _ _ _ _ _ _ _ Hi0K Hcr0 Hq0) as [Ht0 Hf0].
        destruct (Hdet _ _ _ _ _ _ _ Hi1K Hcr1 Hq1) as [Ht1 Hf1].
        assert (Hd0q : hb_denotes mine R Wn hn (Vec (Array, q0)) v0).
        { eapply (hb_denotes_same_cell HF mine R Wn hn r0 q0 i0 u0 g0);
            [ exact Hcr0 | rewrite Ht0, Hf0; exact Hq0 | rewrite <- Hy0; exact Hd0 ]. }
        assert (Hd1q : hb_denotes mine R Wn hn (Vec (Array, q1)) v1).
        { eapply (hb_denotes_same_cell HF mine R Wn hn r1 q1 i1 u1 g1);
            [ exact Hcr1 | rewrite Ht1, Hf1; exact Hq1 | rewrite <- Hy1; exact Hd1 ]. }
        exists Wn, hn, (Vec (Array, q)).
        split; [ | split; [ apply wlek_refl | split; [ exact Hwf0 | ] ] ].
        * eapply hr_body_step; [ exact He0 | exact He1 | exact Hi0 | exact Hi1
                               | exact HKwb | ].
          rewrite (proj2 (Nat.ltb_lt _ _) Hi0K),
                  (proj2 (Nat.ltb_lt _ _) Hi1K); cbn [andb].
          rewrite <- Hslot.
          eapply hr_pair_hit with (hptr := hptr) (mptr := mptr)
            (x0 := y0) (x1 := y1) (a := i0) (b := i1)
            (has := flags) (memo := memo).
          all: solve [ assumption | now apply not_eq_sym ].
        * eapply hbd_pair;
            [ exact (proj1 Hcq) | exact (proj2 Hcq) | exact Hd0q | exact Hd1q ].
    - (* second id out of range *)
      exists (hr_own HF Wn cp), hBp, (Vec (Array, cp)).
      split; [ | split; [ exact Hwlekp | split; [ exact Hwfp | exact Hdenp ] ] ].
      eapply hr_body_step; [ exact He0 | exact He1 | exact Hi0 | exact Hi1
                           | exact HKwb | ].
      rewrite (proj2 (Nat.ltb_lt _ _) Hi0K), (proj2 (Nat.ltb_ge _ _) Hi1K).
      cbn [andb]. exact Hevp.
    - (* first id out of range *)
      exists (hr_own HF Wn cp), hBp, (Vec (Array, cp)).
      split; [ | split; [ exact Hwlekp | split; [ exact Hwfp | exact Hdenp ] ] ].
      eapply hr_body_step; [ exact He0 | exact He1 | exact Hi0 | exact Hi1
                           | exact HKwb | ].
      rewrite (proj2 (Nat.ltb_ge _ _) Hi0K). cbn [andb]. exact Hevp.
  Qed.
End hb_pair_build.

(** ** Interning a leaf

    The enumeration protocol of [Hashcons.v], with the slot addressed by the
    payload.  Note that the payload is only ever *subscripted with* and
    *stored* -- never compared against anything. *)

Section hb_leaf.
  Context `{Heap}.
  Context (HF : HeapFacts).
  Variable globals : list (Ident.t * SemanticsSpec.value).
  Variable lfptr lvptr nptr : pointer.
  Hypothesis Hin_f : In (hb_lflags, Vec (Array, lfptr)) globals.
  Hypothesis Hin_v : In (hb_lvals,  Vec (Array, lvptr)) globals.
  Hypothesis Hin_n : In (hr_next,   Vec (Array, nptr))  globals.
  Hypothesis Hvf : lvptr <> lfptr.
  Hypothesis Hnf : nptr <> lfptr.
  Hypothesis Hnv : nptr <> lvptr.

  Lemma hb_leaf_hit (locals : Malfunction.Ident.Map.t) (h0 h : heap)
      (e0 : Malfunction.t) (K n : nat) (lf lv : list SemanticsSpec.value) :
    deref h lfptr lf -> deref h lvptr lv ->
    SemanticsSpec.eval globals locals h0 e0 h (value_Int (Int, Z.of_nat n)) ->
    (n < List.length lf)%nat -> (n < List.length lv)%nat ->
    nth n lf (fail "") = value_Int (Int, 1%Z) ->
    SemanticsSpec.eval globals locals h0 (hb_constr_b K e0) h
      (nth n lv (fail "")).
  Proof.
    intros Hdf Hdv He0 Hltf Hltv Hflag.
    unfold hb_constr_b.
    eapply eval_app_sing; [ eapply eval_lambda_sing | exact He0 | ].
    eapply eval_switch.
    - eapply hr_get;
        [ eapply eval_global; exact Hin_f | exact Hdf | hr_var | exact Hltf ].
    - rewrite Hflag. cbn [find_match List.existsb cond hc_at].
      rewrite (to_Z_int_of_nat 0 hc_wb_0), (to_Z_int_of_nat 1 hc_wb_1).
      cbn. reflexivity.
    - eapply hr_get;
        [ eapply eval_global; exact Hin_v | exact Hdv | hr_var | exact Hltv ].
  Qed.

  Lemma hb_leaf_miss (locals : Malfunction.Ident.Map.t)
      (h0 h hA hB hC hD hE : heap) (e0 : Malfunction.t) (K n nid : nat)
      (lf lv nxtc : list SemanticsSpec.value) (cptr : pointer) :
    deref h lfptr lf -> deref h lvptr lv -> deref h nptr nxtc ->
    hf_alloc h lfptr -> hf_alloc h lvptr -> hf_alloc h nptr ->
    SemanticsSpec.eval globals locals h0 e0 h (value_Int (Int, Z.of_nat n)) ->
    (Z.of_nat (nid + 1) < 2 ^ 62)%Z ->
    (n < List.length lf)%nat -> (n < List.length lv)%nat ->
    nth n lf (fail "") = value_Int (Int, 0%Z) ->
    (0 < List.length nxtc)%nat ->
    nth 0 nxtc (fail "") = value_Int (Int, Z.of_nat nid) ->
    (nid < K)%nat ->
    (Z.of_nat K < Malfunction.Int63.wB)%Z ->
    (3 < int_to_nat PArray.max_length)%nat ->
    fresh h cptr hA ->
    update hA cptr
      [Block (int_of_nat 0, [value_Int (Int, Z.of_nat nid);
                             value_Int (Int, Z.of_nat n)])] hB ->
    update hB lvptr (List.set lv n (Vec (Array, cptr))) hC ->
    update hC lfptr (List.set lf n (value_Int (Int, 1%Z))) hD ->
    update hD nptr (List.set nxtc 0 (value_Int (Int, Z.of_nat (nid + 1)))) hE ->
    SemanticsSpec.eval globals locals h0 (hb_constr_b K e0) hE (Vec (Array, cptr)).
  Proof.
    intros Hdf Hdv Hdn Haf Hav Han He0 Hb1 Hltf Hltv Hflag Hltn Hnxt HnidK HKwb
           Hml Hfr HuA HuB HuC HuD.
    pose proof (hf_fresh_new _ _ _ Hfr) as Hnew.
    assert (Hcf : cptr <> lfptr) by (intros ->; exact (Hnew Haf)).
    assert (Hcv : cptr <> lvptr) by (intros ->; exact (Hnew Hav)).
    assert (Hcn : cptr <> nptr) by (intros ->; exact (Hnew Han)).
    assert (HdvB : deref hB lvptr lv)
      by (eapply hf_update_other; [ exact HuA | congruence | ];
          eapply hf_fresh_deref; eauto).
    assert (HdfC : deref hC lfptr lf)
      by (eapply hf_update_other; [ exact HuB | congruence | ];
          eapply hf_update_other; [ exact HuA | congruence | ];
          eapply hf_fresh_deref; eauto).
    assert (HdnD : deref hD nptr nxtc)
      by (eapply hf_update_other; [ exact HuC | congruence | ];
          eapply hf_update_other; [ exact HuB | congruence | ];
          eapply hf_update_other; [ exact HuA | congruence | ];
          eapply hf_fresh_deref; eauto).
    unfold hb_constr_b.
    eapply eval_app_sing; [ eapply eval_lambda_sing | exact He0 | ].
    eapply eval_switch.
    - eapply hr_get;
        [ eapply eval_global; exact Hin_f | exact Hdf | hr_var | exact Hltf ].
    - rewrite Hflag. cbn [find_match List.existsb cond hc_at].
      rewrite (to_Z_int_of_nat 0 hc_wb_0). cbn. reflexivity.
    - eapply eval_let_named.
      { eapply hr_get; [ eapply eval_global; exact Hin_n | exact Hdn
                       | eapply hr_num_eval; exact hc_wb_0 | exact Hltn ]. }
      rewrite Hnxt.
      eapply eval_let_body.
      (* is there an id left? *)
      eapply eval_switch.
      { eapply hr_lt_true;
          [ hr_var | eapply hr_num_eval; exact HKwb | exact HnidK ]. }
      { cbn [find_match List.existsb cond hc_at].
        rewrite (to_Z_int_of_nat 0 hc_wb_0), (to_Z_int_of_nat 1 hc_wb_1).
        cbn. reflexivity. }
      unfold hb_intern_leaf.
      eapply eval_let_named.
      { eapply eval_vecnew_array.
        - eapply hr_num_eval; exact hc_wb_1.
        - apply Nat2Z.is_nonneg.
        - rewrite Nat2Z.id. eapply Nat.le_trans;
            [ | apply Nat.lt_le_incl; exact Hml ]; repeat constructor.
        - eapply eval_block.
          + repeat (econstructor; [ hr_var | ]). econstructor.
          + cbn. eapply Nat.lt_trans; [ | exact Hml ]; repeat constructor.
        - exact Hfr.
        - rewrite Nat2Z.id. cbn. exact HuA. }
      eapply eval_let_body.
      eapply eval_let_unnamed.
      { eapply hr_set; [ eapply eval_global; exact Hin_v | exact HdvB
                       | hr_var | exact Hltv | hr_var | exact HuB ]. }
      eapply eval_let_unnamed.
      { eapply hr_set; [ eapply eval_global; exact Hin_f | exact HdfC
                       | hr_var | exact Hltf
                       | eapply hr_num_eval; exact hc_wb_1 | exact HuC ]. }
      eapply eval_let_unnamed.
      { eapply hr_set; [ eapply eval_global; exact Hin_n | exact HdnD
                       | eapply hr_num_eval; exact hc_wb_0 | exact Hltn
                       | | exact HuD ].
        eapply hr_add_eval;
          [ hr_var | eapply hr_num_eval; exact hc_wb_1 | exact Hb1 ]. }
      eapply eval_let_body. hr_var.
  Qed.

  (* The counter has run out: allocate an un-interned leaf with the sentinel
     id.  Same fallback as [Pair]'s, and what keeps the layer total. *)
  Lemma hb_leaf_full (locals : Malfunction.Ident.Map.t)
      (h0 h hA hB : heap) (e0 : Malfunction.t) (K n nid : nat)
      (lf nxtc : list SemanticsSpec.value) (cptr : pointer) :
    deref h lfptr lf -> deref h nptr nxtc ->
    SemanticsSpec.eval globals locals h0 e0 h (value_Int (Int, Z.of_nat n)) ->
    (n < List.length lf)%nat ->
    nth n lf (fail "") = value_Int (Int, 0%Z) ->
    (0 < List.length nxtc)%nat ->
    nth 0 nxtc (fail "") = value_Int (Int, Z.of_nat nid) ->
    (K <= nid)%nat ->
    (Z.of_nat K < Malfunction.Int63.wB)%Z ->
    (3 < int_to_nat PArray.max_length)%nat ->
    fresh h cptr hA ->
    update hA cptr
      [Block (int_of_nat 0, [hr_int K; value_Int (Int, Z.of_nat n)])] hB ->
    SemanticsSpec.eval globals locals h0 (hb_constr_b K e0) hB
      (Vec (Array, cptr)).
  Proof.
    intros Hdf Hdn He0 Hltf Hflag Hltn Hnxt HnidK HKwb Hml Hfr HuA.
    unfold hb_constr_b.
    eapply eval_app_sing; [ eapply eval_lambda_sing | exact He0 | ].
    eapply eval_switch.
    - eapply hr_get;
        [ eapply eval_global; exact Hin_f | exact Hdf | hr_var | exact Hltf ].
    - rewrite Hflag. cbn [find_match List.existsb cond hc_at].
      rewrite (to_Z_int_of_nat 0 hc_wb_0). cbn. reflexivity.
    - eapply eval_let_named.
      { eapply hr_get; [ eapply eval_global; exact Hin_n | exact Hdn
                       | eapply hr_num_eval; exact hc_wb_0 | exact Hltn ]. }
      rewrite Hnxt.
      eapply eval_let_body.
      eapply eval_switch.
      + eapply hr_lt_false;
          [ hr_var | eapply hr_num_eval; exact HKwb | exact HnidK ].
      + cbn [find_match List.existsb cond hc_at].
        rewrite (to_Z_int_of_nat 0 hc_wb_0). cbn. reflexivity.
      + unfold hb_alloc_leaf.
        eapply eval_vecnew_array.
        * eapply hr_num_eval; exact hc_wb_1.
        * apply Nat2Z.is_nonneg.
        * rewrite Nat2Z.id. eapply Nat.le_trans;
            [ | apply Nat.lt_le_incl; exact Hml ]; repeat constructor.
        * eapply eval_block.
          -- repeat (econstructor;
                     [ solve [ eapply hr_num_eval; exact HKwb | hr_var ] | ]).
             econstructor.
          -- cbn. eapply Nat.lt_trans; [ | exact Hml ]; repeat constructor.
        * exact Hfr.
        * rewrite Nat2Z.id. cbn. exact HuA.
  Qed.

  (* Sharing for the leaf: the second [B] of the same payload is a hit -- same
     node, and the heap is not touched.  The recursive analogue is
     [HashconsRec.hr_shares]. *)
  Lemma hb_shares (locals : Malfunction.Ident.Map.t)
      (h0 h hA hB hC hD hE : heap) (e0 : Malfunction.t) (K n nid : nat)
      (lf lv nxtc : list SemanticsSpec.value) (cptr : pointer) :
    deref h lfptr lf -> deref h lvptr lv -> deref h nptr nxtc ->
    hf_alloc h lfptr -> hf_alloc h lvptr -> hf_alloc h nptr ->
    SemanticsSpec.eval globals locals h0 e0 h (value_Int (Int, Z.of_nat n)) ->
    (* the payload is still computable afterwards -- it does not read the heap *)
    SemanticsSpec.eval globals locals hE e0 hE (value_Int (Int, Z.of_nat n)) ->
    (Z.of_nat (nid + 1) < 2 ^ 62)%Z ->
    (n < List.length lf)%nat -> (n < List.length lv)%nat ->
    nth n lf (fail "") = value_Int (Int, 0%Z) ->
    (0 < List.length nxtc)%nat ->
    nth 0 nxtc (fail "") = value_Int (Int, Z.of_nat nid) ->
    (nid < K)%nat ->
    (Z.of_nat K < Malfunction.Int63.wB)%Z ->
    (3 < int_to_nat PArray.max_length)%nat ->
    fresh h cptr hA ->
    update hA cptr
      [Block (int_of_nat 0, [value_Int (Int, Z.of_nat nid);
                             value_Int (Int, Z.of_nat n)])] hB ->
    update hB lvptr (List.set lv n (Vec (Array, cptr))) hC ->
    update hC lfptr (List.set lf n (value_Int (Int, 1%Z))) hD ->
    update hD nptr (List.set nxtc 0 (value_Int (Int, Z.of_nat (nid + 1)))) hE ->
    (* first build: interns *)
    SemanticsSpec.eval globals locals h0 (hb_constr_b K e0) hE (Vec (Array, cptr))
    (* second build: finds it, same node, same heap *)
    /\ SemanticsSpec.eval globals locals hE (hb_constr_b K e0) hE
         (Vec (Array, cptr)).
  Proof.
    intros Hdf Hdv Hdn Haf Hav Han He0 He0' Hb1 Hltf Hltv Hflag Hltn Hnxt
           HnidK HKwb Hml Hfr HuA HuB HuC HuD.
    split.
    - eapply hb_leaf_miss; eassumption.
    - assert (HdfE : deref hE lfptr (List.set lf n (value_Int (Int, 1%Z))))
        by (eapply hf_update_other; [ exact HuD | congruence | ];
            eapply hf_update_same; exact HuC).
      assert (HdvE : deref hE lvptr (List.set lv n (Vec (Array, cptr))))
        by (eapply hf_update_other; [ exact HuD | congruence | ];
            eapply hf_update_other; [ exact HuC | congruence | ];
            eapply hf_update_same; exact HuB).
      eassert (Hhit : SemanticsSpec.eval globals locals hE (hb_constr_b K e0) hE _).
      { eapply hb_leaf_hit;
          [ exact HdfE | exact HdvE | exact He0'
          | rewrite List.length_set; exact Hltf
          | rewrite List.length_set; exact Hltv
          | rewrite List.nth_set_same by exact Hltf; reflexivity ]. }
      revert Hhit. rewrite List.nth_set_same by exact Hltv. exact (fun x => x).
  Qed.

End hb_leaf.

(** ** The transformer, and [val_rel] *)

Definition hb_uci (K : nat) (mine : Kernames.inductive)
    (inner : Kernames.inductive -> list nat -> nat -> constr_impl)
    : Kernames.inductive -> list nat -> nat -> constr_impl :=
  fun i num_args m es => if i == mine then hb_constr K m es else inner i num_args m es.

Definition hb_uei (mine : Kernames.inductive)
    (inner : Kernames.inductive -> list nat -> elim_impl)
    : Kernames.inductive -> list nat -> elim_impl :=
  fun i num_args => if i == mine then hb_elim else inner i num_args.

Definition hb_upi (mine : Kernames.inductive)
    (inner : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl)
    : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl := inner.

Section hb_vr.
  Context `{Heap}.
  Variable K : nat.
  Variable mine : Kernames.inductive.
  Variable R : EWcbvEvalNamed.value -> SemanticsSpec.value -> Prop.
  Variable Sigma : EAst.global_declarations.
  Variable num_args : list nat.
  Variable inner_uci : Kernames.inductive -> list nat -> nat -> constr_impl.
  Variable inner_uei : Kernames.inductive -> list nat -> elim_impl.
  Variable inner_upi : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl.
  Variable inv : world hr_backend -> heap -> EWcbvEvalNamed.value ->
                 SemanticsSpec.value -> Prop.

  Hypothesis Hlk : lookup_constructor_args Sigma mine = Some num_args.
  Hypothesis Hinv_mine : forall W h x v, hb_denotes mine R W h x v -> inv W h v x.
  Hypothesis Hml : (3 <= int_to_nat PArray.max_length)%nat.

  Local Notation UCI := (hb_uci K mine inner_uci).
  Local Notation UEI := (hb_uei mine inner_uei).
  Local Notation UPI := (hb_upi mine inner_upi).
  Local Notation VR := (val_rel Sigma UCI UEI UPI hr_backend hr_vbackend inv).

  (* The leaf's payload has to be handed back by [elim_hit] as a related value.
     This is the second -- and last -- thing the layer assumes of the inner
     backend: that an [R]-related pair is related at every world.  True of any
     representation that does not depend on the heap, which is what an
     all-nullary inductive's is. *)
  Hypothesis R_vr : forall vb xb W h, R vb xb -> VR W h vb xb.

  Lemma hb_val_rel (W : world hr_backend) (h : heap)
      (x : SemanticsSpec.value) (v : EWcbvEvalNamed.value) :
    hb_denotes mine R W h x v ->
    forall (W' : world hr_backend) (h' : heap),
      wlek tt W h W' h' -> VR W' h' v x.
  Proof.
    intros Hd.
    induction Hd as [ p i vb xb Hown HR Hdr
                    | p i y0 y1 v0 v1 Hown Hdr Hd0 IH0 Hd1 IH1 ];
      intros W' h' Hw.
    - (* leaf *)
      assert (Hd' : hb_denotes mine R W' h' (Vec (Array, p))
                      (vConstruct mine 0 [vb]))
        by (eapply hb_denotes_wlek; [ exact Hw | eapply hbd_leaf; eassumption ]).
      econstructor; [ exact Hlk | | ].
      + intros W2 h2 Hw2. eapply Hinv_mine.
        eapply hb_denotes_wlek; [ exact Hw2 | exact Hd' ].
      + intros W2 h2 Hw2.
        assert (Hdr2 : deref h2 p [Block (int_of_nat 0, [hr_int i; xb])]).
        { destruct Hw as [Hx1 Hp1], Hw2 as [Hx2 Hp2].
          apply Hp2; [ now apply Hx1 | now apply Hp1 ]. }
        intros globals locals discr brs nms br Hdiscr Hnth Hnms Hdup Hna Hwbn Hmlx.
        exists [xb]. split; [ | split; [ reflexivity | ] ].
        { constructor; [ eapply R_vr; exact HR | constructor ]. }
        intros h'' vv Hbr.
        unfold UEI, hb_uei. rewrite eqb_refl. unfold hb_elim.
        eapply eval_switch.
        * eapply hr_payload_eval;
            [ eapply Hdiscr | eexists; split; [ reflexivity | exact Hdr2 ] ].
        * unfold mapi. eapply (hr_find_match (hb_br discr) brs 0 nms br 0);
            [ exact Hnth | ].
          cbn. eapply Z.le_lt_trans; [ | exact hc_wb_1 ].
          apply (proj1 (Z.leb_le _ _)); reflexivity.
        * unfold hb_br. destruct nms as [ | nm [ | nm' nms ] ];
            cbn in Hnms; try discriminate.
          eapply eval_apply_lambda; [ reflexivity | exact Hdup | | exact Hbr ].
          constructor; [ | constructor ].
          eapply (hr_fld_eval globals locals h2 discr (Vec (Array, p)) 0
                    [hr_int i; xb] 1);
            [ eapply Hdiscr | eexists; split; [ reflexivity | exact Hdr2 ]
            | cbn; repeat constructor
            | cbn; eapply Nat.le_trans; [ | exact Hml ]; repeat constructor
            | exact hc_wb_1 ].
    - (* pair *)
      assert (Hd' : hb_denotes mine R W' h' (Vec (Array, p))
                      (vConstruct mine 1 [v0; v1]))
        by (eapply hb_denotes_wlek; [ exact Hw | eapply hbd_pair; eassumption ]).
      econstructor; [ exact Hlk | | ].
      + intros W2 h2 Hw2. eapply Hinv_mine.
        eapply hb_denotes_wlek; [ exact Hw2 | exact Hd' ].
      + intros W2 h2 Hw2.
        assert (Hdr2 : deref h2 p [Block (int_of_nat 1, [hr_int i; y0; y1])]).
        { destruct Hw as [Hx1 Hp1], Hw2 as [Hx2 Hp2].
          apply Hp2; [ now apply Hx1 | now apply Hp1 ]. }
        assert (Hwtr : wlek tt W h W2 h2) by (eapply wlek_trans; eassumption).
        intros globals locals discr brs nms br Hdiscr Hnth Hnms Hdup Hna Hwbn Hmlx.
        exists [y0; y1]. split; [ | split; [ reflexivity | ] ].
        { constructor; [ eapply IH0; exact Hwtr | ].
          constructor; [ eapply IH1; exact Hwtr | constructor ]. }
        intros h'' vv Hbr.
        unfold UEI, hb_uei. rewrite eqb_refl. unfold hb_elim.
        eapply eval_switch.
        * eapply hr_payload_eval;
            [ eapply Hdiscr | eexists; split; [ reflexivity | exact Hdr2 ] ].
        * unfold mapi. eapply (hr_find_match (hb_br discr) brs 1 nms br 0);
            [ exact Hnth | ].
          cbn. eapply Z.le_lt_trans; [ | exact hc_wb_1 ].
          apply (proj1 (Z.leb_le _ _)); reflexivity.
        * unfold hb_br. destruct nms as [ | nm [ | nm' [ | nm'' nms ] ] ];
            cbn in Hnms; try discriminate.
          eapply eval_apply_lambda; [ reflexivity | exact Hdup | | exact Hbr ].
          constructor.
          { eapply (hr_fld_eval globals locals h2 discr (Vec (Array, p)) 1
                      [hr_int i; y0; y1] 1);
              [ eapply Hdiscr | eexists; split; [ reflexivity | exact Hdr2 ]
              | cbn; repeat constructor | cbn; exact Hml | exact hc_wb_1 ]. }
          constructor; [ | constructor ].
          { eapply (hr_fld_eval globals locals h2 discr (Vec (Array, p)) 1
                      [hr_int i; y0; y1] 2);
              [ eapply Hdiscr | eexists; split; [ reflexivity | exact Hdr2 ]
              | cbn; repeat constructor | cbn; exact Hml
              | exact (hc_small 2 ltac:(repeat constructor)) ]. }
  Qed.
End hb_vr.

(** ** Stage 3's layer data: the leaf table

    Two tables, unowned like the memo, holding one interned node per payload.
    The slot index *is* the payload -- which is why the layer needs the payload
    to be an integer in a bounded range, and nothing more.  Which integer stands
    for which source value is never used. *)

Definition hb_leafinv `{Heap} (HF : HeapFacts)
    (R : EWcbvEvalNamed.value -> SemanticsSpec.value -> Prop)
    (lfptr lvptr hptr mptr nptr : pointer) (nleaf : nat)
    (W : world hr_backend) (h : heap) : Prop :=
  exists lf lv,
       W lfptr = None /\ W lvptr = None
    /\ lfptr <> lvptr
    /\ lfptr <> hptr /\ lfptr <> mptr /\ lfptr <> nptr
    /\ lvptr <> hptr /\ lvptr <> mptr /\ lvptr <> nptr
    /\ hf_alloc h lfptr /\ hf_alloc h lvptr
    /\ deref h lfptr lf /\ List.length lf = nleaf
    /\ deref h lvptr lv /\ List.length lv = nleaf
    /\ (forall n, n < nleaf -> nth n lf (fail "") = hr_int 0
                            \/ nth n lf (fail "") = hr_int 1)
    (* a set slot holds an interned node whose payload is that slot's index *)
    /\ (forall n, n < nleaf -> nth n lf (fail "") = hr_int 1 ->
          exists q j, nth n lv (fail "") = Vec (Array, q)
                   /\ hr_node_at W h q j (int_of_nat 0) [hr_int n]).

(* It survives a [Pair] allocation: the leaf tables are none of the memo tables
   and none of the fresh cell, and the interned nodes are owned. *)
Lemma hb_leaf_step `{Heap} (HF : HeapFacts) R lfptr lvptr hptr mptr nptr nleaf :
  forall (W : world hr_backend) (h h' : heap) (c : pointer),
    W c = None -> ~ hf_alloc h c ->
    W hptr = None -> W mptr = None -> W nptr = None ->
    (forall q, hf_alloc h q -> hf_alloc h' q) ->
    (forall p ws, p <> c -> p <> hptr -> p <> mptr -> p <> nptr ->
       deref h p ws -> deref h' p ws) ->
    hb_leafinv HF R lfptr lvptr hptr mptr nptr nleaf W h ->
    hb_leafinv HF R lfptr lvptr hptr mptr nptr nleaf (hr_own HF W c) h'.
Proof.
  intros W h h' c Hc Hnew Hoh Hom Hon Halloc Hkeep
    (lf & lv & Hof & Hov & Hfv & Hfh & Hfm & Hfn & Hvh & Hvm & Hvn
     & Haf & Hav & Hdf & Llf & Hdv & Llv & Hflg & Hslot).
  assert (Hfc : lfptr <> c) by (intros ->; contradiction).
  assert (Hvc : lvptr <> c) by (intros ->; contradiction).
  exists lf, lv.
  repeat split; try assumption.
  - rewrite hr_own_other by exact Hfc. exact Hof.
  - rewrite hr_own_other by exact Hvc. exact Hov.
  - now apply Halloc.
  - now apply Halloc.
  - apply Hkeep; assumption.
  - apply Hkeep; assumption.
  - intros n Hn Hset. destruct (Hslot n Hn Hset) as (q & j & Hq & Ho & Hd).
    assert (Hqc : q <> c) by (intros Heq; rewrite Heq, Hc in Ho; discriminate).
    exists q, j. split; [ exact Hq | split ].
    + rewrite hr_own_other by exact Hqc. exact Ho.
    + apply Hkeep; try assumption;
        intros Heq; rewrite Heq in Ho; congruence.
Qed.

(** ** Building a [B]: the three leaf paths, assembled *)

Section hb_leaf_build.
  Context `{Heap}.
  Context (HF : HeapFacts).
  Variable mine : Kernames.inductive.
  Variable R : EWcbvEvalNamed.value -> SemanticsSpec.value -> Prop.
  Variable K nleaf : nat.
  Variable hptr mptr nptr lfptr lvptr : pointer.
  Variable globals : list (Ident.t * SemanticsSpec.value).

  Hypothesis Hin_h : In (hr_has,    Vec (Array, hptr))  globals.
  Hypothesis Hin_m : In (hr_memo,   Vec (Array, mptr))  globals.
  Hypothesis Hin_n : In (hr_next,   Vec (Array, nptr))  globals.
  Hypothesis Hin_f : In (hb_lflags, Vec (Array, lfptr)) globals.
  Hypothesis Hin_v : In (hb_lvals,  Vec (Array, lvptr)) globals.
  Hypothesis Hroom : forall h : heapGen SemanticsSpec.value, hf_room h.
  Hypothesis HKwb : (Z.of_nat K < Malfunction.Int63.wB)%Z.
  Hypothesis HKK : (Z.of_nat (K * K) < 2 ^ 62)%Z.
  Hypothesis Hml : (3 < int_to_nat PArray.max_length)%nat.

  Local Notation LEAF := (hb_leafinv HF R lfptr lvptr hptr mptr nptr nleaf).
  Local Notation WF := (hr_wf_world HF K hptr mptr nptr LEAF).

  Lemma hb_leaf_build (locals : Malfunction.Ident.Map.t)
      (Wn : world hr_backend) (h0 hn : heap)
      (vb : EWcbvEvalNamed.value) (n : nat) (e0 : Malfunction.t) :
    WF Wn hn ->
    R vb (hr_int n) -> (n < nleaf)%nat ->
    SemanticsSpec.eval globals locals h0 e0 hn (hr_int n) ->
    exists W' h' x,
      SemanticsSpec.eval globals locals h0 (hb_constr_b K e0) h' x /\
      wlek tt Wn hn W' h' /\ WF W' h' /\
      hb_denotes mine R W' h' x (vConstruct mine 0 [vb]).
  Proof.
    intros Hwf HR Hn He0.
    pose proof Hwf as Hwf0.
    destruct Hwf as (nfr & flags & memo & nxtc & Hhn & Hmn & Hnn & Hhm & Hhp & Hmp & Hah & Ham & Han & Hdh & Llh & Hdm & Llm & Hdn & Lln & Hn0 & HnxK & HLeaf & Hdet & Hlt & Hmemo & Hflg & Hoal & Hder).
    destruct HLeaf as (lf & lv & Hof & Hov & Hfv & Hfh & Hfm & Hfn & Hvh & Hvm & Hvn & Haf & Hav & Hdf & Llf & Hdv & Llv & Hlflg & Hslot).
    assert (Hltf : (n < List.length lf)%nat) by (rewrite Llf; exact Hn).
    assert (Hltv : (n < List.length lv)%nat) by (rewrite Llv; exact Hn).
    assert (Hltn : (0 < List.length nxtc)%nat) by (rewrite Lln; repeat constructor).
    destruct (Hlflg n Hn) as [Hmiss | Hhit].
    - (* empty slot *)
      destruct (Nat.ltb_spec nfr K) as [HnfrK | HnfrK].
      + (* room left: intern *)
        assert (Hnfr1 : (Z.of_nat (nfr + 1) < 2 ^ 62)%Z)
          by (eapply Z.le_lt_trans; [ | exact HKK ];
              apply (proj1 (Nat2Z.inj_le _ _)); clear - HnfrK; nia).
        destruct (hf_fresh_exists hn (Hroom hn)) as (cptr & hA & Hfr).
        destruct (hf_update_exists hA cptr
                    [Block (int_of_nat 0, [hr_int nfr; hr_int n])]) as (hB & HuA).
        destruct (hf_update_exists hB lvptr
                    (List.set lv n (Vec (Array, cptr)))) as (hC & HuB).
        destruct (hf_update_exists hC lfptr
                    (List.set lf n (hr_int 1))) as (hD & HuC).
        destruct (hf_update_exists hD nptr
                    (List.set nxtc 0 (hr_int (nfr + 1)))) as (hE & HuD).
        pose proof (hf_fresh_new _ _ _ Hfr) as Hnew.
        assert (Hfree : Wn cptr = None).
        { destruct (Wn cptr) as [ [] | ] eqn:E; [ | reflexivity ].
          exfalso. exact (Hnew (Hoal _ E)). }
        assert (Hcf : cptr <> lfptr) by (intros ->; exact (Hnew Haf)).
        assert (Hcv : cptr <> lvptr) by (intros ->; exact (Hnew Hav)).
        assert (Hch : cptr <> hptr) by (intros ->; exact (Hnew Hah)).
        assert (Hcm : cptr <> mptr) by (intros ->; exact (Hnew Ham)).
        assert (Hcn : cptr <> nptr) by (intros ->; exact (Hnew Han)).
        (* a cell that is none of the four written ones reads the same *)
        assert (Hkeep : forall p ws, p <> cptr -> p <> lvptr -> p <> lfptr ->
                          p <> nptr -> deref hn p ws -> deref hE p ws).
        { intros p ws H1 H2 H3 H4 Hdp.
          eapply hf_update_other; [ exact HuD | exact H4 | ].
          eapply hf_update_other; [ exact HuC | exact H3 | ].
          eapply hf_update_other; [ exact HuB | exact H2 | ].
          eapply hf_update_other; [ exact HuA | exact H1 | ].
          eapply hf_fresh_deref; eauto. }
        assert (Hfwd : forall p ws, Wn p = Some tt -> deref hn p ws -> deref hE p ws).
        { intros p ws Hop Hdp. apply Hkeep; try assumption;
            intros ->; congruence || exact (Hnew (Hoal _ Hop)). }
        assert (Halloc : forall q, hf_alloc hn q -> hf_alloc hE q).
        { intros q Hq. eapply hf_update_alloc'; [ exact HuD | ].
          eapply hf_update_alloc'; [ exact HuC | ].
          eapply hf_update_alloc'; [ exact HuB | ].
          eapply hf_update_alloc'; [ exact HuA | ].
          eapply hf_fresh_alloc; eauto. }
        assert (Hwlek : wlek tt Wn hn (hr_own HF Wn cptr) hE)
          by (split; [ now apply hr_own_wext | exact Hfwd ]).
        assert (Hcnew : hr_node_at (hr_own HF Wn cptr) hE cptr nfr
                          (int_of_nat 0) [hr_int n]).
        { split; [ apply hr_own_here | ].
          eapply hf_update_other; [ exact HuD | congruence | ].
          eapply hf_update_other; [ exact HuC | congruence | ].
          eapply hf_update_other; [ exact HuB | congruence | ].
          eapply hf_update_same; exact HuA. }
        exists (hr_own HF Wn cptr), hE, (Vec (Array, cptr)).
        split; [ | split; [ exact Hwlek | split ] ].
        * eapply hb_leaf_miss; try eassumption;
            solve [ assumption | now apply not_eq_sym ].
        * (* the invariant *)
          eapply (hr_wf_step HF K hptr mptr nptr LEAF Wn hn hE cptr nfr (nfr + 1) 0
                    [hr_int n] flags memo).
          -- exact Hwf0.
          -- intros nxt0 Hd.
             destruct nxtc as [ | a [ | b l ] ]; cbn in Lln; try discriminate.
             pose proof (hf_deref_det _ _ _ _ Hdn Hd) as Heq.
             injection Heq as Ha. cbn in Hn0. rewrite Hn0 in Ha.
             unfold hr_int in Ha. injection Ha as Hz. apply Nat2Z.inj in Hz.
             subst nxt0. split; [ clear - HnfrK; lia | intros _; clear - HnfrK; lia ].
          -- clear - HnfrK; lia.
          -- left; clear - HnfrK; lia.
          -- exact Hfree.
          -- exact Hch.
          -- exact Hcm.
          -- exact Hcn.
          -- eapply hf_update_alloc'; [ exact HuD | ].
             eapply hf_update_alloc'; [ exact HuC | ].
             eapply hf_update_alloc'; [ exact HuB | ].
             eapply hf_update_alloc; exact HuA.
          -- exact Halloc.
          -- exact Hfwd.
          -- exact (proj2 Hcnew).
          -- apply Hkeep; [ congruence | congruence | congruence | congruence | exact Hdh ].
          -- exact Llh.
          -- apply Hkeep; [ congruence | congruence | congruence | congruence | exact Hdm ].
          -- exact Llm.
          -- assert (Hset : List.set nxtc 0 (hr_int (nfr + 1)) = [hr_int (nfr + 1)])
               by (destruct nxtc as [ | a [ | b l ] ]; cbn in Lln;
                   try discriminate; reflexivity).
             rewrite <- Hset. eapply hf_update_same; exact HuD.
          -- (* the memo is untouched *)
             intros key Hkey Hset.
             destruct (Hmemo key Hkey Hset)
               as (j0 & j1 & p0 & p1 & q & j & t0 & f0 & t1 & f1 &
                   Hc0 & Hc1 & Hj0 & Hj1 & Hk & Hslot' & Hcq).
             exists j0, j1, p0, p1, q, j, t0, f0, t1, f1.
             split; [ eapply hr_node_at_mono; [ exact HF | exact Hwlek | exact Hc0 ] | ].
             split; [ eapply hr_node_at_mono; [ exact HF | exact Hwlek | exact Hc1 ] | ].
             split; [ exact Hj0 | ]. split; [ exact Hj1 | ]. split; [ exact Hk | ].
             split; [ exact Hslot' | ].
             eapply hr_node_at_mono; [ exact HF | exact Hwlek | exact Hcq ].
          -- exact Hflg.
          -- (* the leaf table, with the slot just filled *)
             exists (List.set lf n (hr_int 1)), (List.set lv n (Vec (Array, cptr))).
             assert (Hdf' : deref hE lfptr (List.set lf n (hr_int 1)))
               by (eapply hf_update_other; [ exact HuD | congruence | ];
                   eapply hf_update_same; exact HuC).
             assert (Hdv' : deref hE lvptr (List.set lv n (Vec (Array, cptr))))
               by (eapply hf_update_other; [ exact HuD | congruence | ];
                   eapply hf_update_other; [ exact HuC | congruence | ];
                   eapply hf_update_same; exact HuB).
             repeat split; try assumption;
               try solve [ rewrite hr_own_other by (now apply not_eq_sym); assumption
                         | now apply Halloc
                         | rewrite List.length_set; assumption ].
             ++ intros m Hm.
                destruct (Nat.eq_dec m n) as [-> | Hne].
                ** right. now rewrite List.nth_set_same by exact Hltf.
                ** rewrite List.nth_set_other by (now apply not_eq_sym).
                   exact (Hlflg m Hm).
             ++ intros m Hm Hset.
                destruct (Nat.eq_dec m n) as [-> | Hne].
                ** exists cptr, nfr.
                   split; [ now rewrite List.nth_set_same by exact Hltv | exact Hcnew ].
                ** rewrite List.nth_set_other in Hset by (now apply not_eq_sym).
                   destruct (Hslot m Hm Hset) as (q & j & Hq & Hcq).
                   exists q, j.
                   split; [ rewrite List.nth_set_other by (now apply not_eq_sym);
                            exact Hq | ].
                   eapply hr_node_at_mono; [ exact HF | exact Hwlek | exact Hcq ].
        * eapply hbd_leaf; [ apply hr_own_here | exact HR | exact (proj2 Hcnew) ].
      + (* counter exhausted: an un-interned leaf *)
        destruct (hf_fresh_exists hn (Hroom hn)) as (cptr & hA & Hfr).
        destruct (hf_update_exists hA cptr
                    [Block (int_of_nat 0, [hr_int K; hr_int n])]) as (hB & HuA).
        pose proof (hf_fresh_new _ _ _ Hfr) as Hnew.
        assert (Hfree : Wn cptr = None).
        { destruct (Wn cptr) as [ [] | ] eqn:E; [ | reflexivity ].
          exfalso. exact (Hnew (Hoal _ E)). }
        assert (Hch : cptr <> hptr) by (intros ->; exact (Hnew Hah)).
        assert (Hcm : cptr <> mptr) by (intros ->; exact (Hnew Ham)).
        assert (Hcn : cptr <> nptr) by (intros ->; exact (Hnew Han)).
        assert (Hkeep : forall p ws, p <> cptr -> deref hn p ws -> deref hB p ws).
        { intros p ws H1 Hdp.
          eapply hf_update_other; [ exact HuA | exact H1 | ].
          eapply hf_fresh_deref; eauto. }
        assert (Hfwd : forall p ws, Wn p = Some tt -> deref hn p ws -> deref hB p ws).
        { intros p ws Hop Hdp. apply Hkeep; [ | exact Hdp ].
          intros ->. exact (Hnew (Hoal _ Hop)). }
        assert (Halloc : forall q, hf_alloc hn q -> hf_alloc hB q).
        { intros q Hq. eapply hf_update_alloc'; [ exact HuA | ].
          eapply hf_fresh_alloc; eauto. }
        assert (Hwlek : wlek tt Wn hn (hr_own HF Wn cptr) hB)
          by (split; [ now apply hr_own_wext | exact Hfwd ]).
        assert (Hcnew : hr_node_at (hr_own HF Wn cptr) hB cptr K
                          (int_of_nat 0) [hr_int n])
          by (split; [ apply hr_own_here | eapply hf_update_same; exact HuA ]).
        exists (hr_own HF Wn cptr), hB, (Vec (Array, cptr)).
        split; [ | split; [ exact Hwlek | split ] ].
        * eapply hb_leaf_full; try eassumption;
            solve [ assumption | now apply not_eq_sym ].
        * eapply (hr_wf_step HF K hptr mptr nptr LEAF Wn hn hB cptr K nfr 0
                    [hr_int n] flags memo).
          -- exact Hwf0.
          -- intros nxt0 Hd.
             destruct nxtc as [ | a [ | b l ] ]; cbn in Lln; try discriminate.
             pose proof (hf_deref_det _ _ _ _ Hdn Hd) as Heq.
             injection Heq as Ha. cbn in Hn0. rewrite Hn0 in Ha.
             unfold hr_int in Ha. injection Ha as Hz. apply Nat2Z.inj in Hz.
             subst nxt0. split; [ clear; lia | intros Hbad; clear - Hbad; lia ].
          -- exact HnxK.
          -- now right.
          -- exact Hfree.
          -- exact Hch.
          -- exact Hcm.
          -- exact Hcn.
          -- eapply hf_update_alloc; exact HuA.
          -- exact Halloc.
          -- exact Hfwd.
          -- exact (proj2 Hcnew).
          -- apply Hkeep; [ congruence | exact Hdh ].
          -- exact Llh.
          -- apply Hkeep; [ congruence | exact Hdm ].
          -- exact Llm.
          -- destruct nxtc as [ | a [ | b l ] ]; cbn in Lln; try discriminate.
             cbn in Hn0. rewrite <- Hn0. apply Hkeep; [ congruence | exact Hdn ].
          -- intros key Hkey Hset.
             destruct (Hmemo key Hkey Hset)
               as (j0 & j1 & p0 & p1 & q & j & t0 & f0 & t1 & f1 &
                   Hc0 & Hc1 & Hj0 & Hj1 & Hk & Hslot' & Hcq).
             exists j0, j1, p0, p1, q, j, t0, f0, t1, f1.
             split; [ eapply hr_node_at_mono; [ exact HF | exact Hwlek | exact Hc0 ] | ].
             split; [ eapply hr_node_at_mono; [ exact HF | exact Hwlek | exact Hc1 ] | ].
             split; [ exact Hj0 | ]. split; [ exact Hj1 | ]. split; [ exact Hk | ].
             split; [ exact Hslot' | ].
             eapply hr_node_at_mono; [ exact HF | exact Hwlek | exact Hcq ].
          -- exact Hflg.
          -- eapply hb_leaf_step;
               [ exact Hfree | exact Hnew | exact Hhn | exact Hmn | exact Hnn
               | exact Halloc | | ].
             ++ intros p ws H1 _ _ _ Hd. now apply Hkeep.
             ++ exists lf, lv. repeat split; assumption.
        * eapply hbd_leaf; [ apply hr_own_here | exact HR | exact (proj2 Hcnew) ].
    - (* the slot is taken: reuse the interned node *)
      destruct (Hslot n Hn Hhit) as (q & j & Hq & Hcq).
      exists Wn, hn, (Vec (Array, q)).
      split; [ | split; [ apply wlek_refl | split; [ exact Hwf0 | ] ] ].
      + rewrite <- Hq.
        eapply hb_leaf_hit; try eassumption;
          solve [ assumption | now apply not_eq_sym ].
      + eapply hbd_leaf; [ exact (proj1 Hcq) | exact HR | exact (proj2 Hcq) ].
  Qed.
End hb_leaf_build.

(** ** [uci_correct] for [B of bool | Pair] *)

Lemma Forall2_one {A B} (R : A -> B -> Prop) a bs :
  Forall2 R [a] bs -> exists b, bs = [b] /\ R a b.
Proof.
  intros HF. inversion HF as [ | x0 y0 l0 l0' H0 HF1 ]; subst.
  inversion HF1; subst. exists y0. now split.
Qed.

Lemma Forall2_acc_one {X A B} (R : X -> A -> X -> B -> Prop) x es z b :
  Forall2_acc R x es z [b] -> exists e0, es = [e0] /\ R x e0 z b.
Proof.
  intros HF. inversion HF as [ | x0 y0 z0 a0 c0 l0 l0' H0 HF1 ]; subst.
  inversion HF1; subst. exists a0. now split.
Qed.

Section hb_correct.
  Context `{Heap}.
  Context (HF : HeapFacts).
  Variable mine bl : Kernames.inductive.
  Variable R : EWcbvEvalNamed.value -> SemanticsSpec.value -> Prop.
  Variable K nleaf : nat.
  Variable hptr mptr nptr lfptr lvptr : pointer.
  Variable Sigma : EAst.global_declarations.
  Variable num_args : list nat.
  Variable inner_uci : Kernames.inductive -> list nat -> nat -> constr_impl.
  Variable inner_uei : Kernames.inductive -> list nat -> elim_impl.
  Variable inner_upi : Kernames.inductive -> list Kernames.ident -> nat -> proj_impl.
  Variable inv : world hr_backend -> heap -> EWcbvEvalNamed.value ->
                 SemanticsSpec.value -> Prop.

  Local Notation UCI := (hb_uci K mine inner_uci).
  Local Notation UEI := (hb_uei mine inner_uei).
  Local Notation UPI := (hb_upi mine inner_upi).
  Local Notation VR := (val_rel Sigma UCI UEI UPI hr_backend hr_vbackend inv).
  Local Notation WP := (wpres Sigma UCI UEI UPI hr_backend hr_vbackend inv).
  Local Notation LEAF := (hb_leafinv HF R lfptr lvptr hptr mptr nptr nleaf).
  Local Notation WF := (hr_wf_world HF K hptr mptr nptr LEAF).

  Hypothesis Hlk : lookup_constructor_args Sigma mine = Some num_args.
  Hypothesis Hinv_mine : forall W h x v, inv W h v x <-> hb_denotes mine R W h x v.
  Hypothesis Hml : (3 < int_to_nat PArray.max_length)%nat.
  Hypothesis Hna0 : nth_error num_args 0 = Some 1.
  Hypothesis Hna1 : nth_error num_args 1 = Some 2.
  Hypothesis Hnalen : List.length num_args = 2.
  Hypothesis HKwb : (Z.of_nat K < Malfunction.Int63.wB)%Z.
  Hypothesis HKK : (Z.of_nat (K * K) < 2 ^ 62)%Z.
  Hypothesis Hroom : forall h : heapGen SemanticsSpec.value, hf_room h.

  (* What the layer assumes of the representation it does not own.  [R_inj] is
     the only one correctness needs; [R_int] is what lets the payload index the
     leaf table; [R_vr]/[R_of_vr] say [R] is the inner backend's relation on
     leaf values.  None of them names a particular value. *)
  Hypothesis R_inj : forall vb vb' xb, R vb xb -> R vb' xb -> vb = vb'.
  Hypothesis R_int : forall vb xb, R vb xb -> exists n, (n < nleaf)%nat /\ xb = hr_int n.
  Hypothesis R_vr : forall vb xb W h, R vb xb -> VR W h vb xb.
  Hypothesis R_of_vr : forall vb xb W h,
    (exists m a, vb = vConstruct bl m a) -> VR W h vb xb -> R vb xb.

  (* The typing side conditions the untyped framework cannot supply. *)
  Hypothesis Hleaf_typed :
    forall vb, wf_value Sigma (vConstruct mine 0 [vb]) ->
      exists m a, vb = vConstruct bl m a.
  Hypothesis Hpair_typed :
    forall v0 v1, wf_value Sigma (vConstruct mine 1 [v0; v1]) ->
      (exists m0 a0, v0 = vConstruct mine m0 a0)
      /\ (exists m1 a1, v1 = vConstruct mine m1 a1).

  Definition hb_globals_ok (globals : list (Ident.t * SemanticsSpec.value)) : Prop :=
       In (hr_has, Vec (Array, hptr)) globals
    /\ In (hr_memo, Vec (Array, mptr)) globals
    /\ In (hr_next, Vec (Array, nptr)) globals
    /\ In (hb_lflags, Vec (Array, lfptr)) globals
    /\ In (hb_lvals, Vec (Array, lvptr)) globals.

  (* Spell the arguments out: [eapply] on a statement this size does not
     terminate (same family as the [eassumption] blow-up in [Hashcons.v]). *)
  Lemma hb_vr W h x v : hb_denotes mine R W h x v -> VR W h v x.
  Proof.
    intros Hd.
    exact (hb_val_rel K mine R Sigma num_args inner_uci inner_uei inner_upi inv
             Hlk (fun W0 h0 x0 v0 Hd0 => proj2 (Hinv_mine W0 h0 x0 v0) Hd0)
             (Nat.lt_le_incl _ _ Hml) R_vr W h x v Hd W h (wlek_refl tt W h)).
  Qed.

  Lemma hb_vr_inv W h v x :
    (exists m a, v = vConstruct mine m a) -> VR W h v x -> hb_denotes mine R W h x v.
  Proof.
    intros [m [a ->]] Hr. inversion Hr; subst. apply Hinv_mine.
    match goal with
    | Hg : forall W2 h2, wlek _ _ _ _ _ -> inv _ _ _ _ |- _ =>
        apply Hg; apply wlek_refl
    end.
  Qed.

  Lemma hb_wpres W h W' h' : wlek tt W h W' h' -> WP W h W' h'.
  Proof.
    intros Hw. eapply wpres_step with (k := tt).
    - intros [] []. now left.
    - exact (proj1 Hw).
    - intros k0 Hne. destruct k0. congruence.
    - intros i m args x _ Hi W2 h2 H2. apply Hi. eapply wlek_trans; eassumption.
    - intros i na m args x _ Hh W2 h2 H2. apply Hh. eapply wlek_trans; eassumption.
  Qed.

  (* [B]: intern the leaf, or reuse the interned one. *)
  Lemma hb_uci_correct_leaf globals locals (args : list EWcbvEvalNamed.value)
      es W h Wn hn xs cn :
    hb_globals_ok globals ->
    nth_error num_args 0 = Some cn ->
    nth_error num_args 0 = Some (List.length args) ->
    Forall2_acc (SemanticsSpec.eval globals locals) h es hn xs ->
    WP W h Wn hn -> WF Wn hn ->
    Forall2 (VR Wn hn) args xs ->
    Forall (wf_value Sigma) args ->
    exists W' h' x,
      SemanticsSpec.eval globals locals h (hb_constr K 0 es) h' x /\
      WP Wn hn W' h' /\ WF W' h' /\ VR W' h' (vConstruct mine 0 args) x.
  Proof.
    intros (Hgh & Hgm & Hgn & Hgf & Hgv) Hcn Hfull Hacc Hwp Hwf Hrel Hwfargs.
    rewrite Hna0 in Hfull. injection Hfull as Hlen1.
    destruct args as [ | vb [ | vb' args ] ]; cbn in Hlen1; try discriminate.
    destruct (Forall2_one _ _ _ Hrel) as (xb & -> & Hr0).
    destruct (Forall2_acc_one _ _ _ _ _ Hacc) as (e0 & -> & He0).
    assert (Hwfc : wf_value Sigma (vConstruct mine 0 [vb]))
      by (econstructor; [ exact Hlk | exact Hna0 | exact Hwfargs ]).
    pose proof (R_of_vr vb xb Wn hn (Hleaf_typed vb Hwfc) Hr0) as HR.
    destruct (R_int _ _ HR) as (n & Hn & ->).
    destruct (hb_leaf_build HF mine R K nleaf hptr mptr nptr lfptr lvptr globals
                Hgn Hgf Hgv Hroom HKwb HKK Hml
                locals Wn h hn vb n e0 Hwf HR Hn He0)
      as (W' & h' & x & Hev & Hwlek & Hwf' & Hden).
    exists W', h', x.
    split; [ exact Hev | split; [ now apply hb_wpres
                                | split; [ exact Hwf' | now apply hb_vr ] ] ].
  Qed.

  (* [Pair]: stage 2's four paths, unchanged. *)
  Lemma hb_uci_correct_pair globals locals (args : list EWcbvEvalNamed.value)
      es W h Wn hn xs cn :
    hb_globals_ok globals ->
    nth_error num_args 1 = Some cn ->
    nth_error num_args 1 = Some (List.length args) ->
    Forall2_acc (SemanticsSpec.eval globals locals) h es hn xs ->
    WP W h Wn hn -> WF Wn hn ->
    Forall2 (VR Wn hn) args xs ->
    Forall (wf_value Sigma) args ->
    exists W' h' x,
      SemanticsSpec.eval globals locals h (hb_constr K 1 es) h' x /\
      WP Wn hn W' h' /\ WF W' h' /\ VR W' h' (vConstruct mine 1 args) x.
  Proof.
    intros (Hgh & Hgm & Hgn & Hgf & Hgv) Hcn Hfull Hacc Hwp Hwf Hrel Hwfargs.
    rewrite Hna1 in Hfull. injection Hfull as Hlen2.
    destruct args as [ | v0 [ | v1 [ | v2 args ] ] ]; cbn in Hlen2; try discriminate.
    destruct (Forall2_pair _ _ _ _ Hrel) as (y0 & y1 & -> & Hr0 & Hr1).
    destruct (Forall2_acc_pair _ _ _ _ _ _ Hacc) as (e0 & e1 & h1 & -> & He0 & He1).
    assert (Hwfc : wf_value Sigma (vConstruct mine 1 [v0; v1]))
      by (econstructor; [ exact Hlk | exact Hna1 | exact Hwfargs ]).
    destruct (Hpair_typed _ _ Hwfc) as [Hty0 Hty1].
    pose proof (hb_vr_inv _ _ _ _ Hty0 Hr0) as Hd0.
    pose proof (hb_vr_inv _ _ _ _ Hty1 Hr1) as Hd1.
    destruct (hb_pair_build HF mine R K hptr mptr nptr LEAF
                (hb_leaf_step HF R lfptr lvptr hptr mptr nptr nleaf)
                globals (conj Hgh (conj Hgm Hgn)) Hroom HKwb HKK Hml
                (Malfunction.Ident.Map.add hr_x1 y1
                   (Malfunction.Ident.Map.add hr_x0 y0 locals))
                Wn hn y0 y1 v0 v1 Hwf Hd0 Hd1 eq_refl eq_refl)
      as (W' & h' & x & Hev & Hwlek & Hwf' & Hden).
    exists W', h', x.
    split; [ | split; [ now apply hb_wpres
                      | split; [ exact Hwf' | now apply hb_vr ] ] ].
    cbn [hb_constr]. eapply hr_enter; [ exact He0 | exact He1 | exact Hev ].
  Qed.

  Lemma hb_uci_correct_mine globals locals i num_args' m args es W h Wn hn xs cn :
    i = mine ->
    hb_globals_ok globals ->
    lookup_constructor_args Sigma i = Some num_args' ->
    nth_error num_args' m = Some cn ->
    nth_error num_args' m = Some (List.length args) ->
    Forall2_acc (SemanticsSpec.eval globals locals) h es hn xs ->
    WP W h Wn hn -> WF Wn hn ->
    Forall2 (VR Wn hn) args xs ->
    Forall (wf_value Sigma) args ->
    exists W' h' x,
      SemanticsSpec.eval globals locals h (UCI i num_args' m es) h' x /\
      WP Wn hn W' h' /\ WF W' h' /\ VR W' h' (vConstruct i m args) x.
  Proof.
    intros -> Hgo Hlk' Hcn Hfull Hacc Hwp Hwf Hrel Hwfargs.
    rewrite Hlk in Hlk'. injection Hlk' as <-.
    unfold hb_uci. rewrite eqb_refl.
    destruct m as [ | [ | m ] ].
    - eapply hb_uci_correct_leaf with (cn := cn) (xs := xs) (W := W);
        try assumption.
    - eapply hb_uci_correct_pair with (cn := cn) (xs := xs) (W := W);
        try assumption.
    - exfalso.
      assert (Hnone : nth_error num_args (S (S m)) = None)
        by (apply nth_error_None; rewrite Hnalen;
            apply le_n_S, le_n_S, Nat.le_0_l).
      rewrite Hnone in Hcn. discriminate.
  Qed.

  (* The transformer: delegate every other inductive to the inner backend. *)
  Hypothesis inner_uci_correct :
    forall globals locals i num_args' m args es W h Wn hn xs cn,
      i <> mine ->
      hb_globals_ok globals ->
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

  Lemma hb_uci_correct :
    forall globals locals i num_args' m args es W h Wn hn xs cn,
      hb_globals_ok globals ->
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
    destruct (eqb_spec i mine) as [-> | Hne].
    - eapply hb_uci_correct_mine
        with (num_args' := num_args') (cn := cn) (xs := xs) (W := W);
        try assumption; reflexivity.
    - unfold hb_uci.
      destruct (eqb_spec i mine) as [Hc | _]; [ now destruct (Hne Hc) | ].
      exact (inner_uci_correct globals locals i num_args' m args es W h Wn hn xs cn
               Hne Hgo Hlk' Hcn Hcnle Hfull Hwb Hmlen Hes Hp Hww Hrel Hwfargs).
  Qed.

End hb_correct.
