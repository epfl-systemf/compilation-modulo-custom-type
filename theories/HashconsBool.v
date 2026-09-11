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

(* Intern a leaf: exactly the enumeration protocol of [Hashcons.v], except the
   slot is chosen by the payload rather than by a constructor number. *)
Definition hb_constr_b (e0 : Malfunction.t) : Malfunction.t :=
  Mapply (Mlambda ([hb_lx],
    Mswitch
      (Mvecget (Array, Mglobal hb_lflags, Mvar hb_lx),
       [ ([hc_at 0],
          Mlet ([Named (hr_nid, Mvecget (Array, Mglobal hr_next, hc_num 0));
                 Named (hr_cell,
                        Mvecnew (Array, hc_num 1,
                                 Mblock (int_of_nat 0,
                                         [Mvar hr_nid; Mvar hb_lx])))],
            Mlet ([Unnamed (Mvecset (Array, Mglobal hb_lvals,  Mvar hb_lx, Mvar hr_cell));
                   Unnamed (Mvecset (Array, Mglobal hb_lflags, Mvar hb_lx, hc_num 1));
                   Unnamed (Mvecset (Array, Mglobal hr_next, hc_num 0,
                                     hr_add (Mvar hr_nid) (hc_num 1)))],
                  Mvar hr_cell)))
       ; ([hc_at 1], Mvecget (Array, Mglobal hb_lvals, Mvar hb_lx)) ])),
   [e0]).

Definition hb_constr (K : nat) (m : nat) (es : list Malfunction.t) : Malfunction.t :=
  match m, es with
  | 0, [e0] => hb_constr_b e0
  | _, [e0; e1] => hr_constr_pair K e0 e1
  | _, _ => Mstring "hb: bad constructor application"
  end.

(* Both constructors store their payload in the node's own block, so the
   eliminator reads fields the same way for a leaf and for a pair. *)
Definition hb_elim (discr : Malfunction.t)
    (brs : list (list Ident.t * Malfunction.t)) : Malfunction.t :=
  Mswitch (hr_payload discr,
           mapi (fun i '(nms, b) =>
                   ([Tag (int_of_nat i)],
                    match nms with
                    | [] => b
                    | [_] => Mapply_ (Mlambda_ (nms, b), [ hr_fld 1 discr ])
                    | _   => Mapply_ (Mlambda_ (nms, b),
                                      [ hr_fld 1 discr ; hr_fld 2 discr ])
                    end)) brs).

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
