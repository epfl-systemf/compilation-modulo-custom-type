(** * What a mutating backend needs from the heap

    [Malfunction/SemanticsSpec.v] gives [Heap] as four bare relations:

    << Class Heap `{Pointer} := {
         heapGen : forall (value : Type), Type;
         fresh  : forall {value}, heapGen value -> pointer -> heapGen value -> Prop;
         deref  : forall {value}, heapGen value -> pointer -> list value -> Prop;
         update : forall {value}, heapGen value -> pointer -> list value -> heapGen value -> Prop }. >>

    No laws.  Nothing says a fresh pointer exists, that an update takes effect,
    or that it leaves other cells alone.  The default backend never noticed,
    because it never mutates: primitive arrays go through [unsupported_arrays].

    mypatcher does not need any of this -- it targets CompCert Clight, so its
    memory is [Mem.mem] and the framing lemmas ([Mem.load_store_other],
    [Mem.load_alloc_other], [Mem.unchanged_on]) come with the memory model.
    [HeapFacts] is the same set of laws, written out for [Heap]. *)

From Stdlib Require Import List Lia ZArith Bool.
Export ListNotations.
From Malfunction Require Import utils_array SemanticsSpec Malfunction.

Class HeapFacts `{Heap} := {
  (* extending a world at one cell needs to decide equality of addresses *)
  hf_ptr_dec : forall p q : pointer, {p = q} + {p <> q};
  (* a cell holds one thing: needed to compare two nodes by their id *)
  hf_deref_det : forall (h : heapGen SemanticsSpec.value) p vs ws,
      deref h p vs -> deref h p ws -> vs = ws;

  (* which cells exist: what tells a fresh pointer apart from an old one *)
  hf_alloc : heapGen SemanticsSpec.value -> pointer -> Prop;
  (* allocation can fail on a finite address space, so it is guarded *)
  hf_room  : heapGen SemanticsSpec.value -> Prop;

  hf_fresh_exists : forall h : heapGen SemanticsSpec.value,
      hf_room h -> exists ptr (h' : heapGen SemanticsSpec.value), fresh h ptr h';
  hf_fresh_new : forall (h : heapGen SemanticsSpec.value) ptr h',
      fresh h ptr h' -> ~ hf_alloc h ptr;
  hf_fresh_alloc : forall (h : heapGen SemanticsSpec.value) ptr h' q,
      fresh h ptr h' -> hf_alloc h q -> hf_alloc h' q;
  hf_fresh_deref : forall (h : heapGen SemanticsSpec.value) ptr h' q
                          (vs : list SemanticsSpec.value),
      fresh h ptr h' -> deref h q vs -> deref h' q vs;

  hf_update_exists : forall (h : heapGen SemanticsSpec.value) ptr
                            (vs : list SemanticsSpec.value),
      exists h' : heapGen SemanticsSpec.value, update h ptr vs h';
  hf_update_alloc : forall (h : heapGen SemanticsSpec.value) ptr
                           (vs : list SemanticsSpec.value) h',
      update h ptr vs h' -> hf_alloc h' ptr;
  hf_update_alloc' : forall (h : heapGen SemanticsSpec.value) ptr
                            (vs : list SemanticsSpec.value) h' q,
      update h ptr vs h' -> hf_alloc h q -> hf_alloc h' q;
  hf_update_same : forall (h : heapGen SemanticsSpec.value) ptr
                          (vs : list SemanticsSpec.value) h',
      update h ptr vs h' -> deref h' ptr vs;
  hf_update_other : forall (h : heapGen SemanticsSpec.value) ptr
                           (vs : list SemanticsSpec.value) h' q
                           (ws : list SemanticsSpec.value),
      update h ptr vs h' -> q <> ptr -> deref h q ws -> deref h' q ws;
}.

(** ** The canonical heap, corrected

    Upstream's [update] reads [h ptr] where it means [h ptr']:

    << update := fun _ '(max_ptr,h) ptr arr '(max_ptr',h') =>
         max_ptr' = … /\ forall ptr', h' ptr' = if Int63.eqb ptr ptr' then arr else h ptr >>

    so after any write *every* unrelated cell reads back the updated one's old
    contents, and framing is unprovable.  One character. *)

Definition CanonicalHeapFixed : @Heap CanonicalPointer :=
{| heapGen := fun value => (int * (int -> list value))%type;
   fresh := fun _ '(ptr,h) (fresh_ptr : @pointer CanonicalPointer) '(ptr',h') =>
              Int63.ltb ptr fresh_ptr = true /\ fresh_ptr = ptr' /\ h = h';
   deref := fun _ '(_,h) ptr val => h ptr = val;
   update := fun _ '(max_ptr,h) ptr arr '(max_ptr',h') =>
     max_ptr' = int_of_nat (max (int_to_nat max_ptr) (int_to_nat ptr))
     /\ forall ptr', h' ptr' = if Int63.eqb ptr ptr' then arr else h ptr' |}.

(** ** Arithmetic used by the instance *)

Lemma Z_of_int_to_nat (x : int) : Z.of_nat (int_to_nat x) = Int63.to_Z x.
Proof.
  unfold int_to_nat. rewrite Z2Nat.id; [ reflexivity | ].
  now destruct (Uint63.to_Z_bounded x).
Qed.

Lemma to_Z_int_of_nat' n :
  (Z.of_nat n < Malfunction.Int63.wB)%Z ->
  Int63.to_Z (int_of_nat n) = Z.of_nat n.
Proof.
  intros Hlt. unfold int_of_nat. rewrite Int63.of_Z_spec.
  apply Z.mod_small. split; [ apply Nat2Z.is_nonneg | exact Hlt ].
Qed.

(* The watermark [update] installs is the max of the old one and the pointer. *)
Lemma to_Z_watermark (w p : int) :
  Int63.to_Z (int_of_nat (max (int_to_nat w) (int_to_nat p)))
  = Z.max (Int63.to_Z w) (Int63.to_Z p).
Proof.
  rewrite to_Z_int_of_nat'.
  - rewrite Nat2Z.inj_max, !Z_of_int_to_nat. reflexivity.
  - rewrite Nat2Z.inj_max, !Z_of_int_to_nat.
    destruct (Uint63.to_Z_bounded w), (Uint63.to_Z_bounded p).
    apply Z.max_lub_lt; assumption.
Qed.

(** ** The instance

    [hf_room] is spelled "there is a pointer above the watermark", which is what
    allocation on a finite address space actually needs, and is exactly the
    premise [fresh] wants. *)

(* [cbn] unfolds [to_Z] into its 63-step [to_Z_rec] expansion -- 63 nested
   [Z.double]/[Z.succ_double] over [land]/[lsr] -- which then makes [lia]
   hopeless.  Seal it: nothing below needs to compute it. *)
Opaque Uint63.to_Z.

(* [program_simpl] would introduce and destruct everything for us under
   generated names; keep the binders so the proofs below can name them. *)
Local Obligation Tactic := idtac.

#[export] Program Instance CanonicalHeapFixedFacts :
  @HeapFacts CanonicalPointer CanonicalHeapFixed :=
{| hf_alloc := fun h q => (Int63.to_Z q <= Int63.to_Z (fst h))%Z;
   hf_room  := fun h => exists p, Int63.ltb (fst h) p = true |}.
Next Obligation.                                     (* hf_ptr_dec *)
  intros p q. destruct (Int63.eqb p q) eqn:E.
  - left. now apply Uint63.eqb_spec.
  - right. intros ->. now rewrite Uint63.eqb_refl in E.
Defined.
Next Obligation.                                     (* hf_deref_det *)
  intros h p vs ws Hv Hw. destruct h as [w f]. cbn in *. congruence.
Qed.
Next Obligation.                                     (* hf_fresh_exists *)
  intros h [p Hp]. destruct h as [w f]. cbn in *.
  exists p, (p, f). cbn. split; [ exact Hp | split; reflexivity ].
Qed.
Next Obligation.                                     (* hf_fresh_new *)
  intros h ptr h' Hf. destruct h as [w f], h' as [w' f']. cbn in *.
  destruct Hf as [Hlt _]. apply Uint63.ltb_spec in Hlt. lia.
Qed.
Next Obligation.                                     (* hf_fresh_alloc *)
  intros h ptr h' q Hf Ha. destruct h as [w f], h' as [w' f']. cbn in *.
  destruct Hf as [Hlt [<- _]]. apply Uint63.ltb_spec in Hlt. lia.
Qed.
Next Obligation.                                     (* hf_fresh_deref *)
  intros h ptr h' q vs Hf Hd. destruct h as [w f], h' as [w' f']. cbn in *.
  destruct Hf as [_ [_ <-]]. exact Hd.
Qed.
Next Obligation.                                     (* hf_update_exists *)
  intros h ptr vs. destruct h as [w f].
  exists (int_of_nat (max (int_to_nat w) (int_to_nat ptr)),
          fun q => if Int63.eqb ptr q then vs else f q).
  cbn. split; [ reflexivity | intros; reflexivity ].
Qed.
Next Obligation.                                     (* hf_update_alloc *)
  intros h ptr vs h' Hu. destruct h as [w f], h' as [w' f']. cbn in *.
  destruct Hu as [-> _]. rewrite to_Z_watermark. apply Z.le_max_r.
Qed.
Next Obligation.                                     (* hf_update_alloc' *)
  intros h ptr vs h' q Hu Ha. destruct h as [w f], h' as [w' f']. cbn in *.
  destruct Hu as [-> _]. rewrite to_Z_watermark.
  etransitivity; [ exact Ha | apply Z.le_max_l ].
Qed.
Next Obligation.                                     (* hf_update_same *)
  intros h ptr vs h' Hu. destruct h as [w f], h' as [w' f']. cbn in *.
  destruct Hu as [_ Hf]. rewrite Hf, Uint63.eqb_refl. reflexivity.
Qed.
Next Obligation.                                     (* hf_update_other *)
  intros h ptr vs h' q ws Hu Hne Hd. destruct h as [w f], h' as [w' f']. cbn in *.
  destruct Hu as [_ Hf]. rewrite Hf.
  destruct (Int63.eqb ptr q) eqn:Eq; [ | exact Hd ].
  apply Uint63.eqb_spec in Eq. congruence.
Qed.
