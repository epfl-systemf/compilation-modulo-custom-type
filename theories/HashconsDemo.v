(** * Demo: what the hash-consing backend emits, and that it really shares

    [Compute] the code the backend generates, and restate the sharing property
    proved in [Hashcons.v].  Nothing here is used by the development; it exists
    to be read. *)

From Malfunction Require Import HashconsBool Hashcons HashconsRec Serialize Compile Malfunction utils_array.
Set Warnings "-masking-absolute-name".
Require Import CeresBS.CeresFormat.
From MetaRocq.Utils Require Import bytestring.
From Stdlib Require Import List Strings.String.
Import ListNotations.
Open Scope string_scope.

Definition show (t : Malfunction.t) : String.string :=
  bytestring.String.to_string (string_of_sexp (to_sexp_t t)).

(** ** Building a value of constructor 3

    Cold path allocates a one-cell vector holding the tag, records it in both
    tables, and returns it; hot path just reads the value table.  The flag
    table decides which. *)

Compute show (hc_constr 3).
(*
  (switch (load $def_$hc_flags 3)
    ((0 0) (let ($$hc_new (makevec 1 3))
             (let (_ (store $def_$hc_vals 3 $$hc_new))
                  (_ (store $def_$hc_flags 3 1))
               $$hc_new)))
    ((1 1) (load $def_$hc_vals 3)))
*)

(** ** Eliminating one

    Every constructor is nullary, so a branch binds nothing and the tag is read
    straight out of the interned cell.  The discriminee is always a variable --
    [compile]'s [tCase] binds it with an [Mlet] first -- so re-reading it costs
    nothing. *)

Definition demo_brs : list (list Ident.t * Malfunction.t) :=
  [ ([], Mnum (numconst_Int (int_of_nat 10)))
  ; ([], Mnum (numconst_Int (int_of_nat 20)))
  ; ([], Mnum (numconst_Int (int_of_nat 30))) ].

Compute show (hc_elim (Mvar discr_ident) demo_brs).
(*
  (switch (load $$discr 0) ((0 0) 10) ((1 1) 20) ((2 2) 30))
*)

(** ** The property that makes it hash-consing

    Two calls at the same tag return the *identical* value, and the second one
    does not touch the heap. *)

About hc_shares.
Print Assumptions hc_shares.

(** ** The recursive backend: [t = Done | Pair of (t * t)]

    Values are integer ids.  [Done] is the constant id 1.  [Pair] binds its two
    arguments (so they are evaluated once), computes the memo key [a*K + b],
    and either reads the existing id or allocates a node and records it. *)

Compute show (hr_constr 16 0 []).
Compute show (hr_constr 16 1 [Mvar "a"%bs; Mvar "b"%bs]).
Compute show (hr_elim (Mvar discr_ident)
                [ ([], Mnum (numconst_Int (int_of_nat 99)))
                ; (["l"%bs; "r"%bs], Mvar "l"%bs) ]).

(** ** The bool-leaf backend: [u = B of bool | Pair of (u * u)]

    [Pair] is unchanged from above.  [B] switches on the *inner* backend's
    representation of the bool and returns one of two pre-allocated nodes --
    there are only two leaves, so they need neither memo nor counter. *)

Compute show (hb_constr 16 0 [Mvar "b"%bs]).
Compute show (hb_elim (Mvar discr_ident)
                [ (["p"%bs], Mvar "p"%bs)
                ; (["l"%bs; "r"%bs], Mvar "l"%bs) ]).
