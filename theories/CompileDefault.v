From MetaRocq.Utils Require Import utils.
From Stdlib Require Import List String.
Import ListNotations.
Local Open Scope bs.

From MetaRocq.Utils Require Import bytestring MRList.
From MetaRocq Require Import EAst.

From Malfunction Require Import utils_array Malfunction Compile.

Definition uci (i : Kernames.inductive) (num_args : list nat) (m : nat) : constr_impl :=
  fun es =>
    match es with
    | [] => Mnum (numconst_Int (int_of_nat (nonblocks_until m num_args)))
    | _ => Mblock (int_of_nat (blocks_until m num_args), es)
    end.

Definition uei (i : Kernames.inductive) (num_args : list nat) : elim_impl :=
  fun discr brs => Mcase (num_args, discr, brs).

Definition upi (i : Kernames.inductive) (args : list Kernames.ident) (nargs : nat) : proj_impl :=
  fun bod => Mfield (int_of_nat (List.length args - 1 - nargs), bod).

Lemma uci_nil i num_args m :
  uci i num_args m [] = Mnum (numconst_Int (int_of_nat (nonblocks_until m num_args))).
Proof. reflexivity. Qed.

Lemma uci_cons i num_args m e es :
  uci i num_args m (e :: es) = Mblock (int_of_nat (blocks_until m num_args), e :: es).
Proof. reflexivity. Qed.

Lemma uei_eq i num_args discr brs :
  uei i num_args discr brs = Mcase (num_args, discr, brs).
Proof. reflexivity. Qed.

Lemma upi_eq i args nargs bod :
  upi i args nargs bod = Mfield (int_of_nat (List.length args - 1 - nargs), bod).
Proof. reflexivity. Qed.

