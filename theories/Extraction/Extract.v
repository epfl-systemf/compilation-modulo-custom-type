From Demo Require Import SortCompile.
From Demo Require Import PoolDemo.
From compcert Require Import Clight Csyntax Values.
From compcert Require Import Integers Floats AST.
From Stdlib Require Import BinNums BinPos BinInt BinNat.
From Stdlib Require Import extraction.Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNativeString.

Extraction Blacklist List String Int.
Set Extraction AccessOpaque.

Definition _force_camlcoq :=
  (Pos.compare, Pos.pred, Pos.succ,
   N.compare,
   Z.add, Z.compare, Z.land, Z.div, Z.div_eucl, Z.modulo, Z.mul,
   Z.opp, Z.pred, Z.sub, Z.succ, Z.of_N,
   Integers.Ptrofs.signed,
   Floats.Float.of_bits, Floats.Float.to_bits,
   Floats.Float32.of_bits, Floats.Float32.to_bits).

Definition _force_ba : AST.builtin_arg unit := AST.BA tt.
Definition _force_br : AST.builtin_res unit := AST.BR tt.

Separate Extraction
  SortCompile.Default.cprog
  SortCompile.Default.name_table
  SortCompile.Char.cprog
  SortCompile.Char.name_table
  SortCompile.CharArray.cprog
  SortCompile.CharArray.name_table
  Pool.cprog
  Pool.name_table
  Csyntax.function
  Values.val
  Clight.type_of_function
  Csyntax.type_of_function
  _force_camlcoq
  _force_ba
  _force_br.
