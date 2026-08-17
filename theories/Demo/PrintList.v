From Stdlib Require Import String Ascii List Bool ZArith Lia.
Import ListNotations.
Open Scope string_scope.

From compcert Require Import Integers AST Ctypes Cop Clight Memory Values.
From compcert Require Import Errors.
From compcert Require Import Ctypes.
From compcert Require Import Globalenvs Coqlib Maps Events ClightBigstep.

From Source Require Import Calculus.
From Demo Require SortProgram.
From Compiler Require Import LowerClight LowerClightCorrect.

From Compiler Require LowerClightDefault LowerClightChar LowerClightArray.

Module SP := SortProgram.

Print SP.f_print.
(* Definition print_custom_impl: custom_impl := ltac:(admit). *)
  
