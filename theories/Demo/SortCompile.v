From Stdlib Require Import String Ascii List Bool ZArith.
Import ListNotations.
Open Scope string_scope.

From compcert Require Import Integers AST Ctypes Cop Clight Memory Values.
From compcert Require Import Errors.
From compcert Require Import Ctypes.

From Source Require Import Calculus.
From Demo Require SortProgram.
From Compiler Require Import LowerClight LowerClightCorrect.

From Compiler Require LowerClightDefault LowerClightChar LowerClightArray.

Module SP := SortProgram.

Module Default.
  #[local] Definition Φ := SP.program.

  Axiom Hptr64: Archi.ptr64 = true.
  

  Definition leaf_dec: value -> bool := fun _ => false.
  Definition leaf_rel: mem -> value -> val -> Prop := fun _ _ _ => False.
  Lemma leaf_incr: forall m v x,
      leaf_rel m v x -> forall m', mem_incr m m' -> leaf_rel m' v x.
  Proof. intros. auto. Qed.
  Lemma leaf_casted: forall m v x,
      leaf_rel m v x -> val_casted x tvalp.
  Proof. intros. inversion H. Qed.

  #[local] Definition fenv := fun s =>
                if s =? "not" then Some 20%positive
                else if s =? "beq" then Some 21%positive
                else if s =? "char_le" then Some 22%positive
                else if s =? "insert" then Some 23%positive
                else if s =? "sort" then Some 24%positive
                else if s =? "main" then Some 25%positive
                else None.
                                                          
  #[local] Definition prog: res Clight.program :=
    build_program fenv 100%positive
      (LowerClightDefault.uci SP.reg)
      (LowerClightDefault.uei SP.reg)
      []
      25%positive Φ.

  Example prog_ok: match prog with OK _ => true | Error _ => false end = true.
  Proof. reflexivity. Qed.
  (* Eval compute in prog. *)
End Default.

Module Char.
  #[local] Definition Φ := SP.program.

  Lemma Hptr64: Archi.ptr64 = true.
  Proof. reflexivity. Qed.

  Definition leaf_dec: value -> bool := fun _ => false.
  Definition leaf_rel: mem -> value -> val -> Prop := fun _ _ _ => False.
  Lemma leaf_incr: forall m v x,
      leaf_rel m v x -> forall m', mem_incr m m' -> leaf_rel m' v x.
  Proof. intros. auto. Qed.
  Lemma leaf_casted: forall m v x,
      leaf_rel m v x -> val_casted x tvalp.
  Proof. intros. inversion H. Qed.

  #[local] Definition fenv := fun s =>
                if s =? "not" then Some 20%positive
                else if s =? "beq" then Some 21%positive
                else if s =? "char_le" then Some 22%positive
                else if s =? "insert" then Some 23%positive
                else if s =? "sort" then Some 24%positive
                else if s =? "main" then Some 25%positive
                else None.
                                                          
  #[local] Definition prog: res Clight.program :=
    build_program fenv 100%positive
      (LowerClightChar.cuci SP.reg)
      (LowerClightChar.cuei SP.reg)
      []
      25%positive Φ.

  Example prog_ok: match prog with OK _ => true | Error _ => false end = true.
  Proof. reflexivity. Qed.
  (* Eval compute in prog. *)
End Char.

Module CharArray.
  #[local] Definition Φ := SP.program.

  Lemma Hptr64: Archi.ptr64 = true.
  Proof. reflexivity. Qed.

  Definition leaf_dec: value -> bool := fun _ => false.
  Definition leaf_rel: mem -> value -> val -> Prop := fun _ _ _ => False.
  Lemma leaf_incr: forall m v x,
      leaf_rel m v x -> forall m', mem_incr m m' -> leaf_rel m' v x.
  Proof. intros. auto. Qed.
  Lemma leaf_casted: forall m v x,
      leaf_rel m v x -> val_casted x tvalp.
  Proof. intros. inversion H. Qed.

  #[local] Definition fenv := fun s =>
                if s =? "not" then Some 20%positive
                else if s =? "beq" then Some 21%positive
                else if s =? "char_le" then Some 22%positive
                else if s =? "insert" then Some 23%positive
                else if s =? "sort" then Some 24%positive
                else if s =? "main" then Some 25%positive
                else None.
                                                          
  #[local] Definition prog: res Clight.program :=
    build_program fenv 100%positive
      (LowerClightArray.ccuci SP.reg)
      (LowerClightArray.ccuei SP.reg)
      []
      25%positive Φ.

  Example prog_ok: match prog with OK _ => true | Error _ => false end = true.
  Proof. reflexivity. Qed.
  (* Eval compute in prog. *)

End CharArray.
