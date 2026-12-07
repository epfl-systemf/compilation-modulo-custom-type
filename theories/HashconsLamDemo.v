From Stdlib Require Import List ZArith.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Common Require Import Kernames Universes BasicAst Primitive.
From MetaRocq.Erasure Require Import EAst EPrimitive.
From Malfunction Require Import Malfunction utils_array Compile CompileDefault SemanticsSpec
     HashconsLam.
From Malfunction Require Interpreter.
Import ListNotations.
Open Scope bs.

Definition kn_term : kername := (MPfile ["HashconsLamDemo"], "term").
Definition ind_term : inductive := {| inductive_mind := kn_term; inductive_ind := 0 |}.

Definition kn_nat : kername := (MPfile ["HashconsLamDemo"], "nat").
Definition ind_nat : inductive := {| inductive_mind := kn_nat; inductive_ind := 0 |}.

Definition lam_Sigma : global_declarations :=
  [ (kn_term, InductiveDecl
       {| ind_finite := Finite; ind_npars := 0;
          ind_bodies :=
            [ {| ind_name := "term"; ind_propositional := false; ind_kelim := IntoAny;
                 ind_ctors := [ {| cstr_name := "Var"; cstr_nargs := 1 |}
                              ; {| cstr_name := "Lam"; cstr_nargs := 1 |}
                              ; {| cstr_name := "App"; cstr_nargs := 2 |} ];
                 ind_projs := [] |} ] |})
  ; (kn_nat, InductiveDecl
       {| ind_finite := Finite; ind_npars := 0;
          ind_bodies :=
            [ {| ind_name := "nat"; ind_propositional := false; ind_kelim := IntoAny;
                 ind_ctors := [ {| cstr_name := "O"; cstr_nargs := 0 |}
                              ; {| cstr_name := "S"; cstr_nargs := 1 |} ];
                 ind_projs := [] |} ] |}) ].

Definition N := 4.
Definition K := 8.

Definition lam_uci := hl_uci N K ind_term uci.
Definition lam_uei := hl_uei ind_term uei.
Definition lam_upi := hl_upi ind_term upi.

Definition Var (n : nat) : term :=
  tConstruct ind_term 0 [tPrim (existT _ primInt (primIntModel (int_of_nat n)))].
Definition Lam (t : term) : term := tConstruct ind_term 1 [t].
Definition App (t u : term) : term := tConstruct ind_term 2 [t; u].

Definition src : term := App (Lam (Var 0)) (Lam (Var 0)).

Definition prog : Malfunction.t := compile lam_Sigma lam_uci lam_uei lam_upi src.

Definition natlit (n : nat) : term :=
  Nat.iter n (fun t => tConstruct ind_nat 1 [t]) (tConstruct ind_nat 0 []).

Definition build : term :=
  tFix [ {| dname := nNamed "build";
            dbody := tLambda (nNamed "n")
              (tCase (ind_nat, 0) (tVar "n")
                 [ ([], Var 0)
                 ; ([nNamed "m"], App (tApp (tVar "build") (tVar "m"))
                                      (tApp (tVar "build") (tVar "m"))) ]);
            rarg := 0 |} ] 0.

Definition tree_prog (depth : nat) : Malfunction.t :=
  compile lam_Sigma lam_uci lam_uei lam_upi (tApp build (natlit depth)).

Local Existing Instance CanonicalPointer.

Definition FixedHeap : @Interpreter.Heap CanonicalPointer :=
{| Interpreter.heapGen := fun value => (int * (int -> PArray.array value))%type;
   Interpreter.fresh := fun _ '(m, h) =>
     let p := Int63.add m (int_of_nat 1) : @pointer CanonicalPointer in (p, (p, h));
   Interpreter.deref := fun _ '(_, h) p => h p;
   Interpreter.update := fun _ '(m, h) p arr =>
     (m, fun p' => if Int63.eqb p p' then arr else h p') |}.

Local Existing Instance FixedHeap.

Definition NK := N + K + K * K.

Definition h0 : Interpreter.heap :=
  (int_of_nat 3,
   fun p => if Int63.eqb p (int_of_nat 1) then PArray.make (int_of_nat NK) (value_Int (Int, 0%Z))
            else if Int63.eqb p (int_of_nat 2) then PArray.make (int_of_nat NK) (value_Int (Int, 0%Z))
            else if Int63.eqb p (int_of_nat 3) then PArray.make (int_of_nat 1) (value_Int (Int, 0%Z))
            else PArray.make (int_of_nat 0) (value_Int (Int, 0%Z))).

Definition globals : @Malfunction.Ident.Map.t value :=
  fun nm => if Malfunction.Ident.eqb nm hl_flags then Vec (Array, int_of_nat 1)
            else if Malfunction.Ident.eqb nm hl_memo then Vec (Array, int_of_nat 2)
            else if Malfunction.Ident.eqb nm hl_next then Vec (Array, int_of_nat 3)
            else fail "no such global".

Definition run := Interpreter.interpret h0 globals empty_locals prog.

Definition cell (h : Interpreter.heap) (v : value) : value :=
  match v with
  | Vec (_, p) => PArray.get (Interpreter.deref h p) (int_of_nat 0)
  | _ => fail "not a cell"
  end.

Definition report :=
  let '(h, v) := run in
  let app := cell h v in
  match app with
  | Block (_, [_; l1; l2]) => (fst h, v, app, cell h l1, cell h l2)
  | _ => (fst h, v, app, app, app)
  end.

Compute report.

Fixpoint spine (fuel : nat) (h : Interpreter.heap) (v : value) : list (value * bool) :=
  match fuel with
  | 0 => []
  | S f =>
      match v, cell h v with
      | Vec (_, p), Block (_, [i; l; r]) =>
          (i, match l, r with Vec (_, a), Vec (_, b) => Int63.eqb a b | _, _ => false end)
          :: spine f h l
      | _, Block (_, i :: _) => [(i, true)]
      | _, _ => []
      end
  end.

Definition tree_report (depth : nat) :=
  let '(h, v) := Interpreter.interpret h0 globals empty_locals (tree_prog depth) in
  (fst h, spine (S depth) h v).

Compute tree_report 8.
