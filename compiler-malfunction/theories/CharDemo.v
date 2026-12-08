From Stdlib Require Import List ZArith Ascii.
From Stdlib Require Import Strings.String.
Require Import CeresBS.CeresFormat.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Common Require Import Kernames Universes BasicAst.
From MetaRocq.Erasure Require Import EAst.
From Malfunction Require Import Malfunction utils_array Serialize Compile CompileDefault
     SemanticsSpec CharBackend CharLe.
From Malfunction Require Interpreter.
Import ListNotations.
Open Scope bs.

Definition show (t : Malfunction.t) : bytestring.string := string_of_sexp (to_sexp_t t).

Definition kn_bool : kername := (MPfile ["CharDemo"], "bool").
Definition kn_ascii : kername := (MPfile ["CharDemo"], "ascii").
Definition kn_list : kername := (MPfile ["CharDemo"], "list").
Definition kn_char_le : kername := (MPfile ["CharDemo"], "char_le").
Definition ind_bool : inductive := {| inductive_mind := kn_bool; inductive_ind := 0 |}.
Definition ind_ascii : inductive := {| inductive_mind := kn_ascii; inductive_ind := 0 |}.
Definition ind_list : inductive := {| inductive_mind := kn_list; inductive_ind := 0 |}.

Definition mk_decl (nm : ident) (ctors : list (ident * nat)) : global_decl :=
  InductiveDecl
    {| ind_finite := Finite; ind_npars := 0;
       ind_bodies :=
         [ {| ind_name := nm; ind_propositional := false; ind_kelim := IntoAny;
              ind_ctors := map (fun '(c, n) => {| cstr_name := c; cstr_nargs := n |}) ctors;
              ind_projs := [] |} ] |}.

Definition char_le_src : term := char_le_t ind_bool ind_ascii.

Definition Sigma : global_declarations :=
  [ (kn_char_le, ConstantDecl {| cst_body := Some char_le_src |})
  ; (kn_bool, mk_decl "bool" [("true", 0); ("false", 0)])
  ; (kn_ascii, mk_decl "ascii" [("Ascii", 8)])
  ; (kn_list, mk_decl "list" [("nil", 0); ("cons", 2)]) ].

Definition B := ite ind_bool.
Definition nil_ : term := tConstruct ind_list 0 [].
Definition cons_ (h t : term) : term := tConstruct ind_list 1 [h; t].
Definition app2 (f a b : term) : term := tApp (tApp f a) b.

Definition insert_t : term :=
  tLambda (nNamed "x")
    (tFix [ {| dname := nNamed "ins";
               dbody := tLambda (nNamed "l")
                 (tCase (ind_list, 0) (tVar "l")
                    [ ([], cons_ (tVar "x") nil_)
                    ; ([nNamed "t"; nNamed "h"],
                       B (app2 (tConst kn_char_le) (tVar "x") (tVar "h"))
                         (cons_ (tVar "x") (cons_ (tVar "h") (tVar "t")))
                         (cons_ (tVar "h") (tApp (tVar "ins") (tVar "t")))) ]);
               rarg := 0 |} ] 0).

Definition sort_t : term :=
  tFix [ {| dname := nNamed "sort";
            dbody := tLambda (nNamed "l")
              (tCase (ind_list, 0) (tVar "l")
                 [ ([], nil_)
                 ; ([nNamed "t"; nNamed "h"],
                    app2 (tVar "insert") (tVar "h") (tApp (tVar "sort") (tVar "t"))) ]);
            rarg := 0 |} ] 0.

Definition bool_t (b : bool) : term := if b then tru ind_bool else fls ind_bool.

Definition ascii_t (c : ascii) : term :=
  match c with
  | Ascii b0 b1 b2 b3 b4 b5 b6 b7 =>
      tConstruct ind_ascii 0 (map bool_t [b0; b1; b2; b3; b4; b5; b6; b7])
  end.

Fixpoint string_t (s : Strings.String.string) : term :=
  match s with
  | Strings.String.EmptyString => nil_
  | Strings.String.String c s => cons_ (ascii_t c) (string_t s)
  end.

Definition sort_prog (s : Strings.String.string) : term :=
  tLetIn (nNamed "insert") insert_t (tApp sort_t (string_t s)).

Definition le_prog (a b : ascii) : term := app2 (tConst kn_char_le) (ascii_t a) (ascii_t b).

Definition before (t : term) : Malfunction.t := compile Sigma uci uei upi t.

Definition after (t : term) : Malfunction.t :=
  compile Sigma (ch_uci ind_bool ind_ascii uci) (ch_uei ind_bool ind_ascii uei)
                (ch_upi ind_bool ind_ascii upi) t.

Redirect "char_A_before" Compute show (before (ascii_t "A"%char)).
Redirect "char_A_after" Compute show (after (ascii_t "A"%char)).

Redirect "char_le_before" Compute show (before char_le_src).
Redirect "char_le_after" Compute show (after char_le_src).
Redirect "char_le_custom" Compute show cl_native_code.

Redirect "insert_before" Compute show (before insert_t).
Redirect "insert_after" Compute show (after insert_t).

Local Existing Instance CanonicalPointer.
Local Existing Instance Interpreter.CanonicalHeap.

Definition h0 : Interpreter.heap :=
  (int_of_nat 0, fun _ => PArray.make (int_of_nat 0) (value_Int (Int, 0%Z))).

Definition eval_closed (p : Malfunction.t) : value :=
  snd (Interpreter.interpret h0 (fun _ => fail "no globals") empty_locals p).

Definition char_le_name := Kernames.string_of_kername kn_char_le.

Definition globals_with (impl : value) : @Malfunction.Ident.Map.t value :=
  fun nm => if Malfunction.Ident.eqb nm char_le_name then impl else fail "no such global".

Definition run_before (p : term) : value :=
  snd (Interpreter.interpret h0 (globals_with (eval_closed (before char_le_src)))
         empty_locals (before p)).

Definition run_after (p : term) : value :=
  snd (Interpreter.interpret h0 (globals_with (eval_closed (after char_le_src)))
         empty_locals (after p)).

Definition run_custom (p : term) : value :=
  snd (Interpreter.interpret h0 (globals_with (eval_closed cl_native_code))
         empty_locals (after p)).

Definition int_of (v : value) : Z :=
  match v with value_Int (_, z) => z | _ => (-1)%Z end.

Definition decode_before (v : value) : Z :=
  match v with
  | Block (_, bs) =>
      fold_right (fun b acc => (if Z.eqb (int_of b) 0 then 1 else 0) + 2 * acc)%Z 0%Z bs
  | _ => (-1)%Z
  end.

Fixpoint list_of (fuel : nat) (v : value) : list value :=
  match fuel with
  | 0 => []
  | S f => match v with Block (_, [h; t]) => h :: list_of f t | _ => [] end
  end.

Definition to_string (zs : list Z) : Strings.String.string :=
  fold_right (fun z s => Strings.String.String (ascii_of_nat (Z.to_nat z)) s) Strings.String.EmptyString zs.

Definition sorted_before (s : Strings.String.string) :=
  to_string (map decode_before (list_of 100 (run_before (sort_prog s)))).
Definition sorted_after (s : Strings.String.string) :=
  to_string (map int_of (list_of 100 (run_after (sort_prog s)))).
Definition sorted_custom (s : Strings.String.string) :=
  to_string (map int_of (list_of 100 (run_custom (sort_prog s)))).

Compute (run_before (le_prog "a"%char "b"%char), run_after (le_prog "a"%char "b"%char),
         run_custom (le_prog "a"%char "b"%char)).
Compute (run_before (le_prog "b"%char "a"%char), run_after (le_prog "b"%char "a"%char),
         run_custom (le_prog "b"%char "a"%char)).

Local Open Scope string_scope.
Compute (sorted_before "verified extraction", sorted_after "verified extraction",
         sorted_custom "verified extraction").
