From Stdlib Require Import String List.
Import ListNotations.
Open Scope string_scope.

From Source Require Import Calculus.

Definition reg: type_registry :=
  [ ("Bool", [("False", []); ("True", [])]);
    ("Char", [("MkChar", ["Bool"; "Bool"; "Bool"; "Bool";
                          "Bool"; "Bool"; "Bool"; "Bool"])]);
    ("List", [("Nil", []); ("Cons", ["Char"; "List"])])
    (* ("Unit", [("tt", [])]) *)
  ].

Definition bFalse: exp := Constr "Bool" "False" [].
Definition bTrue: exp := Constr "Bool" "True" [].

Definition nilE: exp := Constr "List" "Nil" [].
Definition consE (h t: exp): exp :=
  Constr "List" "Cons" [("Char", h); ("List", t)].

Definition charE (b0 b1 b2 b3 b4 b5 b6 b7: exp): exp :=
  Constr "Char" "MkChar"
    [("Bool", b0); ("Bool", b1); ("Bool", b2); ("Bool", b3);
     ("Bool", b4); ("Bool", b5); ("Bool", b6); ("Bool", b7)].

Definition f_not: fundef :=
  ("not", [("x", Some "Bool")],
   Elim "Bool" (Var "x")
     [ MkBranch "True" [] bFalse;
       MkBranch "False" [] bTrue ]
     bFalse,
   None).

Definition f_beq: fundef :=
  ("beq", [("x", Some "Bool"); ("y", Some "Bool")],
   Elim "Bool" (Var "x")
     [ MkBranch "True" [] (Var "y");
       MkBranch "False" [] (Call "not" [Var "y"]) ]
     bFalse,
   None).

(* This is lexicographic ordering *)
Definition f_char_le: fundef :=
  ("char_le", [("a", Some "Char"); ("b", Some "Char")],
    Elim "Char" (Var "a")
      [ MkBranch "MkChar" ["a0"; "a1"; "a2"; "a3"; "a4"; "a5"; "a6"; "a7"]
          (Elim "Char" (Var "b")
             [ MkBranch "MkChar" ["b0"; "b1"; "b2"; "b3"; "b4"; "b5"; "b6"; "b7"]
                 (Elim "Bool" (Call "beq" [Var "a7"; Var "b7"])
                    [ MkBranch "True" []
                        (Elim "Bool" (Call "beq" [Var "a6"; Var "b6"])
                           [ MkBranch "True" []
                               (Elim "Bool" (Call "beq" [Var "a5"; Var "b5"])
                                  [ MkBranch "True" []
                                      (Elim "Bool" (Call "beq" [Var "a4"; Var "b4"])
                                         [ MkBranch "True" []
                                             (Elim "Bool" (Call "beq" [Var "a3"; Var "b3"])
                                                [ MkBranch "True" []
                                                    (Elim "Bool" (Call "beq" [Var "a2"; Var "b2"])
                                                       [ MkBranch "True" []
                                                           (Elim "Bool" (Call "beq" [Var "a1"; Var "b1"])
                                                              [ MkBranch "True" []
                                                                  (Elim "Bool" (Call "beq" [Var "a0"; Var "b0"])
                                                                     [ MkBranch "True" [] bTrue;
                                                                       MkBranch "False" [] (Call "not" [Var "a0"]) ]
                                                                     bFalse);
                                                                MkBranch "False" [] (Call "not" [Var "a1"]) ]
                                                              bFalse);
                                                         MkBranch "False" [] (Call "not" [Var "a2"]) ]
                                                       bFalse);
                                                  MkBranch "False" [] (Call "not" [Var "a3"]) ]
                                                bFalse);
                                           MkBranch "False" [] (Call "not" [Var "a4"]) ]
                                         bFalse);
                                    MkBranch "False" [] (Call "not" [Var "a5"]) ]
                                  bFalse);
                             MkBranch "False" [] (Call "not" [Var "a6"]) ]
                           bFalse);
                      MkBranch "False" [] (Call "not" [Var "a7"]) ]
                    bFalse) ]
             bFalse) ]
      bFalse,
    None).

Definition f_insert: fundef :=
  ("insert", [("x", Some "Char"); ("l", Some "List")],
   Elim "List" (Var "l")
     [ MkBranch "Nil" [] (consE (Var "x") nilE);
       MkBranch "Cons" ["h"; "t"]
         (Elim "Bool" (Call "char_le" [Var "x"; Var "h"])
            [ MkBranch "True" []
                (consE (Var "x") (consE (Var "h") (Var "t")));
              MkBranch "False" []
                (consE (Var "h") (Call "insert" [Var "x"; Var "t"])) ]
            nilE) ]
     nilE,
   None).

Definition f_sort: fundef :=
  ("sort", [("l", Some "List")],
   Elim "List" (Var "l")
     [ MkBranch "Nil" [] nilE;
       MkBranch "Cons" ["h"; "t"]
         (Call "insert" [Var "h"; Call "sort" [Var "t"]]) ]
     nilE,
    None).

Definition f_print: fundef :=
  ("print", [("x", None)], Var "x", None).

Definition f_main: fundef :=
  ("main", [],
   Let "l"
     (consE (charE bFalse bTrue bFalse bFalse bFalse bFalse bFalse bFalse)
        (consE (charE bTrue bFalse bFalse bFalse bFalse bFalse bFalse bFalse)
           (consE (charE bTrue bTrue bFalse bFalse bFalse bFalse bFalse bFalse)
              nilE)))
     (Call "print" [Call "sort" [Var "l"]]),
   None).

Definition program: fundefs :=
  [f_not; f_beq; f_char_le; f_insert; f_sort; f_print; f_main].
