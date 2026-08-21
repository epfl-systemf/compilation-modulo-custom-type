From Stdlib Require Import String ZArith List.
Import ListNotations.

From Source Require Import Calculus.
From compcert Require Import Integers AST Ctypes Cop Clight.
From compcert Require Import Errors.

Definition _malloc: ident := 12%positive.

Definition tint: type := type_int32s.
Definition tvoidptr: type := Tpointer Tvoid noattr.
Definition tulong: type := Tlong Unsigned noattr.
Definition tvalp: type := Tpointer Tvoid noattr.
Definition ty_fn_n (n: nat): type := Tfunction (List.repeat tvalp n) tvalp cc_default.

Definition ty_malloc: type := Tfunction [tulong] tvoidptr cc_default.

Definition c_int (z: Z): expr := Econst_int (Int.repr z) tint.


Infix "·" := Ssequence (right associativity, at level 49).


Fixpoint index_in (cs: list (cname * list typename)) (c: cname): option nat :=
  match cs with
  | [] => None
  | (c', _) :: rest =>
      if String.eqb c c' then Some 0
      else match index_in rest c with Some n => Some (S n) | None => None end
  end.

Fixpoint fresh_tag_aux
  (reg: type_registry) (t: typename) (c: cname) (acc: nat): option nat :=
  match reg with
  | [] => None
  | (t', cs) :: rest =>
      if String.eqb t t' then
        match index_in cs c with Some n => Some (acc + n) | None => None end
      else fresh_tag_aux rest t c (acc + List.length cs)
  end.

Lemma fresh_tag_aux_none: forall reg t c acc cs,
    lookup_type reg t = Some cs -> index_in cs c = None ->
    fresh_tag_aux reg t c acc = None.
Proof.
  induction reg as [|[t' cs'] rest IH]; intros t c acc cs Hlk Hidx; simpl in *.
  - discriminate Hlk.
  - destruct (String.eqb t t') eqn:E.
    + injection Hlk as Hlk; subst cs'. rewrite Hidx. reflexivity.
    + eapply IH; eassumption.
Qed.

Fixpoint num_constructors (reg: type_registry): nat :=
  match reg with
  | [] => 0
  | (_, cs) :: rest => List.length cs + num_constructors rest
  end.

Definition tag (reg: type_registry) (t: typename) (c: cname): nat :=
  match fresh_tag_aux reg t c 0 with Some n => n | None => num_constructors reg end.

Record generator := mkgenerator {
                        gen_next: positive;
                        gen_trail: list (ident * type)
                      }.

Lemma gen_next_mk: forall p tr, gen_next (mkgenerator p tr) = p.
Proof. reflexivity. Qed.

Inductive result (A: Type) (s: generator): Type :=
| Err: errmsg -> result A s
| Res: A -> forall s', Coqlib.Ple (gen_next s) (gen_next s') -> result A s.

Arguments Err {A s}.
Arguments Res {A s}.

Definition mon (A: Type) := forall s, result A s.

Definition ret {A} (x: A): mon A := fun s => Res x s (Coqlib.Ple_refl (gen_next s)).

Definition bind {A B} (m: mon A) (f: A -> mon B): mon B :=
  fun s => match m s with
        | Err e => Err e
        | Res a s' i =>
            match f a s' with
            | Err e => Err e
            | Res b s'' i' => Res b s'' (Coqlib.Ple_trans _ _ _ i i')
            end
        end.

Definition fail {A} (e: errmsg): mon A := fun s => Err e.

Definition gensym (ty: type): mon ident :=
  fun s => Res (gen_next s)
          (mkgenerator (Pos.succ (gen_next s)) ((gen_next s, ty) :: gen_trail s))
          (Coqlib.Ple_succ (gen_next s)).

Definition new_ident: mon ident :=
  fun s => Res (gen_next s)
          (mkgenerator (Pos.succ (gen_next s)) (gen_trail s))
          (Coqlib.Ple_succ (gen_next s)).

Notation "x <- c1 ;; c2" :=
  (bind c1 (fun x => c2))
    (at level 61, c1 at next level, right associativity).

Notation "' pat <- c1 ;; c2" :=
  (bind c1 (fun x => match x with pat => c2 end))
    (at level 61, pat pattern, c1 at next level, right associativity).

Definition venv := list (var * ident).

Fixpoint lookup_venv (rho: venv) (x: var): option ident :=
  match rho with
  | [] => None
  | (y, i) :: r => if String.eqb x y then Some i else lookup_venv r x
  end.

Fixpoint find_lbr
  (brs: list (cname * list (var * ident) * (statement * expr))) (c: cname)
  : option (list (var * ident) * (statement * expr)) :=
  match brs with
  | [] => None
  | (c', binds, se) :: r =>
      if String.eqb c c' then Some (binds, se) else find_lbr r c
  end.

Fixpoint bind_params_aux (xs: list (var * option typename)) {struct xs}
  : mon (list (ident * type) * venv) :=
  match xs with
  | [] => ret ([], [])
  | (x, _) :: rest =>
      xi <- new_ident ;;
      '(params, rho) <- bind_params_aux rest ;;
      ret ((xi, tvalp) :: params, (x, xi) :: rho)
  end.

Definition bind_params (xs: list (var * option typename)): mon (list (ident * type) * venv) :=
  bind_params_aux xs.

Fixpoint bind_temps (bs: list var) {struct bs}: mon (list (var * ident)) :=
  match bs with
  | [] => ret []
  | x :: r => i <- gensym tvalp ;; rest <- bind_temps r ;; ret ((x, i) :: rest)
  end.

Lemma add_repr64: forall a b,
    Int64.add (Int64.repr a) (Int64.repr b) = Int64.repr (a + b).
Proof.
  intros a b. unfold Int64.add. apply Int64.eqm_samerepr.
  apply Int64.eqm_add; apply Int64.eqm_sym; apply Int64.eqm_unsigned_repr.
Qed.

Lemma mul_repr64: forall a b,
    Int64.mul (Int64.repr a) (Int64.repr b) = Int64.repr (a * b).
Proof.
  intros a b. unfold Int64.mul. apply Int64.eqm_samerepr.
  apply Int64.eqm_mult; apply Int64.eqm_sym; apply Int64.eqm_unsigned_repr.
Qed.

Lemma find_lbr_cons: forall c' binds' se' r c,
    find_lbr ((c', binds', se') :: r) c
    = if String.eqb c c' then Some (binds', se') else find_lbr r c.
Proof.
  intros. reflexivity.
Qed.

Lemma find_lbr_hit:
  forall (reg: type_registry) (t0: typename)
    (l pre post: list (cname * list (var * ident) * (statement * expr)))
    (c: cname) (binds: list (var * ident)) (body: statement * expr),
    l = (pre ++ (c, binds, body) :: post)%list ->
    Forall (fun lb => tag reg t0 (fst (fst lb)) <> tag reg t0 c) pre ->
    find_lbr l c = Some (binds, body).
Proof.
  intros reg t0 l pre. revert l. induction pre as [|lb pre IH];
    intros l post c binds body Hl Hpre; subst l.
  - simpl. rewrite String.eqb_refl. reflexivity.
  - destruct lb as [[c' binds'] se']. simpl.
    inversion Hpre as [|? ? Hne Hpre']; subst.
    destruct (String.eqb c c') eqn:E.
    + apply String.eqb_eq in E; subst c'. exfalso; apply Hne; reflexivity.
    + eapply IH; [reflexivity | exact Hpre'].
Qed.

Lemma find_lbr_miss:
  forall (reg: type_registry) (t0: typename)
    (l: list (cname * list (var * ident) * (statement * expr)))
    (c: cname),
    Forall (fun lb => tag reg t0 (fst (fst lb)) <> tag reg t0 c) l ->
    find_lbr l c = None.
Proof.
  intros reg t0 l c. induction l as [|lb l IH]; intros HF.
  - reflexivity.
  - destruct lb as [[c' binds'] se']. rewrite find_lbr_cons.
    inversion HF as [|? ? Hne Hpre']; subst.
    destruct (String.eqb c c') eqn:E.
    + apply String.eqb_eq in E; subst c'. exfalso; apply Hne; reflexivity.
    + apply IH; exact Hpre'.
Qed.

Definition res_get {A} {g: generator} (r: result A g): option (A * generator) :=
  match r with Res a g' _ => Some (a, g') | Err _ => None end.

Definition mon_ok {A} {g: generator} (r: result A g) (a: A) (g': generator): Prop :=
  exists i, r = Res a g' i.

Lemma mon_ok_incr: forall {A} {g} (r: result A g) a g',
    mon_ok r a g' -> Coqlib.Ple (gen_next g) (gen_next g').
Proof.
  now intros * [? _].
Qed.

Lemma bind_inv:
  forall {A B} (mm: mon A) (ff: A -> mon B) gg r gg',
    mon_ok (bind mm ff gg) r gg' ->
    exists a g1, mon_ok (mm gg) a g1 /\ mon_ok (ff a g1) r gg'.
Proof.
  intros * [? H]. unfold bind in H.
  destruct (mm _); try discriminate.
  destruct (ff _ _) eqn:?; try discriminate.
  Coqlib.inv H. eexists; eexists; unfold mon_ok; split; eauto.
Qed.

Lemma gensym_inv: forall ty g a g',
    mon_ok (gensym ty g) a g' ->
    a = gen_next g /\
      g' = mkgenerator (Pos.succ (gen_next g)) ((gen_next g, ty) :: gen_trail g).
Proof.
  intros * [? H]. unfold gensym in H. Coqlib.inv H. auto.
Qed.

Lemma ret_inv: forall {A} (x: A) g a g',
    mon_ok (ret x g) a g' -> a = x /\ g' = g.
Proof.
  intros * [? H]. unfold ret in H. Coqlib.inv H. auto.
Qed.

Lemma new_ident_inv: forall g a g',
    mon_ok (new_ident g) a g' ->
    a = gen_next g /\ g' = mkgenerator (Pos.succ (gen_next g)) (gen_trail g).
Proof.
  intros * [? H]. unfold new_ident in H. Coqlib.inv H. auto.
Qed.

Ltac mokret H :=
  let iz := fresh "iz" in destruct H as [iz H];
                          apply (f_equal res_get) in H; cbn in H; injection H; clear H; intros; subst.

Ltac monadInv H :=
  cbv beta iota in H;
  match type of H with
  | mon_ok (fail _ _) _ _ =>
      let iz := fresh "iz" in destruct H as [iz H]; unfold fail in H; discriminate
  | mon_ok (ret _ _) _ _ => mokret H
  | mon_ok (gensym _ _) _ _ => mokret H
  | mon_ok (bind _ _ _) _ _ =>
      let v := fresh "v" in
      let gg := fresh "g" in
      let E := fresh "EQ" in
      apply bind_inv in H; destruct H as [v [gg [E H]]];
      try (match type of v with
           | (_ * _)%type => let a := fresh "a" in let b := fresh "b" in destruct v as [a b]
           end);
      cbv beta iota in H
  | _ => idtac
  end.

Lemma bind_params_struct: forall xs g params rho g',
    mon_ok (bind_params_aux xs g) (params, rho) g' ->
    map fst rho = map fst xs /\
      map fst params = map snd rho /\
      (forall i, In i (map fst params) -> Coqlib.Ple (gen_next g) i /\ Coqlib.Plt i (gen_next g')) /\
      Coqlib.Ple (gen_next g) (gen_next g').
Proof.
  induction xs as [|[x ot] rest IH]; intros g params rho g' H.
  - apply ret_inv in H as [A ?]. Coqlib.inv A.
    repeat match goal with |- _ /\ _ => split end; eauto.
    intros; Coqlib.inv H.
    eapply Coqlib.Ple_refl.
  - simpl in H.
    monadInv H; monadInv H. monadInv H.
    apply new_ident_inv in EQ as [? ?].
    subst.
    Coqlib.exploit IH; eauto. intros (? & ? &? & ?). simpl in *.
    repeat match goal with |- _ /\ _ => split end;
      eauto using Coqlib.Ple_refl, Coqlib.Ple_trans, Coqlib.Ple_succ; try congruence.
    intros i Hi. destruct Hi as [Hi|Hi]; auto.
    + subst i; split; [apply Coqlib.Ple_refl |].
      eapply Coqlib.Plt_Ple_trans; eauto using Coqlib.Plt_succ.
    + Coqlib.exploit H1; eauto.
      intros []; split; eauto.
      eapply Coqlib.Ple_trans; eauto using Coqlib.Ple_succ.
Qed.

Section Lowering.

  Variable reg: type_registry.
  Variable fenv: var -> option (ident * nat).
  Variable max_arity: nat.
  Variable first_temp: positive.

  (* Custom constructor implementation *)
  Definition constr_impl := list expr -> mon (statement * expr).
  (* Custom pattern-matching eliminator implementation*)
  Definition elim_impl := expr ->
                          list (cname * list (var * ident) * (statement * expr)) ->
                          (statement * expr) ->
                          mon (statement * expr).
  Variable user_constr_impl: typename -> cname -> constr_impl.
  Variable user_elim_impl: typename -> elim_impl.

  (* Custom function implementations (replacing the body without inlining) *)
  Definition custom_impl := venv -> mon (statement * expr).
  Variable custom_funs: list (var * custom_impl).

  Fixpoint lower_args (lower_exp: venv -> exp -> mon (statement * expr))
    (rho: venv) (es: list exp) {struct es}
    : mon (statement * list expr) :=
    match es with
    | [] => ret (Sskip, [])
    | x :: rest =>
        '(s1, ex)  <- lower_exp rho x ;;
        '(s2, exs) <- lower_args lower_exp rho rest ;;
        ret (s1 · s2, ex :: exs)
    end.

  Fixpoint lower_targs (lower_exp: venv -> exp -> mon (statement * expr))
    (rho: venv) (es: list (typename * exp)) {struct es}
    : mon (statement * list expr) :=
    match es with
    | [] => ret (Sskip, [])
    | (_, x) :: rest =>
        '(s1, ex)  <- lower_exp rho x ;;
        '(s2, exs) <- lower_targs lower_exp rho rest ;;
        ret (s1 · s2, ex :: exs)
    end.

  Fixpoint lower_brs (lower_exp: venv -> exp -> mon (statement * expr))
    (rho: venv) (brs: list branch) {struct brs}
    : mon (list (cname * list (var * ident) * (statement * expr))) :=
    match brs with
    | [] => ret []
    | (c, bs, body) :: rest =>
        binds <- bind_temps bs ;;
        '(sb, eb) <- lower_exp (binds ++ rho) body ;;
        others <- lower_brs lower_exp rho rest ;;
        ret ((c, binds, (sb, eb)) :: others)
    end.

  Definition c_long (z: Z): expr := Econst_long (Int64.repr z) tulong.

  Definition slot (p: ident) (i: nat): expr :=
    Ederef (Ebinop Oadd (Etempvar p (Tpointer tvalp noattr))
                        (c_int (Z.of_nat i)) (Tpointer tvalp noattr)) tvalp.

  Fixpoint store_fields (p: ident) (i: nat) (exs: list expr): statement :=
    match exs with
    | [] => Sskip
    | e :: rest => Sassign (slot p (S i)) e · store_fields p (S i) rest
    end.
  
  Fixpoint apply_cascade (s: nat -> statement) (n: nat) :=
    match n with
    | 0 => LScons (Some (Z.of_nat n)) (s 0) LSnil
    | S n => LScons (Some (Z.of_nat (S n))) (s (S n)) (apply_cascade s n)
    end.

  Fixpoint rev_slots (p: ident) (i n: nat): list expr :=
    match n with
    | 0 => []
    | S n' => slot p (i + n) :: rev_slots p i n'
    end.

  Definition slots (p: ident) (i n: nat): list expr :=
    rev (rev_slots p i n).

  Fixpoint lower_exp (rho: venv) (e: exp): mon (statement * expr) :=
    match e with
    | Var x =>
        match lookup_venv rho x with
        | Some i => ret (Sskip, Etempvar i tvalp)
        | None => fail (msg "lower_exp: unbound variable")
        end

    | Let x e1 e2 =>
        '(s1, ex1) <- lower_exp rho e1 ;;
        i <- gensym tvalp ;;
        '(s2, ex2) <- lower_exp ((x, i) :: rho) e2 ;;
        ret (s1 · Sset i ex1 · s2, ex2)

    | Call f args =>
        match fenv f with
        | Some (fid, n) =>
            '(sa, exs) <- lower_args lower_exp rho args ;;
            r <- gensym tvalp ;;
            ret (sa · Scall (Some r) (Evar fid (ty_fn_n n)) exs,
                Etempvar r tvalp)
        | None => fail (msg "lower_exp: unbound function in Call")
        end

    | Constr t c targs =>
        '(sa, exs) <- lower_targs lower_exp rho targs ;;
        '(sk, cell) <- user_constr_impl t c exs;;
        ret (sa · sk, cell)

    | Elim t scrut branches default =>
        '(ss, scrut_e) <- lower_exp rho scrut ;;
        '(sd, def_e) <- lower_exp rho default ;;
        lowered_brs <- lower_brs lower_exp rho branches ;;
        '(sbody, res_e) <- user_elim_impl t scrut_e lowered_brs (sd, def_e) ;;
        ret (ss · sbody, res_e)

    | Thunk f args =>
        match fenv f with
        | Some (fid, n) => 
            '(sa, exs) <- lower_args lower_exp rho args ;;
            p <- gensym tvalp ;;
            ret (Scall (Some p) (Evar _malloc ty_malloc)
                   [Esizeof (Tarray tvalp (2 + Z.of_nat (length exs)) noattr) tulong] ·
                   Sassign (slot p 0) (Evar fid (ty_fn_n n)) ·
                   Sassign (slot p 1) (c_int (Z.of_nat (length exs))) ·
                   store_fields p 1 exs,
                Etempvar p tvalp)
        | None => fail (msg "lower_exp: unbound function in Thunk")
        end

    | Apply ek args =>
        '(sf, k) <- lower_exp rho ek ;;
        '(sa, exs) <- lower_args lower_exp rho args ;;
        kargs <- gensym tvalp ;;
        f <- gensym tvalp ;;
        cnt <- gensym tulong ;;
        r <- gensym tvalp ;;
        ret (sf ·
               sa ·
               Sset kargs k ·
               Sset f (slot kargs 0) ·
               Sset cnt (slot kargs 1) ·
               Sswitch (Ebinop Oadd (Etempvar cnt tulong) (c_long (Z.of_nat (length args))) tulong)
               (apply_cascade
                  (fun n => Scall
                           (Some r)
                           (Etempvar f (ty_fn_n n))
                           (slots kargs 1 (n - length exs) ++ exs) ·
                           Sbreak)
                  max_arity),
            Etempvar r tvalp)
    end.
  
  Definition run {A} (m: mon A): res (A * generator) :=
    match m (mkgenerator first_temp []) with
    | Res a s' _ => OK (a, s')
    | Err e => Error e
    end.

  Definition lower_fundef (lower_exp: venv -> exp -> mon (statement * expr))
    (fd: Calculus.fundef): res function :=
    let '(f, xs, body, _tlab) := fd in
    match run ('(params, rho) <- bind_params xs ;;
               '(s, e) <- lower_exp rho body ;;
               ret (params, s, e)) with
    | OK (params, s, e, final) =>
        OK (mkfunction tvalp cc_default params []
              (rev (gen_trail final))
              (s · Sreturn (Some e)))
    | Error m => Error m
    end.

  Open Scope error_monad_scope.

  Fixpoint lower_fundefs (Phi: fundefs): res (list (ident * globdef fundef type)) :=
    match Phi with
    | [] => OK []
    | fd :: rest =>
        let '(f, _, _, _) := fd in
        match fenv f with
        | Some (fid, _) =>
            (* If we have a custom implementation for [f], we use it;
               otherwise, we compile its body normally *)
            match find (fun '(id, _) => String.eqb id f) custom_funs with
            | Some (_, genfunc) =>
                do func <- lower_fundef (fun rho _ => genfunc rho) fd;
                do gs <- lower_fundefs rest;
                OK ((fid, Gfun (Ctypes.Internal func)) :: gs)
            | None =>
                do func <- lower_fundef lower_exp fd;
                do gs <- lower_fundefs rest;
                OK ((fid, Gfun (Ctypes.Internal func)) :: gs)
            end
        | None => Error (msg "lower_fundefs: unbound function name")
        end
    end.

End Lowering.

Open Scope error_monad_scope.
Definition malloc_def: ident * globdef fundef type :=
  (_malloc, Gfun (Ctypes.External EF_malloc [tulong] tvoidptr cc_default)).

Definition prog_max_arity (Phi: fundefs): nat :=
  fold_left (fun a '(_, xs, _, _) => Nat.max a (length xs)) Phi 0.

Definition build_program
  (fenv: var -> option (ident * nat)) (first_temp: positive)
  (uci: typename -> cname -> constr_impl) (uei: typename -> elim_impl)
  (custom_funs: list (var * custom_impl))
  (main_id: ident) (Phi: fundefs): res Clight.program :=
  do defs <- lower_fundefs fenv (prog_max_arity Phi)
              first_temp uci uei custom_funs Phi;
  let alldefs := malloc_def :: defs in
  Ctypes.make_program [] alldefs (map fst alldefs) main_id.

Definition prog_fun_base: positive := 100%positive.

Definition fenv_map: Type := list (var * (ident * nat)).
Fixpoint lookup_fenv (al: fenv_map) (x: var): option (ident * nat) :=
  match al with
  | [] => None
  | (y, v) :: r => if String.eqb x y then Some v else lookup_fenv r x
  end.

Fixpoint assign_funs (Phi: fundefs) (next: positive): fenv_map :=
  match Phi with
  | [] => []
  | (f, xs, _, _) :: rest => (f, (next, length xs)) :: assign_funs rest (Pos.succ next)
  end.

Definition build_program_auto
  (uci: typename -> cname -> constr_impl) (uei: typename -> elim_impl)
  (custom_funs: list (var * custom_impl))
  (Phi: fundefs): res Clight.program :=
  let al := assign_funs Phi prog_fun_base in
  let first_temp := Pos.add prog_fun_base (Pos.of_nat (length Phi)) in
  match lookup_fenv al "main"%string with
  | Some (main_id, _) =>
      build_program (lookup_fenv al) first_temp uci uei custom_funs main_id Phi
  | None => Error (msg "build_program_auto: missing main")
  end.
