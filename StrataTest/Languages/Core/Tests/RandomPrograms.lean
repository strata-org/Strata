/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import Strata.Languages.Core
public meta import Strata.Util.Name

/-! # Random Core programs for differential tests

`generate seed` is a random `Core.Program`, the same for the same seed: one to three
procedures over `int` and `bool` parameters, whose bodies are structured, loop-free and
call-free. The bodies declare variables (with and without an initial value), assign and
havoc them, assert and assume Boolean expressions, branch (on a Boolean expression, on a
constant guard, or nondeterministically), and open labeled blocks that `exit` leaves early.
Every expression is well-typed in the scope where it occurs, and every assertion has a
label of its own (`a0`, `a1`, …), so verdicts and concrete failures can be matched by label.

Among the programs are the shapes of three soundness bugs fixed in Core's verifier: an `if`
whose guard folds to a constant and whose live arm declares a name declared again after it
(`f5540d7d`), variables declared without a value and read after later writes (`02e45d94`),
and an `assume` followed by an `exit` out of a block, in a procedure before another one
(`3a949942`). Local names come from a pool of four, so that sibling scopes reuse them.

The programs are built as the DDM translation builds them: variables and operators carry
their types, and a negative literal is `Int.Neg` of a natural number. Every expression has
the synthesized source location `loc`, and statements have empty metadata. So
`Core.formatProgram` prints them in Core syntax, and the parser gives the same program back,
up to locations and metadata.

`generate seed (full := true)` is a program for tests of the printer and parser, built the same
way from more of Core. Its names of procedures, parameters, variables and binders, its labels and
its string literals come from pools of what the printer has to quote or escape: dots, spaces,
keywords, `|`, `\`, quotes, newlines, non-ASCII letters, and the quantifier characters `∀`, `∃`
and `ε`. Its expressions are also of the types `string`, `Map int int` and `Sequence int`, with
map lookups and updates, sequence lengths and extensions, string concatenation, and quantifiers;
its bodies also `cover`. The program declares the alias `type I := int`. A procedure has up to three
inputs and three outputs, an output possibly named like an input (an inout parameter, or an input
and an output of one name and two types, `int` and `I` among them), free and checked pre- and
postconditions, and an opaque or transparent body, structured or a control-flow graph whose blocks
end in `return`, `goto`, a conditional `goto`, or a nondeterministic `goto a, b`. The references to
an input and an output of one name and two types carry the type of the one last in a declaration
order drawn at random, as the translation gives them. Labels may repeat, and an input and an output
of one name may differ in type, so such a program need not type-check. Among these programs are the
shapes that printing and reading back have to get right: a procedure whose outputs list an output
of its own before an inout parameter, references to an input and an output of one name and two
types that carry the input's type, a map update whose key ends in `]` (`m[m[0] := 0]`), and an
assignment `x := x[k := v]` of a typed map, which prints as `x[k] := v`.
The cases `full` adds have weight zero without it and draw nothing, so a program without `full`
does not depend on them. -/

meta section
public section

namespace Core.RandomPrograms

open Lambda (LMonoTy)

/-! ## Random choices

A generator is a function of a random-number generator, threaded through `GenM` with the
counters that keep labels unique in a program. -/

/-- The generator's state: the random-number generator, and the number of assertions,
    assumptions, blocks and nondeterministic `goto`s generated so far, which name the next
    ones. -/
structure GenState where
  rng : StdGen
  asserts : Nat := 0
  assumes : Nat := 0
  blocks : Nat := 0
  /-- Whether each procedure declares every local name at most once. -/
  uniqueLocals : Bool := false
  /-- The local names the current procedure has declared. -/
  declared : List String := []
  choices : Nat := 0

/-- Generators. -/
abbrev GenM := StateM GenState

/-- The state a generator of seed `seed` starts from. Its first number is dropped: for every
    seed below 53,667 it is `40014 * (seed + 1) - 40692` modulo `2147483562`, a multiple of 3,
    so `below 3` would always give `2`. The numbers are Lean's `StdGen`; a test pins a seed. -/
def GenState.ofSeed (seed : Nat) : GenState := { rng := (stdNext (mkStdGen seed)).2 }

/-- A number below `n`, uniformly; `0` when `n = 0`. -/
def below (n : Nat) : GenM Nat := modifyGet fun s =>
  let (k, rng) := randNat s.rng 0 (n - 1)
  (k, { s with rng })

/-- An element of `xs`, uniformly; `default` when `xs` is empty. -/
def pick {α : Type} [Inhabited α] (xs : List α) : GenM α := do
  return xs.getD (← below xs.length) default

/-- The result of one of `cases`, chosen with probability proportional to its weight. -/
def weighted {α : Type} [Inhabited α] (cases : List (Nat × GenM α)) : GenM α := do
  let mut k ← below (cases.foldl (· + ·.1) 0)
  for (w, g) in cases do
    if k < w then return ← g
    k := k - w
  return default

/-! ## Expressions -/

/-- What a statement may refer to: the variables in scope, innermost first, with their types
    and whether they may be assigned (locals and outputs), and the labels of the enclosing
    blocks; and whether the program is a `full` one. -/
structure Scope where
  vars : List (String × LMonoTy × Bool) := []
  labels : List String := []
  full : Bool := false
  deriving Inhabited

/-- The alias a `full` program declares, `type I := int`. -/
def aliasDecl : Decl := .type (.syn { name := "I", typeArgs := [], type := .int }) #[]

/-- The type `I` that `aliasDecl` declares. -/
def aliasTy : LMonoTy := .tcons "I" []

/-- The type that `ty` stands for: `int` for `aliasTy`, else `ty` itself. -/
def resolved (ty : LMonoTy) : LMonoTy := if ty == aliasTy then .int else ty

/-- The variables in `s` whose type stands for `ty`, with their types. -/
def Scope.ofType (s : Scope) (ty : LMonoTy) : List (String × LMonoTy) :=
  (s.vars.filter (resolved ·.2.1 == ty)).map fun (x, t, _) => (x, t)

/-- The types of parameters and variables: `int` and `bool`, `int` twice as likely, or with
    `full` each of `int`, `bool`, `string`, `Map int int` and `Sequence int`. -/
def types (full : Bool) : List LMonoTy :=
  if full then [.int, .bool, .string, mapTy .int .int, seqTy .int] else [.int, .int, .bool]

/-- The names of procedures, parameters, variables and binders in a `full` program. -/
def namePool : List String :=
  ["x", "a.e", ".e", "∀", "∃y", "ε", "x y", "x'", "old", "goto", "return", "var", "forall",
    "é", "|", "\\", "a.ε", "_", "$x", "x!", "x?", "x@1"]

/-- The labels in a `full` program. -/
def labelPool : List String :=
  ["l", ".e", "a.e", "∀", "∃", "ε", "∀ x. x", "∃ x . y", "ε.f", "entry", "goto", "return",
    "x y", "|", "\\", "assert", "requires", "l.", ".", "::", "é", "𝔸"]

/-- The string literals in a `full` program. -/
def strPool : List String :=
  ["", "a", "∀ x. x", "a.e", "\"", "\\", "\n", "\t", "|.e|", "ε.", "é", "𝔸", "x::y", "'"]

/-- `x` if it is not in `taken`, else the first of `x_1`, `x_2`, … that is not. -/
def freshName (taken : List String) (x : String) : String :=
  Strata.Name.freshNameBy taken.contains taken.length x

/-- `n` names from `pool`, each made fresh among the ones before it. -/
def freshNames (pool : List String) (n : Nat) : GenM (List String) := do
  return Strata.Name.freshNamesBy (fun _ => false) n (← (List.range n).mapM fun _ => pick pool)

/-- The source location of every expression the generator builds. -/
def loc : ExprSourceLoc := .synthesized "random-program"

/-- The variable `x` of type `ty`. -/
def var (x : String) (ty : LMonoTy) : Expression.Expr := .fvar loc ⟨x, ()⟩ (some ty)

/-- The operator `op` applied to `a` and `b`. -/
def app2 (op a b : Expression.Expr) : Expression.Expr := .app loc (.app loc op a) b

/-- The integer literal `n`; a negative one is `Int.Neg` of a natural number. -/
def intLit (n : Int) : Expression.Expr :=
  if n < 0 then .app loc intNegOp (.intConst loc (-n)) else .intConst loc n

/-- A small integer, between `-3` and `3`, or now and then `10` or `-10`. -/
def smallInt : GenM Int := do
  if (← below 8) == 0 then pick [10, -10] else return (← below 7 : Nat) - (3 : Int)

/-- A random value of type `ty` for an input: an integer drawn by `smallInt`, or either
    Boolean; `none` for any other type. Unlike `leaf`'s literals, a negative integer is one
    constant, not `Int.Neg` of a natural number. -/
def value (ty : LMonoTy) : Option (GenM Expression.Expr) :=
  if ty == .int then some do return .intConst valueLoc (← smallInt)
  else if ty == .bool then some do return .boolConst valueLoc ((← below 2) == 0)
  else none

/-- A literal of type `ty`, one of `types true`, as the translation builds it. -/
def literal (ty : LMonoTy) : GenM Expression.Expr := do
  if ty == .int then return intLit (← smallInt)
  else if ty == .bool then return .boolConst loc ((← below 2) == 0)
  else if ty == .string then return .strConst! loc (← pick strPool)
  else if ty == mapTy .int .int then
    let ty := LMonoTy.mkArrow (.ftvar "") [mapTy .int (.ftvar "")]
    return .app loc (coreOpExpr (.map .Const) (some ty)) (intLit (← smallInt))
  else return coreOpExpr (.seq .Empty) (some (seqTy .int))

/-- A variable in `s` whose type stands for `ty`, or a literal of type `ty`. -/
def leaf (s : Scope) (ty : LMonoTy) : GenM Expression.Expr := do
  let vs := s.ofType ty
  if vs.isEmpty || (← below 4) == 0 then literal ty
  else let (x, t) ← pick vs; return var x t

/-- An expression of type `ty` (one of `types s.full`) in `s`, at most `depth` operators deep.
    Divisors are nonzero literals, so that no division by zero needs a meaning. A quantifier's
    variable is named apart from the variables in scope. -/
def expr (s : Scope) (ty : LMonoTy) : Nat → GenM Expression.Expr
  | 0 => leaf s ty
  | d + 1 =>
    let full (w : Nat) := if s.full then w else 0
    let ite := do return .ite loc (← expr s .bool d) (← expr s ty d) (← expr s ty d)
    if ty == .int then weighted [
      (4, leaf s .int),
      (2, return app2 intAddOp (← expr s .int d) (← expr s .int d)),
      (2, return app2 intSubOp (← expr s .int d) (← expr s .int d)),
      (1, return app2 intMulOp (← expr s .int d) (intLit (← smallInt))),
      (1, return .app loc intNegOp (← expr s .int d)),
      (1, do
        let op ← pick [intDivOp, intModOp, intDivTOp, intModTOp]
        return app2 op (← expr s .int d) (intLit (← pick [2, 3, -2, -3]))),
      (1, ite),
      (full 2, do
        let m ← expr s (mapTy .int .int) d
        return app2 (coreOpExpr (.map .Select)) m (← expr s .int d)),
      (full 2, return .app loc (coreOpExpr (.seq .Length)) (← expr s (seqTy .int) d))]
    else if ty == .bool then weighted [
      (2, leaf s .bool),
      (4, do
        let op ← pick [intLtOp, intLeOp, intGtOp, intGeOp]
        return app2 op (← expr s .int d) (← expr s .int d)),
      (1, return .eq loc (← expr s .int d) (← expr s .int d)),
      (1, return .app loc boolNotOp (.eq loc (← expr s .int d) (← expr s .int d))),
      (1, return .app loc boolNotOp (← expr s .bool d)),
      (2, do
        let op ← pick [boolAndOp, boolOrOp, boolImpliesOp, boolEquivOp]
        return app2 op (← expr s .bool d) (← expr s .bool d)),
      (1, return .eq loc (← expr s .bool d) (← expr s .bool d)),
      (1, ite),
      (full 2, do
        let u ← pick (types true)
        return .eq loc (← expr s u d) (← expr s u d)),
      (full 3, do
        let u ← pick (types true)
        let x := freshName (s.vars.map (·.1)) (← pick namePool)
        let body ← expr { s with vars := (x, u, false) :: s.vars } .bool d
        let body := Lambda.LExpr.varClose 0 (⟨x, ()⟩, some u) body
        if (← below 2) == 0 then return .all loc x (some u) body
        else return .exist loc x (some u) body)]
    else if ty == .string then weighted [(3, leaf s ty), (1, ite),
      (3, return app2 strConcatOp (← expr s ty d) (← expr s ty d))]
    else if ty == mapTy .int .int then weighted [(3, leaf s ty), (1, ite),
      (3, do
        let m ← expr s ty d
        return .app loc (app2 (coreOpExpr (.map .Update)) m (← expr s .int d)) (← expr s .int d))]
    else weighted [(3, leaf s ty), (1, ite),
      (3, return app2 (coreOpExpr (.seq .Build)) (← expr s ty d) (← expr s .int d))]

/-! ## Statements -/

/-- The pool of local names. It is small, so that sibling scopes declare the same names. -/
def localNames : List String := ["x", "y", "z", "w"]

/-- A guard of a branch: mostly a Boolean expression, sometimes one the evaluator folds
    (`true`, `false`, `v == v`), sometimes nondeterministic. -/
def branchGuard (s : Scope) : GenM (Imperative.ExprOrNondet Expression) := weighted [
  (5, return .det (← expr s .bool 2)),
  (1, return .det (.boolConst loc ((← below 2) == 0))),
  (1, do let v ← leaf s .int; return .det (.eq loc v v)),
  (1, return .nondet)]

/-- A fresh label: `a0`, `a1`, … for assertions, `assume_0`, `assume_1`, … for assumptions
    (the DDM translation's names for unlabeled ones), `L0`, `L1`, … for blocks. -/
def freshLabel (kind : String) : GenM String := do
  let st ← get
  match kind with
  | "assert" => set { st with asserts := st.asserts + 1 }; return s!"a{st.asserts}"
  | "assume" => set { st with assumes := st.assumes + 1 }; return s!"assume_{st.assumes}"
  | _ => set { st with blocks := st.blocks + 1 }; return s!"L{st.blocks}"

/-- The name to declare for `x`: `x` itself, unless locals are unique and the procedure has
    declared `x` already; then the first of `x_1`, `x_2`, … it has not declared
    (`Strata.Name.freshNameBy`). -/
def declare (x : String) : GenM String := do
  let st ← get
  let y := if st.uniqueLocals then
    Strata.Name.freshNameBy st.declared.contains st.declared.length x else x
  set { st with declared := y :: st.declared }
  return y

/-- Defaults for `weighted`, which returns them only for a list without a case of positive
    weight; every list it is given has one. -/
private instance : Inhabited Command := ⟨.cmd default⟩
private instance : Inhabited (Imperative.DetTransferCmd String Expression) := ⟨.finish #[]⟩

/-- A label of a `kind` of statement (`assert`, `assume`, `cover` or `block`): one from
    `labelPool` in a `full` program, else `freshLabel kind`. -/
def label (s : Scope) (kind : String) : GenM String :=
  if s.full then pick labelPool else freshLabel kind

/-- A command, and the scope after it. A `full` program's locals are named apart from the
    variables in scope. -/
def simple (s : Scope) : GenM (Command × Scope) := do
  let fresh := localNames.filter fun x => !(s.vars.any (·.1 == x))
  let locals := s.vars.filter (·.2.2)
  weighted [
    (if fresh.isEmpty && !s.full then 0 else 3, do
      let x ← declare (← if s.full then freshName (s.vars.map (·.1)) <$> pick namePool
        else pick fresh)
      let ty ← pick (types s.full)
      let e ← if (← below 4) == 0 then pure .nondet else .det <$> expr s ty 2
      return (.cmd (.init ⟨x, ()⟩ (.forAll [] ty) e #[]),
        { s with vars := (x, ty, true) :: s.vars })),
    (if locals.isEmpty then 0 else 3, do
      let (x, ty, _) ← pick locals
      return (.cmd (.set ⟨x, ()⟩ (.det (← expr s (resolved ty) 2)) #[]), s)),
    (if locals.isEmpty then 0 else 1, do
      return (.cmd (.set ⟨(← pick locals).1, ()⟩ .nondet #[]), s)),
    (3, do return (.cmd (.assert (← label s "assert") (← expr s .bool 2) #[]), s)),
    (1, do
      let e ← if (← below 5) == 0 then pure (.boolConst loc false) else expr s .bool 2
      return (.cmd (.assume (← label s "assume") e #[]), s)),
    (if s.full then 1 else 0, do
      return (.cmd (.cover (← label s "cover") (← expr s .bool 2) #[]), s))]

/-- A statement without nested statements, and the scope after it. -/
def simpleStmt (s : Scope) : GenM (Statement × Scope) :=
  Prod.map Imperative.Stmt.cmd id <$> simple s

/-- `n` results of `step` in sequence, each in the scope the one before leaves, and the scope
    the last one leaves. -/
def sequence {α : Type} (s : Scope) (n : Nat) (step : Scope → GenM (α × Scope)) :
    GenM (List α × Scope) := do
  let mut s := s
  let mut out := #[]
  for _ in [0:n] do
    let (x, s') ← step s
    out := out.push x
    s := s'
  return (out.toList, s)

/-- A list of statements in scope `s`, with branches and blocks nested at most `depth`
    deep. Declarations in a nested list are not in scope after it. -/
def stmts (s : Scope) : (depth : Nat) → GenM (List Statement)
  | 0 => do Prod.fst <$> sequence s ((← below 3) + 1) simpleStmt
  | d + 1 => do
    Prod.fst <$> sequence s ((← below 4) + 1) fun s => do
      let choice ← below 10
      if choice < 6 then simpleStmt s
      else if choice < 8 then
        let c ← branchGuard s
        let t ← stmts s d
        let f ← if (← below 3) == 0 then pure [] else stmts s d
        return (.ite c t f #[], s)
      else if choice < 9 || s.labels.isEmpty then
        let l ← label s "block"
        return (.block l (← stmts { s with labels := l :: s.labels } d) #[], s)
      else return (.exit (← pick s.labels) #[], s)

/-! ## Procedures and programs -/

/-- A control-flow graph in scope `s`: one to four blocks with distinct labels from `labelPool`,
    each of up to four commands in the scope the block before it leaves, as the grammar scopes them.
    A block ends in `return`, `goto l`, a conditional `goto`, or `goto a, b`, which is, as the
    translation has it, a choice variable declared without a value at the end of the block, and
    a conditional `goto` on it; the choice variables of a program are numbered in order. -/
def cfg (s : Scope) : GenM DetCFG := do
  let labels ← freshNames labelPool ((← below 4) + 1)
  let (blocks, _) ← sequence s labels.length fun s => do
    let (cmds, s) ← sequence s (← below 5) simple
    let (choice, transfer) ← weighted [
      (2, return ([], .finish #[])),
      (3, do let l ← pick labels; return ([], .condGoto (.boolConst loc true) l l #[])),
      (3, return ([], .condGoto (← expr s .bool 2) (← pick labels) (← pick labels) #[])),
      (2, do
        let k ← modifyGet fun st => (st.choices, { st with choices := st.choices + 1 })
        let x := s!"{nondetChoicePrefix}{k}"
        return ([.cmd (.init ⟨x, ()⟩ (.forAll [] .bool) .nondet #[])],
          .condGoto (var x .bool) (← pick labels) (← pick labels) #[]))]
    let block : Imperative.DetBlock String Command Expression :=
      { cmds := cmds ++ choice, transfer }
    return (block, s)
  return { entry := ← pick labels, blocks := labels.zip blocks }

/-- A procedure named `name` with one to three parameters (`a`, `b`, `c`). -/
def proc (name : String) : GenM Procedure := do
  let params ← (["a", "b", "c"].take ((← below 3) + 1)).mapM fun x =>
    return (x, ← pick (types false))
  let s : Scope := { vars := params.reverse.map fun (x, ty) => (x, ty, false) }
  modify ({ · with declared := [] })
  return {
    header := { name := ⟨name, ()⟩, typeArgs := [], outputs := [],
                inputs := params.map fun (x, ty) => (⟨x, ()⟩, ty) }
    spec := { preconditions := [], postconditions := [] }
    body := .structured (← stmts s 3) false }

/-- A merge of `xs` and `ys` that keeps the order of each, drawn at random. -/
def randomMerge {α : Type} : List α → List α → GenM (List α)
  | [], ys => return ys
  | xs, [] => return xs
  | x :: xs, y :: ys => do
    if (← below 2) == 0 then return x :: (← randomMerge xs (y :: ys))
    else return y :: (← randomMerge (x :: xs) ys)

/-- A procedure of a `full` program named `name`: up to three inputs, and up to three outputs,
    each a parameter of its own or named like an input, of its type (an inout parameter), of
    `aliasTy` for an `int` input, or of a type drawn anew; up to two preconditions and two
    postconditions, each free or checked; and an opaque or transparent body, structured or a
    control-flow graph. In the contract and the body an output hides the input of its name, and
    where the two have different types, a variable of that name has the type of the one last in
    a declaration order of the parameters drawn at random, as the translation gives it. -/
def fullProc (name : String) : GenM Procedure := do
  modify ({ · with declared := [] })
  let inputs : List (String × LMonoTy) ←
    (← freshNames namePool (← below 4)).mapM fun x => return (x, ← pick (types true))
  let outputs ← (List.range (← below 4)).foldlM (init := []) fun outs _ => do
    let unshared := inputs.filter fun (x, _) => !outs.any (·.1 == x)
    let ints := unshared.filter (·.2 == .int)
    let out ← weighted [
      (2, return (freshName ((inputs ++ outs).map (·.1)) (← pick namePool), ← pick (types true))),
      (if unshared.isEmpty then 0 else 2, pick unshared),
      (if unshared.isEmpty then 0 else 1, return ((← pick unshared).1, ← pick (types true))),
      (if ints.isEmpty then 0 else 1, return ((← pick ints).1, aliasTy))]
    return outs ++ [out]
  let shown := inputs.filter fun (x, _) => !outputs.any (·.1 == x)
  let declared ← randomMerge inputs outputs
  let outVars := outputs.map fun (o, ty) =>
    (o, ((declared.reverse.find? (·.1 == o)).map (·.2)).getD ty, true)
  let vars := shown.map (fun (x, ty) => (x, ty, false)) ++ outVars
  let s : Scope := { full := true, vars := vars.reverse }
  let pre ← below 3
  let clauses ← (← freshNames labelPool (pre + (← below 3))).mapM fun l => do
    let check : Procedure.Check := { expr := ← expr s .bool 3 }
    return (l, if (← below 2) == 0 then { check with attr := .Free } else check)
  let opq := (← below 2) == 0
  let body ← if (← below 2) == 0 then (.structured · opq) <$> stmts s 3
    else (.cfg · opq) <$> cfg s
  let sig (ps : List (String × LMonoTy)) := ps.map fun (x, ty) => ((⟨x, ()⟩ : CoreIdent), ty)
  return {
    header := { name := ⟨name, ()⟩, typeArgs := [], inputs := sig inputs, outputs := sig outputs }
    spec := { preconditions := clauses.take pre, postconditions := clauses.drop pre }
    body }

/-- The random program of seed `seed`: one to three procedures, `p0`, `p1`, …, or, with `full`,
    named from `namePool`. With `uniqueLocals`, each procedure declares every local name at most
    once, as the lowering to CFGs requires (`uniqueInits`). With the option off, the program does
    not depend on it; with it on, a renamed local leaves its first name free in the scope, so
    later choices can differ. -/
def generate (seed : Nat) (uniqueLocals : Bool := false) (full : Bool := false) : Program :=
  let gen : GenM Program := do
    let n := (← below 3) + 1
    let procs ← if full then freshNames namePool n >>= (·.mapM fullProc)
      else (List.range n).mapM fun i => proc s!"p{i}"
    return { decls := (if full then [aliasDecl] else []) ++ procs.map (.proc · #[]) }
  (gen.run { GenState.ofSeed seed with uniqueLocals }).1

/-! ## Shrinking

A test that finds a program with a problem shrinks it greedily with `shrinks`, so that the
program it prints is small. A step may leave the program ill-formed (a read of a variable
whose declaration was removed, or a name declared twice after an arm is spliced into its
context); the shrinker keeps only candidates with a problem of the same kind. -/

mutual
/-- The statement lists that may replace `s` in a smaller program: an arm of a branch, the
    body of a block, or `s` with one of its own lists one step smaller. -/
def stmtShrinks : Statement → List (List Statement)
  | .ite c t f md => [t, f] ++ (stmtsShrinks t).map (fun t' => [.ite c t' f md])
      ++ (stmtsShrinks f).map (fun f' => [.ite c t f' md])
  | .block l b md => [b] ++ (stmtsShrinks b).map (fun b' => [.block l b' md])
  | _ => []

/-- The lists one step smaller than `ss`: one statement removed, or one statement replaced
    by one of its `stmtShrinks`. -/
def stmtsShrinks : List Statement → List (List Statement)
  | [] => []
  | s :: ss => [ss] ++ (stmtShrinks s).map (· ++ ss) ++ (stmtsShrinks ss).map (s :: ·)
end

/-- The programs one step smaller than `p`: one procedure removed, or one procedure's body
    one step smaller. -/
def shrinks (p : Program) : List Program :=
  let n := p.decls.length
  let dropOne := if n ≤ 1 then [] else (List.range n).map fun i => { decls := p.decls.eraseIdx i }
  let inBody := (List.range n).flatMap fun i => match p.decls[i]? with
    | some (Decl.proc q md) => match q.body with
      | .structured ss opq => (stmtsShrinks ss).map fun b =>
        { decls := p.decls.set i (.proc { q with body := .structured b opq } md) }
      | _ => []
    | _ => []
  dropOne ++ inBody

end Core.RandomPrograms

end -- public section
end -- meta section
