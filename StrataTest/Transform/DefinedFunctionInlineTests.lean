/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Transform.DefinedFunctionInline
import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Tests for the inlining of defined functions

A call of a defined function is replaced by its body with the argument substituted; a call of a
function on a cycle of the call graph fails closed, and the cycle is reported, and so do a
function with a precondition, unfoldings producing more nodes than the budget, and a function
that is not fully applied. A declaration that names no operator the procedure can reach is kept
as it is. `inlineProcedure` inlines a procedure of a type-checked program, its specification and
the axioms it can observe included.
-/

open _root_.Core

namespace Strata.DefinedFunctionInlineTests

private def m : _root_.Core.ExpressionMetadata := default

private def intTy : Lambda.LMonoTy := .int

/-- The variable `x` at type `int`. -/
private def x : Expression.Expr := .read m ⟨"x", ()⟩ (some intTy)

/-- A call of the unary `int` function `f` on `a`. -/
private def call (f : String) (a : Expression.Expr) : Expression.Expr :=
  .app m (.op m ⟨f, ()⟩ (some (Lambda.LMonoTy.mkArrow' intTy [intTy]))) a

private def lit (n : Int) : Expression.Expr := .const m (.intConst n)

/-- `a + b` on integers. -/
private def add (a b : Expression.Expr) : Expression.Expr :=
  .app m (.app m (.op m ⟨"Int.Add", ()⟩ (some (.arrow intTy (.arrow intTy intTy)))) a) b

/-- The unary `int` function `f` with body `b` over its formal `x`. -/
private def fn (f : String) (b : Expression.Expr) : Lambda.LFunc CoreLParams :=
  { name := ⟨f, ()⟩, inputs := [(⟨"x", ()⟩, intTy)], output := intTy, body := some b }

private def y : Expression.Expr := .read m ⟨"y", ()⟩ (some intTy)

/-- The binary `int` operator `o` with result type `r`. -/
private def op2 (o : String) (r : Lambda.LMonoTy) : Expression.Expr :=
  .op m ⟨o, ()⟩ (some (.arrow intTy (.arrow intTy r)))

/-- `add2 (x, y) := x + y`. -/
private def add2 : Lambda.LFunc CoreLParams :=
  { name := ⟨"add2", ()⟩, inputs := [(⟨"x", ()⟩, intTy), (⟨"y", ()⟩, intTy)], output := intTy,
    body := some (add x y) }

/-- `p (x) := x + 1`, which requires `0 < x`. -/
private def pre : Lambda.LFunc CoreLParams :=
  { fn "p" (add x (lit 1)) with
    preconditions := [⟨.app m (.app m (op2 "Int.Lt" .bool) (lit 0)) x, default⟩] }

/-- The built-in factory with `inc (x) := x + 1`, `f (x) := g (x)`, `g (x) := f (x)`,
    `dbl (x) := x + x`, `add2`, `p` and `ng (x) := -x`. -/
private def fac : Lambda.Factory CoreLParams :=
  ((((((_root_.Core.Factory.pushIfNew (fn "inc" (add x (lit 1)))).pushIfNew
    (fn "f" (call "g" x))).pushIfNew (fn "g" (call "f" x))).pushIfNew
    (fn "dbl" (add x x))).pushIfNew add2).pushIfNew pre).pushIfNew
    (fn "ng" (.app m (.op m ⟨"Int.Neg", ()⟩ (some (.arrow intTy intTy))) x))

/-- Whether `inlineTop` gives `r` on `e`. -/
private def inlinesTo (e r : Expression.Expr) : Bool :=
  match DefinedFunctionInline.inlineTop fac e with
  | .ok e' => e' == r
  | .error _ => false

/-- The size of what `inlineTop` gives on `e`, if it succeeds. -/
private def inlinedSize (e : Expression.Expr) : Option Nat :=
  (DefinedFunctionInline.inlineTop fac e).toOption.map (Lambda.LExpr.size _ ·)

/-- The message of `inlineTop` on `e`, if it fails. -/
private def failure (e : Expression.Expr) : Option String :=
  match DefinedFunctionInline.inlineTop fac e with
  | .ok _ => none
  | .error msg => some msg

/-! ## A call of a defined function is inlined -/

#guard inlinesTo (call "inc" (lit 5)) (add (lit 5) (lit 1))
#guard inlinesTo (call "inc" (call "inc" (lit 5))) (add (add (lit 5) (lit 1)) (lit 1))
#guard inlinesTo (add (lit 2) (lit 3)) (add (lit 2) (lit 3))

/-! ## A function on a cycle of the call graph fails closed -/

#guard failure (call "f" (lit 5)) ==
  some "unsupported: calls of defined functions nested too deep to inline"
#guard DefinedFunctionInline.cycleProblem fac ["f", "g"] ==
  some "unsupported: function f is recursive"
#guard DefinedFunctionInline.cycleProblem fac ["inc"] == none
#guard DefinedFunctionInline.cycleProblem
    (fac.pushIfNew { fn "r" (lit 0) with isRecursive := true }) ["r"] ==
  some "unsupported: function r is recursive"

/-! ## A function outside the inlinable fragment fails closed, with the reason -/

/-- Why `f`, called through an operator annotated `ty` (by default its own type), cannot be
    inlined, if it cannot. -/
private def problem (f : Lambda.LFunc CoreLParams)
    (ty : Option Lambda.LMonoTy :=
      some (Lambda.LMonoTy.mkArrow' f.output (f.inputs.map Prod.snd))) :
    Option String :=
  DefinedFunctionInline.fnProblem ty f (f.body.getD (lit 0))

#guard problem (fn "inc" (add x (lit 1))) == none
#guard problem { fn "p" x with typeArgs := ["a"] } == some "unsupported: function p is polymorphic"
#guard problem pre == some "unsupported: function p has preconditions"
#guard problem { fn "p" x with output := .tcons "real" [] } ==
  some "unsupported: function p has a parameter or result outside int and bool"
#guard problem { fn "p" (add x x) with inputs := [(⟨"x", ()⟩, intTy), (⟨"x", ()⟩, intTy)] } ==
  some "unsupported: function p has two parameters with the same name"
#guard problem (fn "p" (.bvar m 0)) ==
  some "unsupported: the body of function p has a binder or a polymorphic operator"
#guard problem (fn "p" (add x y)) ==
  some "unsupported: the body of function p reads a variable that is not a parameter"
#guard problem (fn "p" (.read m ⟨"x", ()⟩ (some .bool))) ==
  some "unsupported: the body of function p reads a parameter at another type"
#guard problem { fn "p" (lit 5) with inputs := [], output := .bool } ==
  some "unsupported: the body of function p does not type check at its result type"
#guard problem (fn "p" (lit 5)) ==
  some "unsupported: function p does not read every parameter at its type"
#guard problem (fn "inc" (add x (lit 1))) (ty := none) ==
  some "unsupported: a call of function inc without its type"

/-! ## A function with a precondition is not inlined

Inlining a call would drop the obligation its precondition gives at the call. -/

#guard failure (call "p" (lit (-5))) == some "unsupported: function p has preconditions"

/-! ## Inlining is bounded in the nodes it adds, not only in depth

`dbl` reads its parameter twice, so `n` nested calls unfold `2 ^ n - 1` times, and each unfolding
copies its argument twice. An unfolding is charged only the nodes it adds. -/

/-- `n` nested calls of `dbl` on `a`. -/
private def nestOn (a : Expression.Expr) : Nat → Expression.Expr
  | 0 => a
  | n + 1 => call "dbl" (nestOn a n)

/-- The sum of `n + 1` literals. -/
private def big : Nat → Expression.Expr
  | 0 => lit 0
  | n + 1 => add (big n) (lit (n + 1))

#guard inlinesTo (nestOn (lit 1) 2) (add (add (lit 1) (lit 1)) (add (lit 1) (lit 1)))
-- 14 nested calls give 65,533 nodes; 15 would give 131,069.
#guard inlinedSize (nestOn (lit 1) 14) == some 65533
#guard failure (nestOn (lit 1) 15) ==
  some "unsupported: inlining adds more than 100000 nodes or unfoldings"
#guard failure (nestOn (lit 1) 40) ==
  some "unsupported: inlining adds more than 100000 nodes or unfoldings"
-- A large argument copied by the unfoldings: 12 nested calls of `dbl` around the sum of 1001
-- literals, a 4,025-node input, would give about 16 million nodes.
#guard Lambda.LExpr.size _ (nestOn (big 1000) 12) == 4025
#guard failure (nestOn (big 1000) 12) ==
  some "unsupported: inlining adds more than 100000 nodes or unfoldings"

/-- `n` nested calls of `inc` on `a`. -/
private def incOn (a : Expression.Expr) : Nat → Expression.Expr
  | 0 => a
  | n + 1 => call "inc" (incOn a n)

-- A function that reads its parameter once is charged 2 nodes per call, whatever its argument:
-- one call around a 100,001-node argument, and 30 nested calls around a 4,001-node one.
#guard Lambda.LExpr.size _ (big 25000) == 100001
#guard Lambda.LExpr.size _ (incOn (big 25000) 1) == 100003
#guard inlinedSize (incOn (big 25000) 1) == some 100005
#guard inlinesTo (incOn (big 1000) 30)
  ((List.range 30).foldl (fun e _ => add e (lit 1)) (big 1000))
-- Calls nested in arguments do not count toward the depth limit: their arguments are inlined
-- first. 300 nested calls of `inc`, past the 256 nested unfoldings `inlineFuel` allows.
#guard inlinesTo (incOn (lit 0) 300) ((List.range 300).foldl (fun e _ => add e (lit 1)) (lit 0))
-- Every unfolding costs at least 1, so the budget bounds the number of unfoldings even when
-- they add no node: `ng` adds none, and 10 nested calls fit a budget of 10 but not of 9.
/-- `n` nested calls of `ng` on `a`. -/
private def ngOn (a : Expression.Expr) : Nat → Expression.Expr
  | 0 => a
  | n + 1 => call "ng" (ngOn a n)

#guard Lambda.LExpr.size _ (ngOn (lit 0) 10) == 21
#guard ((DefinedFunctionInline.inlineExpr fac
  DefinedFunctionInline.inlineFuel 10 (ngOn (lit 0) 10)).map
  fun (s, b) => (s.size, b)).toOption == some (21, 0)
#guard ((DefinedFunctionInline.inlineExpr fac
  DefinedFunctionInline.inlineFuel 9 (ngOn (lit 0) 10)).map
  (·.2)).toOption == none
-- At the limit: `dbl (h (big 24999))`, of 100,001 nodes, adds exactly 100,000 and is inlined,
-- leaving none of the budget; the same call around an argument one node larger adds 100,001
-- and fails.
#guard Lambda.LExpr.size _ (call "h" (big 24999)) == 99999
#guard inlinedSize (call "dbl" (call "h" (big 24999))) == some 200001
#guard ((DefinedFunctionInline.inlineExpr fac DefinedFunctionInline.inlineFuel
  DefinedFunctionInline.inlineBudget (call "dbl" (call "h" (big 24999)))).map
  fun (s, b) => (s.size, b)).toOption == some (200001, 0)
#guard failure (call "dbl" (.ite m (.const m (.boolConst true)) (big 24999) (lit 0))) ==
  some "unsupported: inlining adds more than 100000 nodes or unfoldings"

/-- `add2` applied to `a` and `b`. -/
private def add2On (a b : Expression.Expr) : Expression.Expr :=
  .app m (.app m (.op m ⟨"add2", ()⟩ (some (.arrow intTy (.arrow intTy intTy)))) a) b

/-- Whether `inlineExpr` succeeds on `e` and the size it reports is the size of its result. -/
private def sizeExact (e : Expression.Expr) : Bool :=
  match DefinedFunctionInline.inlineExpr fac DefinedFunctionInline.inlineFuel
      DefinedFunctionInline.inlineBudget e with
  | .ok (s, _) => s.size == Lambda.LExpr.size _ s.expr
  | .error _ => false

-- The size `inlineExpr` computes from the inlined body, the formals' occurrence counts and the
-- sizes of the arguments is the real size of its result: on nested calls of `dbl`, `inc` and
-- `ng`, on `add2` fully applied, on calls nested in the two arguments of `add2` and on a call of
-- `add2` nested in the argument of `dbl`, and at the limit of the budget.
#guard sizeExact (nestOn (lit 1) 14)
#guard sizeExact (nestOn (big 10) 5)
#guard sizeExact (incOn (big 1000) 30)
#guard sizeExact (incOn (big 25000) 1)
#guard sizeExact (ngOn (lit 0) 10)
#guard sizeExact (add2On (lit 1) (lit 2))
#guard sizeExact (add2On (call "inc" (big 3)) (nestOn (lit 1) 3))
#guard sizeExact (add2On (add2On (lit 1) (call "dbl" x)) (incOn x 2))
#guard sizeExact (nestOn (add2On (call "dbl" (big 2)) (lit 1)) 4)
#guard sizeExact (call "dbl" (call "h" (big 24999)))

/-! ## No call of a defined function is left -/

/-- `add2` applied to `a` only. -/
private def add2Partial (a : Expression.Expr) : Expression.Expr :=
  .app m (.op m ⟨"add2", ()⟩ (some (.arrow intTy (.arrow intTy intTy)))) a

#guard inlinesTo (.app m (add2Partial (lit 1)) (lit 2)) (add (lit 1) (lit 2))
#guard failure (add2Partial (lit 1)) ==
  some "unsupported: a defined function that is not fully applied"

/-! ## Statements are inlined throughout, and a procedure call fails closed -/

private def md0 : Imperative.MetaData Expression := default

/-- `a > 0` on integers. -/
private def pos (a : Expression.Expr) : Expression.Expr :=
  .app m (.app m (op2 "Int.Gt" .bool) a) (lit 0)

/-- A block holding a conditional on `inc (x) > 0` whose branch is a loop with the invariant
    `inc (x) > 0`, the measure `inc (x)` and an assertion of `inc (x) > 0` in its body. -/
private def nested (e : Expression.Expr) : Statements :=
  [.block "b" [.ite (.det (pos e))
    [.loop (.det (pos e)) (some e) [("inv", pos e)] [Statement.check "a" (pos e) md0] md0]
    [] md0] md0]

/-- `inlineBlock` on `ss` within the whole budget. -/
private def inlineBlockOf (ss : Statements) : Except String Statements :=
  (DefinedFunctionInline.inlineBlock fac ss).run' DefinedFunctionInline.inlineBudget

#guard (inlineBlockOf (nested (call "inc" x))).toOption == some (nested (add x (lit 1)))
/-- The message of `inlineBlock` on `ss`, if it fails. -/
private def blockFailure (ss : Statements) : Option String :=
  match inlineBlockOf ss with
  | .ok _ => none
  | .error msg => some msg

#guard blockFailure [Statement.check "a" (pos x) md0, Statement.call "q" none [] md0] ==
  some "unsupported: inlining in a procedure with calls"
#guard blockFailure [Statement.call "q" none [] md0] ==
  some "unsupported: inlining in a procedure with calls"

/-! ## One budget bounds the growth of a whole procedure

The expressions of a block are charged to one budget: one assertion over 14 nested calls of
`dbl`, which add 65,504 nodes, fits the budget, and so do two over 13 nested calls, but four of
the former do not, although each fits on its own. -/

/-- An assertion of `e == 0`. -/
private def assertZero (e : Expression.Expr) : Statement :=
  Statement.check "a" (.eq m e (lit 0)) md0

#guard Lambda.LExpr.size _ (nestOn (lit 1) 14) == 29
#guard ((DefinedFunctionInline.inlineBlock fac [assertZero (nestOn (lit 1) 14)]).run
  DefinedFunctionInline.inlineBudget).toOption.map (·.2) == some (100000 - 65504)
/-- The sizes of the asserted expressions of `ss` and the budget left, after `inlineBlock` on
    `ss` within the whole budget. -/
private def assertSizesLeft (ss : Statements) : Option (List Nat × Nat) :=
  ((DefinedFunctionInline.inlineBlock fac ss).run DefinedFunctionInline.inlineBudget).toOption.map
    fun (ss', n) => (ss'.filterMap fun
      | Statement.assert _ b _ | Statement.check _ b _ => some (Lambda.LExpr.size _ b)
      | _ => none, n)

#guard assertSizesLeft (List.replicate 2 (assertZero (nestOn (lit 1) 13))) ==
  some ([32767, 32767], 34524)
#guard blockFailure (List.replicate 4 (assertZero (nestOn (lit 1) 14))) ==
  some "unsupported: inlining adds more than 100000 nodes or unfoldings"

/-! ## Declarations the procedure cannot observe are kept as they are -/

/-- Whether `inlineDecl` with the reachable operators `reach` gives `r` on `d`. -/
private def declTo (reach : List String) (d r : Decl) : Bool :=
  match (DefinedFunctionInline.inlineDecl fac reach d).run' DefinedFunctionInline.inlineBudget with
  | .ok d' => d' == r
  | .error _ => false

/- The operators reachable from `f` include its callee `g`; a declaration that names a
    reachable operator makes its other operators reachable (`h` through `inc`). -/
#guard DefinedFunctionInline.reachable fac [] ["f"] == ["f", "g"]
#guard DefinedFunctionInline.reachable fac [.ax ⟨"a", add (call "inc" x) (call "h" x)⟩ md0] ["inc"]
  == ["inc", "h"]
#guard DefinedFunctionInline.reachable fac [.ax ⟨"a", call "h" x⟩ md0] ["inc"] == ["inc"]

/-- `h (0)`. -/
private def h0 : Expression.Expr := call "h" (lit 0)

/-- `h (0) == 1 && h (0) == 2`: unsatisfiable. -/
private def contradiction : Expression.Expr :=
  .app m (.app m (.op m ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
    (.eq m h0 (lit 1))) (.eq m h0 (lit 2))

/- An axiom over no reachable operator is kept as it is, even an unsatisfiable one, and so are
    its calls; one over a reachable operator, or over no user operator, gets its calls inlined. -/
#guard declTo ["inc"] (.ax ⟨"a", contradiction⟩ md0) (.ax ⟨"a", contradiction⟩ md0)
#guard declTo ["inc"] (.ax ⟨"a", add (call "h" x) (call "dbl" x)⟩ md0)
  (.ax ⟨"a", add (call "h" x) (call "dbl" x)⟩ md0)
#guard declTo ["inc"] (.ax ⟨"a", call "inc" (lit 5)⟩ md0) (.ax ⟨"a", add (lit 5) (lit 1)⟩ md0)
#guard declTo [] (.ax ⟨"a", lit 5⟩ md0) (.ax ⟨"a", lit 5⟩ md0)

/- So is a `distinct` declaration; one over a reachable operator gets its calls inlined. -/
#guard declTo ["inc"] (.distinct ⟨"d", ()⟩ [call "h" x, lit 0] md0)
  (.distinct ⟨"d", ()⟩ [call "h" x, lit 0] md0)
#guard declTo ["inc"] (.distinct ⟨"d", ()⟩ [call "inc" x, lit 0] md0)
  (.distinct ⟨"d", ()⟩ [add x (lit 1), lit 0] md0)

/-! ## The operators of an expression

`hasDefCall` and `userOps` give what they give through the list of the operators of an
expression (`Lambda.LExpr.getOps`), on expressions with and without calls of defined functions,
under binders and in triggers included. -/

/-- Expressions over the operators of `fac`. -/
private def opInputs : List Expression.Expr :=
  [call "inc" (lit 5), add (lit 2) (lit 3), call "h" x, big 50, nestOn (lit 1) 3,
    incOn (big 10) 3, add2On (call "h" x) (call "dbl" x), contradiction, pos (call "ng" x),
    .ite m (pos x) (call "ng" x) (call "h" (lit 0)),
    .abs m "n" (some intTy) (call "dbl" (.bvar m 0)),
    .quant m .all "n" (some intTy) (call "inc" (.bvar m 0)) (pos (call "h" (.bvar m 0))),
    .quant m .all "n" (some intTy) (call "h" (.bvar m 0)) (pos (.bvar m 0))]

#guard opInputs.map (DefinedFunctionInline.hasDefCall fac) ==
  opInputs.map fun e => (Lambda.LExpr.getOps e).any fun o =>
    DefinedFunctionInline.isUserFn o.name && (fac[o.name]?).any (·.body.isSome)
#guard opInputs.map (DefinedFunctionInline.hasDefCall fac) ==
  [true, false, false, false, true, true, true, false, true, true, true, true, false]
#guard opInputs.map DefinedFunctionInline.userOps ==
  opInputs.map fun e => ((Lambda.LExpr.getOps e).map (·.name)).filter DefinedFunctionInline.isUserFn
#guard DefinedFunctionInline.userOps (add2On (call "h" x) (call "dbl" (call "inc" x))) ==
  ["add2", "h", "dbl", "inc"]

/-! ## The operators of a statement list

`blockUserOps` gives what it gives through the list of the operators of a statement list
(`Imperative.Block.getOps`), on declarations, assignments, events, procedure calls and nested
blocks, conditionals and loops, their guards, measures and invariants included. -/

/-- `int` as a type scheme. -/
private def intS : Expression.Ty := .forAll [] intTy

/-- Statement lists over the operators of `fac`. -/
private def blockInputs : List Statements :=
  [[], nested (call "inc" x), nested (call "h" (call "dbl" x)),
    [Statement.init ⟨"z", ()⟩ intS (.det (call "inc" x)) md0,
      Statement.init ⟨"w", ()⟩ intS .nondet md0, Statement.set ⟨"z", ()⟩ (call "h" x) md0,
      Statement.havoc ⟨"z", ()⟩ md0, Statement.assume "u" (pos (call "ng" x)) md0,
      Statement.cover "c" (pos (add2On x (call "dbl" x))) md0],
    [Statement.call "q" none
      [.inArg (call "h" x), .inoutArg ⟨"z", ()⟩, .outArg ⟨"w", ()⟩, .inArg (call "inc" (lit 0))]
      md0],
    [.ite .nondet [.exit "l" md0] [Statement.check "a" (pos (call "inc" x)) md0] md0,
      .loop .nondet none [("i1", pos (call "h" x)), ("i2", pos (call "ng" x))]
        [.block "l" [Statement.assume "v" (pos (call "dbl" x)) md0] md0] md0,
      .loop (.det (pos (call "dbl" x))) (some (call "inc" x)) [] [] md0]]

#guard blockInputs.map DefinedFunctionInline.blockUserOps ==
  blockInputs.map fun ss => ((Imperative.Block.getOps (P := Expression) (C := Command) ss).map
    (·.name)).filter DefinedFunctionInline.isUserFn
#guard blockInputs.map DefinedFunctionInline.blockUserOps ==
  [[], List.replicate 5 "inc", (List.replicate 5 ["h", "dbl"]).flatten,
    ["inc", "h", "ng", "add2", "dbl"], ["h", "inc"], ["inc", "h", "ng", "dbl", "dbl", "inc"]]

/-! ## A procedure of a program is inlined, with its specification and the axioms it observes

`P` reaches `inc` only. The axiom `inc_1` names `inc`, so it is inlined; `dbl_h` names only `dbl`
and `h`, which `P` cannot reach, so it is kept with its call of `dbl`. `Q` calls no defined
function, and there is no procedure `R`. -/

private def inlinePgm : StrataDDM.Program :=
#strata
program Core;
function inc(x : int) : int { int.add(x, 1) }
function dbl(x : int) : int { int.add(x, x) }
function h(x : int) : int;
axiom [inc_1]: inc(1) == 2;
axiom [dbl_h]: h(dbl(1)) == 2;
procedure P(x : int, out r : int)
spec {
  requires [pos]: int.gt(inc(x), 0);
  ensures [post]: r == inc(x);
} {
  r := inc(x);
  check [a]: int.gt(r, x);
};
procedure Q(x : int)
{
  check [b]: int.gt(x, 0);
};
#end

/-- `inlineProcedure` on the procedure `f` of the type-checked `inlinePgm`, printed. -/
private def inlineIn (f : String) : IO Unit :=
  match _root_.Core.typeCheck .default (Strata.Core.getProgram inlinePgm).1 with
  | .error e => IO.println s!"type error: {e.format none}"
  | .ok p => match DefinedFunctionInline.inlineProcedure p f with
    | .error m => IO.println m
    | .ok p' => IO.println (if p' == p then "unchanged" else toString (Std.format p'))

/--
info: [Strata.Core] Type checking succeeded.

program Core;

function inc (x : int) : int {
  int.add(x, 1)
}
function dbl (x : int) : int {
  int.add(x, x)
}
function h (x : int) : int;
axiom [inc_1]: int.add(1, 1) == 2;
axiom [dbl_h]: h(dbl(1)) == 2;
procedure P (x : int, out r : int)
spec {
  requires [pos]: int.gt(int.add(x, 1), 0);
  ensures [post]: r == int.add(x, 1);
  } {
  r := int.add(x, 1);
  check [a]: int.gt(r, x);
};
procedure Q (x : int)
{
  check [b]: int.gt(x, 0);
};
-/
#guard_msgs (whitespace := lax) in
#eval inlineIn "P"

/--
info: [Strata.Core] Type checking succeeded.

unchanged
-/
#guard_msgs (whitespace := lax) in
#eval inlineIn "Q"

/--
info: [Strata.Core] Type checking succeeded.

unsupported: no procedure R
-/
#guard_msgs (whitespace := lax) in
#eval inlineIn "R"

#guard ((Strata.Core.getProgram inlinePgm).1.findProcByString? "P").map
    DefinedFunctionInline.procUserOps == some ["inc", "inc", "inc"]


/-! ## The functions of a datatype are left as they are

`IntList..isNil` and `IntList..hd` are generated by the datatype declaration: `T` keeps their
calls and gets its call of `inc` inlined, and `U`, which calls only them, is unchanged. -/

private def dtPgm : StrataDDM.Program :=
#strata
program Core;
datatype IntList { Nil(), Cons(hd : int, tl : IntList) };
function inc(x : int) : int { int.add(x, 1) }
procedure T(l : IntList, x : int)
{
  assume [n]: !IntList..isNil(l);
  check [t]: int.gt(inc(IntList..hd(l)), IntList..hd(l));
};
procedure U(l : IntList)
{
  check [u]: IntList..isNil(l) || IntList..isCons(l);
};
#end

/-- `inlineProcedure` on the procedure `f` of the type-checked `dtPgm`, printed. -/
private def inlineDt (f : String) : IO Unit :=
  match _root_.Core.typeCheck .default (Strata.Core.getProgram dtPgm).1 with
  | .error e => IO.println s!"type error: {e.format none}"
  | .ok p => match DefinedFunctionInline.inlineProcedure p f with
    | .error m => IO.println m
    | .ok p' => IO.println (if p' == p then "unchanged" else toString (Std.format p'))

/--
info: [Strata.Core] Type checking succeeded.

program Core;

datatype IntList {
  Nil(),
  Cons(hd : int, tl : IntList)
};
function inc (x : int) : int {
  int.add(x, 1)
}
procedure T (l : IntList, x : int)
{
  assume [n]: !(IntList..isNil(l));
  check [t]: int.gt(int.add(IntList..hd(l), 1), IntList..hd(l));
};
procedure U (l : IntList)
{
  check [u]: IntList..isNil(l) || IntList..isCons(l);
};
-/
#guard_msgs (whitespace := lax) in
#eval inlineDt "T"

/--
info: [Strata.Core] Type checking succeeded.

unchanged
-/
#guard_msgs (whitespace := lax) in
#eval inlineDt "U"

/-! ## Recursion and binders in an observed axiom make the procedure fail

The functions a recursive datatype generates are recognized by the declaration that generates
them, its eliminator included; a user `rec` function with a `@[cases]` parameter is not one of
them, and a procedure calling it is rejected. An axiom the procedure observes is inlined like the
procedure: `fact_1` names `inc`, which `P` calls, so `P` fails because `fact` is recursive, and
`h_pos` names `inc` under a quantifier, so `Q`, which calls only `h`, fails too. -/

private def recPgm : StrataDDM.Program :=
#strata
program Core;
datatype IntList { Nil(), Cons(hd : int, tl : IntList) };
rec function len (@[cases] xs : IntList) : int
{
  if IntList..isNil(xs) then 0 else int.add(1, len(IntList..tl(xs)))
};
procedure V(l : IntList)
{
  check [v]: int.ge(len(l), 0);
};
#end

private def factPgm : StrataDDM.Program :=
#strata
program Core;
rec function fact (n : int) : int
{
  if int.le(n, 0) then 1 else int.mul(n, fact(int.sub(n, 1)))
};
function inc(x : int) : int { int.add(x, 1) }
axiom [fact_1]: fact(inc(0)) == 1;
procedure P(x : int)
{
  check [p]: int.gt(inc(x), x);
};
#end

private def binderPgm : StrataDDM.Program :=
#strata
program Core;
function inc(x : int) : int { int.add(x, 1) }
function h(x : int) : int;
axiom [h_pos]: forall n : int :: int.gt(h(inc(n)), 0);
procedure Q(x : int)
{
  check [q]: int.gt(h(x), 0);
};
#end

/-- `inlineProcedure` on the procedure `f` of the type-checked `pgm`, printed. -/
private def inlineOf (pgm : StrataDDM.Program) (f : String) : IO Unit :=
  match _root_.Core.typeCheck .default (Strata.Core.getProgram pgm).1 with
  | .error e => IO.println s!"type error: {e.format none}"
  | .ok p => match DefinedFunctionInline.inlineProcedure p f with
    | .error m => IO.println m
    | .ok p' => IO.println (if p' == p then "unchanged" else toString (Std.format p'))

/-- The generated functions of `recPgm` that `datatypeFnNames` finds among `names`. -/
private def generatedAmong (names : List String) : IO Unit :=
  match _root_.Core.typeCheck .default (Strata.Core.getProgram recPgm).1 with
  | .error e => IO.println s!"type error: {e.format none}"
  | .ok p =>
    let gen := DefinedFunctionInline.datatypeFnNames p.decls
    IO.println (names.filter gen.contains)

/--
info: [Strata.Core] Type checking succeeded.

[IntList$Elim, Nil, Cons, IntList..isNil, IntList..hd]
-/
#guard_msgs (whitespace := lax) in
#eval generatedAmong ["IntList$Elim", "Nil", "Cons", "IntList..isNil", "IntList..hd", "len"]

/--
info: [Strata.Core] Type checking succeeded.

unsupported: function len is recursive
-/
#guard_msgs (whitespace := lax) in
#eval inlineOf recPgm "V"

/--
info: [Strata.Core] Type checking succeeded.

unsupported: function fact is recursive
-/
#guard_msgs (whitespace := lax) in
#eval inlineOf factPgm "P"

/--
info: [Strata.Core] Type checking succeeded.

unsupported: a call of a defined function under a binder
-/
#guard_msgs (whitespace := lax) in
#eval inlineOf binderPgm "Q"
end Strata.DefinedFunctionInlineTests
