/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataCortex.Implementation.Interpret
meta import StrataCortex.Tests.Util.TestCortex

/-! # Time binders on the interpreter

Runs of programs whose annotations read locations bound to a time stamp: `e@entry`, the state
at entry of the running procedure; `e@current`; and `e@l`, the state that the last
`snapshot l` of the running procedure recorded. The wire format has no time binders: the tests
write them as marker operators that `demark` replaces after the translation. The `old` forms of
the input languages are tested in `CortexOld`. -/

open Strata Cortex.Wire Cortex.TestCortex

namespace Cortex.TimeBindersTest

/-- `e` with the marker operators of the tests replaced by what they stand for: `$entry(e)`,
`$current(e)` and `$at:l(e)` by the time binders `e@entry`, `e@current` and `e@l`, `$fld:C.f(o)`
by the read of the field `C.f` of `o`, `$elem(a, i)` by the read of the element `i` of `a`,
`$forall(e)` by `∀ k : int. e`, `$forallIn(lo, hi, e)` by `∀ k : int. (lo <= k && k < hi) ==> e`
in the form the front ends give it, `$lam(e)` by `λ k : int. e`, `$k` by the variable `k` they
bind, `$k1` by the variable of the binder around that, and `$apply(f, a)` by the application of
`f` to `a`. -/
meta partial def demark : Cortex.Expr → Cortex.Expr
  | .op m o _ =>
    if o.name == "$k" then .bvar m 0 else if o.name == "$k1" then .bvar m 1 else .op m o none
  | .app m (.app _ (.app _ (.op _ o _) lo) hi) e =>
    if o.name == "$forallIn" then
      let cmp n a b := mkCallAt n (.arrow .int (.arrow .int .bool)) [a, b]
      .quant m .all "k" (some .int) (.bvar m 0) (.ite m
        (.ite m (cmp "Int.Le" (demark lo) (.bvar m 0)) (cmp "Int.Lt" (.bvar m 0) (demark hi)) ff)
        (demark e) tt)
    else .app m (demark (.app m (.app m (.op m o none) lo) hi)) (demark e)
  | .app m (.op _ o _) e =>
    let e' := demark e
    if o.name == "$entry" then .read m (.stateAt e' .entry) none
    else if o.name == "$current" then .read m (.stateAt e' .current) none
    else if o.name == "$forall" then .quant m .all "k" (some .int) (.bvar m 0) e'
    else if o.name == "$lam" then .abs m "k" (some .int) e'
    else if o.name.startsWith "$at:" then
      .read m (.stateAt e' (.custom (o.name.drop 4).toString)) none
    else if o.name.startsWith "$fld:" then
      match (o.name.drop 5).toString.splitOn "." with
      | [c, f] => .read m (.field e' ⟨c, f⟩) none
      | _ => .app m (.op m o none) e'
    else .app m (demark (.op m o none)) e'
  | .app m (.app m' (.op _ o _) a) i =>
    if o.name == "$elem" then .read m (.elem (demark a) (demark i)) none
    else if o.name == "$apply" then .app m (demark a) (demark i)
    else .app m (.app m' (.op m' o none) (demark a)) (demark i)
  | .app m f e => .app m (demark f) (demark e)
  | .abs m n ty b => .abs m n ty (demark b)
  | .quant m k n ty tr b => .quant m k n ty (demark tr) (demark b)
  | .ite m c t f => .ite m (demark c) (demark t) (demark f)
  | .eq m a b => .eq m (demark a) (demark b)
  | e => e

/-- The command `c` with its markers replaced (`demark`), and an `assume` labeled
`$snapshot:l` replaced by the command `snapshot l`. -/
meta def demarkCmd : IRCmd → IRCmd
  | .cmd (.assert lbl e md) => .cmd (.assert lbl (demark e) md)
  | .cmd (.check lbl e md) => .cmd (.check lbl (demark e) md)
  | .cmd (.assume lbl e md) =>
    if lbl.startsWith "$snapshot:" then .snapshot (lbl.drop 10).toString md
    else .cmd (.assume lbl (demark e) md)
  | c => c

/-- `m` with the markers of its annotations replaced (`demarkCmd`). -/
meta def demarkProgram (m : UnorderedProgram) : UnorderedProgram :=
  m.mapProcedures fun p =>
    { p with
      requires := p.requires.map fun q => { q with cond := demark q.cond }
      ensures := p.ensures.map fun q => { q with cond := demark q.cond }
      body := p.body.map fun b =>
        { b with
          invariants := b.invariants.map fun inv =>
            { inv with invariants := inv.invariants.map fun (n, e) => (n, demark e) }
          cfg := { b.cfg with blocks := b.cfg.blocks.map fun (l, blk) =>
            (l, { blk with cmds := blk.cmds.map demarkCmd }) } } }

/-- Runs the entries of the wire program `p`, with the functions `fns` and its markers replaced
(`demarkProgram`), after the cleanup unless `cleanup` is false: the position of each failed
check, the stops and the errors. -/
meta def run (p : Wire.Program) (fns : List (Lambda.LFunc Core.CoreLParams) := [])
    (cleanup : Bool := true) : IO Unit := do
  match Cortex.wireToCortexForRun p with
  | .error e => IO.println s!"invalid: {e}"
  | .ok m =>
    let m := TypeCheck.annotateOps { m with functions := m.functions ++ fns }
    match Cortex.interpretProgram (demarkProgram m) 1000 cleanup with
    | .error e => IO.println s!"error: {e}"
    | .ok outcome => do
      if outcome.diagnostics.isEmpty && outcome.stops.isEmpty && outcome.errors.isEmpty then
        IO.println "all checks hold"
      for d in outcome.diagnostics do
        IO.println s!"{d.fileRange.range.start.byteIdx}: {d.message}"
      for name in outcome.stops do IO.println s!"stop: '{name}'"
      for (name, reason) in outcome.errors do IO.println s!"error: '{name}': {reason}"

meta def entryOf (e : Wire.Expr) : Wire.Expr := .op "$entry" [e]
meta def currentOf (e : Wire.Expr) : Wire.Expr := .op "$current" [e]
meta def atOf (l : String) (e : Wire.Expr) : Wire.Expr := .op s!"$at:{l}" [e]
meta def fld (o : Wire.Expr) : Wire.Expr := .op "$fld:Node.v" [o]
meta def elem (a i : Wire.Expr) : Wire.Expr := .op "$elem" [a, i]
meta def add (a b : Wire.Expr) : Wire.Expr := .op "Int.Add" [a, b]
meta def snapshot (l : String) (n : Nat) : Cmd := .assume s!"$snapshot:{l}" (.bool true) (at_ n)
meta def check (l : String) (e : Wire.Expr) (n : Nat) : Cmd := .assert l e none (at_ n)

/-- A program with the class `Node`, which has the integer field `v`, and the procedures
`procs`. -/
meta def nodeP (procs : List Wire.Procedure) : Wire.Program :=
  { composites := [{ name := "Node", extending := [], fields := [{ name := "v", ty := .int }] }],
    constrained := [], procedures := procs }

/-- A procedure `p` with the inputs `ins`, which runs `cmds` at the position 10. -/
meta def callee (ins : List Param) (cmds : List Cmd) : Wire.Procedure :=
  { name := "p", inputs := ins, outputs := [], throws := none, requires := [], entry := false,
    source := at_ 10,
    body := some { entry := "b0", handlers := [], blocks := [blk "b0" cmds (.finish (at_ 10))] } }

/-! ## `entry` -/

/-- An entry procedure that makes two nodes, of `v` 3 and 4, and calls `p` on them. -/
meta def mainTwoNodes : Wire.Procedure := entry "main" 1
  [.init "n" (.named "Node") none (at_ 2), .new "n" "Node" (at_ 2),
   .writeField (.var "n") "Node" "v" (.int 3) (at_ 3),
   .init "m" (.named "Node") none (at_ 4), .new "m" "Node" (at_ 4),
   .writeField (.var "m") "Node" "v" (.int 4) (at_ 5), .call [] "p" [.var "n", .var "m"] (at_ 6)]

-- `p` sets `x.v` to 7, so at 11 `x.v` is 7 and `(x.v)@entry` is 3: the check at 14 fails.
/-- info: 14: assertion does not hold -/
#guard_msgs in
#eval run (nodeP [mainTwoNodes, callee [⟨"x", .named "Node"⟩, ⟨"y", .named "Node"⟩]
  [.writeField (.var "x") "Node" "v" (.int 7) (at_ 11),
   check "a" (.eq (fld (.var "x")) (.int 7)) 12,
   check "b" (.eq (entryOf (fld (.var "x"))) (.int 3)) 13,
   check "c" (.eq (entryOf (fld (.var "x"))) (.int 7)) 14]])

-- The innermost binder wins. `r` is `x` (the node of `v` 3) and then `y` (the node of `v` 4,
-- set to 9 at 13). `((r@current).v)@entry` reads the `v` at entry of the current `r`, `y`: 4,
-- so the check at 15 fails. `(r.v)@entry` reads `r` at entry, where the store has no `r`
-- (declared in the body), so the current `r`: 4 as well. `r.v` is 9.
/-- info: 15: assertion does not hold -/
#guard_msgs in
#eval run (nodeP [mainTwoNodes, callee [⟨"x", .named "Node"⟩, ⟨"y", .named "Node"⟩]
  [.init "r" (.named "Node") (some (.var "x")) (at_ 11), .set "r" (some (.var "y")) (at_ 12),
   .writeField (.var "y") "Node" "v" (.int 9) (at_ 13),
   check "a" (.eq (entryOf (fld (currentOf (.var "r")))) (.int 4)) 14,
   check "b" (.eq (entryOf (fld (currentOf (.var "r")))) (.int 3)) 15,
   check "c" (.eq (entryOf (fld (.var "r"))) (.int 4)) 16,
   check "d" (.eq (fld (.var "r")) (.int 9)) 17]])

/-- An entry procedure that calls `p(1, 10)`. -/
meta def mainInts : Wire.Procedure := entry "main" 1 [.call [] "p" [.int 1, .int 10] (at_ 2)]

-- `p` sets `x` to 101 and `y` to 1010. `(x + y@current)@entry` is 1 + 1010 = 1011, and
-- `(x + y)@entry` is 1 + 10 = 11, so the check at 15 fails. Nested binders:
-- `(x@current)@entry` is the current 101 and `(x@entry)@current` the entry 1.
/-- info: 15: assertion does not hold -/
#guard_msgs in
#eval run (nodeP [mainInts, callee [⟨"x", .int⟩, ⟨"y", .int⟩]
  [.set "x" (some (add (.var "x") (.int 100))) (at_ 11),
   .set "y" (some (add (.var "y") (.int 1000))) (at_ 12),
   check "a" (.eq (entryOf (add (.var "x") (currentOf (.var "y")))) (.int 1011)) 13,
   check "b" (.eq (entryOf (add (.var "x") (.var "y"))) (.int 11)) 14,
   check "c" (.eq (entryOf (add (.var "x") (currentOf (.var "y")))) (.int 11)) 15,
   check "d" (.eq (entryOf (currentOf (.var "x"))) (.int 101)) 16,
   check "e" (.eq (currentOf (entryOf (.var "x"))) (.int 1)) 17]])

/-- An entry procedure that makes the array `[5, 6, 0]` and calls `p` on it and 0. -/
meta def mainArray : Wire.Procedure := entry "main" 1
  [.init "a" (.array .int) none (at_ 2), .newArray "a" .int (.int 3) (at_ 2),
   .writeElem (.var "a") (.int 0) (.int 5) .int (at_ 3),
   .writeElem (.var "a") (.int 1) (.int 6) .int (at_ 4), .call [] "p" [.var "a", .int 0] (at_ 5)]

-- `p` sets `k` to 1 and `a[0]` to 50. `a[k@entry]` is the current `a[0]`, 50; `(a[k])@entry`
-- is `a[0]` at entry, 5; `a[k]` is `a[1]`, 6. The check at 16 fails.
/-- info: 16: assertion does not hold -/
#guard_msgs in
#eval run (nodeP [mainArray, callee [⟨"a", .array .int⟩, ⟨"k", .int⟩]
  [.set "k" (some (.int 1)) (at_ 11), .writeElem (.var "a") (.int 0) (.int 50) .int (at_ 12),
   check "a" (.eq (elem (.var "a") (entryOf (.var "k"))) (.int 50)) 13,
   check "b" (.eq (entryOf (elem (.var "a") (.var "k"))) (.int 5)) 14,
   check "c" (.eq (elem (.var "a") (.var "k")) (.int 6)) 15,
   check "d" (.eq (entryOf (elem (.var "a") (.var "k"))) (.int 50)) 16]])

-- A read of the heap whose index is the bound `k` of `∀ k. a[k] == (a[k])@entry` is not run:
-- the run stops at the check.
/--
info: 11: the run stops here: unsupported: a heap read that depends on a bound variable
stop: 'main'
-/
#guard_msgs in
#eval run (nodeP [mainArray, callee [⟨"a", .array .int⟩, ⟨"k", .int⟩]
  [check "a" (.op "$forall" [.eq (elem (.var "a") (.op "$k" []))
    (entryOf (elem (.var "a") (.op "$k" [])))]) 11]])

/-! ## Functions under `entry` -/

/-- `f(x : int) : int := x + 1`, whose formal is named as the input of `p`. -/
meta def fInc : Lambda.LFunc Core.CoreLParams :=
  let x : Core.CoreExpr := .read Core.coreLoc ⟨"x", ()⟩ none
  { name := ⟨"f", ()⟩, inputs := [(⟨"x", ()⟩, .int)], output := .int,
    body := some (.app Core.coreLoc (.app Core.coreLoc (.op Core.coreLoc ⟨"Int.Add", ()⟩ none) x)
      (.const Core.valueLoc (.intConst 1))), attr := #[.inlineIfAllValues] }

-- `p` sets `x` to 101. `(f(x))@entry` is `f(1)` = 2, and `f(x)` is `f(101)` = 102: the check
-- at 14 fails.
/-- info: 14: assertion does not hold -/
#guard_msgs in
#eval run (nodeP [mainInts, callee [⟨"x", .int⟩, ⟨"y", .int⟩]
  [.set "x" (some (add (.var "x") (.int 100))) (at_ 11),
   check "a" (.eq (entryOf (.op "f" [.var "x"])) (.int 2)) 12,
   check "b" (.eq (.op "f" [.var "x"]) (.int 102)) 13,
   check "c" (.eq (entryOf (.op "f" [.var "x"])) (.int 102)) 14]]) [fInc]

/-- `sum(n : int) : int := if n <= 0 then 0 else n + sum(n - 1)`, recursive. -/
meta def fSum : Lambda.LFunc Core.CoreLParams :=
  let n : Core.CoreExpr := .read Core.coreLoc ⟨"n", ()⟩ none
  let op (o : String) (a b : Core.CoreExpr) : Core.CoreExpr :=
    .app Core.coreLoc (.app Core.coreLoc (.op Core.coreLoc ⟨o, ()⟩ none) a) b
  let int (i : Int) : Core.CoreExpr := .const Core.valueLoc (.intConst i)
  { name := ⟨"sum", ()⟩, inputs := [(⟨"n", ()⟩, .int)], output := .int, isRecursive := true,
    body := some (.ite Core.coreLoc (op "Int.Le" n (int 0)) (int 0)
      (op "Int.Add" n (.app Core.coreLoc (.op Core.coreLoc ⟨"sum", ()⟩ none)
        (op "Int.Sub" n (int 1))))), attr := #[.inlineIfAllValues] }

-- `p` sets `x` to 4. `(sum(x))@entry` is `sum(1)` = 1, and `sum(x)` is `sum(4)` = 10: the check
-- at 14 fails.
/-- info: 14: assertion does not hold -/
#guard_msgs in
#eval run (nodeP [mainInts, callee [⟨"x", .int⟩, ⟨"y", .int⟩]
  [.set "x" (some (.int 4)) (at_ 11),
   check "a" (.eq (entryOf (.op "sum" [.var "x"])) (.int 1)) 12,
   check "b" (.eq (.op "sum" [.var "x"]) (.int 10)) 13,
   check "c" (.eq (entryOf (.op "sum" [.var "x"])) (.int 10)) 14]]) [fSum]

/-! ## Postconditions -/

/-- The postcondition `cond` at the position 9. -/
meta def post (cond : Wire.Expr) : Wire.Postcondition :=
  { label := "", cond, summary := none, source := at_ 9 }

/-- `deposit(this : Node, amount : int)`, which adds `amount + extra` to `this.v`, with the
postcondition `this.v == (this.v)@entry + amount` at the position 9. -/
meta def deposit (extra : Int) : Wire.Procedure :=
  { (callee [⟨"this", .named "Node"⟩, ⟨"amount", .int⟩]
      [.init "b" .int none (at_ 11), .readField "b" (.var "this") "Node" "v" (at_ 11),
       .writeField (.var "this") "Node" "v" (add (add (.var "b") (.var "amount")) (.int extra))
         (at_ 12)]) with
    name := "deposit"
    ensures := [post (.eq (fld (.var "this"))
      (add (entryOf (fld (.var "this"))) (.var "amount")))] }

/-- An entry procedure that makes a node of `v` 3 and deposits 5 in it. -/
meta def mainDeposit : Wire.Procedure := entry "main" 1
  [.init "n" (.named "Node") none (at_ 2), .new "n" "Node" (at_ 2),
   .writeField (.var "n") "Node" "v" (.int 3) (at_ 3),
   .call [] "deposit" [.var "n", .int 5] (at_ 4)]

-- `deposit` sets `n.v` to 3 + 5 = 8, and `(this.v)@entry + amount` is 3 + 5 = 8.
/-- info: all checks hold -/
#guard_msgs in
#eval run (nodeP [mainDeposit, deposit 0])

-- `deposit` sets `n.v` to 3 + 5 + 1 = 9, not 8: the postcondition fails.
/-- info: 9: postcondition does not hold -/
#guard_msgs in
#eval run (nodeP [mainDeposit, deposit 1])

/-- `bump(a : int[], i : int)`, which adds 1 to `a[i]` and then sets `i` to 2, with the
postcondition `a[i] == (a[i])@entry + d` at the position 9; `i` there is its entry value. -/
meta def bump (d : Int) : Wire.Procedure :=
  { (callee [⟨"a", .array .int⟩, ⟨"i", .int⟩]
      [.init "e" .int none (at_ 11), .readElem "e" (.var "a") (.var "i") .int (at_ 11),
       .writeElem (.var "a") (.var "i") (add (.var "e") (.int 1)) .int (at_ 12),
       .set "i" (some (.int 2)) (at_ 13)]) with
    name := "bump"
    ensures := [post (.eq (elem (.var "a") (.var "i"))
      (add (entryOf (elem (.var "a") (.var "i"))) (.int d)))] }

/-- An entry procedure that makes the array `[5, 6, 0]` and calls `bump` on it and 1. -/
meta def mainBump : Wire.Procedure := entry "main" 1
  [.init "a" (.array .int) none (at_ 2), .newArray "a" .int (.int 3) (at_ 2),
   .writeElem (.var "a") (.int 0) (.int 5) .int (at_ 3),
   .writeElem (.var "a") (.int 1) (.int 6) .int (at_ 4), .call [] "bump" [.var "a", .int 1] (at_ 5)]

-- `bump` sets `a[1]` to 7; `i` is 1 in the postcondition, and `(a[1])@entry` is 6: 7 == 6 + 1.
/-- info: all checks hold -/
#guard_msgs in
#eval run (nodeP [mainBump, bump 1])

-- 7 != 6 + 0: the postcondition fails.
/-- info: 9: postcondition does not hold -/
#guard_msgs in
#eval run (nodeP [mainBump, bump 0])

/-! ## Snapshots -/

-- `n.v` is 3 at the snapshot `l`, then 7. `(n.v)@l` is 3 and `k@l` is 1. No snapshot `m` is
-- taken, so `k@m` reads the current `k`, 2. The checks at 9 and 11 fail.
/-- info:
9: assertion does not hold
11: assertion does not hold
-/
#guard_msgs in
#eval run (nodeP [entry "main" 1
  [.init "n" (.named "Node") none (at_ 2), .new "n" "Node" (at_ 2),
   .writeField (.var "n") "Node" "v" (.int 3) (at_ 3), .init "k" .int (some (.int 1)) (at_ 4),
   snapshot "l" 5, .writeField (.var "n") "Node" "v" (.int 7) (at_ 6),
   .set "k" (some (.int 2)) (at_ 7),
   check "a" (.eq (atOf "l" (fld (.var "n"))) (.int 3)) 8,
   check "b" (.eq (atOf "l" (fld (.var "n"))) (.int 7)) 9,
   check "c" (.eq (atOf "l" (.var "k")) (.int 1)) 10,
   check "d" (.eq (atOf "l" (.var "k")) (.int 2)) 11,
   check "e" (.eq (atOf "m" (.var "k")) (.int 2)) 12]])


/-! The store binds the value of `x` at the snapshot label `l` under the name `old @l$x`
(`labelIdent`). The names of `(b$c)@a` and of `c@(a$b)` are the same, so the type checker refuses
a read at a label with `$`, and the name decodes (`labelOf?`) to the read of `b$c` at `a`. The
interpreter, which records snapshots by label, reads both. -/
#guard labelIdent "a" ⟨"b$c", ()⟩ = labelIdent "a$b" ⟨"c", ()⟩
#guard labelOf? (labelIdent "a" ⟨"b$c", ()⟩) = some ("a", ⟨"b$c", ()⟩)

/-- `main` with `b$c` 1 and `c` 5 at the snapshots `a` and `a$b`, then `b$c` 2, and the checks
`cs`. -/
meta def twoLabels (cs : List Cmd) : Wire.Program :=
  nodeP [entry "main" 1 ([.init "b$c" .int (some (.int 1)) (at_ 2),
    .init "c" .int (some (.int 5)) (at_ 2), snapshot "a" 3, snapshot "a$b" 4,
    .set "b$c" (some (.int 2)) (at_ 5)] ++ cs)]

meta def readA : Cmd := check "a" (.eq (atOf "a" (.var "b$c")) (.int 1)) 6
meta def readAB : Cmd := check "b" (.eq (atOf "a$b" (.var "c")) (.int 5)) 7

/-- The result of the time checks of the type checker (`TypeCheck.timeCheck`) on `p` with its
markers replaced. -/
meta def timeCheckMsg (p : Wire.Program) : IO Unit :=
  match Cortex.wireToCortexForRun p with
  | .error e => IO.println s!"invalid: {e}"
  | .ok m => IO.println (match TypeCheck.timeCheck (demarkProgram m) with
    | .ok () => "ok"
    | .error e => s!"refused: {e}")

/-- info: all checks hold -/
#guard_msgs in
#eval run (twoLabels [readA, readAB])

/-- info: ok -/
#guard_msgs in
#eval timeCheckMsg (twoLabels [readA])

/--
info: refused: procedure main, block b0, assert b: the label a$b is read, and it has the character $
-/
#guard_msgs in
#eval timeCheckMsg (twoLabels [readA, readAB])

/-! A block that no path reaches holds every fact about snapshots, so the type checker does not
refuse its reads: here the block `dead` reads `k` at the label `m`, which no snapshot takes. -/
meta def deadRead (reach : Bool) : Wire.Program :=
  nodeP [{ entry "main" 1 [] with
    body := some { entry := "b0", handlers := [], blocks := [
      blk "b0" [.init "k" .int (some (.int 1)) (at_ 2)]
        (if reach then .goto "dead" (at_ 3) else .finish (at_ 3)),
      blk "dead" [check "a" (.eq (atOf "m" (.var "k")) (.int 1)) 4] (.finish (at_ 5))] } }]

/-- info: ok -/
#guard_msgs in
#eval timeCheckMsg (deadRead false)

/--
info: refused: procedure main, block dead, assert a: the label m is read where no snapshot labeled m is taken on every path
-/
#guard_msgs in
#eval timeCheckMsg (deadRead true)

-- The snapshot `l` of `q` records its own state, and after the call `k@l` reads the snapshot
-- `l` of `main`, where `k` is 1.
/-- info: all checks hold -/
#guard_msgs in
#eval run (nodeP [entry "main" 1
  [.init "k" .int (some (.int 1)) (at_ 2), snapshot "l" 3, .set "k" (some (.int 2)) (at_ 4),
   .call [] "q" [] (at_ 5), check "a" (.eq (atOf "l" (.var "k")) (.int 1)) 6],
  { (callee [] [.init "j" .int (some (.int 5)) (at_ 11), snapshot "l" 12,
      .set "j" (some (.int 6)) (at_ 13), check "b" (.eq (atOf "l" (.var "j")) (.int 5)) 14])
    with name := "q" }])

/-- An entry procedure with a loop that runs 3 times from `s = 10` and `i = 0`, adding 1 to `s`
and to `i`, after the snapshot `before`, and the invariant `inv` at its header. -/
meta def loopWith (inv : Wire.Expr) : Wire.Program :=
  let b : Wire.Body := {
      entry := "b0", handlers := [],
      invariants := [{ header := "h", invariants := [⟨"inv", inv, none, at_ 20⟩] }],
      blocks := [
        blk "b0" [.init "s" .int (some (.int 10)) (at_ 2), .init "i" .int (some (.int 0)) (at_ 3),
          snapshot "before" 4] (.goto "h" (at_ 4)),
        blk "h" [] (.condGoto (.op "Int.Lt" [.var "i", .int 3]) "body" "done" (at_ 5)),
        blk "body" [.set "s" (some (add (.var "s") (.int 1))) (at_ 6),
          .set "i" (some (add (.var "i") (.int 1))) (at_ 7)] (.goto "h" (at_ 7)),
        blk "done" [] (.finish (at_ 8))] }
  nodeP [{ (entry "main" 1 []) with body := some b }]

-- `s == s@before + i` holds at the header for `i` = 0, 1, 2, 3.
/-- info: all checks hold -/
#guard_msgs in
#eval run (loopWith (.eq (.var "s") (add (atOf "before" (.var "s")) (.var "i"))))

-- `s == s@before + i + i` holds at `i` = 0 (10 == 10) and fails at `i` = 1 (11 != 12).
/-- info: 20: assertion does not hold -/
#guard_msgs in
#eval run (loopWith (.eq (.var "s") (add (add (atOf "before" (.var "s")) (.var "i")) (.var "i"))))

/-! ## A snapshot around a call -/

-- `main` sets `n.v` to 3 and takes the snapshot `l`. `p` sets `n.v` to 7 and takes its own
-- snapshot `l`, where `n.v` is 7. After the call, `(n.v)@l` reads the snapshot `l` of `main`
-- again, 3, and `n.v` is 7. The check at 8 fails.
/-- info: 8: assertion does not hold -/
#guard_msgs in
#eval run (nodeP [entry "main" 1
  [.init "n" (.named "Node") none (at_ 2), .new "n" "Node" (at_ 2),
   .writeField (.var "n") "Node" "v" (.int 3) (at_ 3), snapshot "l" 4,
   .call [] "p" [.var "n"] (at_ 5),
   check "a" (.eq (atOf "l" (fld (.var "n"))) (.int 3)) 6,
   check "b" (.eq (fld (.var "n")) (.int 7)) 7,
   check "c" (.eq (atOf "l" (fld (.var "n"))) (.int 7)) 8],
  callee [⟨"x", .named "Node"⟩] [.writeField (.var "x") "Node" "v" (.int 7) (at_ 11),
    snapshot "l" 12, check "d" (.eq (atOf "l" (fld (.var "x"))) (.int 7)) 13]])

/-! ## Snapshots and the cleanup

A snapshot records every variable, so the cleanup passes treat it as a read of each variable in
scope (`Liveness.cmdLiveUses`), and copy coalescing redirects no assignment across it. -/

/-- `set k := 1; snapshot l; set k := 2`, then the checks `k@l == 1` and `k == 2`. -/
meta def snapStore : Wire.Program :=
  nodeP [entry "main" 1
    [.init "k" .int none (at_ 2), .set "k" (some (.int 1)) (at_ 3), snapshot "l" 4,
     .set "k" (some (.int 2)) (at_ 5), check "a" (.eq (atOf "l" (.var "k")) (.int 1)) 6,
     check "b" (.eq (.var "k") (.int 2)) 7]]

-- Only `k@l` reads the first store, and dead-store elimination keeps it.
/-- info: all checks hold -/
#guard_msgs in
#eval run snapStore

/-- info: all checks hold -/
#guard_msgs in
#eval run snapStore (cleanup := false)

/-- The procedure `q`, which returns 5. -/
meta def five : Wire.Procedure :=
  { (callee [] [.set "r" (some (.int 5)) (at_ 11)]) with name := "q", outputs := [⟨"r", .int⟩] }

/-- `call t := q(); snapshot l; x := t`, then checks that `x@l` is 0 and `x@current` is 5. Copy
propagation leaves the reads under binders, so `t` is dead after the copy. -/
meta def snapCopy : Wire.Program :=
  nodeP [entry "main" 1
    [.init "x" .int (some (.int 0)) (at_ 2), .init "t" .int none (at_ 2),
     .call ["t"] "q" [] (at_ 3), snapshot "l" 4, .set "x" (some (.var "t")) (at_ 5),
     check "a" (.eq (atOf "l" (.var "x")) (.int 0)) 6,
     check "b" (.eq (currentOf (.var "x")) (.int 5)) 7],
   five]

-- Coalescing the copy into the call would assign `x` before the snapshot, where `x@l` is 0.
/-- info: all checks hold -/
#guard_msgs in
#eval run snapCopy

/-- `call t := q(); x := t; snapshot l; t := 7`, then checks that `t@l` is 5 and `x@current` is
5. -/
meta def snapAfterCopy : Wire.Program :=
  nodeP [entry "main" 1
    [.init "x" .int (some (.int 0)) (at_ 2), .init "t" .int (some (.int 0)) (at_ 2),
     .call ["t"] "q" [] (at_ 3), .set "x" (some (.var "t")) (at_ 4), snapshot "l" 5,
     .set "t" (some (.int 7)) (at_ 6), check "a" (.eq (atOf "l" (.var "t")) (.int 5)) 7,
     check "b" (.eq (currentOf (.var "x")) (.int 5)) 8],
   five]

-- The snapshot reads `t`, so `t` is live after the copy, which stays: coalescing it into the
-- call would leave `t` at 0 at the snapshot.
/-- info: all checks hold -/
#guard_msgs in
#eval run snapAfterCopy

/-! ## No capture -/

/-- `((λk. k@entry) y)@current`. -/
meta def applied : Wire.Expr :=
  currentOf (.op "$apply" [.op "$lam" [entryOf (.op "$k" [])], .var "y"])

-- The binder `entry` on the bound `k` changes nothing, and the argument `y` is read at `current`:
-- 5, not its entry value 1. Substituting `y` for `k` in the surface syntax would give
-- `(y@entry)@current`, which is 1. The check at 13 fails.
/-- info: 13: assertion does not hold -/
#guard_msgs in
#eval run (nodeP [entry "main" 1 [.call [] "p" [.int 1] (at_ 2)],
  callee [⟨"y", .int⟩] [.set "y" (some (.int 5)) (at_ 11),
    check "a" (.eq applied (.int 5)) 12, check "b" (.eq applied (.int 1)) 13]])

/-! ## Bounded quantifiers -/

/-- `∀ k. lo <= k && k < hi ==> a[k] == (a[k])@entry`. -/
meta def unchangedIn (lo hi : Wire.Expr) : Wire.Expr :=
  .op "$forallIn" [lo, hi, .eq (elem (.var "a") (.op "$k" []))
    (entryOf (elem (.var "a") (.op "$k" [])))]

-- A bounded quantifier runs as a loop over `k`, which is read in the current state also under
-- `entry`. `p` sets `a[2]` to 7: the elements 0 and 1 are unchanged, so the check at 12 holds
-- and the one at 13 fails. The check at 14 nests two quantifiers, the inner one's bounds reading
-- the outer counter; with `a[k] < a[j]` for `k < j < 2` it holds on `[5, 6]`.
/-- info: 13: assertion does not hold -/
#guard_msgs in
#eval run (nodeP [mainArray, callee [⟨"a", .array .int⟩, ⟨"k", .int⟩]
  [.writeElem (.var "a") (.int 2) (.int 7) .int (at_ 11),
   check "a" (unchangedIn (.int 0) (.int 2)) 12,
   check "b" (unchangedIn (.int 0) (.int 3)) 13]])

/-- info: all checks hold -/
#guard_msgs in
#eval run (nodeP [mainArray, callee [⟨"a", .array .int⟩, ⟨"k", .int⟩]
  [.writeElem (.var "a") (.int 2) (.int 7) .int (at_ 11),
   check "a" (unchangedIn (.int 0) (.var "k")) 12,
   check "b" (.op "$forallIn" [.int 0, .int 2, .op "$forallIn" [add (.op "$k1" []) (.int 1),
     .int 2, .op "Int.Lt" [elem (.var "a") (.op "$k1" []), elem (.var "a") (.op "$k" [])]]]) 14]])

-- No time binder is left after `lowerStamps`: one in a precondition is refused.
/--
info: error: lowering: procedure p: a time binder in a precondition, which the run does not evaluate
-/
#guard_msgs in
#eval run (nodeP [mainInts, { callee [⟨"x", .int⟩, ⟨"y", .int⟩] [] with
  requires := [{ cond := .op "Int.Lt" [entryOf (.var "x"), .int 5], summary := none }] }])

/-! ## The binding check of snapshot labels

`TypeCheck.timeCheck` accepts a read at the label `l` in a check of a body only where a
`snapshot l` is taken on every path before it, of a variable declared before that snapshot. The
labels of a procedure are distinct and are neither `entry` nor `current`, and pre- and
postconditions read no label. -/

/-- The result of `TypeCheck.timeCheck` on the wire program `p` with its markers replaced
(`demarkProgram`). -/
meta def bindCheck (p : Wire.Program) : IO Unit :=
  match Cortex.wireToCortexForRun p with
  | .error e => IO.println s!"invalid: {e}"
  | .ok m => match TypeCheck.timeCheck (demarkProgram m) with
    | .ok () => IO.println "accepted"
    | .error e => IO.println s!"refused: {e}"

/-- An entry procedure whose block `b0` branches on `c` to `b1`, which runs `yes`, and to `b2`,
which runs `no`; both go to `b3`, which runs `after`. -/
meta def diamond (yes no after : List Cmd) : Wire.Program :=
  let b : Wire.Body := {
      entry := "b0", handlers := [],
      blocks := [
        blk "b0" [.init "c" .bool (some (.bool true)) (at_ 2),
          .init "k" .int (some (.int 1)) (at_ 2)]
          (.condGoto (.var "c") "b1" "b2" (at_ 2)),
        blk "b1" yes (.goto "b3" (at_ 3)),
        blk "b2" no (.goto "b3" (at_ 4)),
        blk "b3" after (.finish (at_ 5))] }
  nodeP [{ (entry "main" 1 []) with body := some b }]

-- A loop invariant that reads the snapshot `before`, taken before the loop: the snapshot
-- dominates the header, which the back edge also reaches.
/-- info: accepted -/
#guard_msgs in
#eval bindCheck (loopWith (.eq (.var "s") (add (atOf "before" (.var "s")) (.var "i"))))

-- Reads of a field and of a local at `l`, after `snapshot l`.
/-- info: accepted -/
#guard_msgs in
#eval bindCheck (nodeP [entry "main" 1
  [.init "n" (.named "Node") none (at_ 2), .new "n" "Node" (at_ 2),
   .init "k" .int (some (.int 1)) (at_ 3), snapshot "l" 4,
   .writeField (.var "n") "Node" "v" (.int 7) (at_ 5), .set "k" (some (.int 2)) (at_ 6),
   check "a" (.eq (atOf "l" (fld (.var "n"))) (atOf "l" (.var "k"))) 7]])

-- Snapshots with one label on both branches: the labels of a procedure are distinct.
/-- info: refused: procedure main: two snapshots have the same label -/
#guard_msgs in
#eval bindCheck (diamond [snapshot "l" 3] [snapshot "l" 4]
  [check "a" (.eq (atOf "l" (.var "k")) (.int 1)) 5])

-- A read at `l` before `snapshot l`.
/--
info: refused: procedure main, block b0, assert a: the label l is read where no snapshot
labeled l is taken on every path
-/
#guard_msgs (whitespace := lax) in
#eval bindCheck (nodeP [entry "main" 1
  [.init "k" .int (some (.int 1)) (at_ 2), check "a" (.eq (atOf "l" (.var "k")) (.int 1)) 3,
   snapshot "l" 4]])

-- A snapshot taken on one branch only does not dominate the join.
/--
info: refused: procedure main, block b3, assert a: the label l is read where no snapshot
labeled l is taken on every path
-/
#guard_msgs (whitespace := lax) in
#eval bindCheck (diamond [snapshot "l" 3] []
  [check "a" (.eq (atOf "l" (.var "k")) (.int 1)) 5])

-- A variable declared on one branch only, either one, is not declared at the join, so a
-- snapshot taken there does not hold it; declared on both branches, it is.
/--
info: refused: procedure main, block b3, assert a: j is read at l but is declared after the
snapshot labeled l
-/
#guard_msgs (whitespace := lax) in
#eval bindCheck (diamond [.init "j" .int (some (.int 1)) (at_ 3)] []
  [snapshot "l" 5, check "a" (.eq (atOf "l" (.var "j")) (.int 1)) 5])

/--
info: refused: procedure main, block b3, assert a: j is read at l but is declared after the
snapshot labeled l
-/
#guard_msgs (whitespace := lax) in
#eval bindCheck (diamond [] [.init "j" .int (some (.int 2)) (at_ 4)]
  [snapshot "l" 5, check "a" (.eq (atOf "l" (.var "j")) (.int 1)) 5])

/-- info: accepted -/
#guard_msgs in
#eval bindCheck (diamond [.init "j" .int (some (.int 1)) (at_ 3)]
  [.init "j" .int (some (.int 2)) (at_ 4)]
  [snapshot "l" 5, check "a" (.eq (atOf "l" (.var "j")) (.int 1)) 5])

-- A variable declared after the snapshot.
/--
info: refused: procedure main, block b0, assert a: j is read at l but is declared after the
snapshot labeled l
-/
#guard_msgs (whitespace := lax) in
#eval bindCheck (nodeP [entry "main" 1
  [snapshot "l" 2, .init "j" .int (some (.int 1)) (at_ 3),
   check "a" (.eq (atOf "l" (.var "j")) (.int 1)) 4]])

-- Two snapshots with one label.
/-- info: refused: procedure main: two snapshots have the same label -/
#guard_msgs in
#eval bindCheck (nodeP [entry "main" 1 [snapshot "l" 2, snapshot "l" 3]])

-- A snapshot labeled `entry`.
/-- info: refused: procedure main: a snapshot is labeled entry or current -/
#guard_msgs in
#eval bindCheck (nodeP [entry "main" 1 [snapshot "entry" 2]])

-- A postcondition that reads a label.
/--
info: refused: procedure deposit, postcondition : reads the label l, which only a check in a
body can read
-/
#guard_msgs (whitespace := lax) in
#eval bindCheck (nodeP [mainDeposit, { deposit 0 with
  ensures := [post (.eq (fld (.var "this")) (atOf "l" (fld (.var "this"))))] }])

/-! ## Typing through the elaboration

`TypeCheck.timeCheck` types each expression through its elaboration (`Sem.LocExpr.elabC`): a
computation (a precondition, the expressions of a command other than a check, the condition of
a jump) has no `T` or `M` type, so no time binder, and a check has the type `M Bool`. A binder
whose type erases to `$Stamp` is refused. -/

/-- `e` with each `$sbind(e')` replaced by `(λ (s : $Stamp). e') 0`: an abstraction over the type
of time stamps, which no surface syntax writes. -/
meta def stampBind (e : Cortex.Expr) : Cortex.Expr :=
  Cortex.mapExpr (fun
    | .app m (.op _ o _) e' => if o.name == "$sbind" then
        some (.app m (.abs m "s" (some (.tcons "$Stamp" [])) e')
          (.const m (.intConst 0)))
      else none
    | _ => none) e

/-- `bindCheck` with the markers of every expression replaced. -/
meta def typeCheck (p : Wire.Program) : IO Unit :=
  match Cortex.wireToCortexForRun p with
  | .error e => IO.println s!"invalid: {e}"
  | .ok m => match TypeCheck.timeCheck (demarkProgram (m.mapExprs (stampBind ∘ demark))) with
    | .ok () => IO.println "accepted"
    | .error e => IO.println s!"refused: {e}"

-- A time binder in an assignment.
/--
info: refused: procedure main, block b0, the initialization of j: a computation has a time
binder
-/
#guard_msgs (whitespace := lax) in
#eval typeCheck (nodeP [entry "main" 1
  [.init "k" .int (some (.int 1)) (at_ 2), .init "j" .int (some (currentOf (.var "k"))) (at_ 3)]])

-- A time binder in the condition of a jump.
/-- info: refused: procedure main, block b0: the condition of the jump has a time binder -/
#guard_msgs in
#eval typeCheck (nodeP [{ (entry "main" 1 []) with body := some {
  entry := "b0", handlers := [],
  blocks := [blk "b0" [.init "c" .bool (some (.bool true)) (at_ 2)]
      (.condGoto (currentOf (.var "c")) "b1" "b1" (at_ 2)),
    blk "b1" [] (.finish (at_ 3))] } }])

-- A time binder in a precondition.
/-- info: refused: procedure deposit: a precondition has a time binder -/
#guard_msgs in
#eval typeCheck (nodeP [mainDeposit, { deposit 0 with
  requires := [{ cond := .eq (currentOf (.var "amount")) (.int 5), summary := none }] }])

-- A check that is not a Boolean.
/-- info: refused: procedure main, block b0, assert a: the check does not have the type M Bool -/
#guard_msgs in
#eval typeCheck (nodeP [entry "main" 1
  [.init "k" .int (some (.int 1)) (at_ 2), check "a" (currentOf (.var "k")) 3]])

-- A time binder in a check, at a Boolean.
/-- info: accepted -/
#guard_msgs in
#eval typeCheck (nodeP [mainDeposit, deposit 0])

-- A binder of the type of time stamps.
/-- info: refused: procedure main: a binder has the type $Stamp of time stamps -/
#guard_msgs in
#eval typeCheck (nodeP [entry "main" 1
  [.init "k" .int (some (.int 1)) (at_ 2), check "a" (.eq (.op "$sbind" [.var "k"]) (.int 1)) 3]])

/-! ## A procedure without a body

A call of a procedure without a body stops the run, so its postconditions are never checked: one
with `old` does not stop the run of an entry that does not call it. -/

/-- A program with the global `g`; the procedure `ext`, without a body, with the postcondition
`cond`; and an entry `main` that asserts `false` at the position 2. -/
meta def extP (cond : Wire.Expr) : Wire.Program :=
  { composites := [], constrained := [],
    globals := [{ name := "g", ty := .int, init := some (.int 0), source := at_ 0 }],
    procedures := [entry "main" 1 [check "a" (.bool false) 2],
      { name := "ext", inputs := [], outputs := [], throws := none, requires := [],
        entry := false, source := at_ 10, ensures := [post cond], body := none }] }

/-- info: 2: assertion does not hold -/
#guard_msgs in
#eval run (extP (.eq (.var "g") (add (.old (.var "g")) (.int 1))))

/-- info: 2: assertion does not hold -/
#guard_msgs in
#eval run (extP (.eq (.var "g") (.old (.var "g"))))

/-! ## Guarded reads

An `assert`, an `assume` or a postcondition `c ==> e` or `ite c e true` runs `e` only where `c`
holds, so an element read in `e` that is out of range where `c` does not hold is not run. -/

/-- An entry procedure that makes an `int` array of length 1 and calls `p` on it and `i`. -/
meta def mainShort (i : Int) : Wire.Procedure := entry "main" 1
  [.init "a" (.array .int) none (at_ 2), .newArray "a" .int (.int 1) (at_ 2),
   .call [] "p" [.var "a", .int i] (at_ 3)]

/-- `i < 1 ==> old(a[i]) == a[i]`, as an `ite` when `imp` is false. -/
meta def guarded (imp : Bool) : Wire.Expr :=
  let g := .op "Int.Lt" [.var "i", .int 1]
  let e := .eq (.old (.elem (.var "a") (.var "i"))) (.elem (.var "a") (.var "i"))
  if imp then .op "Bool.Implies" [g, e] else .ite g e (.bool true)

/-- `p(a : int[], i : int)`, which sets `a[0]` to 7 at the position 11 and then runs `cmds`,
with the postconditions `posts`. -/
meta def setsA0 (cmds : List Cmd) (posts : List Wire.Postcondition := []) : Wire.Procedure :=
  { callee [⟨"a", .array .int⟩, ⟨"i", .int⟩]
      (.writeElem (.var "a") (.int 0) (.int 7) .int (at_ 11) :: cmds) with ensures := posts }

-- `i` is 5: the guard does not hold, and `a[5]` is not read.
/-- info: all checks hold -/
#guard_msgs in
#eval run (nodeP [mainShort 5, callee [⟨"a", .array .int⟩, ⟨"i", .int⟩]
  [check "a" (guarded false) 11, check "b" (guarded true) 12]])

-- `i` is 0: the guard holds, and `a[0]` is 7, not its entry value 0; the checks at 12 and 13
-- fail.
/--
info: 12: assertion does not hold
13: assertion does not hold
-/
#guard_msgs in
#eval run (nodeP [mainShort 0, setsA0 [check "a" (guarded false) 12, check "b" (guarded true) 13]])

-- An `assume` whose guard does not hold; the run goes on to the check at 12.
/-- info: 12: assertion does not hold -/
#guard_msgs in
#eval run (nodeP [mainShort 5, callee [⟨"a", .array .int⟩, ⟨"i", .int⟩]
  [.assume "a" (guarded true) (at_ 11), check "b" (.bool false) 12]])

-- Postconditions: they hold for `i` 5, where the guard does not hold, and fail for `i` 0.
/-- info: all checks hold -/
#guard_msgs in
#eval run (nodeP [mainShort 5, setsA0 [] [post (guarded false), post (guarded true)]])

/-- info: 9: postcondition does not hold -/
#guard_msgs in
#eval run (nodeP [mainShort 0, setsA0 [] [post (guarded false)]])

/-- info: 9: postcondition does not hold -/
#guard_msgs in
#eval run (nodeP [mainShort 0, setsA0 [] [post (guarded true)]])

/-! The guard of `c && e`, of `c || e` and of `!(c && e)` splits the same way: `e` runs only
where `c` holds, where `c` does not hold, and where `c` holds. -/

/-- `old(a[i]) == a[i]`, which reads `a[i]` at entry and now. -/
meta def sameA : Wire.Expr := .eq (.old (.elem (.var "a") (.var "i"))) (.elem (.var "a") (.var "i"))

/-- `i < 1 && old(a[i]) == a[i]`, `1 <= i || old(a[i]) == a[i]` and
`!(i < 1 && !(old(a[i]) == a[i]))`. -/
meta def andG : Wire.Expr := .op "Bool.And" [.op "Int.Lt" [.var "i", .int 1], sameA]
meta def orG : Wire.Expr := .op "Bool.Or" [.op "Int.Le" [.int 1, .var "i"], sameA]
meta def notAndG : Wire.Expr :=
  .op "Bool.Not" [.op "Bool.And" [.op "Int.Lt" [.var "i", .int 1], .op "Bool.Not" [sameA]]]

-- `i` is 5: `a[5]` is not read; the conjunction does not hold, the two others hold.
/-- info: 11: assertion does not hold -/
#guard_msgs in
#eval run (nodeP [mainShort 5, callee [⟨"a", .array .int⟩, ⟨"i", .int⟩]
  [check "a" andG 11, check "b" orG 12, check "c" notAndG 13]])

-- `i` is 0: `a[0]` is 7, not its entry value 0, and none holds.
/--
info: 12: assertion does not hold
13: assertion does not hold
14: assertion does not hold
-/
#guard_msgs in
#eval run (nodeP [mainShort 0, setsA0 [check "a" andG 12, check "b" orG 13, check "c" notAndG 14]])

/-! A guarded annotation splits its block (`stampBody`); the handler that covers the block covers
the blocks split off it, so an exception thrown after the annotation is caught: the check in the
handler fails, and no exception escapes. -/

/-- `p(a : int[], i : int)`, whose block `b0`, covered by a handler of `Exn` with the target `h`,
checks `i < 1 ==> old(a[i]) == a[i]` as an `ite` and then throws; `h` asserts `false`. -/
meta def throwsAfterGuard : Wire.Procedure :=
  let h : Wire.Handler :=
    { covered := ["b0"], catchType := some "Exn", binder := "e", target := "h", source := at_ 10 }
  { (callee [⟨"a", .array .int⟩, ⟨"i", .int⟩] []) with
    body := some { entry := "b0", handlers := [h], blocks := [
        blk "b0" [.init "e" (.named "Exn") none (at_ 11), .init "x" (.named "Exn") none (at_ 12),
          .new "x" "Exn" (at_ 12), check "a" (guarded false) 13, .throw (.var "x") none (at_ 15)]
          (.finish (at_ 16)),
        blk "h" [check "b" (.bool false) 17] (.finish (at_ 18))] } }

/-- info: 17: assertion does not hold -/
#guard_msgs in
#eval run { nodeP [mainShort 5, throwsAfterGuard] with
  composites := [{ name := "Node", extending := [], fields := [{ name := "v", ty := .int }] },
    { name := "Exn", extending := [], fields := [] }] }

end Cortex.TimeBindersTest
