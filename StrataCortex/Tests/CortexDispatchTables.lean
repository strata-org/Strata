/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataCortex.Implementation.Pipeline
meta import StrataCortex.Implementation.Interpret
meta import StrataCortex.Tests.Util.TestCortex

/-!
# Dispatch tables

A composite's dispatch table (`selects`) names the procedure that a virtual call runs on the composite's objects, in
place of the receiver's same-named procedure. The program below is Java's package-private overriding (JVMS 5.4.5):
`B.m` and `B2.m` are declared in another package than `A.m`, so a call of `A.m` runs `A.m` on a `B` and on a `B2`,
while `B1.m` overrides `A.m`, `C.m` overrides `B1.m`, and `B2.m` overrides `B.m`. `D` and `E` have no table: a `D`
runs its `m` by name, while an `E` is a `B1`, whose entry comes first.
-/

open Strata Cortex.Wire
open Cortex.TestCortex (at_ blk interpret)

namespace Cortex.DispatchTablesTest

/-- A method of `cls` returning `v`. -/
meta def method (name cls : String) (v : Int) (src : Nat) : Wire.Procedure :=
  { name, inputs := [{ name := "this", ty := .named cls }], outputs := [{ name := "r", ty := .int }], throws := none,
    requires := [], entry := false, source := at_ src,
    body := some { entry := "b0", handlers := [], blocks := [blk "b0" [.set "r" (some (.int v)) (at_ src)] (.finish (at_ src))] } }

/-- `cls`'s `callM`, which returns what its virtual call of `cls`'s `m` does. -/
meta def callM (cls : String) (src : Nat) : Wire.Procedure :=
  { name := s!"{cls}$callM", inputs := [{ name := "this", ty := .named cls }], outputs := [{ name := "r", ty := .int }],
    throws := none, requires := [], entry := false, source := at_ src,
    body := some { entry := "b0", handlers := [], blocks := [
      blk "b0" [.virtualCall ["r"] cls "m" [.var "this"] (at_ src)] (.finish (at_ src))] } }

/-- `new cls`, then `owner`'s `callM` on it, which must return `v`. -/
meta def calls (cls owner : String) (v : Int) (src : Nat) : List Cmd :=
  [.init s!"o{src}" (.named cls) none (at_ src), .new s!"o{src}" cls (at_ src),
   .init s!"r{src}" .int none (at_ src), .call [s!"r{src}"] s!"{owner}$callM" [.var s!"o{src}"] (at_ src),
   .assert s!"a{src}" (.eq (.var s!"r{src}") (.int v)) none (at_ src)]

meta def program : Wire.Program :=
  { composites := [
      { name := "A", extending := [], fields := [] },
      { name := "B", extending := ["A"], fields := [],
        selects := [{ called := "A$m", target := "A$m" }, { called := "B$m", target := "B$m" }] },
      { name := "B2", extending := ["B"], fields := [],
        selects := [{ called := "A$m", target := "A$m" }, { called := "B$m", target := "B2$m" }] },
      { name := "B1", extending := ["A"], fields := [], selects := [{ called := "A$m", target := "B1$m" }] },
      { name := "C", extending := ["B1"], fields := [], selects := [{ called := "A$m", target := "C$m" }] },
      { name := "D", extending := ["A"], fields := [] },
      { name := "E", extending := ["B1"], fields := [] }],
    constrained := [],
    procedures := [
      method "A$m" "A" 1 1, callM "A" 2, method "B$m" "B" 2 3, callM "B" 4, method "B2$m" "B2" 22 5,
      method "B1$m" "B1" 11 6, method "C$m" "C" 33 7, method "D$m" "D" 4 8, method "E$m" "E" 55 9,
      { name := "run", inputs := [], outputs := [], throws := none, requires := [], entry := true, source := at_ 10,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" (calls "B" "A" 1 11 ++ calls "B2" "A" 1 12 ++ calls "B2" "B" 22 13 ++ calls "B1" "A" 11 14 ++
            calls "C" "A" 33 15 ++ calls "D" "A" 4 16 ++ calls "E" "A" 11 17) (.finish (at_ 18))] } }] }

-- Every check holds. Without the tables, a `B`, a `B2` and an `E` run their own `m` for a call of `A.m`.
/--
info: 11: assertion does not hold
12: assertion does not hold
17: assertion does not hold
-/
#guard_msgs in
#eval do
  interpret program
  interpret { program with composites := program.composites.map fun (c : Wire.Composite) => { c with selects := [] } }

-- What a call of `A.m` may run, as dispatch tries it: the tables' entries, those of composites with more ancestors
-- first (`B2` before `C`, as declared), then `D.m`; not `E.m`, as an `E` is a tabled `B1`. The semantics'
-- `dispatch` takes the first that an object is one of.
#guard match Cortex.wireToCortex program with
  | .ok m => m.dispatchTargets "A" "m" == [("B2", "A$m"), ("C", "C$m"), ("B", "A$m"), ("B1", "B1$m"), ("D", "D$m")] &&
      m.dispatch "A" "m" (.tcons "E" []) == "B1$m" && m.dispatch "A" "m" (.tcons "D" []) == "D$m" &&
      m.dispatch "A" "m" (.tcons "A" []) == "A$m"
  | .error _ => false

-- Lowering tests only the entries before the last ones that run the owner's procedure, which the default runs: a call
-- of `B.m` tests for a `B2` alone.
#guard match Cortex.wireToCortex program >>= Cortex.LowerDispatch.run with
  | .ok m => ((m.findProcedure? "B$callM").bind (·.body)).any fun b =>
      (b.cfg.blocks.filter fun (l, _) => (l.splitOn "$dispatch_test").length > 1).length == 1
  | .error _ => false

/-- What `wireToCortex` says of `program` with `selects` as `C`'s table. -/
meta def withTableOfC (selects : List Wire.Select) : String :=
  match Cortex.wireToCortex { program with composites := program.composites.map fun (c : Wire.Composite) =>
      if c.name == "C" then { c with selects := selects } else c } with
  | .ok _ => "accepted"
  | .error e => e

-- A table has one entry for a call.
/-- info: "duplicate dispatch table entry of composite 'C' for 'A$m'" -/
#guard_msgs in
#eval withTableOfC [{ called := "A$m", target := "C$m" }, { called := "A$m", target := "C$m" }]

-- An entry names procedures of the program, and the one it runs takes and returns as many values as the call.
/-- info: "composite 'C': dispatch table entry for unknown procedure 'Nope$m'" -/
#guard_msgs in
#eval withTableOfC [{ called := "Nope$m", target := "C$m" }]

/-- info: "composite 'C': dispatch table entry for 'A$m' runs unknown procedure 'Nope$m'" -/
#guard_msgs in
#eval withTableOfC [{ called := "A$m", target := "Nope$m" }]

/-- info: "composite 'C': 'run' takes or returns another number of values than 'A$m'" -/
#guard_msgs in
#eval withTableOfC [{ called := "A$m", target := "run" }]

end Cortex.DispatchTablesTest
