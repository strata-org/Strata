/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Cortex.ToCore
import StrataDDM.Integration.Lean.HashCommands
meta import StrataTest.Languages.Core.Tests.TestUtil

/-! # Axioms attached to function blocks

Axioms attach to function blocks only: a function, or a `rec` function block, a function outside
any block being its own block, never a single member of a `rec` block nor a procedure or a
procedure block. An attached axiom is a program axiom (`Decl.ax`) declared after its block, whose
metadata name the block (`Core.Decl.blockAxiomField`, read by `Decl.attachedBlock?`): a function
by its name, a `rec` function block by its first function's name. Like any axiom it holds for the
declarations after it only, so no member of the block assumes it. The attachment is a proof
hint, which nothing prunes by yet.

* As a program axiom placed after `keeper`, `pulse` proves both assertions, also when the axiom
  is attached to the block of `keeper`.
* The type checker rejects an axiom attached to a procedure, to a name that no function has, to
  a member of a `rec` function block other than its first, and to a block declared after the
  axiom. It accepts one attached to a `rec` function block by its first function's name.
* The lowering of Cortex to Core gives a function's axioms as program axioms attached to the
  function, and the function keeps no axiom of its own. -/

meta section

namespace Strata.AttachedAxiomsTest

def placedPgm : StrataDDM.Program :=
#strata
program Core;
const pulse : bool;
const keeper : bool;
axiom [k]: pulse;
procedure Observe() {
  assert [signal]: pulse;
};
procedure Uses() {
  assume [kept]: keeper;
  assert [signalWithKeeper]: pulse;
};
#end

/-- A `rec` function block of `even` and `odd`, and the axiom `k` after it. -/
def recBlockPgm : StrataDDM.Program :=
#strata
program Core;
const pulse : bool;
rec function even(n : int) : bool decreases n
{ if int.le(n, 0) then true else odd(int.sub(n, 1)) }
function odd(n : int) : bool decreases n
{ if int.le(n, 0) then false else even(int.sub(n, 1)) };
axiom [k]: pulse;
procedure Observe() {
  assert [signal]: pulse;
};
#end

/-- The axiom `k` declared before the function `keeper`. -/
def latePgm : StrataDDM.Program :=
#strata
program Core;
const pulse : bool;
axiom [k]: pulse;
const keeper : bool;
procedure Observe() {
  assert [signal]: pulse;
};
#end

/-- The verdicts of `p`'s obligations, one per line. -/
private def verdicts (p : _root_.Core.Program) : IO Unit :=
  _root_.Core.TestUtil.printVerifyVerdicts p

/-- `src`, type checked. -/
private def checked (src : StrataDDM.Program) : IO _root_.Core.Program := do
  let .ok p := _root_.Core.typeCheck .quiet (_root_.Core.TestUtil.translate src)
    | throw (IO.userError "type checking failed")
  return p

/-- `src`, type checked, with its axiom `k` attached to the block of `keeper`. -/
private def attachedToBlock (src : StrataDDM.Program) : IO _root_.Core.Program := do
  let p ← checked src
  return { decls := p.decls.map fun (d : _root_.Core.Decl) => match d with
    | .ax a md => .ax a (md.pushElem _root_.Core.Decl.blockAxiomField (.msg "keeper"))
    | d => d }

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: signal
Property: assert
Result: ✅ pass

Obligation: signalWithKeeper
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify placedPgm

/--
info: attached to the block of keeper: [(some keeper)]
signal ✅ pass
signalWithKeeper ✅ pass
-/
#guard_msgs in
#eval show IO Unit from do
  let p ← attachedToBlock placedPgm
  IO.println s!"attached to the block of keeper: {p.decls.filterMap fun d =>
    if d.kind == .ax then some d.attachedBlock? else none}"
  verdicts p

/-- `src`, type checked, with its axiom `k` attached to `n`, type checked again. -/
private def attachTo (src : StrataDDM.Program) (n : String) : IO Unit := do
  let p ← checked src
  let p : _root_.Core.Program := { decls := p.decls.map fun (d : _root_.Core.Decl) => match d with
    | .ax a md => .ax a (md.pushElem _root_.Core.Decl.blockAxiomField (.msg n))
    | d => d }
  match _root_.Core.typeCheck .quiet p with
  | .ok _ => IO.println s!"{n}: accepted"
  | .error e => IO.println s!"{n}: {e.message}"

/--
info: Observe: Axiom 'k' is attached to procedure 'Observe': axioms are attached to function blocks only.
nothere: Axiom 'k' is attached to 'nothere', which names no function of the program: axioms are attached to function blocks only.
even: accepted
odd: Axiom 'k' is attached to 'odd', a member of the `rec` function block of 'even' other than its first: an axiom is attached to a `rec` function block by the name of its first function, 'even'.
keeper: Axiom 'k' is attached to the function block of 'keeper', which is declared after it: an attached axiom is declared after its block.
-/
#guard_msgs in
#eval show IO Unit from do
  attachTo placedPgm "Observe"
  attachTo placedPgm "nothere"
  attachTo recBlockPgm "even"
  attachTo recBlockPgm "odd"
  attachTo latePgm "keeper"

/-- A Cortex function `k` with a body and the axiom `k`. -/
private def cortexFunc : Lambda.LFunc _root_.Core.CoreLParams :=
  { name := ⟨"k", ()⟩, inputs := [], output := .bool,
    body := some (.const _root_.Core.coreLoc (.boolConst true)),
    axioms := [.op _root_.Core.coreLoc ⟨"k", ()⟩ none] }

-- The lowering of Cortex gives `k`'s axiom as a program axiom attached to `k`, which keeps no
-- axiom of its own.
/-- info: [(k, (0, none)), (k_axiom_0, (0, (some k)))] -/
#guard_msgs in
#eval show IO Unit from do
  match Cortex.ToCore.programToCore (.ordered { decls := [.function cortexFunc] }) with
  | .ok p => IO.println (p.decls.map fun d =>
      (d.name.name, (d.funcs.map (·.axioms.length)).sum, d.attachedBlock?))
  | .error e => IO.println s!"error: {e}"

end Strata.AttachedAxiomsTest
