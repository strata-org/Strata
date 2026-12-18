/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import StrataDDM.Integration.Lean
meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Transform.ContractElim
meta import Strata.Languages.Core.Verifier
import Strata.Transform.ContractElimCorrect

/-! # Tests for contract elimination

Contract elimination's output on small programs, verification of its output, and the axioms
its correctness theorems rest on. -/

meta section

open Core Strata
open Core.ContractElim

private def translate (t : StrataDDM.SourcedProgram) : Core.Program :=
  (TransM.run Inhabited.default (translateProgram t)).fst

private def showElim (t : StrataDDM.SourcedProgram) : IO Unit :=
  IO.println (toString (contractElim (translate t)))

/-- No procedure of the output has a contract, and the output makes the calls the input makes,
    plus one call to each implementation. -/
private def contractsGone (p : Program) : Bool :=
  let q := contractElim p
  let procs (r : Program) := r.decls.filterMap fun | .proc q _ => some q | _ => none
  let calls (r : Program) := ((procs r).flatMap (·.calledProcedureNames)).filter
    (fun n => !n.startsWith (chosenPrefix p))
  (procs q).all (fun q => q.spec.preconditions.isEmpty && q.spec.postconditions.isEmpty) &&
    (calls q).mergeSort (· ≤ ·) == (calls p).mergeSort (· ≤ ·)

/-! ## In-out parameters, `old` and a body -/

def inoutPgm :=
#strata
program Core;
procedure P(inout x : int, out y : int)
spec {
  requires int.gt(x, 0);
  ensures (y == old x);
}
{
  y := x;
};
procedure Q(inout a : int, out b : int) {
  call P(inout a, out b);
};
#end

/--
info: program Core;

procedure $__impl_P (inout x : int, out y : int)
{
  assume [P_requires_0]: int.gt(x, 0);
  $__impl_body_P: {
    y := x;
  }
  assert [P_ensures_1]: y == old x;
  assume [P_ensures_1]: y == old x;
};
procedure P (inout x : int, out y : int)
{
  assert [P_requires_0]: int.gt(x, 0);
  assume [P_requires_0]: int.gt(x, 0);
  call $__impl_P(inout x, out y);
  assume [P_ensures_1]: y == old x;
};
procedure Q (inout a : int, out b : int)
{
  call P(inout a, out b);
};
-/
#guard_msgs in
#eval showElim inoutPgm

#guard contractsGone (translate inoutPgm)

-- Contract elimination marks the procedures with their contract in their bodies for inlining,
-- and nothing else: here `P` and not `$__impl_P`. The input, written in concrete syntax,
-- carries no mark.
private def marked (p : Program) : List String :=
  p.decls.filterMap fun
    | .proc q md => if isMarkedInline md then some q.header.name.name else none
    | _ => none

#guard marked (translate inoutPgm) = []

-- A mark a producer sets on a procedure is a request to inline it, and is kept.
private def markAll (p : Program) : Program :=
  { p with decls := p.decls.map fun
      | .proc q md => .proc q (md.pushElem inlineField (.switch Bool.true))
      | d => d }

-- Every procedure of the input keeps its mark, and no implementation gets one.
#guard marked (contractElim (markAll (translate inoutPgm))) =
  (translate inoutPgm).decls.filterMap fun
    | .proc q _ => some q.header.name.name
    | _ => none

-- A mark the input sets to `false` does not hide contract elimination's own mark.
private def unmarkAll (p : Program) : Program :=
  { p with decls := p.decls.map fun
      | .proc q md => .proc q (md.pushElem inlineField (.switch Bool.false))
      | d => d }

#guard marked (contractElim (unmarkAll (translate inoutPgm))) =
  marked (contractElim (translate inoutPgm))
#guard marked (contractElim (translate inoutPgm)) =
  (translate inoutPgm).decls.filterMap fun
    | .proc q _ => if (splitProc (chosenPrefix (translate inoutPgm)) q).isSome then
        some q.header.name.name else none
    | _ => none

-- The hypotheses of the correctness theorems hold for this program (`sourcePre_of_check`).
#guard sourcePreCheck (translate inoutPgm)

/-! ## Returns

A body runs as a block labeled `""`, so `exit ""`, which the surface syntax has no way to write,
returns from the procedure. In the implementation it exits the body's block, so the
postconditions are checked after it. -/

/-- `inoutPgm` with `P`'s body ending in a return. -/
def retPgm : Program :=
  let p := translate inoutPgm
  { p with decls := p.decls.map fun
    | .proc q md =>
      if q.header.name.name == "P" then
        .proc { q with body := match q.body with
          | .structured ss o => .structured (ss ++ [.exit "" #[]]) o
          | b => b } md
      else .proc q md
    | d => d }

/--
info: program Core;

procedure $__impl_P (inout x : int, out y : int)
{
  assume [P_requires_0]: int.gt(x, 0);
  $__impl_body_P: {
    y := x;
    exit $__impl_body_P;
  }
  assert [P_ensures_1]: y == old x;
  assume [P_ensures_1]: y == old x;
};
procedure P (inout x : int, out y : int)
{
  assert [P_requires_0]: int.gt(x, 0);
  assume [P_requires_0]: int.gt(x, 0);
  call $__impl_P(inout x, out y);
  assume [P_ensures_1]: y == old x;
};
procedure Q (inout a : int, out b : int)
{
  call P(inout a, out b);
};
-/
#guard_msgs in
#eval IO.println (toString (contractElim retPgm))

/-! ## Free clauses, an abstract callee, outputs before in-out parameters -/

def freePgm :=
#strata
program Core;
procedure f(out y : bool, inout j : bool, k : bool, x : bool)
spec {
  free requires (x == k);
  requires (x == j);
  ensures (y == x);
  free ensures (y == k);
};
procedure h(inout j : bool, k : bool) {
  var b : bool;
  call f(out b, inout j, k, k);
};
#end

/--
info: program Core;

procedure $__impl_f (out y : bool, inout j : bool, k : bool, x : bool)
;
procedure f (out y : bool, inout j : bool, k : bool, x : bool)
{
  assume [f_requires_0]: x == k;
  assert [f_requires_1]: x == j;
  assume [f_requires_1]: x == j;
  call $__impl_f(out y, inout j, k, x);
  assume [f_ensures_2]: y == x;
  assume [f_ensures_3]: y == k;
};
procedure h (inout j : bool, k : bool)
{
  var b : bool;
  call f(out b, inout j, k, k);
};
-/
#guard_msgs in
#eval showElim freePgm

#guard contractsGone (translate freePgm)

/-! ## Free clauses of a procedure with a body

The implementation assumes every precondition and asserts only the non-free postconditions; the
procedure asserts only the non-free preconditions and assumes every postcondition. -/

def freeBodyPgm :=
#strata
program Core;
procedure F(x : int, out y : int)
spec {
  free requires int.ge(x, 0);
  ensures (y == x);
  free ensures int.ge(y, x);
}
{
  y := x;
};
#end

/--
info: program Core;

procedure $__impl_F (x : int, out y : int)
{
  assume [F_requires_0]: int.ge(x, 0);
  $__impl_body_F: {
    y := x;
  }
  assert [F_ensures_1]: y == x;
  assume [F_ensures_1]: y == x;
  assume [F_ensures_2]: int.ge(y, x);
};
procedure F (x : int, out y : int)
{
  assume [F_requires_0]: int.ge(x, 0);
  call $__impl_F(x, out y);
  assume [F_ensures_1]: y == x;
  assume [F_ensures_2]: int.ge(y, x);
};
-/
#guard_msgs in
#eval showElim freeBodyPgm

/-! ## Recursion and a polymorphic procedure -/

def recPgm :=
#strata
program Core;
procedure R(n : int, out r : int)
spec {
  requires int.ge(n, 0);
  ensures int.ge(r, 0);
}
{
  if (n == 0) {
    r := 0;
  } else {
    call R(int.sub(n, 1), out r);
  }
};
#end

/--
info: program Core;

rec procedure $__impl_R (n : int, out r : int)
{
  assume [R_requires_0]: int.ge(n, 0);
  $__impl_body_R: {
    if (n == 0) {
      r := 0;
    } else {
      call R(int.sub(n, 1), out r);
    }
  }
  assert [R_ensures_1]: int.ge(r, 0);
  assume [R_ensures_1]: int.ge(r, 0);
}
procedure R (n : int, out r : int)
{
  assert [R_requires_0]: int.ge(n, 0);
  assume [R_requires_0]: int.ge(n, 0);
  call $__impl_R(n, out r);
  assume [R_ensures_1]: int.ge(r, 0);
};
-/
#guard_msgs in
#eval showElim recPgm

#guard contractsGone (translate recPgm)
#guard sourcePreCheck (translate recPgm)

-- The output of a self-recursive procedure type-checks: the implementation, which calls the
-- procedure declared after it, and the procedure are in one procedure block.
/-- info: ok -/
#guard_msgs in
#eval show IO Unit from do
  match ← (Core.runTransforms (contractElim (translate recPgm)) Core.transformPrefix).toBaseIO with
  | .error e => IO.println s!"error: {e}"
  | .ok _ => IO.println "ok"

def mutRecPgm :=
#strata
program Core;
rec procedure Ev(n : int, out r : bool)
spec {
  requires int.ge(n, 0);
}
{
  if (n == 0) {
    r := true;
  } else {
    call Od(int.sub(n, 1), out r);
  }
}
procedure Od(n : int, out r : bool)
spec {
  requires int.ge(n, 0);
}
{
  if (n == 0) {
    r := false;
  } else {
    call Ev(int.sub(n, 1), out r);
  }
};
#end

-- Procedures already in a block keep its tag: the four procedures of the output stay in it, one
-- after another, and the output type-checks.
/-- info: ok -/
#guard_msgs in
#eval show IO Unit from do
  match ← (Core.runTransforms (contractElim (translate mutRecPgm)) Core.transformPrefix).toBaseIO with
  | .error e => IO.println s!"error: {e}"
  | .ok _ => IO.println "ok"

def polyPgm :=
#strata
program Core;
procedure idp<a>(x : a, out r : a)
spec {
  ensures (r == x);
};
procedure Caller(out ai : int) {
  call idp(7, out ai);
};
#end

/--
info: program Core;

procedure $__impl_idp<a> (x : a, out r : a)
;
procedure idp<a> (x : a, out r : a)
{
  call $__impl_idp(x, out r);
  assume [idp_ensures_0]: r == x;
};
procedure Caller (out ai : int)
{
  call idp(7, out ai);
};
-/
#guard_msgs in
#eval showElim polyPgm

#guard contractsGone (translate polyPgm)

-- A polymorphic procedure the transform splits is outside the hypotheses: the check rejects it.
#guard !sourcePreCheck (translate polyPgm)

def polyKeptPgm :=
#strata
program Core;
procedure idk<a>(x : a, out r : a)
{
  r := x;
};
procedure inc(x : int, out y : int)
spec {
  requires int.ge(x, 0);
}
{
  call idk(x, out y);
};
#end

-- A polymorphic procedure without a contract is kept, so it is within the hypotheses.
#guard sourcePreCheck (translate polyKeptPgm)

/-! ## Fresh names

A program that already has names under `$__impl_` gets its implementations under `$__impl__`. -/

def takenPgm :=
#strata
program Core;
procedure $__impl_g(out r : int) {
  r := 0;
};
procedure g(out r : int)
spec {
  ensures int.ge(r, 0);
}
{
  call $__impl_g(out r);
};
#end

/-- info: "$__impl__" -/
#guard_msgs in
#eval chosenPrefix (translate takenPgm)

/--
info: program Core;

procedure $__impl_g (out r : int)
{
  r := 0;
};
procedure $__impl___g (out r : int)
{
  $__impl___body_g: {
    call $__impl_g(out r);
  }
  assert [g_ensures_0]: int.ge(r, 0);
  assume [g_ensures_0]: int.ge(r, 0);
};
procedure g (out r : int)
{
  call $__impl___g(out r);
  assume [g_ensures_0]: int.ge(r, 0);
};
-/
#guard_msgs in
#eval showElim takenPgm

/-! ## Procedures kept with their contracts

A procedure with a control-flow graph body, or whose in-out parameters appear in different orders
among its inputs and its outputs, is kept as it is, contract included: the output's declarations
are the input's. -/

/-- Whether the output of contract elimination on `p` keeps the contract of the procedure `n`. -/
private def keepsContract (p : Program) (n : String) : Bool :=
  (contractElim p).decls.any fun
    | .proc q _ => q.header.name.name == n && !q.spec.preconditions.isEmpty
    | _ => false

/-- `inoutPgm` with `P`'s body made a control-flow graph. -/
def cfgPgm : Program :=
  let p := translate inoutPgm
  { p with decls := p.decls.map fun
    | .proc q md =>
      if q.header.name.name == "P" then .proc { q with body := .cfg ⟨"e", []⟩ false } md
      else .proc q md
    | d => d }

#guard keepsContract cfgPgm "P"

-- The program is kept exactly: `P` keeps its contract and its body, and `Q` has none.
#guard (contractElim cfgPgm).decls = cfgPgm.decls

def swapPgm :=
#strata
program Core;
procedure S(inout a : int, inout b : int)
spec {
  requires int.gt(a, b);
}
{
  a := b;
};
#end

/-- `swapPgm` with `S`'s outputs listed in the other order than its inputs. -/
def swapOrderPgm : Program :=
  let p := translate swapPgm
  { p with decls := p.decls.map fun
    | .proc q md =>
      .proc { q with header := { q.header with outputs := q.header.outputs.reverse } } md
    | d => d }

#guard !keepsContract (translate swapPgm) "S"
#guard keepsContract swapOrderPgm "S"

-- The program is kept exactly.
#guard (contractElim swapOrderPgm).decls = swapOrderPgm.decls

/-! ## Verifying the output

Verifying an implementation checks its procedure's contract, and a caller, with the procedures
it calls inlined, checks their preconditions and relies on their postconditions. A caller that
meets its callee's precondition verifies; one that violates it does not. The procedures with
their contracts moved into their bodies are inlined, not verified on their own. -/

/-- The verdicts of the implementations and the procedures without a contract of the output of
    contract elimination on `t`, with the other procedures inlined. -/
private def verifyElim (t : StrataDDM.SourcedProgram) : IO Unit := do
  let p := translate t
  let pfx := chosenPrefix p
  let withContract := p.decls.filterMap fun
    | .proc q _ =>
      if q.spec.preconditions.isEmpty && q.spec.postconditions.isEmpty then none
      else some q.header.name.name
    | _ => none
  let toVerify := p.decls.filterMap fun
    | .proc q _ => some (if withContract.contains q.header.name.name then
        implName pfx q.header.name.name else q.header.name.name)
    | _ => none
  match ← (Core.runTransforms (contractElim p) (Core.transformPrefix ++
      [Core.passInlineMatching withContract])).toBaseIO with
  | .error e => IO.println s!"error: {e}"
  | .ok (q, _) =>
    match ← (Core.verifyProgram q
        (options := { Core.VerifyOptions.quiet with proceduresToVerify := some toVerify })).toBaseIO with
    | .error e => IO.println s!"error: {e}"
    | .ok r => IO.println (toString r)

def okCallPgm :=
#strata
program Core;
procedure Inc(x : int, out y : int)
spec {
  requires int.ge(x, 0);
  ensures int.gt(y, x);
}
{
  y := int.add(x, 1);
};
procedure Caller(out r : int) {
  call Inc(3, out r);
  assert [r_pos]: int.gt(r, 0);
};
#end

/--
info:
Obligation: Inc_ensures_1
Property: assert
Result: ✅ pass

Obligation: $__inline1_Inc_requires_0
Property: assert
Result: ✅ pass

Obligation: r_pos
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval verifyElim okCallPgm

def badCallPgm :=
#strata
program Core;
procedure Inc(x : int, out y : int)
spec {
  requires int.ge(x, 0);
  ensures int.gt(y, x);
}
{
  y := int.add(x, 1);
};
procedure Caller(out r : int) {
  call Inc(int.sub(0, 3), out r);
};
#end

/--
info:

Obligation $__inline1_Inc_requires_0: failed!

Result obtained during evaluation.

Obligation: Inc_ensures_1
Property: assert
Result: ✅ pass

Obligation: $__inline1_Inc_requires_0
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval verifyElim badCallPgm

end

/-! ## The axioms of the correctness theorems -/

/-- info: 'Core.ContractElim.contractElim_cmd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.ContractElim.contractElim_cmd

/-- info: 'Core.ContractElim.contractElim_stmts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.ContractElim.contractElim_stmts

/-- info: 'Core.ContractElim.contractElim_stmts_prefix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.ContractElim.contractElim_stmts_prefix

/-- info: 'Core.ContractElim.contractElim_assertionValid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.ContractElim.contractElim_assertionValid

/-- info: 'Core.ContractElim.contractElim_assertionsValid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.ContractElim.contractElim_assertionsValid

/-- info: 'Core.ContractElim.sourcePre_of_check' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.ContractElim.sourcePre_of_check
