/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import StrataDDM.Integration.Lean
meta import StrataDDM.Util.Format
meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Languages.Core.ProgramType
meta import Strata.Transform.CoreTransform
meta import Strata.Transform.CallElim
meta import Strata.Transform.CallElimPhase
meta import Strata.Languages.Core.Counterexample.BackLinkCallElimOrigin
meta import Strata.Languages.Core.Counterexample.BackLinkCallElim

/-! # callElim origin extractor: fresh-name agreement with the pass

The extractor `Core.CallElim.callElimOrigin'`, run from the same initial
`CoreTransformState` as the call-elimination pass `Core.CallElim.callElim'`, records
per call site exactly the fresh names the pass generates, in the same order. The tests
compare, on three programs (two calls in one procedure, an `inout` parameter read
through `old` in a postcondition, and calls in both branches of an `if`):

  * `passGeneratedNames p`: the names the pass generates, in generation order;
  * `extractorFreshNames p`: the concatenation of every `CallOrigin.freshNames` the
    extractor records, in traversal order.

The phase itself (`callElimPipelinePhase`) runs the pass without name avoidance when call
elimination's prefixes are free; its generated temporaries carry those prefixes, so avoiding the
program's names changes none of them when no program name has the prefixes. The tests also
compare the phase's names with the extractor's with the prefixes free and with them recorded as
used.

The axioms of the extractor are checked in `CounterexampleCallElimOriginAxioms.lean`,
since `#print axioms` cannot appear in a `module` file.
-/

meta section

open Core
open Core.Transform
open Core.CallElim
open Strata

namespace Strata.CallElimOriginTest

/-- Translate a parsed `#strata` program to `Core.Program`. -/
def translate (t : StrataDDM.SourcedProgram) : Core.Program :=
  (TransM.run Inhabited.default (translateProgram t)).fst

/-- The real forward pass's total fresh-name output, as name strings in
    generation order (oldest first). Runs `callElim'` from the empty initial
    `CoreTransformState` and reads the final generator log. -/
def passGeneratedNames (p : Core.Program) : List String :=
  let (_, finalState) := runWith p callElim' CoreTransformState.emp
  finalState.genState.generated.reverse.map (·.name)

/-- The extractor's recorded fresh names, as name strings in traversal order
    (each site oldest-first). Runs `callElimOrigin'` from the same empty initial
    `CoreTransformState`. An extractor error yields `["<extractor-error>"]`, which
    matches no list of generated names. -/
def extractorFreshNames (p : Core.Program) : List String :=
  match (runWith p callElimOrigin' CoreTransformState.emp).1 with
  | .ok origins => (origins.flatMap (·.freshNames)).map (·.name)
  | .error _ => ["<extractor-error>"]

/-- Number of `.call` sites the extractor records (`0` on an extractor error). -/
def extractorCallCount (p : Core.Program) : Nat :=
  match (runWith p callElimOrigin' CoreTransformState.emp).1 with
  | .ok origins => origins.length
  | .error _ => 0

---------------------------------------------------------------------
/-! ## Representative programs -/

/-- Multiple monomorphic calls in one procedure (two calls to `Double`),
    exercising sequential fresh-name generation across sites. -/
def MultiCallSrc :=
#strata
program Core;

procedure Double(n : int, out result : int)
spec {
  ensures [double_correct]: (result == int.mul(n, 2));
}
{
  result := int.add(n, n);
};

procedure TestProc(x : int, out output : int)
spec {
  ensures [testProc_result]: (output == int.mul(x, 4));
}
{
  call Double(x, out output);
  call Double(output, out output);
};
#end

/-- Inout parameter referenced via `old` in a postcondition, exercising the
    `old_*` fresh-name path in addition to `arg_*`/out temps. -/
def InoutOldSrc :=
#strata
program Core;
procedure f(i : bool, inout j : bool, k : bool, x : bool, y : bool, out z : bool)
spec {
  requires (i == !x);
  ensures (z == (k && old j));
  ensures (z == old j);
};
procedure h(i : bool, inout j : bool, k : bool, l : bool) {
  var b : bool;
  call f(i, inout j, k, k, l, out b);
};
#end

/-- Calls nested inside both branches of an `if`, exercising the extractor's traversal
    of nested statements, which follows the pass's `runStmtsRec` order. -/
def CallInIteSrc :=
#strata
program Core;
procedure Double(n : int, out result : int)
spec {
  ensures [double_correct]: (result == int.mul(n, 2));
}
{
  result := int.add(n, n);
};
procedure g(c : bool, x : int, out output : int) {
  if (c) {
    call Double(x, out output);
  } else {
    call Double(x, out output);
  }
};
#end

def MultiCall  : Core.Program := translate MultiCallSrc
def InoutOld   : Core.Program := translate InoutOldSrc
def CallInIte  : Core.Program := translate CallInIteSrc

---------------------------------------------------------------------
/-! ## Fresh-name agreement -/

-- The extractor records one origin per call written in the program.
/-- info: 2 -/
#guard_msgs in #eval extractorCallCount MultiCall
/-- info: 1 -/
#guard_msgs in #eval extractorCallCount InoutOld
/-- info: 2 -/
#guard_msgs in #eval extractorCallCount CallInIte

-- The names the pass generates (non-empty, so the agreement below is not vacuous).
#guard passGeneratedNames MultiCall ==
  ["$__callElimTmp_arg_0", "$__callElimTmp_output_1", "$__callElimAssume_double_correct_2",
   "$__callElimTmp_arg_3", "$__callElimTmp_output_4", "$__callElimAssume_double_correct_5"]
#guard passGeneratedNames InoutOld ==
  ["$__callElimTmp_arg_0", "$__callElimTmp_arg_1", "$__callElimTmp_arg_2", "$__callElimTmp_arg_3",
   "$__callElimTmp_arg_4", "$__callElimTmp_j_5", "$__callElimTmp_b_6", "$__callElimOld_j_7",
   "$__callElimAssert_f_requires_0_8", "$__callElimPost_f_ensures_1_9",
   "$__callElimPost_f_ensures_2_10"]
#guard passGeneratedNames CallInIte ==
  ["$__callElimTmp_arg_0", "$__callElimTmp_output_1", "$__callElimAssume_double_correct_2",
   "$__callElimTmp_arg_3", "$__callElimTmp_output_4", "$__callElimAssume_double_correct_5"]

-- The extractor's fresh names are the pass's generated names, exactly and in order.
#guard extractorFreshNames MultiCall == passGeneratedNames MultiCall
#guard extractorFreshNames InoutOld == passGeneratedNames InoutOld
#guard extractorFreshNames CallInIte == passGeneratedNames CallInIte

/-- The names the call-elimination phase generates (`callElimPipelinePhase`, which runs the pass
    with name avoidance only when call elimination's prefixes are not free,
    `Transform.withClaimedPrefixes`), from the empty state with the program's recorded prefixes
    trusted as `trusted` says. -/
def phaseGeneratedNames (p : Core.Program) (trusted : Bool) : List String :=
  let (_, finalState) := runWith p callElimPipelinePhase.transform
    { CoreTransformState.emp with identPrefixesTrusted := trusted }
  finalState.genState.generated.reverse.map (·.name)

/-- `p` recording the prefixes `pfxs` as the ones its internal names use. -/
def withPrefixes (p : Core.Program) (pfxs : List String) : Core.Program :=
  { p with usedIdentPrefixes := some pfxs }

-- The phase's names are the extractor's whether the phase avoids the program's names or not:
-- call elimination's prefixes free (no name avoidance), recorded as used (avoidance), and
-- collected from a program that does not use them.
#guard phaseGeneratedNames (withPrefixes MultiCall []) true == extractorFreshNames MultiCall
#guard phaseGeneratedNames (withPrefixes MultiCall [CallElim.callElimPrefix]) true ==
  extractorFreshNames MultiCall
#guard phaseGeneratedNames MultiCall false == extractorFreshNames MultiCall
#guard phaseGeneratedNames (withPrefixes InoutOld []) true == extractorFreshNames InoutOld
#guard phaseGeneratedNames (withPrefixes InoutOld [CallElim.callElimPrefix]) true ==
  extractorFreshNames InoutOld
#guard phaseGeneratedNames (withPrefixes CallInIte []) true == extractorFreshNames CallInIte
#guard phaseGeneratedNames (withPrefixes CallInIte [CallElim.callElimPrefix]) true ==
  extractorFreshNames CallInIte

/-- The precondition targets the extractor records: each generated `$__callElimAssert_*`
    label paired with the label of the callee precondition it checks (`[]` on an
    extractor error). -/
def extractorPreTargets (p : Core.Program) : List (String × String) :=
  match (runWith p callElimOrigin' CoreTransformState.emp).1 with
  | .ok origins => origins.flatMap fun o => o.preconditionTargets.map fun (l, t) => (l, t.label)
  | .error _ => []

-- The generated label is one the pass emitted (`$__callElimAssert_f_requires_0_8` above).
/-- info: [("$__callElimAssert_f_requires_0_8", "f_requires_0")] -/
#guard_msgs in #eval extractorPreTargets InoutOld
#guard extractorPreTargets MultiCall == []

/-! ## A CFG body before a structured one

The pass eliminates the call of the CFG body `C` too, so its names come first; the extractor
records no origin for it but advances the fresh counter as the pass does, so the origin of
the call in the structured `S` after it records the pass's names for that call. -/

/-- A CFG-bodied procedure with a call, then a structured one with a call. -/
def CfgThenStructuredSrc :=
#strata
program Core;

procedure Double(n : int, out result : int)
spec {
  ensures [double_correct]: (result == int.mul(n, 2));
}
{
  result := int.add(n, n);
};

procedure C(x : int, out y : int)
cfg c0 {
  c0: {
    call Double(x, out y);
    return;
  }
};

procedure S(x : int, out y : int)
{
  call Double(x, out y);
};
#end

def CfgThenStructured : Core.Program := translate CfgThenStructuredSrc

/-- info: 1 -/
#guard_msgs in #eval extractorCallCount CfgThenStructured
#guard passGeneratedNames CfgThenStructured ==
  ["$__callElimTmp_arg_0", "$__callElimTmp_y_1", "$__callElimAssume_double_correct_2",
   "$__callElimTmp_arg_3", "$__callElimTmp_y_4", "$__callElimAssume_double_correct_5"]
#guard extractorFreshNames CfgThenStructured == (passGeneratedNames CfgThenStructured).drop 3

/-! ## A program variable named like a temporary

The pass draws its temporaries with `CoreGenState.genAvoiding`, which skips a name of the
program: here the parameter `$__callElimTmp_arg_0`, so the argument's temporary is
`$__callElimTmp_arg_1`. The generator still logs the skipped draw (`passGeneratedNames`); the
extractor records only the names the pass used, so the call-elimination back-link keeps
`$__callElimTmp_arg_0` in a lifted store (`RStore.dropVars`). -/

/-- A procedure whose parameter is named like the pass's first argument temporary. -/
def ClashSrc :=
#strata
program Core;

procedure Inc(n : int, out r : int)
spec {
  ensures [inc_post]: (r == int.add(n, 1));
}
{
  r := int.add(n, 1);
};

procedure P($__callElimTmp_arg_0 : int, out y : int) {
  call Inc($__callElimTmp_arg_0, out y);
  assert [a]: ($__callElimTmp_arg_0 != 5);
};
#end

def Clash : Core.Program := translate ClashSrc

#guard passGeneratedNames Clash ==
  ["$__callElimTmp_arg_0", "$__callElimTmp_arg_1", "$__callElimTmp_y_2",
   "$__callElimAssume_inc_post_3"]
#guard extractorFreshNames Clash ==
  ["$__callElimTmp_arg_1", "$__callElimTmp_y_2", "$__callElimAssume_inc_post_3"]

/-- Whether a store binding `$__callElimTmp_arg_0` and `$__callElimTmp_arg_1` keeps each of them
    once the fresh variables the extractor records for `Clash` are dropped (`RStore.dropVars`). -/
def clashStoreKept : Bool × Bool :=
  match (runWith Clash callElimOrigin' CoreTransformState.emp).1 with
  | .ok origins =>
    let σ : Imperative.RStore Expression := fun (x : Expression.Ident) =>
      if x.name == "$__callElimTmp_arg_0" || x.name == "$__callElimTmp_arg_1" then
        some Imperative.HasBool.tt
      else none
    let σ' := Imperative.RStore.dropVars (callElimFreshVars origins) σ
    ((σ' ⟨"$__callElimTmp_arg_0", ()⟩).isSome, (σ' ⟨"$__callElimTmp_arg_1", ()⟩).isSome)
  | .error _ => (false, true)

-- The program's `$__callElimTmp_arg_0` survives; the pass's temporary `$__callElimTmp_arg_1` is
-- dropped.
#guard clashStoreKept == (true, false)

/-! ## A program variable named like a generated label

The procedure `Q` declares `$__callElimAssert_pre_2`, the label the first precondition check
would get. It is an internal name under call elimination's prefix, so the labels avoid it
(`CallElim.takenLabels`): the phase draws `$__callElimAssert_pre_2`, rejects it and labels the
first check `$__callElimAssert_pre_3`. The extractor avoids the names the phase avoids, so its
names are the phase's apart from that rejected draw, and the labels of the precondition checks
it records are the phase's. -/

/-- Two calls of `g`, whose precondition is labeled `pre`, after a variable named like the
    label of the first precondition check. -/
def LabelClashSrc :=
#strata
program Core;

procedure g(x : int, out y : int)
spec {
  requires [pre]: int.gt(x, 0);
  ensures [post]: (y == x);
}
{
  y := x;
};

procedure Q(out r : int) {
  var $__callElimAssert_pre_2 : int := 5;
  call g(7, out r);
  call g(8, out r);
};
#end

def LabelClash : Core.Program := translate LabelClashSrc

#guard extractorFreshNames LabelClash ==
  (phaseGeneratedNames LabelClash false).erase "$__callElimAssert_pre_2"
#guard extractorFreshNames LabelClash ==
  (phaseGeneratedNames (withPrefixes LabelClash []) true).erase "$__callElimAssert_pre_2"
/--
info: [("$__callElimAssert_pre_3", "pre"), ("$__callElimAssert_pre_7", "pre")]
-/
#guard_msgs in #eval extractorPreTargets LabelClash

/-! ## Per-site expansions

Call sites of different shapes (callees, arities and output targets differ) in both branches
of an `if` and in two procedures. Each recorded expansion is the pass's output at its own
site: reading every expansion of the pass's output body back as its call
(`uncallElimStmts`) gives the source body, procedure by procedure. -/

/-- Calls of different shapes in both branches of an `if`, then in a second procedure. -/
def ShapesSrc :=
#strata
program Core;

procedure Double(n : int, out result : int)
spec {
  ensures [double_correct]: (result == int.mul(n, 2));
}
{
  result := int.add(n, n);
};

procedure Split(n : int, out lo : int, out hi : int)
spec {
  ensures [split_sum]: (int.add(lo, hi) == n);
}
{
  lo := 0;
  hi := n;
};

procedure g(c : bool, x : int, out a : int, out b : int) {
  if (c) {
    call Double(x, out a);
  } else {
    call Split(x, out a, out b);
  }
};

procedure k(x : int, out y : int, out z : int) {
  call Split(x, out z, out y);
  call Double(z, out y);
};
#end

def Shapes : Core.Program := translate ShapesSrc

/-- The structured body of the procedure named `n` of `p`, `[]` if there is none. -/
def bodyOfProc (p : Core.Program) (n : String) : List Statement :=
  p.decls.findSome? (fun
    | .proc q _ => if q.header.name.name == n then
        match q.body with | .structured ss _ => some ss | _ => none
      else none
    | _ => none) |>.getD []

/-- Whether, for the procedure named `n`, the pass rewrites the body and reading its output
    body back through the extractor's origins gives the source body. -/
def roundTrips (p : Core.Program) (n : String) : Bool :=
  match (runWith p callElimOrigin' CoreTransformState.emp).1,
      (runWith p callElim' CoreTransformState.emp).1 with
  | .ok origins, .ok (_, p') =>
    !(bodyOfProc p n).isEmpty && bodyOfProc p' n != bodyOfProc p n &&
      uncallElimStmts origins 0 (bodyOfProc p' n) == bodyOfProc p n
  | _, _ => false

/-- info: 4 -/
#guard_msgs in #eval extractorCallCount Shapes
#guard roundTrips Shapes "g"
#guard roundTrips Shapes "k"
#guard extractorFreshNames Shapes == passGeneratedNames Shapes

end Strata.CallElimOriginTest
