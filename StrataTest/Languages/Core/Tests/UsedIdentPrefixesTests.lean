/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core
import Strata.Transform.CoreTypeCheck
import StrataDDM.Integration.Lean.HashCommands
import StrataTest.Languages.Core.Tests.TestUtil

/-! # The `$__` prefixes a program uses

The type-checking phase records the prefixes of the program's names in the `$__` namespace
(`Program.usedIdentPrefixes`), so that every such name starts with a recorded prefix. A program
that records nothing has its prefixes collected on demand (`Program.knownIdentPrefixes`). A pass
that generates `$__` names adds their prefixes to the record; one that already avoids the
program's names claims its prefixes, and warns and avoids them only when the program may use
them. -/

namespace Strata.UsedIdentPrefixesTests

/-- Variables in the `$__` namespace: one followed by letters, one by a digit and one by an
    underscore. -/
def internalPgm :=
#strata
program Core;
procedure P (x : int)
{
  var $__ndelim_ite$_0 : int := x;
  var $__0 : int := x;
  var $___x : int := x;
  assert [a]: int.ge($__ndelim_ite$_0, int.add($__0, $___x));
};
#end

/-- The same program without them. -/
def plainPgm :=
#strata
program Core;
procedure P (x : int)
{
  assert [a]: int.ge(x, x);
};
#end

/-- The recorded prefixes after the type-checking phase (sorted), whether they cover the
    program's internal names, and whether each prefix of `pfxs` is free. -/
def run (p : Core.Program) (pfxs : List String) : IO Unit := do
  match ← (Core.runTransforms p [Core.typeCheckPipelinePhase .quiet]).toBaseIO with
  | .error e => IO.println e.message
  | .ok (p', _) =>
    IO.println s!"recorded: {p'.usedIdentPrefixes.map (·.mergeSort)}"
    IO.println s!"covered: {p'.identPrefixesCovered}"
    for pfx in pfxs do
      IO.println s!"free {pfx}: {p'.identPrefixesFree [pfx]}"

-- A digit or an underscore after `$__` is kept, so neither name records the bare `$__`, which
-- would overlap every prefix: `$__cse.` stays free.
/--
info: recorded: (some [$__0, $___, $__ndelim])
covered: true
free $__ndelim_ite$: false
free $__cse.: true
-/
#guard_msgs in
#eval run (Core.getProgram internalPgm).fst ["$__ndelim_ite$", "$__cse."]

-- A program without internal names records none, and every prefix is free.
/--
info: recorded: (some [])
covered: true
free $__ndelim_ite$: true
-/
#guard_msgs in
#eval run (Core.getProgram plainPgm).fst ["$__ndelim_ite$"]

-- A program that was not type checked records `none`; its prefixes are collected on demand, so
-- it is not taken as free of `$__ndelim`.
/--
info: recorded: none
known: [$__0, $___, $__ndelim]
free: false
-/
#guard_msgs in
#eval do
  let p := (Core.getProgram internalPgm).fst
  IO.println s!"recorded: {p.usedIdentPrefixes}"
  IO.println s!"known: {p.knownIdentPrefixes.mergeSort}"
  IO.println s!"free: {p.identPrefixesFree ["$__ndelim_ite$"]}"

/-- A nondeterministic `if` and a call to a procedure with a postcondition. -/
def passesPgm :=
#strata
program Core;
procedure g (x : int, out y : int) spec { ensures [g_post]: (y == x); } { y := x; };
procedure P (x : int)
{
  var r : int;
  call g(x, out r);
  if * {
    assert [a]: (r == x);
  }
};
#end

/-- The same program declaring a type named like call elimination's opaque types. -/
def cetyPgm :=
#strata
program Core;
type $__cety0;
procedure g (x : int, out y : int) spec { ensures [g_post]: (y == x); } { y := x; };
procedure P (x : int)
{
  var r : int;
  call g(x, out r);
  if * {
    assert [a]: (r == x);
  }
};
#end

/-- The warnings, then the recorded prefixes (sorted) after type checking, call elimination and
    nondeterminism elimination, and whether they cover the output's internal names. -/
def runPasses (p : Core.Program) : IO Unit := do
  match ← (Core.runTransforms p [Core.typeCheckPipelinePhase .quiet, Core.callElimPipelinePhase,
      Core.NondetElim.nondetElimPipelinePhase]).toBaseIO with
  | .error e => IO.println e.message
  | .ok (p', st) =>
    for w in st.warnings do IO.println s!"[warning] {w.message}"
    IO.println s!"recorded: {p'.usedIdentPrefixes.map (·.mergeSort)}"
    IO.println s!"covered: {p'.identPrefixesCovered}"

-- Each pass adds the prefixes of the names it generates, so they cover the output's internal
-- names. Call elimination's prefixes are free, so it collects no names to avoid and does not
-- warn. It declares no opaque type, so it does not record its type prefix `$__cety`.
/--
info: recorded: (some [$__callElim, $__ndelim_ite$, $__ndelim_loop$])
covered: true
-/
#guard_msgs in
#eval runPasses (Core.getProgram passesPgm).fst

-- The program uses a name with call elimination's type prefix, so call elimination warns and
-- avoids the program's names, as it did before.
/--
info: [warning] callElim: the program uses names starting with '$__cety', which overlaps the prefixes '$__cety' this pass generates; it checks its generated names against the program's (slower).
recorded: (some [$__callElim, $__cety, $__ndelim_ite$, $__ndelim_loop$])
covered: true
-/
#guard_msgs in
#eval runPasses (Core.getProgram cetyPgm).fst

/-- A variable named like the temporary call elimination gives the call's argument. The assertion
    is false: the call does not change the variable. Type checking records `$__callElimTmp`, so
    call elimination warns and draws its temporaries apart from the program's variables. -/
def callTempPgm :=
#strata
program Core;
procedure g(x : int, out y : int) spec { ensures (y == int.add(x, 1)); } { y := int.add(x, 1); };
procedure C(n : int, out r : int) {
  var $__callElimTmp_arg_0 : int := 5;
  call g(7, out r);
  assert [same]: ($__callElimTmp_arg_0 == 7);
};
#end

-- The temporary does not overwrite the variable, so the assertion is not reported as passing: it
-- is `unknown`, as a failure through a call's contract is. (Quiet verification prints no
-- warnings; the `initsOfC` run on `callTempPgm` below shows the warning.)
/--
info:
Obligation: g_ensures_0
Property: assert
Result: ✅ pass

Obligation: same
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Strata.Core.verify callTempPgm (options := .quiet)

/-- The warnings and the variables `C` initializes after the phases `phases`. -/
def initsOfC (phases : List Core.PipelinePhase) (p : Core.Program) : IO Unit := do
  match ← (Core.runTransforms p phases).toBaseIO with
  | .error e => IO.println e.message
  | .ok (p', st) =>
    for w in st.warnings do IO.println s!"[warning] {w.message}"
    let inits := p'.decls.flatMap fun d =>
      if d.name.name == "C" then d.statements.filterMap fun
        | .cmd (.cmd (.init x _ _ _)) => some x.name
        | _ => none
      else []
    IO.println s!"inits: {inits}"

-- Call elimination warns and draws its argument temporary apart from the program's variable.
/--
info: [warning] callElim: the program uses names starting with '$__callElimTmp', which overlaps the prefixes '$__callElim' this pass generates; it checks its generated names against the program's (slower).
inits: [$__callElimTmp_arg_0, $__callElimTmp_arg_1, $__callElimTmp_r_2]
-/
#guard_msgs in
#eval initsOfC [Core.typeCheckPipelinePhase .quiet, Core.callElimPipelinePhase]
  (Core.getProgram callTempPgm).fst

/-- A phase that does not maintain the record and lies in it: it returns `q` type checked, whose
    variable `$__callElimTmp_arg_0` is named like call elimination's first temporary, recording
    that `q` uses no `$__` prefix. -/
def staleRecordPhase (q : Core.Program) : Core.PipelinePhase where
  transform _ := do
    let (_, checked) ← (Core.typeCheckPipelinePhase .quiet).transform q
    return (true, { checked with usedIdentPrefixes := some [] })
  phase.name := "staleRecord"

-- The pipeline does not let the phase after one that does not maintain the record trust it
-- (`CoreTransformState.identPrefixesTrusted`), so call elimination collects the prefixes again,
-- finds `$__callElimTmp`, and still avoids the program's variable. If it trusted the record, call
-- elimination would name its argument temporary `$__callElimTmp_arg_0` too.
/--
info: [warning] callElim: the program uses names starting with '$__callElimTmp', which overlaps the prefixes '$__callElim' this pass generates; it checks its generated names against the program's (slower).
inits: [$__callElimTmp_arg_0, $__callElimTmp_arg_1, $__callElimTmp_r_2]
-/
#guard_msgs in
#eval initsOfC [staleRecordPhase (Core.getProgram callTempPgm).fst, Core.callElimPipelinePhase]
  (Core.getProgram callTempPgm).fst

-- The same stale record on the input program itself: `runTransforms` does not let the first
-- phase trust the input's record, so call elimination, run without type checking first, collects
-- the prefixes, finds `$__callElimTmp`, and avoids the program's variable.
/--
info: [warning] callElim: the program uses names starting with '$__callElimTmp', which overlaps the prefixes '$__callElim' this pass generates; it checks its generated names against the program's (slower).
inits: [$__callElimTmp_arg_0, $__callElimTmp_arg_1, $__callElimTmp_r_2]
-/
#guard_msgs in
#eval show IO Unit from do
  let q := (Core.getProgram callTempPgm).fst
  let (_, checked) ← IO.ofExcept ((Core.Transform.run q
    (Core.typeCheckPipelinePhase .quiet).transform).mapError (·.message))
  initsOfC [Core.callElimPipelinePhase] { checked with usedIdentPrefixes := some [] }

/-- The variables `C` initializes in `p`. -/
def initsIn (p : Core.Program) : List String :=
  p.decls.flatMap fun d =>
    if d.name.name == "C" then d.statements.filterMap fun
      | .cmd (.cmd (.init x _ _ _)) => some x.name
      | _ => none
    else []

/-- Runs `phases` on `p` with the pure run (`backLinksOf`) and with the verifier's
    recording run (`runTransformsWithBackLinks`), from a state that trusts the input's record,
    and prints whether the two output programs agree, the number of carriers each builds, and the
    variables `C` initializes in `backLinksOf`'s output. -/
def backLinksAgree (phases : List Core.PipelinePhase) (p : Core.Program) : IO Unit := do
  let st := { Core.Transform.CoreTransformState.emp with identPrefixesTrusted := true }
  let (q, links) ← IO.ofExcept ((_root_.Core.backLinksOf p phases st).mapError (·.message))
  match ← (_root_.Core.runTransformsWithBackLinks p phases st).toBaseIO with
  | .error e => IO.println e.message
  | .ok (q', _, links') =>
    let same := toString q == toString q'
    IO.println s!"same output: {same}, carriers: {links.length} {links'.length}"
    IO.println s!"inits: {initsIn q}"

-- The pure run (`backLinksOf`) sets prefix trust as the verifier's run does: neither lets call
-- elimination trust the stale record after `staleRecordPhase`, or the input's stale record when it
-- runs first, so both avoid the program's variable `$__callElimTmp_arg_0`.
/--
info: same output: true, carriers: 2 2
inits: [$__callElimTmp_arg_0, $__callElimTmp_arg_1, $__callElimTmp_r_2]
-/
#guard_msgs in
#eval backLinksAgree [staleRecordPhase (Core.getProgram callTempPgm).fst,
  Core.callElimPipelinePhase] (Core.getProgram callTempPgm).fst

/--
info: same output: true, carriers: 1 1
inits: [$__callElimTmp_arg_0, $__callElimTmp_arg_1, $__callElimTmp_r_2]
-/
#guard_msgs in
#eval show IO Unit from do
  let q := (Core.getProgram callTempPgm).fst
  let (_, checked) ← IO.ofExcept ((Core.Transform.run q
    (Core.typeCheckPipelinePhase .quiet).transform).mapError (·.message))
  backLinksAgree [Core.callElimPipelinePhase] { checked with usedIdentPrefixes := some [] }

/-- The files a run wrote under `dir`, sorted by name, with their contents. -/
def filesUnder (dir : System.FilePath) : IO (List (String × String)) := do
  let names : List String := ((← dir.readDir).map (·.fileName)).toList.mergeSort
  names.mapM fun (n : String) => do
    let text ← IO.FS.readFile (dir / n)
    pure (n, text)

/-- Runs `phases` on `p` with `runTransforms` and with `runTransformsRecording false`, each from a
    state that trusts the input's record and writing the program after each phase under its own
    `keepAllFilesPrefix`, and prints whether the two output programs, the prefix trust of the two
    final states and the files the two runs wrote agree. -/
def runsAgree (phases : List Core.PipelinePhase) (p : Core.Program) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let st := { Core.Transform.CoreTransformState.emp with identPrefixesTrusted := true }
    let r1 ← (_root_.Core.runTransforms p phases st
      (keepAllFilesPrefix := some (dir / "a" / "out").toString)).toBaseIO
    let r2 ← (_root_.Core.runTransformsRecording false p phases st
      (keepAllFilesPrefix := some (dir / "b" / "out").toString)).toBaseIO
    match r1, r2 with
    | .ok (q1, st1), .ok (q2, st2, _, _) =>
      let fa ← filesUnder (dir / "a")
      IO.println s!"same output: {toString q1 == toString q2}, \
        same trust: {st1.identPrefixesTrusted == st2.identPrefixesTrusted}, \
        same files: {fa == (← filesUnder (dir / "b"))} ({fa.length})"
    | _, _ => IO.println "a run failed"

-- `runTransforms` sets prefix trust, and writes the program after each phase, as
-- `runTransformsRecording` does, on the programs and phases of `backLinksAgree`.
/--
info: same output: true, same trust: true, same files: true (2)
-/
#guard_msgs in
#eval runsAgree [staleRecordPhase (Core.getProgram callTempPgm).fst,
  Core.callElimPipelinePhase] (Core.getProgram callTempPgm).fst

/--
info: same output: true, same trust: true, same files: true (1)
-/
#guard_msgs in
#eval show IO Unit from do
  let q := (Core.getProgram callTempPgm).fst
  let (_, checked) ← IO.ofExcept ((Core.Transform.run q
    (Core.typeCheckPipelinePhase .quiet).transform).mapError (·.message))
  runsAgree [Core.callElimPipelinePhase] { checked with usedIdentPrefixes := some [] }

/-- Runs `phases` on `p` with `runTransformsRecording false`, from a state that trusts the input's
    record, with `recordInputs` `true` and `false`, and prints the number of phase inputs each
    run records. -/
def inputsRecorded (phases : List Core.PipelinePhase) (p : Core.Program) : IO Unit := do
  let st := { Core.Transform.CoreTransformState.emp with identPrefixesTrusted := true }
  let r ← (_root_.Core.runTransformsRecording false p phases st).toBaseIO
  let r' ← (_root_.Core.runTransformsRecording false p phases st (recordInputs := false)).toBaseIO
  match r, r' with
  | .ok (_, _, _, inputs, _), .ok (_, _, _, inputs', _) =>
    IO.println s!"inputs: {inputs.length} {inputs'.length}"
  | _, _ => IO.println "a run failed"

-- A phase that validates models against its input (CFG loop elimination) has that input recorded
-- only with `recordInputs := true`.
/--
info: inputs: 1 0
-/
#guard_msgs in
#eval show IO Unit from do
  let q := (Core.getProgram callTempPgm).fst
  let (_, checked) ← IO.ofExcept ((Core.Transform.run q
    (Core.typeCheckPipelinePhase .quiet).transform).mapError (·.message))
  inputsRecorded [Core.cfgLoopElimPipelinePhase, Core.callElimPipelinePhase] checked

/-- `P` calls `h`, which calls `g`. -/
def inlineTwicePgm :=
#strata
program Core;
procedure g(x : int, out y : int) spec { ensures (y == x); } { y := x; };
procedure h(x : int, out y : int) { call g(x, out y); };
procedure P(x : int, out r : int) { call h(x, out r); assert [ok]: (r == x); };
#end

-- Inlining twice: the first run records the prefix of its variables, `$__inline`, but not that of
-- its opaque types, `$__inlty`, since it declares none; the two prefixes do not overlap. So the
-- second run finds its type prefix free, but its names' prefix used by the first run's names: it
-- warns and names its variables apart from them.
/--
info: [warning] inlineProcedures: the program uses names starting with '$__inline', which overlaps the prefixes '$__inline' this pass generates; it checks its generated names against the program's (slower).
recorded: (some [$__inline])
covered: true
-/
#guard_msgs in
#eval show IO Unit from do
  match ← (Core.runTransforms (Core.getProgram inlineTwicePgm).fst
      [Core.typeCheckPipelinePhase .quiet, Core.procedureInliningPipelinePhase {},
       Core.procedureInliningPipelinePhase {}]).toBaseIO with
  | .error e => IO.println e.message
  | .ok (p', st) =>
    for w in st.warnings do IO.println s!"[warning] {w.message}"
    IO.println s!"recorded: {p'.usedIdentPrefixes.map (·.mergeSort)}"
    IO.println s!"covered: {p'.identPrefixesCovered}"

/-- The warnings and the variables `C` declares, at any depth, after the phases `phases`. -/
def varsOfC (phases : List Core.PipelinePhase) (p : Core.Program) : IO Unit := do
  match ← (Core.runTransforms p phases).toBaseIO with
  | .error e => IO.println e.message
  | .ok (p', st) =>
    for w in st.warnings do IO.println s!"[warning] {w.message}"
    let vars := p'.decls.flatMap fun d =>
      if d.name.name == "C" then d.statements.flatMap (·.definedVars false) else []
    IO.println s!"vars: {vars.map (·.name)}"

/-- `C` declares a variable named like the first variable inlining would give `g`'s parameter
    `x`, and keeps its value `5` across the call. -/
def inlineClashPgm :=
#strata
program Core;
procedure g(x : int, out y : int) { y := x; };
procedure C(n : int, out r : int) {
  var $__inline1_x : int := 5;
  call g(7, out r);
  assert [kept]: ($__inline1_x == 5);
};
#end

-- Type checking records `$__inline`, so inlining warns and skips the site number `1`, whose
-- names the program's `$__inline1_x` starts with: the parameter's copy is `$__inline2_x`.
/--
info: [warning] inlineProcedures: the program uses names starting with '$__inline', which overlaps the prefixes '$__inline' this pass generates; it checks its generated names against the program's (slower).
vars: [$__inline1_x, $__inline2_x, $__inline2_y]
-/
#guard_msgs in
#eval varsOfC [Core.typeCheckPipelinePhase .quiet, Core.procedureInliningPipelinePhase {}]
  (Core.getProgram inlineClashPgm).fst

/-- A function named like the first function lambda lifting generates, next to a lambda. -/
def liftClashPgm :=
#strata
program Core;
function $__lam_0(x : int) : int { x }
function gi(f : int -> int) : int;
procedure Test(i : int) {
  assert [a]: gi(fun x : int => x) == $__lam_0(i);
};
#end

-- Lambda lifting warns and names its function `$__lam_1`, skipping the program's `$__lam_0`,
-- rather than redeclaring it.
/--
info: [warning] lambdaLift: the program uses names starting with '$__lam', which overlaps the prefixes '$__lam' this pass generates; it checks its generated names against the program's (slower).
functions: [$__lam_0, gi, $__lam_1]
-/
#guard_msgs in
#eval show IO Unit from do
  match ← (Core.runTransforms (Core.getProgram liftClashPgm).fst
      [Core.typeCheckPipelinePhase .quiet, Core.lambdaLiftPipelinePhase]).toBaseIO with
  | .error e => IO.println e.message
  | .ok (p', st) =>
    for w in st.warnings do IO.println s!"[warning] {w.message}"
    IO.println s!"functions: {p'.decls.filterMap fun d =>
      match d with | .func f _ => some f.name.name | _ => none}"

/-- An assertion labeled like the first function lambda lifting generates, next to a lambda. -/
def liftLabelClashPgm :=
#strata
program Core;
function gi(f : int -> int) : int;
procedure Test() {
  assume [pos]: int.gt(gi(fun x : int => x), 0);
  assert [$__lam_0]: int.ge(gi(fun x : int => x), 0);
};
#end

/-- A function the caller supplies, unused by `liftLabelClashPgm`, named like the second
    function lambda lifting generates. -/
def liftExternalFunc : Lambda.LFunc Core.CoreLParams :=
  { name := "$__lam_1", typeArgs := [], inputs := [(⟨"x", ()⟩, .int)], output := .int }

-- Lambda lifting skips the program's `$__lam_0` and the supplied `$__lam_1`, so it names its
-- function `$__lam_2`, and the back end registers it next to `$__lam_1`.
/--
info: [warning] lambdaLift: the program uses names starting with '$__lam', which overlaps the prefixes '$__lam' this pass generates; it checks its generated names against the program's (slower).
functions: [gi, $__lam_2]
$__lam_0: proved
-/
#guard_msgs in
#eval show IO Unit from do
  let F ← IO.ofExcept (Core.Factory.addFactory (Lambda.Factory.ofArray #[liftExternalFunc]))
  match ← (Core.runTransforms (Core.getProgram liftLabelClashPgm).fst
      [Core.typeCheckPipelinePhase .quiet, Core.lambdaLiftPipelinePhase]
      (initState := { Core.Transform.CoreTransformState.emp with factory := F })).toBaseIO with
  | .error e => IO.println e.message
  | .ok (p', st) =>
    for w in st.warnings do IO.println s!"[warning] {w.message}"
    IO.println s!"functions: {p'.decls.filterMap fun d =>
      match d with | .func f _ => some f.name.name | _ => none}"
  let rs ← (Core.verifyProgram (Core.getProgram liftLabelClashPgm).fst .quiet
    (Lambda.Factory.ofArray #[liftExternalFunc])).toIO fun e => IO.userError e
  for r in rs do
    IO.println s!"{r.obligation.label}: {if r.isSuccess then "proved" else "not proved"}"

/-- The warnings, then the recorded prefixes (sorted), after the phases `phases`. -/
def runPhases (phases : List Core.PipelinePhase) (p : Core.Program) : IO Unit := do
  match ← (Core.runTransforms p phases).toBaseIO with
  | .error e => IO.println e.message
  | .ok (p', st) =>
    for w in st.warnings do IO.println s!"[warning] {w.message}"
    IO.println s!"recorded: {p'.usedIdentPrefixes.map (·.mergeSort)}"

/-- An obligation whose models may be spurious, and no lambda. -/
def markOnlyPgm :=
#strata
program Core;
function c() : int;
procedure Q() {
  assume [allFns]: forall g : int -> int :: g(0) == c() || g(0) != c();
  assert [q]: c() == 1;
};
#end

-- Lambda lifting twice on a program it only marks: neither run lifts a lambda, so neither
-- records `$__lam` and the second run does not warn.
/--
info: recorded: (some [$__spuriousModels])
-/
#guard_msgs in
#eval runPhases [Core.typeCheckPipelinePhase .quiet, Core.lambdaLiftPipelinePhase,
  Core.lambdaLiftPipelinePhase] (Core.getProgram markOnlyPgm).fst

-- Opaque type generation twice on a program with no polymorphic procedure: neither run declares a
-- type, so neither records a prefix and the second run does not warn.
/--
info: recorded: (some [])
-/
#guard_msgs in
#eval runPhases [Core.typeCheckPipelinePhase .quiet, Core.genOpaqueTypeParamsPipelinePhase,
  Core.genOpaqueTypeParamsPipelinePhase] (Core.getProgram inlineTwicePgm).fst

/-- `r` doubled 40 times: symbolic evaluation's output shares the subterm `r` stands for at each
    step, so the assertion is a tree of about 2^41 nodes but only about 40 distinct ones. -/
def doublingPgm :=
#strata
program Core;
procedure D($__x : int, out r : int) {
  r := $__x;
  r := int.add(r, r); r := int.add(r, r); r := int.add(r, r); r := int.add(r, r);
  r := int.add(r, r); r := int.add(r, r); r := int.add(r, r); r := int.add(r, r);
  r := int.add(r, r); r := int.add(r, r); r := int.add(r, r); r := int.add(r, r);
  r := int.add(r, r); r := int.add(r, r); r := int.add(r, r); r := int.add(r, r);
  r := int.add(r, r); r := int.add(r, r); r := int.add(r, r); r := int.add(r, r);
  r := int.add(r, r); r := int.add(r, r); r := int.add(r, r); r := int.add(r, r);
  r := int.add(r, r); r := int.add(r, r); r := int.add(r, r); r := int.add(r, r);
  r := int.add(r, r); r := int.add(r, r); r := int.add(r, r); r := int.add(r, r);
  r := int.add(r, r); r := int.add(r, r); r := int.add(r, r); r := int.add(r, r);
  r := int.add(r, r); r := int.add(r, r); r := int.add(r, r); r := int.add(r, r);
  assert [big]: int.ge(r, $__x);
};
#end

-- Collecting the prefixes after symbolic evaluation gives up the tree walk after
-- `Program.InternalNames.treeWalkFuel` nodes and visits each distinct subterm once
-- (`Program.InternalNames.exprNamesPtrCache`); a walk over the whole tree would not finish.
/--
info: recorded: (some [$__x])
-/
#guard_msgs in
#eval runPhases [Core.typeCheckPipelinePhase .quiet, Core.symbolicEvalPipelinePhase .quiet]
  (Core.getProgram doublingPgm).fst

/-- Runs `phases` on `p` and prints the warnings, the record and whether it covers the output's
    internal names (`Program.identPrefixesCovered`). -/
private def runPhasesCovered (phases : List Core.PipelinePhase) (p : Core.Program) : IO Unit := do
  match ← (Core.runTransforms p phases).toBaseIO with
  | .error e => IO.println e.message
  | .ok (p', st) =>
    for w in st.warnings do IO.println s!"[warning] {w.message}"
    IO.println s!"recorded: {p'.usedIdentPrefixes.map (·.mergeSort)}"
    IO.println s!"covered: {p'.identPrefixesCovered}"

/-- A CFG body whose entry block `h` is a loop header, so a jump target, with a nondeterministic
    `goto` after the loop. -/
def hoistEntryPgm :=
#strata
program Core;
procedure P(out y : int)
cfg h {
  @[loopInvariant = (int.ge(y, 0))]
  h: { branch (int.lt(y, 10)) goto body else goto done; }
  body: { y := int.add(y, 1); goto h; }
  done: { goto a, b; }
  a: { return; }
  b: { return; }
};
#end

-- Hoisting the loop's choice needs a new entry block, `$__cfgLoopElim_entry`, since `h` is a
-- jump target: the phase records its prefix, so the record still covers the program's names.
/--
info: recorded: (some [$__cfgLoopElim, $__nondet])
covered: true
-/
#guard_msgs in
#eval runPhasesCovered [Core.typeCheckPipelinePhase .quiet, Core.hoistNondetChoicesPipelinePhase]
  (Core.getProgram hoistEntryPgm).fst

/-- A procedure with a branch and a lemma whose binder is in the `$__` namespace. The binder is
    not a name of the program, so type checking does not record its prefix. -/
private def lemmaBinderPgm :=
#strata
program Core;
lemma [sq] ($__q : int): int.ge(int.mul($__q, $__q), 0);
procedure P(x : int, out r : int) {
  if (int.gt(x, 0)) { r := int.add(x, 1); } else { r := int.sub(1, x); }
  assert [pos]: int.gt(r, 0);
};
#end

-- The path explorer records its symbols' prefix `$__sym` and the evaluator's `$__callty` without
-- walking its output. Stating the lemma opens its `forall` into a free variable named after the
-- binder, so the prefix of that variable, collected from the lemma's block alone, is recorded
-- too.
/--
info: recorded: (some [$__callty, $__q, $__sym])
covered: true
-/
#guard_msgs in
#eval runPhasesCovered [Core.typeCheckPipelinePhase .quiet, Core.symExecPipelinePhase .quiet]
  (Core.getProgram lemmaBinderPgm).fst

-- The same with the paths kept apart.
/--
info: recorded: (some [$__callty, $__q, $__sym])
covered: true
-/
#guard_msgs in
#eval runPhasesCovered [Core.typeCheckPipelinePhase .quiet,
    Core.symExecPipelinePhase .quiet (policy := some .never)]
  (Core.getProgram lemmaBinderPgm).fst

-- Passive VC generation records the lowering's prefix `$__s2u_` and its definitions' prefix
-- `$__vc` without walking its output.
/--
info: recorded: (some [$__s2u_, $__vc])
covered: true
-/
#guard_msgs in
#eval runPhasesCovered [Core.typeCheckPipelinePhase .quiet,
    Core.passiveVCPipelinePhase .uwp []]
  (Core.getProgram lemmaBinderPgm).fst

-- `Naming.avoiding` lengthens a candidate that a name contains anywhere, not only at its start.
#guard let n := Imperative.PassiveVCGen.Naming.avoiding ["ab$__vcx", "a@b"]
  (n.sep, n.defPrefix) == ("@@", "$$__vc")
#guard let n := Imperative.PassiveVCGen.Naming.avoiding ["x", "y"]
  (n.sep, n.defPrefix) == ("@", "$__vc")

/-- A program variable whose name contains `$__vc` and is assigned twice: passive VC generation
    incarnates it (`$__vcx@1`, …) and lengthens its definitions' prefix to `$$__vc`. -/
private def passiveNamesPgm :=
#strata
program Core;
procedure P(x : int, out r : int) {
  var $__vcx : int := x;
  if (int.gt(x, 0)) { $__vcx := int.add($__vcx, 1); } else { $__vcx := int.sub(1, x); }
  r := $__vcx;
  assert [pos]: int.gt(r, 0);
};
#end

-- The incarnations extend the program's `$__vcx`, which type checking records, and no definition
-- is in the `$__` namespace, so the record covers the output.
/--
info: recorded: (some [$__s2u_, $__vc, $__vcx])
covered: true
-/
#guard_msgs in
#eval runPhasesCovered [Core.typeCheckPipelinePhase .quiet,
    Core.passiveVCPipelinePhase .uwp []]
  (Core.getProgram passiveNamesPgm).fst

/-- A program variable under the explorer's prefix `$__sym`. -/
private def symClashPgm :=
#strata
program Core;
procedure P(x : int, out r : int) {
  var $__sym0_r : int := int.add(x, 1);
  if (int.gt(x, 0)) { r := $__sym0_r; } else { r := int.sub(1, x); }
  assert [pos]: int.gt(r, 0);
};
#end

-- The program uses the prefix the path explorer claims, so the phase warns and chooses its
-- symbols' prefix against the procedure's names; the record covers the output.
/--
info: [warning] symExec: the program uses names starting with '$__sym', which overlaps the prefixes '$__sym' this pass generates; it checks its generated names against the program's (slower).
recorded: (some [$__callty, $__sym])
covered: true
-/
#guard_msgs in
#eval runPhasesCovered [Core.typeCheckPipelinePhase .quiet, Core.symExecPipelinePhase .quiet]
  (Core.getProgram symClashPgm).fst

/-- The warnings, the recorded prefixes (sorted) and the program after the phases `phases`. -/
def runPhasesShow (phases : List Core.PipelinePhase) (p : Core.Program) : IO Unit := do
  match ← (Core.runTransforms p phases).toBaseIO with
  | .error e => IO.println e.message
  | .ok (p', st) =>
    for w in st.warnings do IO.println s!"[warning] {w.message}"
    IO.println s!"recorded: {p'.usedIdentPrefixes.map (·.mergeSort)}"
    IO.println (toString (Std.format p'))

/-- A parameter named like the first variable common subexpression elimination generates. -/
def cseClashPgm :=
#strata
program Core;
procedure P(x : int, $__cse.0 : int, out r : int) {
  assert [a]: int.add(int.add(x, 1), int.add(x, 1)) == $__cse.0;
};
#end

-- Common subexpression elimination warns and numbers its variables past the program's
-- `$__cse.0`, so `int.add(x, 1)` becomes `$__cse.1` and the parameter is not captured.
/--
info: [warning] commonSubexprElim: the program uses names starting with '$__cse', which overlaps the prefixes '$__cse.' this pass generates; it checks its generated names against the program's (slower).
recorded: (some [$__cse, $__cse.])
program Core;

procedure P (x : int, $__cse.0 : int, out r : int)
{
  var $__cse.1 : int := int.add(x, 1);
  assert [a]: int.add($__cse.1, $__cse.1) == $__cse.0;
};
-/
#guard_msgs in
#eval runPhasesShow [Core.typeCheckPipelinePhase .quiet, Core.commonSubexprElimPhase]
  (Core.getProgram cseClashPgm).fst

/-- A variable named like the first guard nondeterminism elimination generates. -/
def nondetClashPgm :=
#strata
program Core;
procedure P(n : int, out r : int) {
  var $__ndelim_ite$_0 : bool := true;
  if * { r := 1; } else { r := 2; }
  assert [kept]: $__ndelim_ite$_0;
};
#end

-- Nondeterminism elimination warns and numbers its guards past the program's
-- `$__ndelim_ite$_0`, so the guard is `$__ndelim_ite$_1` and the variable keeps its value.
/--
info: [warning] nondetElim: the program uses names starting with '$__ndelim', which overlaps the prefixes '$__ndelim_ite$', '$__ndelim_loop$' this pass generates; it checks its generated names against the program's (slower).
recorded: (some [$__ndelim, $__ndelim_ite$, $__ndelim_loop$])
program Core;

procedure P (n : int, out r : int)
{
  var $__ndelim_ite$_0 : bool := true;
  var $__ndelim_ite$_1 : bool;
  if ($__ndelim_ite$_1) {
    r := 1;
  } else {
    r := 2;
  }
  assert [kept]: $__ndelim_ite$_0;
};
-/
#guard_msgs in
#eval runPhasesShow [Core.typeCheckPipelinePhase .quiet, Core.NondetElim.nondetElimPipelinePhase]
  (Core.getProgram nondetClashPgm).fst

/-- `nondetClashPgm` with an assertion that fails on one branch of the choice. -/
def nondetClashFailPgm : StrataDDM.Program :=
#strata
program Core;
procedure P(n : int, out r : int) {
  var $__ndelim_ite$_0 : bool := true;
  if * { r := 1; } else { r := 2; }
  assert [one]: r == 1;
};
#end

-- Counterexample lifting confirms the failure through nondeterminism elimination, which numbered
-- the guard from 1 here: its back-link reads the number the phase numbered from
-- (`nondetLinkStart`).
/--
info:
Obligation: one
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify nondetClashFailPgm
  (options := { Core.VerifyOptions.quiet with celMode := .gating })

/-- A variable named like the measure snapshot of the first loop the insertion of loop
    invariant checks numbers. -/
def measureClashPgm :=
#strata
program Core;
procedure P(n : int, out r : int) {
  var $__loop_measure_loop_0 : int := 7;
  r := n;
  while (int.gt(r, 0))
    decreases r
  { r := int.sub(r, 1); }
  assert [kept]: $__loop_measure_loop_0 == 7;
};
#end

-- The insertion of loop invariant checks warns and numbers the loop `loop_1`, skipping the
-- program's `$__loop_measure_loop_0`, so the snapshot does not capture the variable.
/--
info: [warning] insertLoopInvariantAsserts: the program uses names starting with '$__loop', which overlaps the prefixes '$__loop_measure_' this pass generates; it checks its generated names against the program's (slower).
recorded: (some [$__insertLoopInvAssume_, $__loop, $__loop_measure_])
program Core;

procedure P (n : int, out r : int)
{
  var $__loop_measure_loop_0 : int := 7;
  r := n;
  while (int.gt(r, 0))
  {
    var $__loop_measure_loop_1 : int := r;
    assert [insertLoopInvAssert_measure_lb_loop_1]: !(int.lt($__loop_measure_loop_1, 0));
    r := int.sub(r, 1);
    assert [insertLoopInvAssert_measure_decrease_loop_1]: int.lt(r, $__loop_measure_loop_1);
  }
  assume [$__insertLoopInvAssume_exit_not_guard_loop_1]: !(int.gt(r, 0));
  assert [kept]: $__loop_measure_loop_0 == 7;
};
-/
#guard_msgs in
#eval runPhasesShow [Core.typeCheckPipelinePhase .quiet,
  Core.insertLoopInvariantAssertsPipelinePhase] (Core.getProgram measureClashPgm).fst

/-- A block labeled like a block loop elimination generates for the first loop it numbers. -/
def loopElimClashPgm :=
#strata
program Core;
procedure P(n : int, out r : int) {
  r := n;
  $__loopElim_havoc_loop_0: { r := r; }
  while (int.gt(r, 0)) { r := int.sub(r, 1); }
};
#end

-- Loop elimination warns and numbers the loop `loop_1`, so its blocks do not duplicate the
-- program's label `$__loopElim_havoc_loop_0`.
/--
info: [warning] loopElim: the program uses names starting with '$__loopElim', which overlaps the prefixes '$__loopElim' this pass generates; it checks its generated names against the program's (slower).
recorded: (some [$__loopElim, $__loopElimAssume_])
program Core;

procedure P (n : int, out r : int)
{
  r := n;
  $__loopElim_havoc_loop_0: {
    r := r;
  }
  if (int.gt(r, 0)) {
    $__loopElim_arbitrary_iter_facts_loop_1: {
      $__loopElim_havoc_loop_1: {
        havoc r;
      }
      assume [$__loopElimAssume_guard_loop_1]: int.gt(r, 0);
      r := int.sub(r, 1);
    }
    $__loopElim_havoc_loop_1: {
      havoc r;
    }
    assume [$__loopElimAssume_not_guard_loop_1]: !(int.gt(r, 0));
  }
};
-/
#guard_msgs in
#eval runPhasesShow [Core.typeCheckPipelinePhase .quiet, Core.loopElimPipelinePhase]
  (Core.getProgram loopElimClashPgm).fst

/-- Program variables whose recorded prefix `$__s` (`Strata.Name.internalPrefixOf` keeps the
    letters after `$__`) is comparable with the explorer's `$__sym`, though neither starts with
    it. -/
private def symCoarsePgm :=
#strata
program Core;
procedure P(x : int, out r : int) {
  var $__s1 : int := x;
  var $__s_x : int := x;
  if (int.gt(x, 0)) { r := $__s1; } else { r := $__s_x; }
  assert [pos]: int.ge(r, x);
};
#end

-- After type checking the record is trusted, so the path explorer decides from it: it warns and
-- checks its symbols against the procedure's names.
/--
info: [warning] symExec: the program uses names starting with '$__s', which overlaps the prefixes '$__sym' this pass generates; it checks its generated names against the program's (slower).
recorded: (some [$__callty, $__s, $__sym])
covered: true
-/
#guard_msgs in
#eval runPhasesCovered [Core.typeCheckPipelinePhase .quiet, Core.symExecPipelinePhase .quiet]
  (Core.getProgram symCoarsePgm).fst

/-- A loop with a measure, so the insertion of loop invariant checks names its snapshot
    `$__loop_measure_loop_0`. -/
private def measureLoopPgm :=
#strata
program Core;
procedure P(n : int, out r : int) {
  r := n;
  while (int.gt(r, 0))
    decreases r
  { r := int.sub(r, 1); }
};
#end

-- Run apart from the pass that made it, loop elimination does not trust the record, so it walks
-- the program's names: `$__loop_measure_loop_0` collects as `$__loop`, comparable with the
-- `$__loopElim` it claims, but no name starts with `$__loopElim`, so it does not warn.
/--
info: recorded: (some [$__insertLoopInvAssume, $__insertLoopInvAssume_, $__loop, $__loopElim, $__loopElimAssume_, $__loop_measure_])
covered: true
-/
#guard_msgs in
#eval show IO Unit from do
  match ← (Core.runTransforms (Core.getProgram measureLoopPgm).fst
      [Core.typeCheckPipelinePhase .quiet,
        Core.insertLoopInvariantAssertsPipelinePhase]).toBaseIO with
  | .error e => IO.println e.message
  | .ok (p', _) =>
    runPhasesCovered [Core.loopElimPipelinePhase] p'

-- An axiom whose only `$__` name is the element sort of a sequence literal: the sorts constants
-- carry are internal names of the program, so their prefixes are collected and not free.
#guard
  let seqLit : Core.Expression.Expr :=
    .const Core.coreLoc (.sequenceConst (.tcons "$__seqSort_0" []) #[])
  let p : Core.Program :=
    { decls := [.ax { name := "a", e := .eq Core.coreLoc seqLit seqLit } .empty] }
  p.internalNames == ["$__seqSort_0"] && !p.identPrefixesFree ["$__seqSort_"]

end Strata.UsedIdentPrefixesTests
