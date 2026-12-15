/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # A function name in use is not captured by a name a phase generates

Two phases of the default `--vcgen wp` pipeline name what they add with fixed names: lambda
lifting its functions (`$__lam_N`) and termination checking the rank function of a datatype `D`
(`D..adtRank`). Each test below gives the state's factory, or for termination checking also the
program, a function whose name the first name such a phase generates would equal, and shows that
the phase picks another name. Each program verifies with the verdicts of its own semantics:
every `bad` assertion is false on some run and is not proved (`failed`, or `unknown` where it
rests on an uninterpreted function), and every other check is proved.
-/

meta section

namespace Core.GeneratedNameClashTest

/-- Two equal lambdas, which lambda lifting replaces by functions. -/
private def lamPgm :=
#strata
program Core;

function gi(f : int -> int) : int;

procedure P () {
  assert [same]: gi(fun x : int => x) == gi(fun y : int => y);
  assert [bad]: gi(fun x : int => x) == 0;
};
#end

/-- A polymorphic function the caller supplies, named like the first lifted function. Function
    monomorphization drops it from the state's factory before lambda lifting runs. -/
private def lamFn : Lambda.LFunc Core.CoreLParams :=
  { name := "$__lam_0", typeArgs := ["a"], inputs := [(⟨"x", ()⟩, .ftvar "a")],
    output := .ftvar "a" }

/-- One line of `label verdict` for every obligation of `p`, verified with the default
    `--vcgen wp` and the caller's functions `moreFns`. -/
private def printVerdicts (p : StrataDDM.SourcedProgram)
    (moreFns : Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default) : IO Unit := do
  let rs ← Strata.Core.verify p (options := Core.VerifyOptions.quiet) (moreFns := moreFns)
  let vs := rs.toList.map fun r =>
    let v := if r.isSuccess then "proved" else if r.isFailure then "failed" else "unknown"
    s!"{r.obligation.label} {v}"
  IO.println (", ".intercalate vs)

/-- info: same proved, bad unknown -/
#guard_msgs in
#eval printVerdicts lamPgm (Lambda.FactoryG.ofArray #[lamFn])

/- The functions of the program after lambda lifting, run through the default `--vcgen wp`
   phases with the caller's function `lamFn`: the lifted function is not named `$__lam_0`. -/
/-- info: [gi, $__lam_1] -/
#guard_msgs in
#eval show IO Unit from do
  let moreFns := Lambda.FactoryG.ofArray #[lamFn]
  let .ok F₀ := Core.Factory.addFactory moreFns | throw (IO.userError "addFactory")
  let .ok q₀ := Strata.strataProgramToCore lamPgm.program | throw (IO.userError "translate")
  let mut s : Core.Transform.CoreTransformState :=
    { Core.Transform.CoreTransformState.emp with factory := F₀ }
  let mut q := q₀
  for ph in Core.corePipelinePhases Core.VerifyOptions.quiet moreFns do
    match (ph.transform q).run.run s with
    | (.ok (_, q'), s') => q := q'; s := s'
    | (.error e, _) => throw (IO.userError s!"{ph.phase.name}: {e.message}")
    if ph.phase.name == "lambdaLift" then
      IO.println (q.decls.flatMap fun
        | .func f _ => [f.name.name] | .recFuncBlock fs _ => fs.map (·.name.name) | _ => [])

/-- A recursive function on a datatype: termination checking declares the rank function of
    `MyList`. -/
private def rankPgm :=
#strata
program Core;

datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };

rec function ilen (@[cases] xs : MyList int) : int
{
  if MyList..isNil(xs) then 0 else int.add(1, ilen(MyList..tl(xs)))
};

procedure P () {
  assert [len]: ilen(Cons(1, Nil())) == 1;
  assert [bad]: ilen(Cons(1, Nil())) == 2;
};
#end

/-- A function the caller supplies, named like the rank function of `MyList`. -/
private def rankFn : Lambda.LFunc Core.CoreLParams :=
  { name := "MyList..adtRank", inputs := [(⟨"x", ()⟩, .int)], output := .int }

/--
info:

Obligation bad: failed!

Result obtained during evaluation.
ilen_terminates_0 proved, ilen_body_calls_MyList..tl_0 proved, len proved, bad failed
-/
#guard_msgs in
#eval printVerdicts rankPgm (Lambda.FactoryG.ofArray #[rankFn])

/- The functions of the program after termination checking, with the caller's function
   `rankFn`: the rank function of `MyList` is not named `MyList..adtRank`. -/
/-- info: [MyList..adtRank_1, ilen] -/
#guard_msgs in
#eval show IO Unit from do
  let moreFns := Lambda.FactoryG.ofArray #[rankFn]
  let .ok F₀ := Core.Factory.addFactory moreFns | throw (IO.userError "addFactory")
  let .ok q₀ := Strata.strataProgramToCore rankPgm.program | throw (IO.userError "translate")
  let mut s : Core.Transform.CoreTransformState :=
    { Core.Transform.CoreTransformState.emp with factory := F₀ }
  let mut q := q₀
  for ph in Core.corePipelinePhases Core.VerifyOptions.quiet moreFns do
    match (ph.transform q).run.run s with
    | (.ok (_, q'), s') => q := q'; s := s'
    | (.error e, _) => throw (IO.userError s!"{ph.phase.name}: {e.message}")
    if ph.phase.name == "termCheck" then
      IO.println (q.decls.flatMap fun
        | .func f _ => [f.name.name] | .recFuncBlock fs _ => fs.map (·.name.name) | _ => [])

/-- As `rankPgm`, with a function the program declares named like the rank function of
    `MyList`. -/
private def rankDeclPgm :=
#strata
program Core;

datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };

function MyList..adtRank (x : MyList int) : int { 0 }

rec function ilen (@[cases] xs : MyList int) : int
{
  if MyList..isNil(xs) then 0 else int.add(1, ilen(MyList..tl(xs)))
};

procedure P () {
  assert [len]: ilen(Cons(1, Nil())) == 1;
  assert [bad]: ilen(Cons(1, Nil())) == 2;
};
#end

/--
info:

Obligation bad: failed!

Result obtained during evaluation.
ilen_terminates_0 proved, ilen_body_calls_MyList..tl_0 proved, len proved, bad failed
-/
#guard_msgs in
#eval printVerdicts rankDeclPgm

/- The functions of `rankDeclPgm` after termination checking: the rank function of `MyList` is
   not named `MyList..adtRank`. -/
/-- info: [MyList..adtRank, MyList..adtRank_1, ilen] -/
#guard_msgs in
#eval show IO Unit from do
  let .ok q₀ := Strata.strataProgramToCore rankDeclPgm.program | throw (IO.userError "translate")
  let mut s := Core.Transform.CoreTransformState.emp
  let mut q := q₀
  for ph in Core.corePipelinePhases Core.VerifyOptions.quiet do
    match (ph.transform q).run.run s with
    | (.ok (_, q'), s') => q := q'; s := s'
    | (.error e, _) => throw (IO.userError s!"{ph.phase.name}: {e.message}")
    if ph.phase.name == "termCheck" then
      IO.println (q.decls.flatMap fun
        | .func f _ => [f.name.name] | .recFuncBlock fs _ => fs.map (·.name.name) | _ => [])

end Core.GeneratedNameClashTest
