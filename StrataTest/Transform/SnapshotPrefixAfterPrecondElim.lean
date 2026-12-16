/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
public meta import Strata.Transform.PrecondElim
public meta import Strata.Transform.InsertLoopInvariantAsserts
import StrataDDM.Integration.Lean.HashCommands

meta section

/-! # The measure snapshots stay apart from the names precondition elimination adds

The procedure `P` below has the in-out parameter `$__loop_measure`, which does not start with
the base prefix of the measure snapshots of the loop checks, `$__loop_measure_`. When
precondition elimination checks contracts by procedures (`ContractWFMode.procedure`), the
well-formedness procedure `P$$wf` it adds has the input `$__loop_measure_old` for
`old $__loop_measure`, which does start with it. The insertion of loop invariant checks then
names its snapshots under `$__loop_measure__` (`InsertLoopInvAsserts.chosenPrefix`), which no
name of that output starts with. -/

namespace Core.PrecondElim.SnapshotPrefixTest

open Strata

private def translateCore (p : StrataDDM.Program) : Core.Program :=
  (TransM.run Inhabited.default (translateProgram p)).fst

private def measureNamedInout :=
#strata
program Core;
procedure P(inout «$__loop_measure» : int)
spec {
  ensures int.safeDiv(«$__loop_measure», 1) == «$__loop_measure»;
} {
};
#end

/-- The snapshot prefix of the output of precondition elimination, and the inputs of each of its
    procedures, each with whether it starts with that prefix and whether it starts with the base
    prefix `Imperative.InsertLoopInvAsserts.measurePrefix`. -/
private def report (p : StrataDDM.Program) : String :=
  match Core.typeCheck Core.VerifyOptions.default (translateCore p) with
  | .error _ => "type checking failed"
  | .ok tp =>
    match Core.Transform.run tp (fun p => PrecondElim.precondElim p .procedure)
        { Core.Transform.CoreTransformState.emp with factory := Core.Factory } with
    | .error _ => "precondition elimination failed"
    | .ok (_, out) =>
      let mp := InsertLoopInvAsserts.chosenPrefix out
      let procs := out.decls.filterMap fun | .proc q _ => some q | _ => none
      let base := Imperative.InsertLoopInvAsserts.measurePrefix
      "\n".intercalate <| s!"snapshot prefix: {mp}" :: procs.flatMap fun q =>
        q.header.inputs.keys.map fun x =>
          s!"{q.header.name.name} {x.name}: {x.name.startsWith mp} {x.name.startsWith base}"

/--
info: [Strata.Core] Type checking succeeded.

snapshot prefix: $__loop_measure__
P$$wf $__loop_measure: false false
P$$wf $__loop_measure_old: false true
P $__loop_measure: false false
-/
#guard_msgs in
#eval IO.println (report measureNamedInout)

end Core.PrecondElim.SnapshotPrefixTest
