/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import StrataDDM.Integration.Lean
meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Languages.Core.Verifier
meta import Strata.Languages.Core.Analysis.WPPipelineSoundness
meta import StrataTest.Languages.Core.Analysis.WPPipelineSoundness.RunPhases

/-! # The procedure filter reads the cached call graph

`CalleesDeclaredBeforeKeptObligation` takes the state's invariant at `.typed`, which records that
a cached call graph is the program's (`CallGraphCached`). This file shows why: under
`--procedures`, the first procedure filter takes the callees of the kept procedures from the
cached call graph when there is one. In this program `A` calls `B`, and only `A` is listed. With
no cached graph the filter keeps `B` and `A`. With a cached graph that records no calls, it keeps
only `A`, whose callee `B` is then not declared before it, so the run of the phases before
`callElim` ends in a program without `CalleesDeclaredBefore`. -/

meta section

namespace CalleesKeptStaleGraphTest

open Core Core.Transform Strata StrataTest.WPPipelineSoundness

private def prog :=
#strata
program Core;
procedure B(out r : int) { r := 0; };
procedure A(out y : int) { call B(out y); };
#end

private def input : Core.Program :=
  let p := (TransM.run Inhabited.default (translateProgram prog)).fst
  match Core.typeCheck .quiet p with
  | .ok q => q
  | .error _ => p

private def opts : VerifyOptions := { VerifyOptions.default with proceduresToVerify := some ["A"] }

/-- The procedure names of the program the phases before `callElim` return from the state `s`. -/
private def keptFrom (s : CoreTransformState) : List String :=
  match (runPhases (Specification.Analysis.WPPipeline.wpCallElimInputPrefix opts) input s).1 with
  | .ok p => p.decls.filterMap fun
    | .proc q _ => some q.header.name.name
    | _ => none
  | .error _ => []

/-- The start state, with Core's built-ins and the cached call graph `cg`. -/
private def start (cg : Option CallGraph) : CoreTransformState :=
  { CoreTransformState.emp with factory := Core.Factory, cachedAnalyses := { callGraph := cg } }

-- With no cached graph, the filter keeps `A` and its callee `B`.
#guard keptFrom (start none) = ["B", "A"]

-- With a cached graph that records no calls, the filter keeps only `A`.
#guard keptFrom (start (some ⟨{}, {}⟩)) = ["A"]

-- That state is not in `Inv .typed`: its field `CallGraphCached` asks the cached graph's callee
-- closure of every name list to be the program's, and `B` is in the program's closure of `["A"]`
-- but not in the cached graph's.
private def staleClosure : List String := (⟨{}, {}⟩ : CallGraph).getAllCalleesClosure ["A"]
private def programClosure : List String := input.toProcedureCG.getAllCalleesClosure ["A"]
#guard !staleClosure.contains "B" && programClosure.contains "B"

end CalleesKeptStaleGraphTest

end
