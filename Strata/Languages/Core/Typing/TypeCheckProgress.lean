/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Typing.Soundness
public import Strata.Languages.Core.Typing.Preservation.ProgressForever
import all Strata.Util.HMaps
import all Strata.DL.Lambda.LExprTypeEnv

/-! ## Progress for type-checked programs

`Core.typeCheck_progress`: every run of every procedure of a program `Core.typeCheck` accepts, at
ground type arguments, from a store that conforms to the scopes its body is typed in and binds no
other variable, makes progress (`Program.Progresses`): every configuration it reaches is finished,
steps, or is about to run a call whose callee runs forever. This holds for structured and
control-flow graph bodies alike, against a procedure table that contains the checked program's
procedures. It assumes, as the output typing theorems do, that the checker's graph analyses are
correct for the input's control-flow graph bodies (`Program.CFGAnalysesCorrect`).
-/

namespace Core

open Lambda Imperative TypeSpec

public section

/-- Progress for a type-checked program: every procedure of the checked program makes progress
    from the start of a run (`Program.Progresses`), for structured and control-flow graph bodies.
    It assumes that the checker's graph analyses are correct for the input's control-flow graph
    bodies. -/
theorem typeCheck_progress {options : VerifyOptions} {program program' : Program}
    (h : Core.typeCheck options program = .ok program') (hana : program.CFGAnalysesCorrect) :
    program'.Progresses Lambda.TEnv.default.context.types :=
  (typeCheck_sound_output options program program' h hana).1.progress (fun _ => rfl)

end -- public section

end Core
