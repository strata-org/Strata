/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.FilterProcedures
import all Strata.Transform.FilterProcedures
import all Strata.Languages.Core.PipelinePhase
import all Strata.Transform.CoreTransform

/-! # Properties of the procedure filter

The procedure filter returns a sublist of the declarations of its input
(`Core.FilterProcedures.pipelinePhase_decls`), so a property of each declaration of the input
holds of each declaration of the output.

Key theorem: `Core.FilterProcedures.pipelinePhase_decls`. -/

public section

namespace Core
namespace FilterProcedures

/-- **The procedure filter keeps declarations**: every declaration of the program a
    successful run of `filterProceduresPipelinePhase` returns is a declaration of its input. -/
theorem pipelinePhase_decls {ps : List String} {k : Bool} {prog out : Program}
    {s s' : Transform.CoreTransformState} {b : Bool}
    (h : ((filterProceduresPipelinePhase ps k).transform prog).run s = (.ok (b, out), s')) :
    ∀ d ∈ out.decls, d ∈ prog.decls := by
  simp only [filterProceduresPipelinePhase, modelPreservingPipelinePhase, run] at h
  simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, StateT.bind, get, getThe,
    MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, StateT.map,
    StateT.get, pure, ExceptT.bindCont, Transform.incrementStat, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, ExceptT.pure, StateT.pure] at h
  obtain ⟨⟨-, rfl⟩, -⟩ := h
  intro d hd
  exact (List.mem_filter.1 hd).1

end FilterProcedures
end Core

end -- public section
