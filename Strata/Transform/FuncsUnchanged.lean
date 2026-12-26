/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.CoreTransform
public import Strata.Languages.Core.ProgramFactProps
public import Strata.Languages.Core.ProgramFactSet
import Strata.Languages.Core.ProgramFactSetProps
import all Strata.Transform.CoreTransform

/-! # Phases that leave function declarations alone

A phase whose output's functions are all functions of its input keeps the facts that read only
functions (`ProgramFact.readsOnlyFunctions`: `closedFunctionBodies`, `groundFunctionBodies`),
whatever it does to procedures (`ProgramFact.holds_of_funcs_subset`). This file gives the shape
of the transform of such a phase that runs a program function in `Except`
(`liftDiagTransform_funcs`), and the fact set a phase that proves only those facts leaves
unproved (`funcsOnlyProved`). -/

namespace Core

public section

/-- Every fact but those that read only functions: what a phase whose contract proof covers only
    the functions it keeps leaves unproved. -/
@[expose] def funcsOnlyProved : ProgramFactSet :=
  ProgramFactSet.ofList (ProgramFact.all.filter (!·.readsOnlyFunctions))

/-- A fact outside `funcsOnlyProved` reads only functions. -/
theorem readsOnlyFunctions_of_not_mem_funcsOnlyProved {f : ProgramFact}
    (h : f ∉ funcsOnlyProved) : f.readsOnlyFunctions = true := by
  simpa [funcsOnlyProved, ProgramFactSet.mem_ofList, ProgramFact.all_complete] using h

/-- The transform of a phase that runs `F`, an `Except Strata.Message` program function, with its
    error message reworded by `msg`, and returns its output as changed. -/
@[expose] def liftDiagTransform (F : Program → Except Strata.Message Program)
    (msg : Strata.Message → Strata.Message) (p : Program) :
    Transform.CoreTransformM (Bool × Program) := do
  let p' ← Transform.liftDiag (F p |>.mapError msg)
  return (true, p')

/-- A successful run of `liftDiagTransform F` keeps the functions when `F` does. -/
theorem liftDiagTransform_funcs {F : Program → Except Strata.Message Program}
    {msg : Strata.Message → Strata.Message}
    (hF : ∀ p p', F p = .ok p' → ∀ d' ∈ p'.decls, ∃ d ∈ p.decls, d'.funcs = d.funcs)
    {p p' : Program} {s s' : Transform.CoreTransformState} {b : Bool}
    (h : (liftDiagTransform F msg p).run s = (.ok (b, p'), s')) :
    ∀ d' ∈ p'.decls, ∀ g ∈ d'.funcs, ∃ d ∈ p.decls, g ∈ d.funcs := by
  refine funcs_subset_of_funcs_eq ?_
  unfold liftDiagTransform at h
  cases hw : F p with
  | error e =>
    revert h
    simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, StateT.bind, Transform.liftDiag,
      Except.mapError, hw, throw, throwThe, MonadExceptOf.throw, pure, StateT.pure,
      ExceptT.bindCont]
    intro h
    injection h with h
    cases h
  | ok q =>
    simp only [hw, Except.mapError, Transform.liftDiag, ExceptT.run, bind, ExceptT.bind,
      ExceptT.mk, pure, ExceptT.pure, StateT.bind, ExceptT.bindCont, StateT.pure] at h
    obtain ⟨⟨-, rfl⟩, -⟩ := h
    exact hF p _ hw

end -- public section

end Core
