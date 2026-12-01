/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PipelinePhase
public import Strata.Languages.Core.ProgramFactProps
public import Strata.Languages.Core.ProgramFactSetProps
import all Strata.Languages.Core.PipelinePhase

/-! # Properties of pipeline phases

Key results:

* `PipelinePhase.missingRequires_eq_nil_iff` — the diagnostic reports
  nothing missing exactly when the phase may run;
* `PipelinePhase.transforms_iff_runs` — a phase transforms `p` into `p'` exactly when
  it runs from some state to some state;
* `sourceUnitFor_fst` — for a target that is not a declaration check, the unit
  `Program.sourceUnitFor` returns is the unit (`Program.unitOf`) of the procedure it names;
* `sourceUnitFor_snd` — for such a target, the name it returns is the name it is given;
* `sourceUnitFor_stable` — at a phase that maps the unit of every procedure it keeps by a
  function, the unit `Program.sourceUnitFor` picks maps to the next phase's unit for the
  same threaded procedure;
* `composeRuntimeBackLinks_eq_foldl` — `composeRuntimeBackLinks` is its fold, the form a proof
  about the composition rewrites with;
* `composeRuntimeBackLinksLogged_outcome` — the logged composition of runtime back-links
  lifts to the outcome of `composeRuntimeBackLinks`;
* `ProgramUnits.of_units_getElem?` — `(ProgramUnits.of p).units[n]?` is the unit of the first
  structured procedure of `p` named `n`;
* `generatedByMark_keepsIds` — the origin map of a phase that marks the checks it
  generates keeps ids.

What the facts themselves mean on a program lives in
`ProgramFactProps.lean` and `ProgramFactSetProps.lean`, which this module re-exports. -/

namespace Core

public section

/-- The diagnostic reports nothing missing exactly when the phase may
    run. -/
theorem PipelinePhase.missingRequires_eq_nil_iff {p : PipelinePhase} {σ : ProgramFactSet} :
    p.missingRequires σ = [] ↔ p.requires ⊑ σ := by
  simp [PipelinePhase.missingRequires, Strata.Pipeline.missingFacts_eq_nil_iff]

/-- A phase run hides its states in `PipelinePhase.Transforms`. -/
theorem PipelinePhase.transforms_iff_runs {phase : PipelinePhase}
    {p p' : Program} : phase.Transforms p p' ↔ ∃ s s', phase.Runs s p s' p' := by
  constructor
  · rintro ⟨s, changed, s', h⟩; exact ⟨s, s', changed, h⟩
  · rintro ⟨s, s', changed, h⟩; exact ⟨s, changed, s', h⟩

/-- For a target that is not a declaration check, the unit `Program.sourceUnitFor` returns
    is the unit (`Program.unitOf`: the procedure's contract-wrapped body in the phase's
    input, or in its output for a procedure the phase generated) of the procedure it
    names, and `[]` when it names none. -/
theorem sourceUnitFor_fst (input output : Program) (target : Target)
    (hd : ∀ id, target ≠ .declCheck id) (below : Option String) :
    (input.sourceUnitFor output target below).1 =
      ((input.sourceUnitFor output target below).2.map (input.unitOf output)).getD [] := by
  cases target with
  | declCheck id => exact absurd rfl (hd id)
  | _ =>
    unfold Program.sourceUnitFor
    dsimp only
    split <;> rfl

/-- For a target that is not a declaration check, `Program.sourceUnitFor` returns the
    procedure name it is given. -/
theorem sourceUnitFor_snd (input output : Program) {t : Target}
    (ht : ∀ id, t ≠ .declCheck id) (below : Option String) :
    (input.sourceUnitFor output t below).2 = below := by
  cases t <;> first | exact absurd rfl (ht _) | cases below <;> rfl

/-- **The source unit follows the threaded procedure across a unit-mapping phase.**  Let a
    phase with input `I` and output `O` map the unit of every procedure it keeps by `F`,
    and let `F` leave unchanged the unit of every procedure the phase generated.  For a
    target that is not a declaration check and the procedure name `τ` passed up from the
    next phase (whose output is `O'`), the next phase's unit for `τ` is `F` of the unit
    `Program.sourceUnitFor` picks at this phase for `τ` when `O` declares it, whenever the
    latter is not empty. -/
theorem sourceUnitFor_stable {I O O' : Program}
    (F : List Statement → List Statement)
    (hunit : ∀ m, I.hasProc m = true → O.hasProc m = true →
      O.decls.findSome? (Decl.unitNamed m) = (I.decls.findSome? (Decl.unitNamed m)).map F)
    (hgen : ∀ m, I.hasProc m = false → O.hasProc m = true →
      F ((O.decls.findSome? (Decl.unitNamed m)).getD []) =
        (O.decls.findSome? (Decl.unitNamed m)).getD [])
    (t : Target) (ht : ∀ id, t ≠ .declCheck id) (τ : Option String)
    (hne : (I.sourceUnitFor O t (τ.filter O.hasProc)).1 ≠ []) :
    (τ.map (O.unitOf O')).getD [] = F (I.sourceUnitFor O t (τ.filter O.hasProc)).1 := by
  rcases τ with _ | m
  · cases t <;> simp_all [Program.sourceUnitFor]
  · have hsu : (I.sourceUnitFor O t (some m)).1 = I.unitOf O m := by
      cases t <;> first | exact absurd rfl (ht _) | rfl
    cases hO : O.hasProc m
    · cases t <;> simp_all [Program.sourceUnitFor, Option.filter]
    · simp only [Option.filter, hO, ↓reduceIte, hsu, Option.map_some, Option.getD_some,
        Program.unitOf] at hne ⊢
      cases hI : I.hasProc m
      · simp only [hI] at hne ⊢
        exact (hgen m hI hO).symm
      · simp only [↓reduceIte, hunit m hI hO] at hne ⊢
        cases hfs : I.decls.findSome? (Decl.unitNamed m) <;> simp [hfs] at hne ⊢

section RuntimeComposition
open Imperative

/-- `composeRuntimeBackLinks` unfolded to its fold, for rewriting under it. -/
theorem composeRuntimeBackLinks_eq_foldl (target : Target) (π : String → Option Procedure)
    (links : List RuntimeBackLink) (initial : BackLinkOutcome Expression Command)
    (procName : Option String) :
    composeRuntimeBackLinks target π links initial procName =
      (links.reverse.foldl (runtimeComposeStep π) (initial, target, procName)).1 := rfl

/-- The logged composition's first component is `composeRuntimeBackLinks`'s outcome, so every
    result stated about that function holds of it. -/
theorem composeRuntimeBackLinksLogged_outcome (target : Target) (π : String → Option Procedure)
    (links : List RuntimeBackLink) (initial : BackLinkOutcome Expression Command)
    (procName : Option String) :
    (composeRuntimeBackLinksLogged target π links initial procName).1 =
      composeRuntimeBackLinks target π links initial procName := by
  have h : ∀ (ls : List RuntimeBackLink) st k log,
      (ls.foldl (runtimeComposeStepLogged π) (st, k, log)).1 =
        ls.foldl (runtimeComposeStep π) st := by
    intro ls
    induction ls with
    | nil => intro _ _ _; rfl
    | cons l ls ih => intro st k log; exact ih _ _ _
  simp only [composeRuntimeBackLinksLogged, composeRuntimeBackLinks_eq_foldl, h]

end RuntimeComposition

/-- `(ProgramUnits.of p).units[n]?` is the unit (`Decl.unitNamed`) of the first structured
    procedure of `p` named `n`, and `none` when `p` has none. -/
theorem ProgramUnits.of_units_getElem? (p : Program) (n : String) :
    (ProgramUnits.of p).units[n]? = p.decls.findSome? (Decl.unitNamed n) := by
  simp [ProgramUnits.of, ProgramUnits.units_foldl]

/-- `generatedByMark` keeps ids: it maps an assertion either to itself (`same`) or to a check
    generated under that same id (`generated a`). -/
theorem generatedByMark_keepsIds (phase : String) (a : Imperative.AssertId Expression) :
    generatedByMark phase a = .same ∨ generatedByMark phase a = .generated a := by
  unfold generatedByMark
  split
  · exact .inr rfl
  · exact .inl rfl

end -- public section

end Core
