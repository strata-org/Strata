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
* `ProgramUnits.of_units_getElem?` — `(ProgramUnits.of p).units[n]?` is the unit of the first
  structured procedure of `p` named `n`;
* `generatedByMark_keepsIds` — the origin map of a phase that marks the checks it
  generates keeps ids;
* `backLinksOf_eq_nextIdentPrefixesTrusted` — `backLinksOf` sets the trust flag after each
  phase to `PipelinePhase.nextIdentPrefixesTrusted`.
* `Program.shareWith_eq` — passing on the declarations a phase left unchanged
  (`Program.shareWith`) gives the phase's output;
* `identPrefixTrustSound_update` — the trust flag the pipeline runners set after each phase
  (`PipelinePhase.nextIdentPrefixesTrusted`) keeps the trust in the recorded `$__` prefixes sound
  (`IdentPrefixTrustSound`) across a phase that keeps a covering record covering
  (`PipelinePhase.KeepsIdentPrefixesCovered`); `identPrefixTrustSound_untrusted` — a state that
  does not trust the record is sound.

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

/-- Sharing the declaration `a` of a phase's input onto the declaration `b` of its output gives a
    declaration equal to `b`: `a` itself, `b` with the equal body of `a`, or `b`
    (`Decl.shareWith a b = b`). -/
private theorem Decl.shareWith_eq (a b : Decl) : a.shareWith b = b := (a.shareWithEq b).2

/-- Sharing onto a phase's output the declarations the phase left unchanged gives back a program
    equal to that output, so the sharing does not change the result
    (`Program.shareWith prev next = next`). -/
theorem Program.shareWith_eq (prev next : Program) : prev.shareWith next = next := by
  have h : ∀ (o : Option Decl) (b : Decl), o.elim b (·.shareWith b) = b := by
    intro o b
    cases o <;> simp [Decl.shareWith_eq]
  simp [Program.shareWith, Program.shareWith.go, h]

/-- **`backLinksOf` sets the trust flag after each phase to
    `PipelinePhase.nextIdentPrefixesTrusted`**. -/
theorem backLinksOf_eq_nextIdentPrefixesTrusted (p : Program) (phases : List PipelinePhase)
    (initState : Transform.CoreTransformState) :
    backLinksOf p phases initState =
      (fun (q, _, links) => (q, links.toList)) <$>
        phases.foldlM (init := (p,
            { initState with currentProgram := .some p, identPrefixesTrusted := false },
            (#[] : Array PhaseRecord)))
          fun (current, state, links) pp =>
            match Transform.runWith current (fun prog => do
                let (_, next) ← pp.transform prog
                return next) state with
            | (.ok next, newState) =>
              .ok (next, { newState with
                  identPrefixesTrusted := pp.nextIdentPrefixesTrusted state next },
                links.push ⟨pp, current, next⟩)
            | (.error e, _) => .error e := by
  simp only [backLinksOf, PipelinePhase.nextIdentPrefixesTrusted, Program.shareWith_eq]
  rfl

/-! ## Trusting the recorded identifier prefixes along a pipeline

A transform state trusts a program's recorded `$__` prefixes (`Program.usedIdentPrefixes`) when
its flag `identPrefixesTrusted` is set; the pipeline runners set it after each phase to
`PipelinePhase.nextIdentPrefixesTrusted`. -/

/-- The transform state `s` trusts the recorded `$__` prefixes of `p` only when they cover the
    `$__` names of `p`. -/
@[expose] def IdentPrefixTrustSound (s : Transform.CoreTransformState) (p : Program) : Prop :=
  s.identPrefixesTrusted = true → p.identPrefixesCovered = true

/-- **A phase keeps a covering record covering**: every run of `pp` on a program whose recorded
    `$__` prefixes cover its `$__` names returns a program whose recorded prefixes cover its own,
    as `PipelinePhase.maintainsIdentPrefixes` says. -/
@[expose] def PipelinePhase.KeepsIdentPrefixesCovered (pp : PipelinePhase) : Prop :=
  ∀ s p s' p', pp.Runs s p s' p' → p.identPrefixesCovered = true → p'.identPrefixesCovered = true

/-- A state that does not trust the record is sound for every program. -/
theorem identPrefixTrustSound_untrusted (s : Transform.CoreTransformState) (p : Program) :
    IdentPrefixTrustSound { s with identPrefixesTrusted := false } p := nofun

/-- **The trust update keeps the trust sound**: if `pp` runs from a state whose trust is sound
    for its input, and keeps a covering record covering when it says it maintains the record, the
    state the pipeline runners give the next phase (`PipelinePhase.nextIdentPrefixesTrusted`) is
    sound for the output. -/
theorem identPrefixTrustSound_update {pp : PipelinePhase} {s s' : Transform.CoreTransformState}
    {p p' : Program} (hs : IdentPrefixTrustSound s p) (hrun : pp.Runs s p s' p')
    (hkeep : pp.maintainsIdentPrefixes = true → pp.KeepsIdentPrefixesCovered) :
    IdentPrefixTrustSound
      { s' with identPrefixesTrusted := pp.nextIdentPrefixesTrusted s p' } p' := by
  intro ht
  simp only [PipelinePhase.nextIdentPrefixesTrusted, Bool.and_eq_true, Bool.or_eq_true] at ht
  obtain ⟨hm, ht | hc⟩ := ht
  · exact hkeep hm _ _ _ _ hrun (hs ht)
  · exact hc

end -- public section

end Core
