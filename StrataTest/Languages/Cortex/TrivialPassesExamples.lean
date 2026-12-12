/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Cortex.TrivialPassesCorrect
import all Strata.Languages.Cortex.Pipeline
import all Strata.Languages.Cortex.LowerCompositesRef
import all Strata.Languages.Cortex.LowerComposites
import all Strata.Languages.Cortex.LowerGlobals
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.AST
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.TrivialPassesCorrect
import all StrataTest.Languages.Cortex.InitEnvWFExamples
import all Strata.DL.Imperative.MetaData
import Init.Data.String.Lemmas.Pattern.TakeDrop.String

/-! # The premises of the front checks' theorems hold together

For each theorem of `TrivialPassesCorrect.lean`, a small program that the pass accepts, with an
entry (a frame with no postconditions) that satisfies the theorem's precondition and an
initial environment that satisfies the Cortex initial-environment well-formedness
(`CortexInitEnvWF`), so that the theorem says something about the program's runs.

- `entriesNotCalled`: the program of `main`, which declares an `int` local and calls `g`.
- `internalNamesPass`: the program of `g` alone, which returns at once.
- `entriesDoNotThrow`: the program of `main` and `g`, with `main` an entry procedure.
-/

namespace Cortex.Sem.InitEnvWFExamples

open Imperative

/-- `entriesNotCalled` accepts the program of `main`, which calls no entry procedure, and a run
of `main` has a well-formed initial environment. -/
theorem entriesNotCalled_premises (params : Core.Logic.InitEnvWFParams) :
    entriesNotCalled.run (.unordered noComposites) = .ok (.unordered noComposites) ∧
      ∃ ρ, (EventLang.cortex (.unordered noComposites)).initEnvWF params ⟨mainFrame, []⟩ ρ :=
  ⟨rfl, initEnvWF_noComposites params⟩

/-- The program of `g` alone, which returns at once. -/
private def onlyG : UnorderedProgram :=
  { composites := [],
    procedures :=
      [{ name := "g", inputs := [], outputs := [], throws := none, body := some (oneBlock []) }] }

/-- `internalNamesPass` accepts the program of `g`, and a run of the body of `main`, which calls
`g`, has a well-formed initial environment in it. -/
theorem internalNamesPass_premises (params : Core.Logic.InitEnvWFParams) :
    internalNamesPass.run (.unordered onlyG) = .ok (.unordered onlyG) ∧
      ∃ ρ, (EventLang.cortex (.unordered onlyG)).initEnvWF params ⟨mainFrame, []⟩ ρ := by
  have hd : ProgramNames.declared onlyG = ["g"] := rfl
  have hdo : ProgramNames.declaredOps onlyG = [] := rfl
  have hu : ProgramNames.used onlyG = [] := rfl
  have huo : ProgramNames.usedOps onlyG = [] := rfl
  have hpre : ∀ t : String, ("g".startsWith (toString t ++ toString "..")) = false := by
    intro t
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨u, hu⟩ := String.startsWith_string_iff.1 h
    have hl := congrArg List.length hu
    simp [toString] at hl
    omega
  refine ⟨?_, env₀, initEnvWF_of params (by decide) nofun (by decide)
    (by simp [programFields, onlyG, Program.ctx]) (fun p hp b hb => ?_)
    (by simp [onlyG, Program.ctx]) rfl⟩
  · have hT : "g".startsWith "$Tag." = false := by
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨u, hu⟩ := String.startsWith_string_iff.1 h
      simp at hu
    have hR : "g".startsWith "$Ref.composite" = false := by
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨u, hu⟩ := String.startsWith_string_iff.1 h
      simp at hu
    have hin : LowerCompositesRef.isInternalName "g" = false := by
      unfold LowerCompositesRef.isInternalName
      rw [hpre LowerComposites.compositeTy, hpre LowerComposites.typeTagTy, hT,
        show "g".startsWith LowerCompositesRef.refCompositeName = false from hR]
      simp [LowerCompositesRef.refTy, LowerCompositesRef.tagTy, LowerCompositesRef.nullName,
        LowerCompositesRef.compositeTagName, LowerCompositesRef.refOfCompositeName,
        LowerCompositesRef.refValueName,
        LowerComposites.compositeTy, LowerComposites.compositeCtor, LowerComposites.typeTagTy]
    simp [internalNamesPass, Pass.onUnordered, LowerCompositesRef.refuseInternalNames, hd, hdo, hu,
      huo, hin]
    rfl
  · simp only [onlyG, Program.ctx, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    cases hb
    exact ⟨.nil, .nil, rfl⟩

/-- The metadata that marks an entry procedure. -/
private def entryMd : MetaData Core.Expression :=
  MetaData.empty.pushElem MetaData.interpretEntry (.switch true)

/-- The program of `main` and `g`, with `main` an entry procedure that declares `throws E`. -/
private def withEntry : UnorderedProgram :=
  { composites := [],
    procedures := [
      { name := "g", inputs := [], outputs := [], throws := none, body := some (oneBlock []) },
      { name := "main", inputs := [], outputs := [], throws := some "E", body := some mainBody,
        md := entryMd }] }

/-- `withEntry` with the `throws` clause of `main` removed, and `g` unchanged. -/
private def withEntryOut : UnorderedProgram :=
  { composites := [],
    procedures := [
      { name := "g", inputs := [], outputs := [], throws := none, body := some (oneBlock []) },
      { name := "main", inputs := [], outputs := [], throws := none, body := some mainBody,
        md := entryMd }] }

/-- `main` is an entry procedure of `withEntry`, so the pass changes it. -/
example : withEntry.procedures.filter LowerGlobals.isEntry = [withEntry.procedures[1]] := rfl

/-- `entriesDoNotThrow` turns the program of `main` and `g` into `withEntryOut`; no body of it calls the entry
procedure `main`, nor does the body of the frame of `main`; and a run of `main` has a
well-formed initial environment. -/
theorem entriesDoNotThrow_premises (params : Core.Logic.InitEnvWFParams) :
    entriesDoNotThrow.run (.unordered withEntry) = .ok (.unordered withEntryOut) ∧ withEntry.entriesUncalled ∧
      mainFrame.body.callsNoEntry withEntry ∧
      ∃ ρ, (EventLang.cortex (.unordered withEntry)).initEnvWF params ⟨mainFrame, []⟩ ρ := by
  have hcalls : ∀ b ∈ [oneBlock [], mainBody], b.callsNoEntry withEntry := by
    intro b hb lb hlb c hc q hq e he hent heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    simp only [withEntry, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases hb with rfl | rfl <;> simp only [oneBlock, mainBody, List.mem_cons,
      List.not_mem_nil, or_false] at hlb <;> subst hlb <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    · rcases hc with rfl | rfl <;> simp only [IRCmd.callees, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      subst hq
      rcases he with rfl | rfl
      · exact absurd hent (by decide)
      · simp_all
  refine ⟨rfl, fun p hp b hb => ?_, hcalls _ (by simp [mainFrame]), env₀,
    initEnvWF_of params (by decide) nofun (by decide)
      (by simp [programFields, withEntry, Program.ctx]) (fun p hp b hb => ?_)
      (by simp [withEntry, Program.ctx]) rfl⟩
  · simp only [withEntry, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> cases hb <;> exact hcalls _ (by simp)
  · simp only [withEntry, Program.ctx, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> cases hb <;> exact ⟨.nil, .nil, rfl⟩

end Cortex.Sem.InitEnvWFExamples
