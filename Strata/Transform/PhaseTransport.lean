/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.ObligationExtractionTyping
public import Strata.Transform.PassiveVCContractTypeCheck
public import Strata.Transform.CFGLoopElimTypeCheck
import all Strata.Transform.PassiveVCGenCoreProgram

/-! # Carrying properties of programs through pipeline phases

A property `P` of programs is *kept* by a pipeline phase `φ` (`Core.Transport.PhaseKeeps φ P`)
when every successful run of `φ` on a program satisfying `P` returns a program satisfying `P`;
kept properties compose along a list of phases.  A property of every procedure
(`Core.Transport.EveryProc`) is kept by a phase whose output procedures are procedures of its
input, such as the procedure filter (`Core.Transport.filter_keeps_everyProc`).

The precondition of the bracketed CFG contract triple, of every procedure
(`Core.Transport.BracketPre`), holds of the program `Core.typeCheck` returns
(`Core.Transport.typeCheck_bracketPre`).

Key definitions: `Core.Transport.PhaseKeeps`, `Core.Transport.EveryProc`,
`Core.Transport.BracketPre`.

Key theorems: `Core.Transport.PhaseKeeps.comp`, `Core.Transport.filter_keeps_everyProc`,
`Core.Transport.typeCheck_bracketPre`. -/

namespace Core
namespace Transport

open Imperative PassiveVC

public section

/-- The phase `φ` keeps the property `P` of programs: every successful run of `φ` on a program
    satisfying `P` returns a program satisfying `P`. -/
@[expose] def PhaseKeeps (φ : PipelinePhase) (P : Program → Prop) : Prop :=
  ∀ prog out, ObligationExtraction.PhaseRuns φ prog out → P prog → P out

/-- **Kept properties compose**: a property two phases keep holds of the output of a run of the
    first followed by a run of the second on a program satisfying it. -/
theorem PhaseKeeps.comp {φ ψ : PipelinePhase} {P : Program → Prop} (h₁ : PhaseKeeps φ P)
    (h₂ : PhaseKeeps ψ P) {prog mid out : Program}
    (r₁ : ObligationExtraction.PhaseRuns φ prog mid)
    (r₂ : ObligationExtraction.PhaseRuns ψ mid out) (hP : P prog) : P out :=
  h₂ mid out r₂ (h₁ prog mid r₁ hP)

/-- The property `Q` of every procedure of a program. -/
@[expose] def EveryProc (Q : Procedure → Prop) (prog : Program) : Prop :=
  ∀ p md, Decl.proc p md ∈ prog.decls → Q p

/-- **The procedure filter keeps every property of every procedure**: its output procedures are
    procedures of its input. -/
theorem filter_keeps_everyProc (ps : List String) (k : Bool) (Q : Procedure → Prop) :
    PhaseKeeps (filterProceduresPipelinePhase ps k) (EveryProc Q) :=
  fun _ _ ⟨_, _, _, h⟩ hP p md hp => hP p md (FilterProcedures.pipelinePhase_decls h _ hp)

/-- **The precondition of the bracketed CFG contract triple** of a procedure `p`: the names the
    declarations of its parameters and of the `old` snapshots of its in-out parameters declare
    are distinct, every variable its contract commands read is one of them, and a CFG body of
    `p` has distinct block labels. -/
@[expose] def BracketPre (p : Procedure) : Prop :=
  ((headerTypeDecls p.header ++ oldSnapshotDecls p.header).flatMap
    (HasVarsImp.definedVars (P := Expression) · false)).Nodup ∧
  (∀ x ∈ (requiresAssumes p.spec ++ ensuresCmds p.spec).flatMap
      (HasVarsImp.readVars (P := Expression)),
    x ∈ (headerTypeDecls p.header ++ oldSnapshotDecls p.header).flatMap
      (HasVarsImp.definedVars (P := Expression) · false)) ∧
  ∀ g opq, p.body = .cfg g opq → g.labels.Nodup

/-- **Type checking establishes `BracketPre` of every procedure** of the program it returns,
    given a factory or not and whatever extra functions it adds. -/
theorem typeCheck_bracketPre (options : VerifyOptions) (program program' : Program)
    (factory : Option (Lambda.Factory CoreLParams)) (moreFns : Lambda.Factory CoreLParams)
    (h : Core.typeCheck options program factory moreFns = .ok program')
    (hana : program.CFGAnalysesCorrect) :
    EveryProc BracketPre program' := fun p md hp =>
  ⟨(typeCheck_bracketConditions options program program' factory moreFns h hana p md hp).1,
    (typeCheck_bracketConditions options program program' factory moreFns h hana p md hp).2,
    fun g opq hg => CFGLoopElim.typeCheck_cfgLabelsNodup options program program' factory
      moreFns h p md g opq hp hg⟩

/-- The `assume`s and `assert`s of contract clauses read the free variables of the clauses'
    expressions: mapping the clauses by `m`, which keeps their labels, their attributes and the
    free variables of their expressions, keeps the variables the commands read. -/
private theorem checks_readVars_map
    {m : String × Imperative.Check Expression → String × Imperative.Check Expression}
    (hm : ∀ lc, (m lc).1 = lc.1 ∧ (m lc).2.attr = lc.2.attr ∧
      HasFvars.getFvars (P := Expression) (m lc).2.expr = HasFvars.getFvars lc.2.expr)
    (L : List (String × Imperative.Check Expression)) :
    (Check.assumes (C := Command) (L.map m)).flatMap (HasVarsImp.readVars (P := Expression)) =
        (Check.assumes (C := Command) L).flatMap (HasVarsImp.readVars (P := Expression)) ∧
      (Check.asserts (C := Command) (L.map m)).flatMap (HasVarsImp.readVars (P := Expression)) =
        (Check.asserts (C := Command) L).flatMap (HasVarsImp.readVars (P := Expression)) := by
  simp only [Check.assumes, Check.asserts, ListMap.toList, List.map_map, List.flatMap_map]
  constructor <;> congr 1 <;> funext lc <;> obtain ⟨h1, h2, h3⟩ := hm lc
  · simp [HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars, HasPassiveCmds.assume, h3]
  · simp only [Function.comp_def, h2]
    cases lc.2.attr <;> simp [HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
      HasPassiveCmds.assume, HasPassiveCmds.assert, h3]

/-- **`BracketPre` survives a rewrite of the contract clauses that keeps their free
    variables**: a procedure `q` with the header of `p`, the clauses of `p` mapped by `m`, which
    keeps their labels, their attributes and the free variables of their expressions, and a CFG
    body only where `p` has one with the same labels, meets `BracketPre` when `p` does. -/
theorem bracketPre_of_specMap {p q : Procedure}
    {m : String × Imperative.Check Expression → String × Imperative.Check Expression}
    (hm : ∀ lc, (m lc).1 = lc.1 ∧ (m lc).2.attr = lc.2.attr ∧
      HasFvars.getFvars (P := Expression) (m lc).2.expr = HasFvars.getFvars lc.2.expr)
    (hh : q.header = p.header) (hpre : q.spec.preconditions = p.spec.preconditions.map m)
    (hpost : q.spec.postconditions = p.spec.postconditions.map m)
    (hb : ∀ g o, q.body = .cfg g o → ∃ g', p.body = .cfg g' o ∧ g.labels = g'.labels)
    (hP : BracketPre p) : BracketPre q := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨hh ▸ h1, fun x hx => ?_, fun g o hg => ?_⟩
  · have hfm : ∀ L : List (String × Imperative.Check Expression),
        (L.map m).filter (·.2.attr = .Default) = (L.filter (·.2.attr = .Default)).map m :=
      fun L => by
        induction L with
        | nil => rfl
        | cons a L ih =>
          by_cases ha : a.2.attr = .Default <;> simp [ha, ih, (hm a).2.1]
    have he : (requiresAssumes q.spec ++ ensuresCmds q.spec).flatMap
        (HasVarsImp.readVars (P := Expression)) =
        (requiresAssumes p.spec ++ ensuresCmds p.spec).flatMap
          (HasVarsImp.readVars (P := Expression)) := by
      rw [requiresAssumes, ensuresCmds, requiresAssumes, ensuresCmds, List.flatMap_append,
        List.flatMap_append, hpre, hpost]
      have e2 := (checks_readVars_map hm (p.spec.postconditions.toList.filter
        (·.2.attr = .Default))).2
      rw [← hfm] at e2
      exact (congrArg (· ++ _) (checks_readVars_map hm p.spec.preconditions).1).trans
        (congrArg (_ ++ ·) e2)
    rw [hh]
    exact h2 x (he ▸ hx)
  · obtain ⟨g', hg', hl⟩ := hb g o hg
    exact hl ▸ h3 g' o hg'

end -- public section

end Transport
end Core
