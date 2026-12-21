/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeDenote
public import Strata.Languages.Core.Analysis.WPPipelineSoundness
import all Strata.Transform.SeqTotalize
import all Strata.Transform.CoreTransform
import all Strata.Languages.Core.PipelinePhase
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryProps

/-! # Runs of `seqTotalize`

A run of `seqTotalize` rewrites the program declaration by declaration (`totDecl`) and the
state's factory by `totalizeFactory` (`seqTotalize_runs`); `totalizeFactory` rewrites each
function that is not a Core built-in (`totLF`, `totalizeFactory_getElem?`).

Key definitions: `totFn`, `totProc`, `totDecl`, `totLF`.
Key theorems: `seqTotalize_runs`, `totalizeFactory_getElem?`. -/

public section

namespace Core.SeqTotalize

open _root_.Lambda

/-- **A function with its checked sequence operations totalized**: its body, axioms,
    preconditions and measure with every checked sequence operation replaced by its total twin
    (`totalize`), as `seqTotalize` rewrites a program function (a public copy of
    `totalizeFunction`). -/
@[expose] def totFn (f : Function) : Function :=
  { f with
    body := f.body.map totalize
    axioms := f.axioms.map totalize
    preconditions := f.preconditions.map fun pc => { pc with expr := totalize pc.expr }
    measure := f.measure.map totalize }

/-- **A procedure with its checked sequence operations totalized**: every expression of its
    contract and body with every checked sequence operation replaced by its total twin
    (`totalize`), including the commands and guards of a CFG body, as `seqTotalize` rewrites a
    procedure (a public copy of `totalizeProcedure`). -/
@[expose] def totProc (proc : Procedure) : Procedure :=
  let proc := proc.mapExprs totalize
  match proc.body with
  | .cfg g o =>
    { proc with body := .cfg (DetCFG.mapCmdsGuards g (Command.mapExpr totalize) totalize) o }
  | .structured _ _ | .abstract => proc

/-- The rewrite of one declaration, as `totalizeProgram` writes it. -/
@[expose] def totDecl : Decl → Decl
  | .proc proc md => .proc (totProc proc) md
  | .func f md => .func (totFn f) md
  | .recFuncBlock fs md => .recFuncBlock (fs.map totFn) md
  | .ax a md => .ax { a with e := totalize a.e } md
  | .lemma l md => .lemma { l with e := totalize l.e } md
  | .distinct n es md => .distinct n (es.map totalize) md
  | d@(.type ..) => d

/-- A function of the state's factory, as `totalizeFactory` rewrites it. -/
@[expose] def totLF (f : LFunc CoreLParams) : LFunc CoreLParams :=
  if f.name.name ∈ Core.Factory then f else { f with toFunc := totFn f.toFunc }

/-- `totalizeFactory` rewrites each function of the factory by `totLF`. -/
theorem totalizeFactory_toArray (F : Lambda.Factory CoreLParams) :
    (totalizeFactory F).toArray = F.toArray.map totLF := (rfl)

/-- `totalizeFactory` gives each name the rewrite of the function it had. -/
theorem totalizeFactory_getElem? (F : Lambda.Factory CoreLParams) (n : String) :
    (totalizeFactory F)[n]? = (F[n]?).map totLF := by
  show FactoryG.get? _ n = (FactoryG.get? F n).map totLF
  unfold FactoryG.get?
  split
  · rename_i h
    split
    · rfl
    · rename_i h'
      exact nomatch h.symm.trans h'
  · rename_i i h
    split
    · rename_i h'
      exact nomatch h.symm.trans h'
    · rename_i j h'
      obtain rfl := Option.some.inj (h.symm.trans h')
      simp [totalizeFactory_toArray]

/-- **A run of `seqTotalize`**: the program's declarations rewritten one by one, and the
    state's factory rewritten by `totalizeFactory`, the rest of the state kept. -/
theorem seqTotalize_runs {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : seqTotalizePipelinePhase.Runs s p s' p') :
    p' = { p with decls := p.decls.map totDecl } ∧
      s' = { s with factory := totalizeFactory s.factory } := by
  have hdecls : ({ p with decls := p.decls.map fun decl =>
      match decl with
      | .proc proc md => .proc (totalizeProcedure proc) md
      | .func f md => .func (totalizeFunction f) md
      | .recFuncBlock fs md => .recFuncBlock (fs.map totalizeFunction) md
      | .ax a md => .ax { a with e := totalize a.e } md
      | .lemma l md => .lemma { l with e := totalize l.e } md
      | .distinct n es md => .distinct n (es.map totalize) md
      | .type .. => decl } : Program) = { p with decls := p.decls.map totDecl } := by
    congr 1
    exact List.map_congr_left fun d _ => by cases d <;> rfl
  obtain ⟨b, h⟩ := h
  simp only [seqTotalizePipelinePhase, modelPreservingPipelinePhase, totalizeProgram] at h
  have hg : ∀ {α} (k : Lambda.Factory CoreLParams → Transform.CoreTransformM α),
      ((Transform.getFactory >>= k).run).run s = ((k s.factory).run).run s := fun _ => rfl
  rw [hg] at h
  split at h
  · have hs : ∀ {α} (F : Lambda.Factory CoreLParams) (k : Unit → Transform.CoreTransformM α),
        ((Transform.setFactory F >>= k).run).run s =
          ((k ()).run).run { s with factory := F } := fun _ _ => rfl
    rw [hs] at h
    cases h
    exact ⟨hdecls, rfl⟩
  · rename_i hc
    cases h
    refine ⟨hdecls, ?_⟩
    have hc' : ∀ g ∈ s.factory.toArray, g.name.name ∉ Core.Factory →
        totalizeFunction g.toFunc = g.toFunc := fun g hg hn => by
      refine Classical.byContradiction fun hne => hc (Array.any_eq_true'.2 ⟨g, hg, ?_⟩)
      simp [hn, hne]
    have hid : totalizeFactory s.factory = s.factory := by
      refine FactoryG.map_eq_self _ _ _ fun f hf => ?_
      by_cases hn : f.name.name ∈ Core.Factory <;> simp only [hn, ↓reduceIte]
      rw [hc' f hf hn]
    rw [hid]

end Core.SeqTotalize
