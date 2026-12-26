/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PipelineUnitChain
public import Strata.Transform.TerminationCheck
public import Strata.Transform.NondetElim
public import Strata.Transform.FilterProcedures

/-! # Successful runs of a pipeline phase

Key definitions: `PipelinePhase.Produces` (a phase ran successfully on a program and
produced another, from some transform state), `PhasesProduce` (phases run one after the other
produced a program), `PipelinePhase.KeepsRecBlocks` (a phase outputs only recursive blocks of
its input), `Program.RecBlocksErasedFrom` (a program's recursive blocks are another's, their
ascriptions possibly erased), `Decl.isProcNamed` (a declaration is a
procedure of a given name), the input-program condition `Program.ProcNamesUnique` (no
two procedures share a name), `Decl.procOrLemmaName?` (the name of a procedure or lemma
declaration) and `Program.ProcLemmaNamesUnique` (no two procedures or lemmas share a name). -/

namespace Core

open Imperative Transform

public section

/-- `pp` ran successfully on `p` and produced `p'`, as `runTransformsWithBackLinks` runs
    a phase (from some transform state). -/
@[expose] def PipelinePhase.Produces (pp : PipelinePhase) (p p' : Program) : Prop :=
  ∃ s s', Transform.runWith p (fun prog => do
    let (_, next) ← pp.transform prog
    return next) s = (.ok p', s')

/-- The phases `ps`, run one after the other, produce `p'` from `p`. -/
inductive PhasesProduce : List PipelinePhase → Program → Program → Prop
  | nil (p : Program) : PhasesProduce [] p p
  | cons {pp : PipelinePhase} {ps : List PipelinePhase} {p p₁ p' : Program} :
      pp.Produces p p₁ → PhasesProduce ps p₁ p' → PhasesProduce (pp :: ps) p p'

/-- Every recursive block of `p'` is one of `p`. -/
@[expose] def Program.RecBlocksFrom (p p' : Program) : Prop :=
  ∀ fs md, Decl.recFuncBlock fs md ∈ p'.decls → Decl.recFuncBlock fs md ∈ p.decls

/-- Every recursive block of `p'` is one of `p`, or one of `p` with the type ascriptions of its
    members erased. -/
@[expose] def Program.RecBlocksErasedFrom (p p' : Program) : Prop :=
  ∀ fs md, Decl.recFuncBlock fs md ∈ p'.decls → ∃ fs₀, Decl.recFuncBlock fs₀ md ∈ p.decls ∧
    (fs = fs₀ ∨ fs = fs₀.map (·.mapExprs Lambda.LExpr.eraseAscriptions))

/-- A phase keeps recursive blocks: every program it produces from `p` has only recursive
    blocks of `p`. -/
@[expose] def PipelinePhase.KeepsRecBlocks (pp : PipelinePhase) : Prop :=
  ∀ p p', pp.Produces p p' → Program.RecBlocksFrom p p'

/-- The name of a declaration that is a procedure or a lemma, `none` for any other
    declaration. -/
@[expose] def Decl.procOrLemmaName? : Decl → Option String
  | .proc q _ => some q.header.name.1
  | .lemma l _ => some l.name
  | _ => none

/-- No two declarations of `p` that are procedures or lemmas share a name. -/
@[expose] def Program.ProcLemmaNamesUnique (p : Program) : Prop :=
  (p.decls.filterMap Decl.procOrLemmaName?).Nodup

end -- public section

end Core
