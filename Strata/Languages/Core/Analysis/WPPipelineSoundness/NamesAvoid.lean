/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness

/-! # Programs that mention no name of a set

A statement, a contract or a program mentions no name a selector `N` picks: none of the names its
commands read, write or define, its guards, measures and invariants read, its contract's entry
names and conditions, and its axioms and `distinct` declarations (`ProgramNamesUnreserved`). The
selectors of interest pick the names starting with a prefix a phase generates names under.

Key definitions: `NamesAvoid`, `stmtNamesAvoid`, `blockNamesAvoid`, `ContractNamesAvoid`,
`ProgramNamesUnreserved`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Imperative

/-- No name of `xs` is selected by `N`. -/
@[expose] def NamesAvoid (N : Expression.Ident → Bool) (xs : List Expression.Ident) : Prop :=
  ∀ x ∈ xs, N x = Bool.false

/-- The command `c` mentions no name `N` selects: none it reads, reads at a type, modifies or
    defines. -/
@[expose] def cmdNamesAvoid (N : Expression.Ident → Bool) (c : Command) : Prop :=
  NamesAvoid N (HasVarsImp.readVars (P := Expression) c ++
    HasVarsImp.modifiedVars (P := Expression) c ++
    HasVarsImp.definedVars (P := Expression) c Bool.false ++
    (HasTypedVarsImp.typedReadVars (P := Expression) c).map Prod.fst)

/-- The guard `g` reads no name `N` selects. -/
@[expose] def guardNamesAvoid (N : Expression.Ident → Bool) (g : ExprOrNondet Expression) :
    Prop :=
  NamesAvoid N (g.getVars ++ g.getTypedVars.map Prod.fst)

/-- The expressions `es` read no name `N` selects. -/
@[expose] def exprsNamesAvoid (N : Expression.Ident → Bool) (es : List Expression.Expr) :
    Prop :=
  ∀ e ∈ es, NamesAvoid N (HasFvars.getFvars (P := Expression) e ++
    (HasFvars.getTypedFvars (P := Expression) e).map Prod.fst)

mutual
/-- The statement `s` mentions no name `N` selects: in its commands, guards, measures and
    invariants, at every depth. -/
@[expose] def stmtNamesAvoid (N : Expression.Ident → Bool) : Statement → Prop
  | .cmd c => cmdNamesAvoid N c
  | .block _ ss _ => blockNamesAvoid N ss
  | .ite g tss ess _ => guardNamesAvoid N g ∧ blockNamesAvoid N tss ∧ blockNamesAvoid N ess
  | .loop g m inv body _ =>
    guardNamesAvoid N g ∧ exprsNamesAvoid N (m.toList ++ inv.map (·.2)) ∧
      blockNamesAvoid N body
  | .exit _ _ => True

/-- The statement list `ss` mentions no name `N` selects (`stmtNamesAvoid`). -/
@[expose] def blockNamesAvoid (N : Expression.Ident → Bool) : Statements → Prop
  | [] => True
  | s :: ss => stmtNamesAvoid N s ∧ blockNamesAvoid N ss
end

/-- The names a procedure's contract reads at its entry: its inputs, its outputs, its in-out
    parameters and their `old` snapshots. -/
@[expose] def contractEntryNames (q : Procedure) : List Expression.Ident :=
  q.header.inputs.toList.map Prod.fst ++ q.header.outputs.toList.map Prod.fst ++
    ListMap.keys q.header.getInoutParams ++
    (ListMap.keys q.header.getInoutParams).map fun id => CoreIdent.mkOld id.name

/-- The contract of the procedure `q` mentions no name `N` selects: none of its entry names is
    one (`contractEntryNames`), and no pre- or postcondition reads one. -/
@[expose] def ContractNamesAvoid (N : Expression.Ident → Bool) (q : Procedure) : Prop :=
  NamesAvoid N (contractEntryNames q) ∧
    exprsNamesAvoid N (q.spec.preconditions.toList.map (·.2.expr) ++
      q.spec.postconditions.toList.map (·.2.expr))

/-- The expressions a declaration asks the entry to satisfy: an axiom's formula, or the
    expressions a `distinct` declaration asks to differ. -/
@[expose] def entryFormulas : Decl → List Expression.Expr
  | .ax a _ => [a.e]
  | .distinct _ es _ => es
  | _ => []

/-- **No name of the program starts with a prefix `N` selects**: the contract (its entry names
    and conditions, `ContractNamesAvoid`) and the structured body (`blockNamesAvoid`) of every
    procedure, and the axioms and `distinct` declarations (`entryFormulas`), mention no name `N`
    selects. -/
@[expose] def ProgramNamesUnreserved (N : Expression.Ident → Bool) (p : Program) : Prop :=
  (∀ q md, Decl.proc q md ∈ p.decls → ContractNamesAvoid N q ∧
    ∀ ss o, q.body = .structured ss o → blockNamesAvoid N ss) ∧
  ∀ d ∈ p.decls, exprsNamesAvoid N (entryFormulas d)

end Core.Specification.Analysis.WPPipeline

end -- public section
