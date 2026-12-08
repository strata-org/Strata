/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.PassiveVCBracketContractCorrect
public import Strata.Transform.PassiveVCContractTypeCheck
public import Strata.Transform.CFGLoopElimTypeCheck

/-! # Type checking establishes the conditions of the bracketed CFG contract triple

For every procedure of a program that `Core.typeCheck` returns, the names the bracketing
declares are distinct (`BracketDeclsNodup`) and contain every variable its contract commands
read (`ContractReadsDeclared`), and a CFG body has distinct block labels
(`Core.PassiveVC.typeCheck_bracketDecls`); the procedure filter keeps them
(`Core.PassiveVC.filter_bracketDecls`).

Key theorems: `Core.PassiveVC.typeCheck_bracketDecls`, `Core.PassiveVC.filter_bracketDecls`. -/

namespace Core
namespace PassiveVC

public section

/-- **Type checking establishes the conditions of the bracketed CFG contract triple**: for every
    procedure `p` of a program that `Core.typeCheck` returns, given a factory or not and whatever
    extra functions it adds, the names the bracketing declares are distinct, every variable its
    contract commands read is one of them, and a CFG body of `p` has distinct block labels. -/
theorem typeCheck_bracketDecls (options : VerifyOptions) (program program' : Program)
    (factory : Option (Lambda.Factory CoreLParams)) (moreFns : Lambda.Factory CoreLParams)
    (h : Core.typeCheck options program factory moreFns = .ok program')
    (hana : program.CFGAnalysesCorrect) :
    ∀ p md, Decl.proc p md ∈ program'.decls →
      BracketDeclsNodup p.header ∧ ContractReadsDeclared p ∧
        ∀ g opq, p.body = .cfg g opq → g.labels.Nodup :=
  fun p md hp => ⟨(typeCheck_bracketConditions options program program' factory moreFns h hana p md
    hp).1, (typeCheck_bracketConditions options program program' factory moreFns h hana p md hp).2,
    fun g opq hg => CFGLoopElim.typeCheck_cfgLabelsNodup options program program' factory moreFns
      h p md g opq hp hg⟩

/-- **The conditions of the bracketed CFG contract triple pass through the procedure filter**:
    every procedure of the program a run of `filterProceduresPipelinePhase` returns on the output
    of `Core.typeCheck` meets the conditions of `typeCheck_bracketDecls`. -/
theorem filter_bracketDecls {options : VerifyOptions} {program program' out : Program}
    {factory : Option (Lambda.Factory CoreLParams)} {moreFns : Lambda.Factory CoreLParams}
    (h : Core.typeCheck options program factory moreFns = .ok program')
    (hana : program.CFGAnalysesCorrect) {ps : List String}
    {k b : Bool} {s s' : Transform.CoreTransformState}
    (hf : ((filterProceduresPipelinePhase ps k).transform program').run s = (.ok (b, out), s')) :
    ∀ p md, Decl.proc p md ∈ out.decls →
      BracketDeclsNodup p.header ∧ ContractReadsDeclared p ∧
        ∀ g opq, p.body = .cfg g opq → g.labels.Nodup :=
  fun p md hp => typeCheck_bracketDecls options program program' factory moreFns h hana p md
    (FilterProcedures.pipelinePhase_decls hf _ hp)

end -- public section

end PassiveVC
end Core
