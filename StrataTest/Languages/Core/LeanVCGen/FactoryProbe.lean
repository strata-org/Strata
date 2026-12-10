/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Monadic.LeanVCGen.Claims
import Strata.Languages.Core.Monadic.LeanVCGen.Closers
import Strata.DL.Semantics.Monadic.VCGen.Tactic
import Strata.Languages.Core.Logic.LangDefProps
import all Strata.Util.ListMap

/-! # The entry-factory probe

Every entry environment of a procedure carries a runtime factory over the factory declared before
it (`ProcEntryEnv`), and a certificate reads its assertions by denotation over that factory. So
the `valid` verdict about `assert [x] true` in the only procedure `t` of `pT` is certified
(`pT_compCert`), and its claim holds (`pT_leanVerdictClaim`). The claim is not vacuous: `t` has
an entry (`pT_entry`).
-/

namespace Core.Monadic.LeanVCGen.FactoryProbe

open Imperative Imperative.Monadic Strata.Logic Core.Specification Core.Specification.Analysis
  Strata.Semantics.Monadic

/-- The procedure `t`, without parameters or contract, whose body is `assert [x] true`. -/
def tProc : Procedure where
  header := { name := ⟨"t", ()⟩, typeArgs := [], inputs := [], outputs := [] }
  spec := { preconditions := [], postconditions := [] }
  body := .structured [Statement.assert "x" (.boolConst default true) #[]] false

/-- The program whose only declaration is `t`. -/
def pT : Program := { decls := [.proc tProc .empty] }

/-- The id of `t`'s assertion. -/
def ax : AssertId Expression := ⟨"x", #[]⟩

/-- `t` is the procedure `pT` finds under its name. -/
theorem pT_find : pT.findProcByString? "t" = some tProc := by
  simp [Program.findProcByString?, Program.find?, Program.find?.go, pT, Decl.kind, Decl.name,
    Decl.getProc?, tProc]

/-- The factory declared before `t` is `Core.Factory`. -/
theorem pT_factory : pT.factoryBeforeProcedure "t" = Core.Factory := rfl

/-- An entry environment of `t`: the empty store, over `Core.Factory` with its model. -/
noncomputable def ρT : Imperative.Env Expression :=
  { store := fun _ => none,
    factory := { factory := Core.Factory, model := Core.factoryInterp, tyVarVal := fun _ => .bool } }

/-- The entry parameters of the probe: no reserved prefixes, every function declared. -/
def paramsP : Core.Logic.InitEnvWFParams := { prefixIdents := [], declaredFuncs := fun _ => true }

/-- `ρT` is an entry environment of `t`. -/
theorem ρT_entry : ProcEntryEnv paramsP "t" pT tProc ρT := by
  have hwf : WellFormedSemanticEval (P := Expression) ρT.factory :=
    Core.coreFactory_WellFormedSemanticEval _ rfl
  refine ⟨{
    toWellFormedSemanticEval := hwf
    storeValues := fun _ _ h => nomatch h
    storeDefinedAndWellTyped := ?_
    oldInoutMatchesInout := ?_
    storeOnlyEntryScope := fun _ h => nomatch h
    preconditionsHold := ?_
    structuredBodyWF := ?_
    cfgBodyWF := ?_ }, trivial, rfl⟩
  · simp [procVerifyInitIdents, tProc, Procedure.Header.getInoutParams, getInoutParams]
  · simp [Procedure.Header.getInoutParams, tProc, getInoutParams, ListMap.keys]
  · simp [tProc]
  · intro ss _ hss
    cases hss
    refine Core.Logic.BlockInitEnvWF.of_defUseOk (params := paramsP) hwf (fun _ _ h => nomatch h)
      ?_ (fun _ _ _ hp => nomatch hp) (fun _ _ _ hp => nomatch hp) (fun _ _ _ hp => nomatch hp) ?_
      (fun _ _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_
    · simp [Block.definedVars, Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars,
        Cmd.definedVars]
    · simp [Block.defUseWellFormed, Stmt.defUseWellFormed, HasVarsImp.definedVars,
        CmdExt.definedVars, Cmd.definedVars, HasVarsImp.readVars, CmdExt.readVars,
        HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars, paramsP, Cmd.getVars,
        HasFvars.getFvars, Lambda.LExpr.LExpr.getVars]
    · simp [Block.InitTypesInhabited, Block.initTypes, Stmt.initTypes, HasInitTypesImp.initTypes,
        CmdExt.initTypes, Cmd.initTypes]
    · refine ⟨fun _ => none, fun _ _ h => by simp at h, ?_⟩
      simp [Block.fvarTypesWellAnnotated, Stmt.fvarTypesWellAnnotated,
        HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars, Cmd.getTypedVars,
        HasFvars.getTypedFvars, VarTyping.annotates, Expression.typedFvars, Lambda.LExpr.freeVars]
    · simp [Block.measures, Stmt.measures]
  · intro cfg _ h
    cases h

/-- `t` has an entry. -/
theorem pT_entry : ∃ e, coreEntries.entries (entryInput pT "t") e :=
  ⟨⟨"t", tProc, ρT⟩, List.mem_singleton.2 rfl, pT_find, paramsP, ρT_entry⟩

/-- **The certificate of `t`'s assertion**: from every entry environment of `t`, in every world
    and for every oracle, the verification of `t` checking `assert [x] true` does not fail. -/
theorem pT_compCert : CompCert pT "t" ax := by
  intro proc hf params ρ₀ wd ω hent
  obtain rfl : proc = tProc := Option.some.inj (hf.symm.trans pT_find)
  unfold cverifyProcedure
  rw [pT_find]
  wp_vcgen havoc
  all_goals (try simp only [EPost.noFail, EPost.partial, Exit.failed.injEq, exists_eq'])
  rename_i hc
  refine absurd hc ?_
  change ¬ chkKeep _ _ _ (.assert _) = false
  simp only [chkKeep, decide_eq_false_iff_not, Classical.not_not]
  exact fun _ => .inl ⟨hent.2.2, Lambda.LExpr.denoteEval_boolConst⟩

/-- **The claim of `t`'s assertion**: the `valid` verdict about `assert [x] true` is correct on
    every entry of `t`, with conditions read by evaluation. -/
theorem pT_leanVerdictClaim : LeanVerdictClaim pT "t" ax :=
  leanVerdictClaim_of_compCert pT "t" ax pT_compCert

/--
info: '_private.StrataTest.Languages.Core.LeanVCGen.FactoryProbe.0.Core.Monadic.LeanVCGen.FactoryProbe.pT_leanVerdictClaim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pT_leanVerdictClaim

end Core.Monadic.LeanVCGen.FactoryProbe
