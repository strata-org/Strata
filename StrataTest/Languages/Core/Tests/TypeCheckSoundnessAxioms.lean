/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Typing.Soundness
import Strata.Languages.Core.Typing.TypeCheckProgress

/-! # Axioms of the Core typechecker soundness and progress theorems

Each theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`;
a change in the axioms of any of them fails this test. -/

/--
info: 'Core.typeCheck_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.typeCheck_sound

/--
info: 'Core.typeCheck_sound_output' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.typeCheck_sound_output

/--
info: 'Core.typeCheck_sound_extraFunctions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.typeCheck_sound_extraFunctions

/--
info: 'Core.typeCheck_sound_output_extraFunctions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.typeCheck_sound_output_extraFunctions

/--
info: 'Core.Program.typeCheck_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Program.typeCheck_sound

/--
info: 'Core.Program.typeCheck_sound_output' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Program.typeCheck_sound_output

/--
info: 'Core.Program.typeCheck.go_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Program.typeCheck.go_sound

/--
info: 'Core.Program.typeCheck.go_sound_output' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Program.typeCheck.go_sound_output

/--
info: 'Core.Function.typeCheck_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Function.typeCheck_sound

/--
info: 'Core.Function.typeCheck_sound_output' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Function.typeCheck_sound_output

/--
info: 'Core.Procedure.typeCheck_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Procedure.typeCheck_sound

/--
info: 'Core.Procedure.typeCheck_sound_output' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Procedure.typeCheck_sound_output

/--
info: 'Core.Program.typeCheckIn_sound_output' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Program.typeCheckIn_sound_output

/--
info: 'Core.Procedure.typeCheckIn_sound_output' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Procedure.typeCheckIn_sound_output

/--
info: 'Core.CFG.typeCheck_sound_output' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.CFG.typeCheck_sound_output

/--
info: 'Core.Statement.typeCheckAux_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Statement.typeCheckAux_sound

/--
info: 'Core.Statement.typeCheck_sound_output' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Statement.typeCheck_sound_output

/--
info: 'Core.Statement.typeCheckCmd_sound_output' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Statement.typeCheckCmd_sound_output

/-! ## The graph-analyses hypothesis

The output theorems assume that the checker's graph analyses are correct for the input's CFG
bodies (`Program.CFGAnalysesCorrect`, `Procedure.CFGAnalysesCorrect`, `CFG.AnalysesCorrectFor`); a
program without CFG bodies meets this (`Program.CFGAnalysesCorrect.of_no_cfg`). The signatures
below pin it; `typeCheck_callsWellFormed` does not assume it. -/

/--
info: Core.typeCheck_sound_output : ∀ (options : Core.VerifyOptions) (program program' : Core.Program),
  Core.typeCheck options program = Except.ok program' →
    program.CFGAnalysesCorrect →
      Core.TypeSpec.ProgramWellTyped Core.initTyContext Lambda.TEnv.default.context.types program' ∧
        Core.TypeSpec.ProgramNamesWF Core.initTyContext program'
-/
#guard_msgs (whitespace := lax) in
#check @Core.typeCheck_sound_output

/--
info: Core.typeCheck_callsWellFormed : ∀ (options : Core.VerifyOptions) (program program' : Core.Program)
  (factory : Option (Lambda.Factory Core.CoreLParams)) (moreFns : Lambda.Factory Core.CoreLParams),
  Core.typeCheck options program factory moreFns = Except.ok program' → program'.callsWellFormed
-/
#guard_msgs (whitespace := lax) in
#check @Core.typeCheck_callsWellFormed

/--
info: Core.typeCheck_sound_output_extraFunctions : ∀ (options : Core.VerifyOptions) (program program' : Core.Program)
  (factory : Option (Lambda.Factory Core.CoreLParams)) (moreFns : Lambda.Factory Core.CoreLParams),
  Core.typeCheck options program factory moreFns = Except.ok program' →
    program.CFGAnalysesCorrect →
      ∃ C,
        Core.Factory.checkThenAdd
              (have __src := Core.initTyContext;
              { functions := factory.getD Core.Factory, datatypes := __src.datatypes, knownTypes := __src.knownTypes,
                idents := __src.idents, rigidTypeVars := __src.rigidTypeVars })
              Lambda.TEnv.default moreFns.toArray =
            Except.ok C ∧
          Core.TypeSpec.ProgramHasType C Lambda.TEnv.default.context program ∧
            (Core.TypeSpec.ProgramWellTyped C Lambda.TEnv.default.context.types program' ∧
                Core.TypeSpec.ProgramNamesWF C program') ∧
              ∀ (i : Nat) (hi : i < moreFns.toArray.size),
                ∃ Ci,
                  Core.Factory.checkThenAdd
                        (have __src := Core.initTyContext;
                        { functions := factory.getD Core.Factory, datatypes := __src.datatypes,
                          knownTypes := __src.knownTypes, idents := __src.idents,
                          rigidTypeVars := __src.rigidTypeVars })
                        Lambda.TEnv.default (moreFns.toArray.take i) =
                      Except.ok Ci ∧
                    Core.TypeSpec.FuncHasType Ci Lambda.TEnv.default.context moreFns.toArray[i].toFunc
-/
#guard_msgs (whitespace := lax) in
#check @Core.typeCheck_sound_output_extraFunctions

/--
info: Core.Program.typeCheck_sound_output : ∀ (C : Core.Expression.TyContext) (Env Env' : Core.Expression.TyEnv)
  (program program' : Core.Program),
  Core.Program.typeCheck C Env program = Except.ok (program', Env') →
    Lambda.LExpr.TEnvWF Env →
      Lambda.FactorySigWF C.functions →
        Lambda.LExpr.checkContextTypesClosed Env = true →
          Core.AliasRegistryCoherent C Env C.idents →
            Core.AliasBodiesKnown C (Lambda.TEnv.context Env) →
              Lambda.MonoScope (Lambda.TEnv.context Env) →
                Lambda.FactorySigsKnown C.knownTypes C.functions →
                  Lambda.LContext.DatatypesKnown C →
                    C.knownTypes["bool"]? = some 0 →
                      (∀ (c : Lambda.LConst), c.isPrimitive = true → c.ty.knownInstance C.knownTypes = true) →
                        Core.AmbientTypesKnown C.knownTypes Env →
                          program.CFGAnalysesCorrect →
                            Core.TypeSpec.ProgramWellTyped
                                (Lambda.LContext.resolveTable (Lambda.TEnv.context Env).aliases C)
                                (Lambda.TEnv.context Env).dealias.types program' ∧
                              Core.TypeSpec.ProgramNamesWF
                                (Lambda.LContext.resolveTable (Lambda.TEnv.context Env).aliases C) program'
-/
#guard_msgs (whitespace := lax) in
#check @Core.Program.typeCheck_sound_output

/--
info: Core.Program.typeCheckIn_sound_output : ∀ (S : Std.HashSet String) (C : Core.Expression.TyContext)
  (Env Env' : Core.Expression.TyEnv) (program program' : Core.Program),
  Core.Program.typeCheckIn S C Env program = Except.ok (program', Env') →
    (∀ (n : String), n ∈ Core.scopeTyNames C Env → n ∈ S) →
      Lambda.LExpr.TEnvWF Env →
        Lambda.FactorySigWF C.functions →
          Lambda.LExpr.checkContextTypesClosed Env = true →
            Core.AliasRegistryCoherent C Env C.idents →
              Core.AliasBodiesKnown C (Lambda.TEnv.context Env) →
                Lambda.MonoScope (Lambda.TEnv.context Env) →
                  Lambda.FactorySigsKnown C.knownTypes C.functions →
                    Lambda.LContext.DatatypesKnown C →
                      C.knownTypes["bool"]? = some 0 →
                        (∀ (c : Lambda.LConst), c.isPrimitive = true → c.ty.knownInstance C.knownTypes = true) →
                          Core.AmbientTypesKnown C.knownTypes Env →
                            program.CFGAnalysesCorrect →
                              Core.TypeSpec.ProgramWellTyped
                                  (Lambda.LContext.resolveTable (Lambda.TEnv.context Env).aliases C)
                                  (Lambda.TEnv.context Env).dealias.types program' ∧
                                Core.TypeSpec.ProgramNamesWF
                                  (Lambda.LContext.resolveTable (Lambda.TEnv.context Env).aliases C) program'
-/
#guard_msgs (whitespace := lax) in
#check @Core.Program.typeCheckIn_sound_output

/--
info: Core.Program.typeCheck.go_sound_output : ∀ (program : Core.Program) (C : Core.Expression.TyContext)
  (Env : Core.Expression.TyEnv) (out : Core.Decls) (Env' : Core.Expression.TyEnv),
  Core.Program.typeCheck.go program C (Core.Program.typeCheck.startEnv Env) program.decls [] = Except.ok (out, Env') →
    Lambda.LExpr.TEnvWF Env →
      Lambda.FactorySigWF C.functions →
        Lambda.LExpr.checkContextTypesClosed Env = true →
          Core.AliasBodiesKnown C (Lambda.TEnv.context Env) →
            Lambda.MonoScope (Lambda.TEnv.context Env) →
              Core.AliasRegistryCoherent C Env C.idents →
                Lambda.FactorySigsKnown C.knownTypes C.functions →
                  Lambda.LContext.DatatypesKnown C →
                    C.knownTypes["bool"]? = some 0 →
                      (∀ (c : Lambda.LConst), c.isPrimitive = true → c.ty.knownInstance C.knownTypes = true) →
                        Core.AmbientTypesKnown C.knownTypes Env →
                          program.CFGAnalysesCorrect →
                            (∃ C',
                                Core.TypeSpec.DeclsWellTyped { decls := out }
                                  (Lambda.LContext.resolveTable (Lambda.TEnv.context Env).aliases C)
                                  (Lambda.TEnv.context Env).dealias.types out C') ∧
                              Core.TypeSpec.DeclsNamesWF { decls := out } out
-/
#guard_msgs (whitespace := lax) in
#check @Core.Program.typeCheck.go_sound_output

/--
info: Core.Procedure.typeCheck_sound_output : ∀ (C : Core.Expression.TyContext) (Env Env' : Core.Expression.TyEnv)
  (p : Core.Program) (proc proc' : Core.Procedure) (md : Imperative.MetaData Core.Expression),
  Core.Procedure.typeCheck C Env p proc md = Except.ok (proc', Env') →
    Lambda.LExpr.TEnvWF Env →
      Lambda.FactorySigWF C.functions →
        (Lambda.TEnv.context Env).AliasesResolved →
          Lambda.MonoScope (Lambda.TEnv.context Env) →
            (∀ (al : Lambda.TypeAlias),
                al ∈ (Lambda.TEnv.context Env).aliases → C.knownTypes.containsName al.name = false) →
              Lambda.FactorySigsFixed (Lambda.TEnv.context Env).aliases C.functions →
                C.knownTypes["arrow"]? = some 2 →
                  (∀ (c : Lambda.LConst), c.isPrimitive = true → c.ty.knownInstance C.knownTypes = true) →
                    Env.stateSubstInfo.subst.RangeKnown C.knownTypes →
                      Lambda.LExpr.checkContextTypesClosed Env = true →
                        Core.AmbientTypesKnown C.knownTypes Env →
                          proc.CFGAnalysesCorrect →
                            Core.TypeSpec.ProcWellTyped (Core.Program.resolveSigs (Lambda.TEnv.context Env).aliases p)
                                (Lambda.LContext.resolveTable (Lambda.TEnv.context Env).aliases C)
                                (Lambda.TEnv.context Env).dealias.types proc' ∧
                              Core.TypeSpec.ProcNamesWF (Core.Program.resolveSigs (Lambda.TEnv.context Env).aliases p)
                                proc'
-/
#guard_msgs (whitespace := lax) in
#check @Core.Procedure.typeCheck_sound_output

/--
info: Core.Procedure.typeCheckIn_sound_output : ∀ (scope progSigs : Thunk (Std.HashSet String))
  (C : Core.Expression.TyContext) (Env Env' : Core.Expression.TyEnv) (p : Core.Program) (proc proc' : Core.Procedure)
  (md : Imperative.MetaData Core.Expression),
  Core.Procedure.typeCheckIn scope progSigs C Env p proc md = Except.ok (proc', Env') →
    (∀ (n : String), n ∈ Core.scopeTyNames C Env → n ∈ scope.get) →
      (∀ (n : String), n ∈ p.procSigTyNames → n ∈ progSigs.get) →
        Lambda.LExpr.TEnvWF Env →
          Lambda.FactorySigWF C.functions →
            (Lambda.TEnv.context Env).AliasesResolved →
              Lambda.MonoScope (Lambda.TEnv.context Env) →
                (∀ (al : Lambda.TypeAlias),
                    al ∈ (Lambda.TEnv.context Env).aliases → C.knownTypes.containsName al.name = false) →
                  Lambda.FactorySigsFixed (Lambda.TEnv.context Env).aliases C.functions →
                    C.knownTypes["arrow"]? = some 2 →
                      (∀ (c : Lambda.LConst), c.isPrimitive = true → c.ty.knownInstance C.knownTypes = true) →
                        Env.stateSubstInfo.subst.RangeKnown C.knownTypes →
                          Lambda.LExpr.checkContextTypesClosed Env = true →
                            Core.AmbientTypesKnown C.knownTypes Env →
                              proc.CFGAnalysesCorrect →
                                Core.TypeSpec.ProcWellTyped
                                    (Core.Program.resolveSigs (Lambda.TEnv.context Env).aliases p)
                                    (Lambda.LContext.resolveTable (Lambda.TEnv.context Env).aliases C)
                                    (Lambda.TEnv.context Env).dealias.types proc' ∧
                                  Core.TypeSpec.ProcNamesWF
                                    (Core.Program.resolveSigs (Lambda.TEnv.context Env).aliases p) proc'
-/
#guard_msgs (whitespace := lax) in
#check @Core.Procedure.typeCheckIn_sound_output

/--
info: @Core.CFG.typeCheck_sound_output : ∀ {C : Core.Expression.TyContext} {Env : Core.Expression.TyEnv} {P : Core.Program}
  {proc : Core.Procedure} {cfg : Core.DetCFG} {sourceLoc : Strata.FileRange}
  {res : Core.DetCFG × Core.Expression.TyEnv},
  Core.CFG.AnalysesCorrectFor cfg →
    Core.CFG.typeCheck C Env P proc cfg sourceLoc = Except.ok res →
      Lambda.LExpr.TEnvWF Env →
        Lambda.FactorySigWF C.functions →
          (Lambda.TEnv.context Env).AliasesResolved →
            (Lambda.TEnv.context Env).types ≠ [] →
              Lambda.MonoScope (Lambda.TEnv.context Env) →
                (∀ (al : Lambda.TypeAlias),
                    al ∈ (Lambda.TEnv.context Env).aliases → C.knownTypes.containsName al.name = false) →
                  Lambda.FactorySigsFixed (Lambda.TEnv.context Env).aliases C.functions →
                    C.knownTypes["arrow"]? = some 2 →
                      C.knownTypes["bool"]? = some 0 →
                        Lambda.LExpr.LiteralTysKnown C →
                          Env.stateSubstInfo.subst.RangeKnown C.knownTypes →
                            Core.AmbientTypesKnown C.knownTypes Env →
                              Lambda.LExpr.checkContextTypesClosed Env = true →
                              ∃ Γ,
                                Core.TypeSpec.CFGWellTypedWith
                                  (Core.Program.resolveSigs (Lambda.TEnv.context Env).aliases P)
                                  (Lambda.LContext.resolveTable (Lambda.TEnv.context Env).aliases C)
                                  ((Lambda.TEnv.context Env).dealias.subst res.snd.stateSubstInfo.subst).types res.fst
                                  (fun l => (Imperative.CFG.reachableLabels cfg).contains l = true) Γ
-/
#guard_msgs (whitespace := lax) in
#check @Core.CFG.typeCheck_sound_output

/-! ## Progress

Progress for type-checked programs, and for structured and control-flow graph runs, depends only on
the standard axioms. `Core.typeCheck_progress` assumes the graph-analyses hypothesis, as the output
theorems do. -/

/--
info: 'Core.typeCheck_progress' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.typeCheck_progress

/--
info: 'Core.TypeSpec.cfgStep_progress' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.TypeSpec.cfgStep_progress

/--
info: 'Core.TypeSpec.cfg_reachable_configs_progress_forever' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.TypeSpec.cfg_reachable_configs_progress_forever

/--
info: 'Core.TypeSpec.reachable_configs_progress_forever' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.TypeSpec.reachable_configs_progress_forever

/--
info: 'Core.TypeSpec.coreStep_progress_forever' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.TypeSpec.coreStep_progress_forever

/--
info: 'Core.TypeSpec.cfgStep_progress_forever' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.TypeSpec.cfgStep_progress_forever

/--
info: @Core.typeCheck_progress : ∀ {options : Core.VerifyOptions} {program program' : Core.Program},
  Core.typeCheck options program = Except.ok program' →
    program.CFGAnalysesCorrect →
      ∀ {proc : Core.Procedure} {md : Imperative.MetaData Core.Expression},
        Core.Decl.proc proc md ∈ program'.decls →
          ∀ {π : String → Option Core.Procedure},
            (∀ (n : String) (p : Core.Procedure),
                Core.Program.Procedure.find? program'
                      (have s := n;
                      { name := s, metadata := () }) =
                    some p →
                  π n = some p) →
              ∀ {tys : List Core.Expression.Ty},
                (∀ (ty : Core.Expression.Ty), ty ∈ tys → Lambda.LTy.GroundMono ty) →
                  ∀ {inst : Core.Procedure},
                    proc.instantiateTypes tys = some inst →
                      ∀ {ρ : Imperative.Env Core.Expression},
                        Imperative.StoreHasTyping ρ.factory ρ.store
                            (Strata.Util.HMaps.find?
                              (Core.TypeSpec.procBodyScopes Lambda.TEnv.default.context.types inst)) →
                          Imperative.StoreFresh ρ.store
                              (Strata.Util.HMaps.find?
                                (Core.TypeSpec.procBodyScopes Lambda.TEnv.default.context.types inst)) →
                            (∀ (ss : List (Imperative.Stmt Core.Expression Core.Command)) (opq : Bool),
                                inst.body = Imperative.Body.structured ss opq →
                                  ∀ (evs : List (Imperative.Event Core.Expression))
                                    (cfg : Imperative.Config Core.Expression (Imperative.CmdExt Core.Expression)),
                                    Core.CoreStepStarE π (Imperative.Config.stmt (Imperative.Stmt.block "" ss #[]) ρ)
                                        evs cfg →
                                      (∃ ρ', cfg = Imperative.Config.terminal ρ') ∨
                                        (∃ evs' cfg', Core.CoreStepE π cfg evs' cfg') ∨ Core.CallRunsForever π cfg) ∧
                              ∀ (g : Imperative.DetCFG Core.Expression Core.Command) (opq : Bool),
                                inst.body = Imperative.Body.cfg g opq →
                                  ∀ (evs : List (Imperative.Event Core.Expression))
                                    (c : Imperative.CFGConfig String Core.Command Core.Expression),
                                    Imperative.StepCFGStarE Core.Expression (Core.EvalCommandE π)
                                        (Imperative.CFGConfig.atBlock g g.entry ρ) evs c →
                                      (∃ ρ', c = Imperative.CFGConfig.terminal ρ') ∨
                                        (∃ evs' c',
                                            Imperative.StepCFGE Core.Expression (Core.EvalCommandE π) c evs' c') ∨
                                          Core.CFGCallRunsForever π c
-/
#guard_msgs (whitespace := lax) in
#check @Core.typeCheck_progress
