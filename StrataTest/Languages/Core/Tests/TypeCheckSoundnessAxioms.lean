/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Typing.Soundness

/-! # Axioms of the Core typechecker soundness theorems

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

/-! ## The dominator hypothesis

The output theorems assume that `computeIdoms` is correct for the input's CFG bodies
(`Program.CFGIdomsCorrect`, `Procedure.CFGIdomsCorrect`, `ComputeIdomsCorrectFor`); a program
without CFG bodies meets this (`Program.CFGIdomsCorrect.of_no_cfg`). The signatures below pin it;
`typeCheck_callsWellFormed` does not assume it. -/

/--
info: Core.typeCheck_sound_output : ∀ (options : Core.VerifyOptions) (program program' : Core.Program),
  Core.typeCheck options program = Except.ok program' →
    program.CFGIdomsCorrect →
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
    program.CFGIdomsCorrect →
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
                          program.CFGIdomsCorrect →
                            Core.TypeSpec.ProgramWellTyped
                                (Lambda.LContext.resolveTable (Lambda.TEnv.context Env).aliases C)
                                (Lambda.TEnv.context Env).dealias.types program' ∧
                              Core.TypeSpec.ProgramNamesWF
                                (Lambda.LContext.resolveTable (Lambda.TEnv.context Env).aliases C) program'
-/
#guard_msgs (whitespace := lax) in
#check @Core.Program.typeCheck_sound_output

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
                          proc.CFGIdomsCorrect →
                            Core.TypeSpec.ProcWellTyped (Core.Program.resolveSigs (Lambda.TEnv.context Env).aliases p)
                                (Lambda.LContext.resolveTable (Lambda.TEnv.context Env).aliases C)
                                (Lambda.TEnv.context Env).dealias.types proc' ∧
                              Core.TypeSpec.ProcNamesWF (Core.Program.resolveSigs (Lambda.TEnv.context Env).aliases p)
                                proc'
-/
#guard_msgs (whitespace := lax) in
#check @Core.Procedure.typeCheck_sound_output

/--
info: @Core.CFG.typeCheck_sound_output : ∀ {C : Core.Expression.TyContext} {Env : Core.Expression.TyEnv} {P : Core.Program}
  {proc : Core.Procedure} {cfg : Core.DetCFG} {sourceLoc : Strata.FileRange}
  {res : Core.DetCFG × Core.Expression.TyEnv},
  Imperative.CFG.ComputeIdomsCorrectFor cfg →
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
