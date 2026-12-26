/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.DL.Imperative.Monadic.Sound

/-! # Contract-mode soundness without `LawfulHasVal`

A pure expression language `Toy` with one type and three values: `a` and `b` are values of the
factory, `d` is not, and all three have the type. `Toy` is not `LawfulHasVal`.

From the configuration `c₀`, the contract call `call q(out z)` with `z ↦ a`, the oracle `ω`
havocs the output formal of `q` to `d`. `d` shares a type with `a`, but the write-back rejects it
as no value, so the havoc keeps the formal's current value `a` (`opaqueCall`), and the run ends
normally with `z ↦ a` (`denote_normal`). Its observation is a relational observation
(`relObs`), by `denote_sound`, which holds for every `P`.
-/

namespace Imperative.Monadic.NonLawfulHasValTest

open Imperative Imperative.Monadic Strata.Semantics.Monadic

/-- The values: `a` and `b` are values of the factory, `d` is not. -/
inductive V where
  | a | b | d
deriving DecidableEq

/-- The pure expression language: `Bool` expressions, one type, the values `V`. -/
abbrev Toy : PureExpr where
  Ident := String
  Location := String
  ofIdent := fun x => x
  toIdent? := some
  renameLoc := fun f x => f x
  EqIdent := inferInstance
  Expr := Bool
  Ty := Unit
  ExprMetadata := Unit
  TyEnv := Unit
  TyContext := Unit
  Factory := Unit
  Val := V
  eval _ _ e := some (if e then .a else .b)

/-- Booleans of `Toy`: `a` is true, `b` is false; every value has the one type, and `d` is not a
    value. -/
instance : HasBoolOps Toy where
  value _ v := v ≠ .d
  valueOfTy _ _ _ := True
  tt := true
  ff := false
  tt_is_not_ff := Bool.noConfusion
  boolTy := ()
  ttVal _ := .a
  ffVal _ := .b
  ttVal_ne_ffVal _ := V.noConfusion
  boolIsValOfTy _ := ⟨trivial, trivial⟩
  not e := !e
  and e₁ e₂ := e₁ && e₂
  or e₁ e₂ := e₁ || e₂
  imp e₁ e₂ := !e₁ || e₂

/-- No expression is a variable. -/
instance : HasFvar Toy where
  mkFvar _ := true
  mkTypedFvar _ _ := true
  getFvar _ := none

/-- Expressions have no free variables. -/
instance : HasFvars Toy where
  getFvars _ := []
  getTypedFvars _ := []

/-- The `old` name of `x` is `x@old`. -/
instance : HasOldIdent Toy where
  mkOld x := x ++ "@old"

/-- The one procedure header: `q` has no inputs and the output `r`. -/
instance : ProcedureHeader Toy Unit where
  name _ := "q"
  inputParams _ := []
  outputParams _ := ["r"]

/-- `Toy` is not `LawfulHasVal`: `d` has a type and is not a value. -/
theorem not_valueOfTy_isVal :
    ¬ ∀ f v ty, HasVal.valueOfTy (P := Toy) f v ty → HasVal.value (P := Toy) f v :=
  fun h => h () .d () trivial rfl

/-- A procedure is its own instance at any type arguments. -/
instance : ProcedureTypeInstantiation Toy Unit where
  instantiate p _ := some p

/-- The procedure `q`: no contract, an empty body. -/
def q : Procedure Toy (CmdExt Toy) Unit :=
  { header := (), spec := default, body := .structured [] false }

/-- The procedure table: every name is `q`. -/
def π : String → Option (Procedure Toy (CmdExt Toy) Unit) := fun _ => some q

/-- The call `call q(out z)`. -/
def callQ : CmdExt Toy := .call "q" none [.outArg "z"] #[]

/-- The caller's environment: `z ↦ a`. -/
def ρ : Env Toy := ⟨fun x => if x = "z" then some V.a else none, ()⟩

/-- The configuration running the call. -/
def c₀ : AnyConfig Toy (CmdExt Toy) := .stmt (.stmt (.cmd callQ) ρ)

/-- The oracle: every value choice is `d`. -/
def ω : Oracle Toy (Runtime.ofPure Toy) := ⟨fun _ _ => V.d, fun _ _ => false⟩

/-- The check reading that accepts every event. -/
def chk : Event Toy → Bool := fun _ => true

/-- The store binding only `x`, to `v`. -/
def only (x : String) (v : V) : SemanticStore Toy := fun y => if y = x then some v else none

/-- The first machine step from `c₀` in contract mode with the oracle `ω` ends the call: the
    oracle value `d` gives no write-back, so the output formal keeps its value `a`, which is
    written back to `z`. -/
theorem mon_step : ∃ ρ' s, Machine.step (Runtime.ofPure Toy) π .contract chk
    ⟨[], "q", MAnyConfig.ofConfig c₀⟩ (MState.init ω) =
      some (.ok (.inl ⟨[], "q", .stmt (.terminal ρ')⟩), s) ∧ ρ'.store "z" = some .a ∧
      s.trace = [] := by
  have hva : (Runtime.ofPure Toy).isVal () .a = true := isVal_ofPure.2 V.noConfusion
  have hvd : (Runtime.ofPure Toy).isVal () .d = false :=
    Bool.eq_false_iff.2 fun h => isVal_ofPure.1 h rfl
  have hst : ∀ v w, (Runtime.ofPure Toy).storedTy () v w = true :=
    fun _ _ => storedTy_ofPure.2 ⟨(), trivial, trivial⟩
  have hin : ProcedureHeader.inputParams (P := Toy) () = [] := rfl
  have hout : ProcedureHeader.outputParams (P := Toy) () = ["r"] := rfl
  have hq : Calls.typeInstantiatedCallee π "q" none = some q := rfl
  rw [show MAnyConfig.ofConfig c₀ = .stmt (.stmt (.cmd callQ) (REnv.ofEnv ρ)) from rfl,
    Machine.step_nonFinal (Runtime.ofPure Toy) π .contract chk _
    (show (MAnyConfig.stmt (.stmt (.cmd callQ) (REnv.ofEnv ρ))).NonFinal from
      ⟨fun _ h => (nomatch h), fun _ _ h => nomatch h⟩)]
  simp only [Machine.advance, MAnyConfig.step, MConfig.step, cmdStep, contractCall, callQ, hq,
    callEntry_eq, M.map_apply, M.bind_apply, M.ofOption_apply]
  simp only [callEntryO, REnv.ofEnv, ρ, Calls.getInputExprs, List.filterMap_cons_none,
    List.filterMap_nil, evalExprsO, CallArg.getOutArgs, Option.some.injEq,
    List.filterMap_cons_some, readValuesO, ↓reduceIte, Option.map_some, Option.bind_some, hva, q,
    hin, Calls.inoutParams, hout, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
    List.filter_nil, Calls.outputOnlyParams, decide_false, Bool.not_false,
    List.filter_cons_of_pos, initStatesO, Option.isNone_iff_eq_none, Option.map_ite, MState.init,
    ω, opaqueCall, havocCandidates, bind_pure_comp, map_pure, opaqueStores, callExitO,
    CallArg.getLhs, List.nodup_cons, not_false_eq_true, List.nodup_nil, and_self, decide_true,
    Option.map_bind, RStore.withOld, List.find?_nil, RStore.update, havocWith, hst,
    Function.comp_apply, storedTys, Bool.and_self, updateStatesO, Option.isSome_some,
    Option.or_some, Functor.map_map, M.map_apply, pick_apply, hvd, Bool.false_eq_true,
    Option.bind_none, Option.getD_none, preEvents, assertThenAssumeEventsR, Calls.checksAtCall,
    MetaData.setCallSiteFileRange_empty, List.map_id_fun', id_eq, assumeEventsR, M.pure_apply,
    CmdStep.toCfg, Machine.afterStep, deliver]
  exact ⟨⟨RStore.update (fun x => if x = "z" then some V.a else none) "z" V.a, ()⟩,
    (MState.init ω).visit (.havoc "q" callQ "r"), rfl, rfl, rfl⟩

/-- The monadic contract-mode run from `c₀` with the oracle `ω` ends normally with `z ↦ a` and an
    empty trace. -/
theorem denote_normal : ∃ ρ' s, denote (Runtime.ofPure Toy) π .contract chk "q"
    (MAnyConfig.ofConfig c₀) (MState.init ω) = some (.ok (.normal ρ'), s) ∧
      ρ'.store "z" = some .a ∧ s.trace = [] := by
  obtain ⟨ρ', s, hs, hz, ht⟩ := mon_step
  refine ⟨ρ', s, ?_, hz, ht⟩
  unfold denote
  rw [iter_unfold, hs]
  dsimp only
  rw [iter_unfold]
  rfl

/-- The observation of that monadic run is a relational observation of `c₀` in contract mode,
    although `Toy` is not `LawfulHasVal`. -/
theorem relObs : RelObs π .contract chk c₀ (Obs.ofRun (denote (Runtime.ofPure Toy) π
    .contract chk "q" (MAnyConfig.ofConfig c₀) (MState.init ω))) :=
  denote_sound π .contract chk "q" ω c₀ fun _ _ _ _ h => nomatch h

/-- info: 'Imperative.Monadic.NonLawfulHasValTest.not_valueOfTy_isVal' does not depend on any axioms -/
#guard_msgs in #print axioms not_valueOfTy_isVal

/-- info: 'Imperative.Monadic.NonLawfulHasValTest.denote_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms denote_normal

/-- info: 'Imperative.Monadic.NonLawfulHasValTest.relObs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms relObs

end Imperative.Monadic.NonLawfulHasValTest
