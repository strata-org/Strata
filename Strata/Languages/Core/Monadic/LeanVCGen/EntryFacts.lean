/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.LeanVCGen.EvalLemmas
public import Strata.Languages.Core.Monadic.ExecAgree
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.LTy
import all Strata.Languages.Core.Factory
import Strata.DL.Lambda.FactoryProps

/-! # Facts about the entry environment of a procedure

What a procedure body may assume of its entry environment `ρ₀`, read from
`ProcEntryEnv params q p proc ρ₀` and the factory pin
`ρ₀.factory.factory = p.factoryBeforeProcedure q`, in a form that rewriting tactics can use:

- every input, output and `old` snapshot holds a value of its declared type: an integer for `int`,
  a Boolean for `bool` (`EntryVal`, `entryVals`, `entry_int`, `entry_bool`);
- every precondition evaluates to `true` (`entry_preconditions`);
- the factory resolves Core's Int and Boolean operators to Core's built-in functions, since
  `Program.factoryBeforeProcedure` extends `Core.Factory` by `pushIfNew`, which keeps every
  function already present (`coreOpsResolve_factoryBeforeProcedure`, `entry_ops`).

Key definitions: `EntryVal`. Key theorems: `entryVals`, `entry_preconditions`, `entry_ops`,
`coreOpsResolve_factoryBeforeProcedure`.
-/

namespace Core.Monadic.LeanVCGen

open Core Core.Monadic Core.Specification Imperative Lambda

public section

/-! ## Operator resolution in the factory before a procedure -/

/-- Adding a function with `pushIfNew` keeps every function the factory already resolves. -/
private theorem getElem?_pushIfNew {T : LExprParams} {F : Lambda.Factory T} {g fn : LFunc T}
    {n : String} (h : F[n]? = some fn) : (F.pushIfNew g)[n]? = some fn := by
  unfold FactoryG.pushIfNew
  split
  · exact h
  · rename_i hnew
    rw [FactoryG.push_mem_match]
    have hne : n ≠ g.name.name := fun he => hnew (he ▸ FactoryG.getElem?_some_implies_mem h)
    simp only [hne, ↓reduceIte, h]

/-- Adding the functions of a declaration keeps every function the factory already resolves. -/
private theorem getElem?_addFunctionsToFactory {F : Lambda.Factory CoreLParams} {d : Decl}
    {fn : LFunc CoreLParams} {n : String} (h : F[n]? = some fn) :
    (d.addFunctionsToFactory F)[n]? = some fn := by
  unfold Decl.addFunctionsToFactory
  split
  · exact getElem?_pushIfNew h
  · rename_i fs _
    induction fs generalizing F with
    | nil => exact h
    | cons f fs ih => exact ih (getElem?_pushIfNew h)
  · exact h

/-- Folding `pushIfNew` keeps every function the factory already resolves. -/
private theorem getElem?_foldl_pushIfNew {T : LExprParams} {F : Lambda.Factory T} {fn : LFunc T}
    {n : String} (l : List (LFunc T)) (h : F[n]? = some fn) :
    (l.foldl FactoryG.pushIfNew F)[n]? = some fn := by
  induction l generalizing F with
  | nil => exact h
  | cons g l ih => exact ih (getElem?_pushIfNew h)

/-- Adding the functions of a declaration to the runtime factory, a datatype block's generated
    functions included, keeps every function the factory already resolves. -/
private theorem getElem?_addToRuntimeFactory {F : Lambda.Factory CoreLParams} {d : Decl}
    {fn : LFunc CoreLParams} {n : String} (h : F[n]? = some fn) :
    (d.addToRuntimeFactory F)[n]? = some fn := by
  unfold Decl.addToRuntimeFactory
  split
  · split
    · simp only [FactoryG.append]
      exact (Array.foldl_toList ..).symm ▸ getElem?_foldl_pushIfNew _ h
    · exact h
  · exact getElem?_addFunctionsToFactory h

/-- The factory before a procedure resolves every function `Core.Factory` resolves, to the same
    function. -/
theorem factoryBeforeProcedure_getElem? (p : Program) (q : String) {fn : LFunc CoreLParams}
    {n : String} (h : Core.Factory[n]? = some fn) :
    (p.factoryBeforeProcedure q)[n]? = some fn := by
  unfold Program.factoryBeforeProcedure
  generalize Core.Factory = F at h
  induction p.declsBeforeProcedure q generalizing F with
  | nil => exact h
  | cons d ds ih => exact ih _ (getElem?_addToRuntimeFactory h)

/-- A built-in function is found in `Core.Factory` under its name. -/
private theorem coreFactory_getElem? {wf : WFLFunc CoreLParams}
    (h : wf ∈ Core.WFFactoryArray.toList) : Core.Factory[wf.func.name.name]? = some wf.func := by
  have hCore : Core.Factory = Lambda.FactoryG.ofArray (Core.WFFactoryArray.map (·.func)) := rfl
  rw [hCore]
  exact Lambda.FactoryG.get?_ofArray_of_mem (Array.mem_map.mpr ⟨wf, Array.mem_def.mpr h, rfl⟩)
    Core.WFFactoryArray_func_name_nodup

/-- Proves that a built-in function is a member of `Core.WFFactoryArray`. -/
local macro "core_mem" : tactic => `(tactic|
  (simp only [Core.WFFactoryArray, Array.toList_appendList]
   repeat (first | exact List.Mem.head _ | apply List.mem_append_left | apply List.Mem.tail)))

/-- `Core.Factory` resolves Core's Int and Boolean operators to its built-in functions. -/
theorem coreOpsResolve_core : CoreOpsResolve Core.Factory :=
  ⟨coreFactory_getElem? (wf := Lambda.intAddFunc) (by core_mem),
    coreFactory_getElem? (wf := Lambda.intSubFunc) (by core_mem),
    coreFactory_getElem? (wf := Lambda.intMulFunc) (by core_mem),
    coreFactory_getElem? (wf := Lambda.intDivFunc) (by core_mem),
    coreFactory_getElem? (wf := Lambda.intModFunc) (by core_mem),
    coreFactory_getElem? (wf := Lambda.intLtFunc) (by core_mem),
    coreFactory_getElem? (wf := Lambda.intLeFunc) (by core_mem),
    coreFactory_getElem? (wf := Lambda.intGtFunc) (by core_mem),
    coreFactory_getElem? (wf := Lambda.intGeFunc) (by core_mem),
    coreFactory_getElem? (wf := Lambda.boolAndFunc) (by core_mem),
    coreFactory_getElem? (wf := Lambda.boolOrFunc) (by core_mem),
    coreFactory_getElem? (wf := Lambda.boolImpliesFunc) (by core_mem),
    coreFactory_getElem? (wf := Lambda.boolNotFunc) (by core_mem)⟩

/-- The factory before a procedure resolves Core's Int and Boolean operators to Core's built-in
    functions. -/
theorem coreOpsResolve_factoryBeforeProcedure (p : Program) (q : String) :
    CoreOpsResolve (p.factoryBeforeProcedure q) :=
  have h := coreOpsResolve_core
  ⟨factoryBeforeProcedure_getElem? p q h.add, factoryBeforeProcedure_getElem? p q h.sub,
    factoryBeforeProcedure_getElem? p q h.mul, factoryBeforeProcedure_getElem? p q h.div,
    factoryBeforeProcedure_getElem? p q h.mod, factoryBeforeProcedure_getElem? p q h.lt,
    factoryBeforeProcedure_getElem? p q h.le, factoryBeforeProcedure_getElem? p q h.gt,
    factoryBeforeProcedure_getElem? p q h.ge, factoryBeforeProcedure_getElem? p q h.and,
    factoryBeforeProcedure_getElem? p q h.or, factoryBeforeProcedure_getElem? p q h.implies,
    factoryBeforeProcedure_getElem? p q h.not⟩

/-! ## Entry facts -/

/-- What the entry environment's store holds for the variable `x` of declared type `ty`: an
    integer of the factory `f` for `int`, a Boolean of `f` for `bool`, and a value of type `ty`
    otherwise. -/
@[expose] def EntryVal (f : Expression.Factory) (σ : CoreStore) (x : CoreIdent) (ty : LMonoTy) :
    Prop :=
  if ty = .tcons "int" [] then ∃ i, σ x = some (SemValue.ofInt f.model.tcInterp i)
  else if ty = .tcons "bool" [] then ∃ b, σ x = some (SemValue.ofBool f.model.tcInterp b)
  else ∃ v, σ x = some v ∧ HasVal.valueOfTy f v (.forAll [] ty)

/-- An entry environment of `proc` is well formed for `proc`. -/
private theorem procEntryEnv_wf {params : Core.Logic.InitEnvWFParams} {q : String} {p : Program}
    {proc : Procedure} {ρ₀ : Imperative.Env Expression} (h : ProcEntryEnv params q p proc ρ₀) :
    ProcEnvWF params proc ρ₀ :=
  h.1

/-- A value of type `ty` held by `x` is what `EntryVal` says. -/
private theorem entryVal_of_valueOfTy {f : Expression.Factory} {σ : CoreStore} {x : CoreIdent}
    {ty : LMonoTy} {v : Expression.Val} (hx : σ x = some v)
    (hv : HasVal.valueOfTy f v (.forAll [] ty)) : EntryVal f σ x ty := by
  obtain ⟨htc, hty⟩ := hv
  have hty' : ty = v.sort.toMonoTy := Option.some.inj hty
  unfold EntryVal
  split
  · rename_i hi
    obtain ⟨i, hi⟩ := SemValue.exists_ofInt (v := v) (hty' ▸ hi)
    exact ⟨i, hx.trans (htc ▸ hi ▸ rfl)⟩
  · split
    · rename_i hb
      obtain ⟨tc, s, val⟩ := v
      obtain rfl : s = .bool := LSort.toMonoTy_injective (t := .bool) (hty' ▸ hb)
      exact ⟨val, hx.trans (htc ▸ rfl)⟩
    · exact ⟨v, hx, htc, hty⟩

/-- **Store typing at entry.** Every input, output and `old` snapshot of `proc` holds, in an
    entry environment of `proc`, what `EntryVal` says for its declared type. -/
theorem entryVals {params : Core.Logic.InitEnvWFParams} {q : String} {p : Program}
    {proc : Procedure} {ρ₀ : Imperative.Env Expression} (h : ProcEntryEnv params q p proc ρ₀) :
    ∀ it ∈ procVerifyInitIdents proc, EntryVal ρ₀.factory ρ₀.store it.1 it.2 := by
  intro it hit
  obtain ⟨v, hx, hv⟩ := (procEntryEnv_wf h).storeDefinedAndWellTyped it.1 it.2 hit
  exact entryVal_of_valueOfTy hx hv

/-- Every input of `proc` holds, in an entry environment of `proc`, what `EntryVal` says for its
    declared type. -/
theorem entry_inputs {params : Core.Logic.InitEnvWFParams} {q : String} {p : Program}
    {proc : Procedure} {ρ₀ : Imperative.Env Expression} (h : ProcEntryEnv params q p proc ρ₀) :
    ∀ it ∈ proc.header.inputs.toList, EntryVal ρ₀.factory ρ₀.store it.1 it.2 :=
  fun it hit => entryVals h it (List.mem_append_left _ (List.mem_append_left _ hit))

/-- Every output of `proc` holds, in an entry environment of `proc`, what `EntryVal` says for its
    declared type. -/
theorem entry_outputs {params : Core.Logic.InitEnvWFParams} {q : String} {p : Program}
    {proc : Procedure} {ρ₀ : Imperative.Env Expression} (h : ProcEntryEnv params q p proc ρ₀) :
    ∀ it ∈ proc.header.outputs.toList, EntryVal ρ₀.factory ρ₀.store it.1 it.2 :=
  fun it hit => entryVals h it (List.mem_append_left _ (List.mem_append_right _ hit))

/-- The `old` snapshot of every in-out parameter of `proc` holds, in an entry environment of
    `proc`, what `EntryVal` says for the parameter's declared type. -/
theorem entry_olds {params : Core.Logic.InitEnvWFParams} {q : String} {p : Program}
    {proc : Procedure} {ρ₀ : Imperative.Env Expression} (h : ProcEntryEnv params q p proc ρ₀) :
    ∀ it ∈ proc.header.getInoutParams.toList,
      EntryVal ρ₀.factory ρ₀.store (CoreIdent.mkOld it.1.name) it.2 :=
  fun _ hit => entryVals h _ (List.mem_append_right _ (List.mem_map_of_mem hit))

/-- A variable of declared type `int` holds an integer of the entry factory. -/
theorem entry_int {params : Core.Logic.InitEnvWFParams} {q : String} {p : Program}
    {proc : Procedure} {ρ₀ : Imperative.Env Expression} (h : ProcEntryEnv params q p proc ρ₀)
    {x : CoreIdent} (hx : (x, .tcons "int" []) ∈ procVerifyInitIdents proc) :
    ∃ i, ρ₀.store x = some (SemValue.ofInt ρ₀.factory.model.tcInterp i) := by
  have hv := entryVals h _ hx
  simpa [EntryVal] using hv

/-- A variable of declared type `bool` holds a Boolean of the entry factory. -/
theorem entry_bool {params : Core.Logic.InitEnvWFParams} {q : String} {p : Program}
    {proc : Procedure} {ρ₀ : Imperative.Env Expression} (h : ProcEntryEnv params q p proc ρ₀)
    {x : CoreIdent} (hx : (x, .tcons "bool" []) ∈ procVerifyInitIdents proc) :
    ∃ b, ρ₀.store x = some (SemValue.ofBool ρ₀.factory.model.tcInterp b) := by
  have hv := entryVals h _ hx
  simpa [EntryVal] using hv

/-- **Preconditions at entry.** Every precondition of `proc` evaluates to `true` in an entry
    environment of `proc`. -/
theorem entry_preconditions {params : Core.Logic.InitEnvWFParams} {q : String} {p : Program}
    {proc : Procedure} {ρ₀ : Imperative.Env Expression} (h : ProcEntryEnv params q p proc ρ₀) :
    ∀ lc ∈ proc.spec.preconditions.toList,
      LExpr.denoteEval ρ₀.factory ρ₀.store lc.2.expr =
        some (SemValue.ofBool ρ₀.factory.model.tcInterp true) :=
  fun lc hlc => (procEntryEnv_wf h).preconditionsHold lc.1 lc.2 hlc

/-- **Operators at entry.** An entry factory over the factory before the procedure resolves Core's
    Int and Boolean operators to Core's built-in functions. -/
theorem entry_ops {p : Program} {q : String} {ρ₀ : Imperative.Env Expression}
    (hF : ρ₀.factory.factory = p.factoryBeforeProcedure q) : CoreOpsResolve ρ₀.factory.factory :=
  hF ▸ coreOpsResolve_factoryBeforeProcedure p q

end -- public section

end Core.Monadic.LeanVCGen
