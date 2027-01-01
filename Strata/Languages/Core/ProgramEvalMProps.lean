/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.ProgramEvalM
public import Strata.DL.Lambda.FactoryProps
import Strata.DL.Lambda.Denote.FactoryMapProps
public import Strata.DL.Lambda.Denote.LExprDenote
import all Strata.Languages.Core.ProgramEvalM
import all Strata.Languages.Core.InterpreterEval
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.Assumptions
import Strata.DL.Lambda.OperationalSemanticsProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.LExprCtorsInProps
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.Languages.Core.FactoryEvalSoundWF

/-! # The factory `Program.defineAdded` gives `EvalM`

`Program.interpretEntriesEval` runs a program under `EvalM` with the factory
`defineAddedFactory names F`: `F` with each bodiless function named in `names` given the default
of its output type as its body (`withDefaultBody`) when the result passes `userFuncChecked`. That
factory meets every condition that the soundness theorems of `runCoreEvalWith`
(`runCoreEvalWith_sound`, `runCoreEvalWith_sound_execute`) ask of the factory `F₀` the run starts
from, whenever `F` meets those that `evalFactoryWF_of_userFuncs` turns into them:

- it is well formed (`defineAddedFactory_factoryWF`), and each of its functions is a function of
  `Core.Factory` or meets `UserFuncWF` when each function of `F` does
  (`defineAddedFactory_userFuncs`), so it meets `EvalFactoryWF`
  (`defineAddedFactory_evalFactoryWF`);
- it binds every name that `F` binds to a function with a concrete evaluator, `"Bool.Not"`
  included, to the same function (`defineAddedFactory_bindsTo`).

A function given a body had none in `F`, and the functions keep their names, signatures,
evaluators, axioms and constructors, so every model of `defineAddedFactory names F` is a model
of `F` with the same interpretation (`Interp.ofDefineAddedFactory`): it interprets the functions
given a body by their default value, which `F` leaves free. The soundness theorems quantify over
the models of `evalFactory` of the factory the run starts from; that a model of
`evalFactory (defineAddedFactory names F)` gives one of `evalFactory F` is not proved.

Key definitions: `Interp.ofDefineAddedFactory`. Key theorems: `defineAddedFactory_factoryWF`,
`defineAddedFactory_userFuncs`, `defineAddedFactory_evalFactoryWF`,
`defineAddedFactory_bindsTo`. -/

namespace Core

open Lambda

public section

namespace Program

variable {names : Std.HashSet String} {F : Lambda.Factory CoreLParams}

/-- A default value has no free variables. -/
private theorem defaultValueIn_getVars {ty : LMonoTy} {v : Expression.Expr}
    (h : defaultValueIn F ty = some v) : LExpr.LExpr.getVars v = [] := by
  unfold defaultValueIn at h
  split at h
  · rename_i hc
    cases h
    unfold defaultCanonicalValue at hc
    split at hc <;> cases hc <;> (unfold LExpr.LExpr.getVars; rfl)
  · obtain ⟨-, hv⟩ := Option.filter_eq_some_iff.1 h
    exact isValue_getVars_nil F v (Bool.and_eq_true _ _ ▸ hv).1

/-- An expression `defaultBodyAt` gives has no free variables. -/
private theorem defaultBodyAt_getVars : ∀ {d : Nat} {ty : LMonoTy} {v : Expression.Expr},
    defaultBodyAt F d ty = some v → LExpr.LExpr.getVars v = []
  | 0, _, _, h => nomatch h
  | d + 1, ty, v, h => by
    have hfold : ∀ (args : List Expression.Expr) (acc : Expression.Expr),
        LExpr.LExpr.getVars acc = [] → (∀ a ∈ args, LExpr.LExpr.getVars a = []) →
        LExpr.LExpr.getVars (args.foldl (fun acc a => (.app default acc a : Expression.Expr)) acc)
          = [] := by
      intro args
      induction args with
      | nil => exact fun _ hacc _ => hacc
      | cons a args ih =>
        exact fun acc hacc h => ih _ (by simp [hacc, h a (by simp)]) fun b hb => h b (by simp [hb])
    unfold defaultBodyAt at h
    cases hd : defaultValueIn F ty with
    | some w => rw [hd] at h; cases h; exact defaultValueIn_getVars hd
    | none =>
      rw [hd] at h
      split at h
      · cases h
        unfold LExpr.LExpr.getVars; rfl
      · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
        simp [defaultBodyAt_getVars hb]
      · obtain ⟨f, -, hf⟩ := List.exists_of_findSome?_eq_some h
        dsimp only at hf
        split at hf
        · cases hf
        split at hf
        · split at hf
          · cases hf
          obtain ⟨S, -, hS⟩ := Option.bind_eq_some_iff.1 hf
          obtain ⟨args, hargs, rfl⟩ := Option.map_eq_some_iff.1 hS
          refine hfold _ _ (by unfold LExpr.LExpr.getVars; rfl) fun a ha => ?_
          have hmem : ∀ (xs : List LMonoTy) (as : List Expression.Expr),
              xs.mapM (defaultBodyAt F d) = some as →
                ∀ a ∈ as, ∃ x, defaultBodyAt F d x = some a := by
            intro xs
            induction xs with
            | nil => intro as h a ha; cases h; cases ha
            | cons x xs ih =>
              intro as h a ha
              simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
                Option.pure_def, Option.some.injEq] at h
              obtain ⟨b, hb, bs, hbs, rfl⟩ := h
              rcases List.mem_cons.1 ha with rfl | ha
              · exact ⟨x, hb⟩
              · exact ih bs hbs a ha
          obtain ⟨x, hx⟩ := hmem _ _ hargs a ha
          exact defaultBodyAt_getVars hx
        · cases hf
      · cases h

/-- A default body has no free variables. -/
private theorem defaultBodyValue_getVars {ty : LMonoTy} {v : Expression.Expr}
    (h : defaultBodyValue F ty = some v) : LExpr.LExpr.getVars v = [] :=
  defaultBodyAt_getVars h

/-- `defaultBodyIn names F` keeps a function, or gives a bodiless one a closed body `v` and the
    attribute `inline`, the result passing `userFuncChecked`. -/
private theorem defaultBodyIn_cases (fn : LFunc CoreLParams) :
    defaultBodyIn names F fn = fn ∨ (fn.body = none ∧ ∃ v, LExpr.LExpr.getVars v = [] ∧
      defaultBodyIn names F fn = { fn with body := some v, attr := fn.attr.push .inline } ∧
      userFuncChecked F (defaultBodyIn names F fn) = true) := by
  unfold defaultBodyIn withDefaultBody
  split
  · cases hb : fn.body with
    | some b => exact .inl rfl
    | none =>
      cases hv : defaultBodyValue F fn.output with
      | none => exact .inl rfl
      | some v =>
        dsimp only
        split
        · exact .inr ⟨rfl, v, defaultBodyValue_getVars hv, rfl, ‹_›⟩
        · exact .inl rfl
  · exact .inl rfl

/-- `defaultBodyIn names F fn` differs from `fn` in its body and attributes only. -/
private theorem defaultBodyIn_eq (fn : LFunc CoreLParams) :
    defaultBodyIn names F fn = { fn with
      body := (defaultBodyIn names F fn).body
      attr := (defaultBodyIn names F fn).attr } := by
  rcases defaultBodyIn_cases (names := names) (F := F) fn with h | ⟨-, v, -, h, -⟩ <;> rw [h]

/-- `defaultBodyIn names F` keeps a function with a body or with a concrete evaluator. -/
private theorem defaultBodyIn_of_ne {fn : LFunc CoreLParams}
    (h : fn.body ≠ none ∨ fn.concreteEval ≠ none) : defaultBodyIn names F fn = fn := by
  rcases defaultBodyIn_cases (names := names) (F := F) fn with he | ⟨hb, v, -, he, hc⟩
  · exact he
  · rw [he] at hc
    simp only [userFuncChecked, Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
    exact absurd hc.1.1.1 (h.resolve_left (· hb))

/-- `defaultBodyIn names F` keeps a constructor. -/
private theorem defaultBodyIn_of_isConstr {fn : LFunc CoreLParams} (h : fn.isConstr = true) :
    defaultBodyIn names F fn = fn := by
  rcases defaultBodyIn_cases (names := names) (F := F) fn with he | ⟨-, v, -, he, hc⟩
  · exact he
  · rw [he] at hc
    simp only [userFuncChecked, Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact absurd h (by rw [hc.1.1.2]; exact Bool.false_ne_true)

/-- `defaultBodyIn names F` keeps signatures. -/
private theorem defaultBodyIn_sig : LFuncG.SigPreserving (defaultBodyIn names F) :=
  fun fn => by rw [defaultBodyIn_eq fn]

/-- Under each name, `defineAddedFactory names F` holds `defaultBodyIn names F` of the function
    `F` holds. -/
private theorem getElem_defineAddedFactory {n : String} (h : n ∈ defineAddedFactory names F) :
    (defineAddedFactory names F)[n]'h = defaultBodyIn names F (F[n]'h) :=
  FactoryG.getElem_map h

/-- `defineAddedFactory names F` and `F` have the same constructors at every ground
    signature. -/
private theorem isGroundConstr_defineAddedFactory :
    ∀ n as s, (defineAddedFactory names F).isGroundConstr n as s = F.isGroundConstr n as s :=
  FactoryG.isGroundConstr_map defaultBodyIn_sig

/-- A function meeting `UserFuncWF` in `F` meets it in `defineAddedFactory names F`. -/
private theorem userFuncWF_defineAddedFactory {fn : LFunc CoreLParams} (h : UserFuncWF F fn) :
    UserFuncWF (defineAddedFactory names F) fn :=
  ⟨h.1, h.2.1, fun b hb => ⟨(h.2.2 b hb).1, (h.2.2 b hb).2.1, fun c a S hS =>
    (opsConsistent_map defaultBodyIn_sig _).2 ((h.2.2 b hb).2.2 c a S hS)⟩⟩


/-- `defaultBodyIn names F` keeps a function well formed: a body it adds is closed, and the
    function it adds it to is not a constructor and has no concrete evaluator. -/
private theorem defaultBodyIn_wf {fn : LFunc CoreLParams} (h : LFuncWF fn) :
    LFuncWF (defaultBodyIn names F fn) := by
  rcases defaultBodyIn_cases (names := names) (F := F) fn with he | ⟨-, v, hv, he, hc⟩
  · exact he.symm ▸ h
  · rw [he] at hc ⊢
    simp only [userFuncChecked, Bool.and_eq_true, Option.isNone_iff_eq_none,
      Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨hce, hcon⟩, -⟩, -⟩ := hc
    exact {
      toFuncWF := { h.toFuncWF with
        body_freevars := fun b hb x hx => by
          cases hb
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact absurd (hv ▸ LExpr.mem_getVars_of_mem_freeVars hy) List.not_mem_nil }
      constr_no_eval := fun h' => absurd h' (by rw [hcon]; exact Bool.false_ne_true)
      typeArgs_no_gen_prefix := h.typeArgs_no_gen_prefix
      concreteEval_argmatch := fun _ _ _ _ _ hf => nomatch hce.symm.trans hf
      body_or_concreteEval := fun ⟨hs, _⟩ => by simp [hce] at hs
      concreteEval_eraseMetadata := fun _ hf => nomatch hce.symm.trans hf
      concreteEval_freeVars := fun _ hf => nomatch hce.symm.trans hf
      shortCircuit_substFvars := fun _ _ hf => nomatch hce.symm.trans hf }

/-- **`defineAddedFactory` keeps a factory well formed.** -/
theorem defineAddedFactory_factoryWF (h : FactoryWF F) :
    FactoryWF (defineAddedFactory names F) :=
  ⟨fun lf hlf => by
    simp only [defineAddedFactory, FactoryG.map] at hlf
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.1 hlf
    exact defaultBodyIn_wf (h.lfuncs_wf g hg)⟩

/-- **Each function of `defineAddedFactory names F` is a function of `Core.Factory` or a user
    function meeting `UserFuncWF`** when each function of `F` is: a function given a default
    body passes `userFuncChecked`, and the others keep their signatures, which are all that
    `UserFuncWF` reads of the factory. -/
theorem defineAddedFactory_userFuncs
    (h : ∀ fn ∈ F.toArray, fn ∈ Core.Factory.toArray ∨ UserFuncWF F fn) :
    ∀ fn ∈ (defineAddedFactory names F).toArray,
      fn ∈ Core.Factory.toArray ∨ UserFuncWF (defineAddedFactory names F) fn := by
  intro fn hfn
  simp only [defineAddedFactory, FactoryG.map] at hfn
  obtain ⟨g, hg, rfl⟩ := Array.mem_map.1 hfn
  rcases defaultBodyIn_cases (names := names) (F := F) g with he | ⟨-, -, -, -, hc⟩
  · rw [he]
    exact (h g hg).imp id userFuncWF_defineAddedFactory
  · exact .inr (userFuncWF_defineAddedFactory (userFuncWF_of_userFuncChecked hc))

/-- **`defineAddedFactory names F` meets `EvalFactoryWF`** when `F` is well formed and each of
    its functions is a function of `Core.Factory` or a user function meeting `UserFuncWF`. -/
theorem defineAddedFactory_evalFactoryWF (hWF : FactoryWF F)
    (h : ∀ fn ∈ F.toArray, fn ∈ Core.Factory.toArray ∨ UserFuncWF F fn) :
    EvalFactoryWF (defineAddedFactory names F) :=
  evalFactoryWF_of_userFuncs _ (defineAddedFactory_factoryWF hWF) (defineAddedFactory_userFuncs h)

/-- **`defineAddedFactory names F` binds every name `F` binds to a function with a concrete
    evaluator to the same function**, such as `"Bool.Not"` to `Lambda.boolNotFunc`. -/
theorem defineAddedFactory_bindsTo {n : String} {f : LFunc CoreLParams} (h : F.BindsTo n f)
    (hce : f.concreteEval.isSome = true) : (defineAddedFactory names F).BindsTo n f :=
  h.map (defaultBodyIn_of_ne (.inr (Option.isSome_iff_ne_none.1 hce)))

/-- The factory of `defineAdded names E` is `defineAddedFactory` of the factory of `E`. -/
theorem defineAdded_factory (E : Env) : (defineAdded names E).exprEnv.config.factory =
    defineAddedFactory names E.exprEnv.config.factory := (rfl)

/-! ## Models of `defineAddedFactory names F` -/

variable {tc : TyConstrInterp} {op : OpInterp tc}


/-- An interpretation consistent with the function bodies and concrete evaluators of
    `defineAddedFactory names F` is consistent with those of `F`: the functions of `F` with a
    body or an evaluator are kept. -/
private theorem interpConsistent_of_defineAddedFactory
    (h : FactoryG.InterpConsistent tc op (defineAddedFactory names F)) :
    FactoryG.InterpConsistent tc op F := by
  refine ⟨fun n hn body hb => ?_, fun n hn ce hce => ?_⟩
  · have hk : defaultBodyIn names F (F[n]'hn) = F[n]'hn :=
      defaultBodyIn_of_ne (.inl (by rw [hb]; exact Option.some_ne_none _))
    have hc := h.1 n hn body (by rw [getElem_defineAddedFactory (F := F) hn, hk]; exact hb)
    rwa [getElem_defineAddedFactory (F := F) hn, hk] at hc
  · have hk : defaultBodyIn names F (F[n]'hn) = F[n]'hn :=
      defaultBodyIn_of_ne (.inr (by rw [hce]; exact Option.some_ne_none _))
    have hc := h.2 n hn ce (by rw [getElem_defineAddedFactory (F := F) hn, hk]; exact hce)
    rw [getElem_defineAddedFactory (F := F) hn, hk] at hc
    exact LFuncG.InterpConsistentEval.mono
      (fun e he => (LExpr.ctorsIn_congr isGroundConstr_defineAddedFactory e).2 he) hc

end Program

/-- **A model of `Program.defineAddedFactory names F` is a model of `F`**, with the same
    interpretation: the functions given a default body have no body in `F`, and the bodies,
    concrete evaluators, axioms and constructors of the other functions are those of `F`. -/
def Interp.ofDefineAddedFactory {names : Std.HashSet String} {F : Lambda.Factory CoreLParams}
    (M : Interp (Program.defineAddedFactory names F)) : Interp F where
  tcInterp := M.tcInterp
  opInterp := M.opInterp
  allInhabited := M.allInhabited
  interpConsistent := Program.interpConsistent_of_defineAddedFactory M.interpConsistent
  axiomsSatisfied := (FactoryG.axiomsSatisfied_map Program.defaultBodyIn_sig).1 M.axiomsSatisfied
  constrConsistent := (FactoryG.constrInterpConsistent_map Program.defaultBodyIn_sig
    fun _ => Program.defaultBodyIn_of_isConstr).1 M.constrConsistent

end -- public section

end Core
