/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.UncappedLits
public import Strata.DL.Lambda.FactoryWF
public import Strata.DL.Lambda.FactoryProps
public import Strata.DL.Lambda.Denote.FactoryMapProps
public import Strata.DL.Lambda.Denote.LExprSemanticsConsistent
public import Strata.DL.Lambda.Denote.Assumptions
public import Strata.DL.Lambda.LExprEvalAnnotateProps
import all Strata.Languages.Core.UncappedLits
import all Strata.Languages.Core.AggregateTypesFactory
import Strata.Languages.Core.AggregateTypesFactoryProps
import all Strata.Languages.Core.DataLitsProps
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.Factory
import Strata.DL.Lambda.LExprCtorsInProps
import all Strata.DL.Lambda.Denote.LExprSemanticsConsistent
import all Strata.DL.Lambda.Denote.Assumptions

/-! # Well-formedness of the factories with collection literals of any size

`extendUncapped G` (`Strata.Languages.Core.UncappedLits`) keeps a well-formed factory well-formed,
and keeps the conditions under which evaluation preserves denotation (`FactoryG.EvalSoundWF`):
the results it adds are a constant, or the chain `selectChain` of a map literal, well typed at
the instantiated result type, with operator annotations consistent with the factory, and with no
free variables. It keeps short-circuit functions, and every function that is not an operation
`litOpOfFunc?` names, as they are.

Key theorems: `uncapFunc_wf`, `extendUncapped_wf`, `extendUncapped_evalSoundWF`,
`extendUncapped_shortCircuitAnnotates`, `extendUncapped_bindsTo`, `Interp.ofExtendUncapped`. -/

namespace Core
open Lambda

public section

variable {G : @Lambda.Factory CoreLParams}

/-! ## The added evaluators -/

/-- A successful `litEvalU` run is on `n` arguments that are all constants, and is the constant
    the literal evaluator computes from them, under the conditions `litEvalU` checks. -/
private theorem litEvalU_some {n : Nat} {eval : LitEval} {md : CoreExprMetadata}
    {opTy : Option LMonoTy} {args : List (LExprM CoreLParams)} {r : LExprM CoreLParams}
    (h : litEvalU G n eval md opTy args = some r) :
    args.length = n ∧ ∃ cs c, LExpr.constArgs? args = some cs ∧ eval opTy cs = some c ∧
      c.wt = true ∧ opTy.map (LMonoTy.arrowResult n) = some c.ty ∧ c.ctorsIn G = true ∧
      r = .const md c := by
  unfold litEvalU at h
  split at h
  · rename_i hlen
    obtain ⟨c, hc, hr⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨cs, hcs, hev⟩ := Option.bind_eq_some_iff.1 hc
    split at hr
    · rename_i hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact ⟨hlen, cs, c, hcs, hev, hchk.1.1, hchk.1.2, hchk.2, (Option.some.inj hr).symm⟩
    · cases hr
  · cases h

/-- A successful `chainEvalU` run is the chain of a map literal and a key, its two arguments,
    under the conditions `chainEvalU` checks. -/
private theorem chainEvalU_some {md : CoreExprMetadata} {opTy : Option LMonoTy}
    {args : List (LExprM CoreLParams)} {r : LExprM CoreLParams}
    (h : chainEvalU G md opTy args = some r) :
    ∃ k v d es key, LExpr.constArgs? args = some [.mapConst k v d ⟨es⟩, key] ∧
      (LConst.mapConst k v d ⟨es⟩).wt = true ∧ key.wt = true ∧ key.sort = k ∧
      opTy.map (LMonoTy.arrowResult 2) = some v.toMonoTy ∧
      (LConst.mapConst k v d ⟨es⟩).ctorsIn G = true ∧ key.ctorsIn G = true ∧
      r = AggregateLitEval.selectChain md key d es := by
  unfold chainEvalU at h
  split at h
  · rename_i k v d es key hc
    split at h
    · rename_i hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨⟨⟨-, hw⟩, hkw⟩, hks⟩, hty⟩, hcm⟩, hck⟩ := hchk
      exact ⟨k, v, d, es, key, hc, hw, hkw, hks, hty, hcm, hck, (Option.some.inj h).symm⟩
    · cases h
  · cases h

/-- A successful `uncappedEval` run is one of `ce`, or, where `ce` gives no result, one of
    `litEvalU`, or, for `select` on `n` arguments, one of `chainEvalU`. -/
private theorem uncappedEval_cases {n : Nat} {eval : LitEval} {chain : Bool}
    {ce : ConcreteEval CoreLParams} {md : CoreExprMetadata} {opTy : Option LMonoTy}
    {args : List (LExprM CoreLParams)} {r : LExprM CoreLParams}
    (h : uncappedEval G n eval chain ce md opTy args = some r) :
    ce md opTy args = some r ∨ litEvalU G n eval md opTy args = some r ∨
      (args.length = n ∧ chainEvalU G md opTy args = some r) := by
  unfold uncappedEval at h
  cases hc : ce md opTy args with
  | some r' => simp only [hc, Option.orElse_some] at h; exact .inl h
  | none =>
    simp only [hc, Option.orElse_none] at h
    cases hl : litEvalU G n eval md opTy args with
    | some r' => simp only [hl, Option.orElse_some] at h; exact .inr (.inl h)
    | none =>
      simp only [hl, Option.orElse_none] at h
      split at h
      · rename_i hcl
        simp only [Bool.and_eq_true, beq_iff_eq] at hcl
        exact .inr (.inr ⟨hcl.2, h⟩)
      · cases h

/-- `litEvalU` gives results equal up to metadata on arguments equal up to metadata. -/
private theorem litEvalU_eraseMetadata {n : Nat} {eval : LitEval} (md₁ md₂ : CoreExprMetadata)
    (opTy : Option LMonoTy) {args₁ args₂ : List (LExprM CoreLParams)}
    (he : args₁.map LExpr.eraseMetadata = args₂.map LExpr.eraseMetadata) :
    (litEvalU G n eval md₁ opTy args₁).map LExpr.eraseMetadata =
      (litEvalU G n eval md₂ opTy args₂).map LExpr.eraseMetadata := by
  have hlen : args₁.length = args₂.length := by
    simpa using congrArg List.length he
  unfold litEvalU
  rw [hlen, LExpr.constArgs?_eraseMetadata he]
  split
  · cases (LExpr.constArgs? args₂).bind (eval opTy) with
    | none => rfl
    | some c =>
      simp only [Option.bind_some]
      split <;> simp [LExpr.eraseMetadata, LExpr.replaceMetadata]
  · rfl

/-- `chainEvalU` gives results equal up to metadata on arguments equal up to metadata. -/
private theorem chainEvalU_eraseMetadata (md₁ md₂ : CoreExprMetadata) (opTy : Option LMonoTy)
    {args₁ args₂ : List (LExprM CoreLParams)}
    (he : args₁.map LExpr.eraseMetadata = args₂.map LExpr.eraseMetadata) :
    (chainEvalU G md₁ opTy args₁).map LExpr.eraseMetadata =
      (chainEvalU G md₂ opTy args₂).map LExpr.eraseMetadata := by
  unfold chainEvalU
  rw [LExpr.constArgs?_eraseMetadata he]
  split
  · split
    · simp only [Option.map_some, Option.some.injEq]
      exact AggregateLitEval.selectChain_eraseMetadata md₁ md₂ _ _ _
    · rfl
  · rfl

/-- `uncappedEval` gives results equal up to metadata on arguments equal up to metadata, when
    `ce` does. -/
private theorem uncappedEval_eraseMetadata {n : Nat} {eval : LitEval} {chain : Bool}
    {ce : ConcreteEval CoreLParams} (md₁ md₂ : CoreExprMetadata) (opTy : Option LMonoTy)
    {args₁ args₂ : List (LExprM CoreLParams)}
    (he : args₁.map LExpr.eraseMetadata = args₂.map LExpr.eraseMetadata)
    (hce : (ce md₁ opTy args₁).map LExpr.eraseMetadata =
      (ce md₂ opTy args₂).map LExpr.eraseMetadata) :
    (uncappedEval G n eval chain ce md₁ opTy args₁).map LExpr.eraseMetadata =
      (uncappedEval G n eval chain ce md₂ opTy args₂).map LExpr.eraseMetadata := by
  have hlen : args₁.length = args₂.length := by
    simpa using congrArg List.length he
  have hl := litEvalU_eraseMetadata (G := G) (n := n) (eval := eval) md₁ md₂ opTy he
  have hc := chainEvalU_eraseMetadata (G := G) md₁ md₂ opTy he
  unfold uncappedEval
  cases h₁ : ce md₁ opTy args₁ <;> cases h₂ : ce md₂ opTy args₂ <;>
    simp only [h₁, h₂, Option.map_none, Option.map_some, reduceCtorEq] at hce
  · simp only [Option.orElse_none]
    cases l₁ : litEvalU G n eval md₁ opTy args₁ <;> cases l₂ : litEvalU G n eval md₂ opTy args₂ <;>
      simp only [l₁, l₂, Option.map_none, Option.map_some, reduceCtorEq] at hl
    · simp only [Option.orElse_none, hlen]
      split <;> simp_all
    · simpa using hl
  · simpa using hce

/-- A result of `litEvalU`, or of `chainEvalU`, has no free variables. -/
private theorem uncappedEval_getVars {n : Nat} {eval : LitEval} {md : CoreExprMetadata} {opTy : Option LMonoTy}
    {args : List (LExprM CoreLParams)} {r : LExprM CoreLParams}
    (h : litEvalU G n eval md opTy args = some r ∨
      (args.length = n ∧ chainEvalU G md opTy args = some r)) :
    LExpr.LExpr.getVars r = [] := by
  rcases h with h | ⟨-, h⟩
  · obtain ⟨-, -, c, -, -, -, -, -, rfl⟩ := litEvalU_some h
    simp
  · obtain ⟨k, v, d, es, key, -, -, -, -, -, -, -, rfl⟩ := chainEvalU_some h
    exact AggregateLitEval.selectChain_getVars md key d es

/-! ## `uncapFunc` -/

/-- `uncapFunc G f` is `f`, or `f` with its evaluator `ce` extended by `uncappedEval`, for an
    operation of `n` inputs, as many as `f` has, when `f` is neither a constructor nor
    short-circuit. -/
private theorem uncapFunc_cases (f : LFunc CoreLParams) :
    uncapFunc G f = f ∨ ∃ ce n eval chain, f.concreteEval = some ce ∧
      uncapFunc G f = { f with concreteEval := some (uncappedEval G n eval chain ce) } ∧
      n = f.inputs.length ∧ f.isConstr = false ∧
      Strata.DL.Util.FuncAttr.hasShortCircuit f.attr = false := by
  unfold uncapFunc
  split
  · rename_i ce n eval chain hce _
    split
    · rename_i hc
      exact .inr ⟨ce, n, eval, chain, hce, rfl, hc⟩
    · exact .inl rfl
  · exact .inl rfl

/-- `uncapFunc G f` differs from `f` in its concrete evaluator only. -/
private theorem uncapFunc_eq (f : LFunc CoreLParams) :
    uncapFunc G f = { f with concreteEval := (uncapFunc G f).concreteEval } := by
  rcases uncapFunc_cases (G := G) f with h | ⟨_, _, _, _, -, h, -⟩ <;> rw [h]

/-- `uncapFunc G` keeps a constructor or a short-circuit function as it is. -/
private theorem uncapFunc_of_not {f : LFunc CoreLParams}
    (h : f.isConstr = true ∨ Strata.DL.Util.FuncAttr.hasShortCircuit f.attr = true) :
    uncapFunc G f = f := by
  rcases uncapFunc_cases (G := G) f with he | ⟨_, _, _, _, -, -, -, hc, hs⟩
  · exact he
  · simp_all

/-- **`uncapFunc` keeps a function well-formed**: the evaluator it gives answers on as many
    arguments as the function has inputs, depends on the arguments only up to their metadata, and
    returns no free variables beyond those the original evaluator returns. -/
theorem uncapFunc_wf {f : LFunc CoreLParams} (h : LFuncWF f) : LFuncWF (uncapFunc G f) := by
  rcases uncapFunc_cases (G := G) f with he | ⟨ce, n, eval, chain, hce, he, hn, hcon, hsc⟩
  · rw [he]; exact h
  rw [he]
  exact {
    toFuncWF := h.toFuncWF
    constr_no_eval := by simp [hcon]
    typeArgs_no_gen_prefix := h.typeArgs_no_gen_prefix
    concreteEval_argmatch := by
      intro fn md opTy args res hfn hres
      cases hfn
      rcases uncappedEval_cases hres with hr | hr | ⟨hl, -⟩
      · exact h.concreteEval_argmatch ce md opTy args res hce hr
      · exact hn ▸ (litEvalU_some hr).1
      · exact hn ▸ hl
    body_or_concreteEval := by
      have hb := h.body_or_concreteEval
      simp_all
    concreteEval_eraseMetadata := by
      intro fn hfn md1 md2 opTy args1 args2 res1 he hres
      cases hfn
      have hce' : (ce md1 opTy args1).map LExpr.eraseMetadata =
          (ce md2 opTy args2).map LExpr.eraseMetadata := by
        cases h₁ : ce md1 opTy args1 with
        | some r₁ =>
          obtain ⟨r₂, hr₂, heq⟩ :=
            h.concreteEval_eraseMetadata ce hce md1 md2 opTy args1 args2 r₁ he h₁
          simp [hr₂, heq]
        | none =>
          cases h₂ : ce md2 opTy args2 with
          | some r₂ =>
            obtain ⟨r₁, hr₁, -⟩ :=
              h.concreteEval_eraseMetadata ce hce md2 md1 opTy args2 args1 r₂ he.symm h₂
            simp [hr₁] at h₁
          | none => rfl
      have hu := uncappedEval_eraseMetadata (G := G) (n := n) (eval := eval) (chain := chain)
        md1 md2 opTy he hce'
      rw [hres] at hu
      cases h₂ : uncappedEval G n eval chain ce md2 opTy args2 with
      | none => simp [h₂] at hu
      | some r₂ => exact ⟨r₂, rfl, by simpa [h₂] using hu⟩
    concreteEval_freeVars := by
      intro fn hfn md opTy args res hres z hz
      cases hfn
      rcases uncappedEval_cases hres with hr | hr | hr
      · exact h.concreteEval_freeVars ce hce md opTy args res hr z hz
      · simp [uncappedEval_getVars (.inl hr)] at hz
      · simp [uncappedEval_getVars (eval := eval) (.inr hr)] at hz
    shortCircuit_substFvars := by intro hs; simp [hsc] at hs }

/-! ## `extendUncapped` -/

/-- `uncapFunc G` keeps signatures. -/
private theorem uncapFunc_sig : LFuncG.SigPreserving (uncapFunc G) :=
  LFuncG.EvalOnly.sigPreserving uncapFunc_eq

/-- Under each name, `extendUncapped G` holds `uncapFunc G` of the function `G` holds. -/
private theorem getElem_extendUncapped {n : String} (h : n ∈ extendUncapped G) :
    (extendUncapped G)[n]'h = uncapFunc G (G[n]'h) :=
  FactoryG.getElem_map h

/-- Looking a name up in `extendUncapped G` gives `uncapFunc G` of the function `G` holds under
    it. -/
private theorem getElem?_extendUncapped (n : String) :
    (extendUncapped G)[n]? = (G[n]?).map (uncapFunc G) :=
  FactoryG.getElem?_map n

/-- The chain `selectChain` over constants whose datatype values name constructors of `G` has
    operator annotations consistent with `G`. -/
private theorem selectChain_opsConsistent (md : CoreExprMetadata) {key d : LConst}
    (hkey : key.ctorsIn G = true) (hd : d.ctorsIn G = true) :
    ∀ {es : List (LConst × LConst)}, (∀ p ∈ es, p.1.ctorsIn G = true ∧ p.2.ctorsIn G = true) →
      OpsConsistent G (AggregateLitEval.selectChain md key d es)
  | [], _ => OpsConsistent.const hd
  | (k, v) :: rest, hes => by
    have hkv := hes (k, v) List.mem_cons_self
    have hrest := selectChain_opsConsistent md hkey hd (es := rest)
      fun p hp => hes p (List.mem_cons_of_mem _ hp)
    simp only [AggregateLitEval.selectChain]
    split
    · exact OpsConsistent.const hkv.2
    · exact ⟨⟨OpsConsistent.const hkey, OpsConsistent.const hkv.1⟩, OpsConsistent.const hkv.2,
        hrest⟩

/-- **Extending a well-formed factory to literals of any size keeps it well-formed.** -/
theorem extendUncapped_wf (h : FactoryWF G) : FactoryWF (extendUncapped G) :=
  ⟨fun lf hlf => by
    simp only [extendUncapped, FactoryG.map] at hlf
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.1 hlf
    exact uncapFunc_wf (h.lfuncs_wf g hg)⟩

/-- **Extending a factory to literals of any size keeps the conditions under which evaluation
    preserves denotation** (`FactoryG.EvalSoundWF`): an added result is a constant or the chain
    of a map literal, well typed at the instantiated output type, whose operator annotations are
    consistent with the factory, and which has no free variables. -/
theorem extendUncapped_evalSoundWF (h : FactoryG.EvalSoundWF G) :
    FactoryG.EvalSoundWF (extendUncapped G) := by
  obtain ⟨⟨tf, hwf⟩, hstep⟩ : Lambda.FactoryG.EvalSoundWFS G := h
  refine ⟨⟨tf, extendUncapped_wf hwf.factoryWF,
    fun f hf hc => hwf.constrWF f ((FactoryG.constr_mem_map uncapFunc_sig
      (fun _ hc => uncapFunc_of_not (.inl hc)) hc).1 hf) hc, hwf.tfWF⟩,
    fun tyMap => ?_⟩
  obtain ⟨hwt, hewt, hbops, heops, hbann, heann⟩ := hstep tyMap
  refine ⟨fun n hn body hb => ?_, fun n hn ce' hce' md args r' S hr ha => ?_,
    fun n hn body callee args S hb hS => ?_, fun n hn ce' md opTy args r' hce' hr ha => ?_,
    fun n hn body S args hb hlen ha => ?_, fun n hn ce' md opTy args r' hce' hr ha => ?_⟩
  · rw [getElem_extendUncapped (G := G) hn, uncapFunc_eq] at hb ⊢
    exact hwt n hn body hb
  · rw [getElem_extendUncapped (G := G) hn] at hce' hr ha ⊢
    rcases uncapFunc_cases (G := G) (G[n]'hn) with he | ⟨ce, k, eval, chain, hce, he, hk, -⟩ <;>
      rw [he] at hce' hr ha ⊢
    · exact hewt n hn ce' hce' md args r' S hr ha
    · cases hce'
      rcases uncappedEval_cases hr with hr | hr | ⟨hl, hr⟩
      · exact hewt n hn ce hce md args r' S hr ha
      · obtain ⟨-, -, c, -, -, hw, hty, -, rfl⟩ := litEvalU_some hr
        simp only [Option.map_some, Option.some.injEq] at hty
        rw [hk] at hty
        exact (hty.symm.trans (arrowResult_instTy _ S)) ▸ .const hw
      · obtain ⟨kk, v, d, es, key, hcs, hw, hkw, hks, hty, -, -, rfl⟩ := chainEvalU_some hr
        have h2 : (2 : Nat) = k := (AggregateLitEval.constArgs?_length hcs).symm.trans hl
        simp only [Option.map_some, Option.some.injEq] at hty
        rw [h2, hk] at hty
        exact (hty.symm.trans (arrowResult_instTy _ S)) ▸
          AggregateLitEval.selectChain_hasType md hkw hks hw
  · rw [getElem_extendUncapped (G := G) hn, uncapFunc_eq] at hb hS
    exact (opsConsistent_map uncapFunc_sig _).2 (hbops n hn body callee args S hb hS)
  · rw [getElem_extendUncapped (G := G) hn] at hce'
    have haG : ∀ a ∈ args, OpsConsistent G a :=
      fun a h => (opsConsistent_map uncapFunc_sig a).1 (ha a h)
    refine (opsConsistent_map uncapFunc_sig _).2 ?_
    rcases uncapFunc_cases (G := G) (G[n]'hn) with he | ⟨ce, k, eval, chain, hce, he, -⟩ <;>
      rw [he] at hce'
    · exact heops n hn ce' md opTy args r' hce' hr haG
    · cases hce'
      rcases uncappedEval_cases hr.symm with hr' | hr' | ⟨-, hr'⟩
      · exact heops n hn ce md opTy args r' hce hr'.symm haG
      · obtain ⟨-, -, c, -, -, -, -, hc, rfl⟩ := litEvalU_some hr'
        exact OpsConsistent.const hc
      · obtain ⟨kk, v, d, es, key, -, -, -, -, -, hcm, hck, rfl⟩ := chainEvalU_some hr'
        obtain ⟨hd, hes⟩ := LConst.ctorsIn_mapConst.1 hcm
        exact selectChain_opsConsistent md hck hd fun p hp => hes p (Array.mem_def.2 hp)
  · rw [getElem_extendUncapped (G := G) hn, uncapFunc_eq] at hb hlen ⊢
    exact hbann n hn body S args hb hlen ha
  · rw [getElem_extendUncapped (G := G) hn] at hce'
    rcases uncapFunc_cases (G := G) (G[n]'hn) with he | ⟨ce, k, eval, chain, hce, he, -⟩ <;>
      rw [he] at hce'
    · exact heann n hn ce' md opTy args r' hce' hr ha
    · cases hce'
      rcases uncappedEval_cases hr.symm with hr' | hr' | hr'
      · exact heann n hn ce md opTy args r' hce hr'.symm ha
      · exact fvars_annotated_by_of_getVars tyMap _
          (uncappedEval_getVars (.inl hr'))
      · exact fvars_annotated_by_of_getVars tyMap _
          (uncappedEval_getVars (eval := eval) (.inr hr'))

/-- Extending a factory to literals of any size keeps its short-circuit functions as they are,
    so it keeps `FactoryG.ShortCircuitAnnotates`. -/
theorem extendUncapped_shortCircuitAnnotates (h : FactoryG.ShortCircuitAnnotates G) :
    FactoryG.ShortCircuitAnnotates (extendUncapped G) :=
  FactoryG.shortCircuitAnnotates_map uncapFunc_eq (fun _ hs => uncapFunc_of_not (.inr hs)) h

/-- Extending a factory to literals of any size keeps a binding to a function that is not an
    operation `litOpOfFunc?` names. -/
theorem extendUncapped_bindsTo {n : String} {f : LFunc CoreLParams} (h : G.BindsTo n f)
    (hf : litOpOfFunc? f = none) : (extendUncapped G).BindsTo n f := by
  unfold FactoryG.BindsTo at h ⊢
  rw [getElem?_extendUncapped, h, Option.map_some]
  congr 1
  unfold uncapFunc
  split
  · rename_i heq
    simp [hf] at heq
  · rfl

/-- **A model of `extendUncapped G` is a model of `G`**, with the same interpretation: each
    extended evaluator gives the result of the evaluator it extends wherever that one gives
    one. -/
def Interp.ofExtendUncapped (M : Interp (extendUncapped G)) : Interp G :=
  Interp.ofMap uncapFunc_eq (fun _ hc => uncapFunc_of_not (.inl hc)) (fun f _ ce hce => by
    rcases uncapFunc_cases (G := G) f with he | ⟨ce₀, n, eval, chain, hce₀, he, -⟩
    · exact ⟨ce, by rw [he]; exact hce, fun _ _ _ _ h => h⟩
    · obtain rfl := Option.some.inj (hce₀.symm.trans hce)
      refine ⟨_, by rw [he], fun md ty args r hr => ?_⟩
      show (ce₀ md ty args).orElse _ = _
      rw [hr]
      rfl) M

end -- public section
end Core
