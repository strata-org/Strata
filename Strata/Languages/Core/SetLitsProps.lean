/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.SetLits
public import Strata.DL.Lambda.Denote.LExprDenote
public import Strata.DL.Lambda.FactoryWF
import all Strata.Languages.Core.SetLits
import all Strata.Languages.Core.DataLitsProps
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.Factory
public import Strata.DL.Lambda.FactoryProps
public import Strata.DL.Lambda.Denote.FactoryMapProps
public import Strata.DL.Lambda.LExprEvalAnnotateProps
import Strata.DL.Lambda.LTyProps
import Strata.DL.Lambda.OperationalSemanticsProps
import Strata.DL.Lambda.LExprCtorsInProps
import Strata.DL.Lambda.Denote.LExprAnnotated
public import Strata.DL.Lambda.Denote.LExprSemanticsConsistent
public import Strata.DL.Lambda.Denote.Assumptions
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import all Strata.DL.Lambda.Denote.LExprSemanticsConsistent
import all Strata.DL.Lambda.Denote.Assumptions

/-! # Well-formedness of the factories with set values

`withSetLit F` (`Strata.Languages.Core.SetLits`) adds the constructor of set values to `F`, and
keeps a well-formed factory well-formed. When no constructor of `F` produces a `Set` sort, it
extends `F` (`FactoryG.Extends`), so a model of `withSetLit F` is a model of `F`
(`Interp.restrict`); this holds when every constructor of `F` is one of a datatype not named `Set`.
It keeps the bindings of `F`, and the operator annotations consistent with `F` of an expression
with no operator named `Set#lit`, which `setLitFree` checks of the function bodies;
`withSetLitChecked F` keeps the bindings of `F`, and extends `F` under the same condition on its
constructors. `extendSets G` gives the `Set` operations of `G` evaluators; it keeps a well-formed
factory well-formed, and keeps the conditions under which evaluation preserves denotation (`FactoryG.EvalSoundWF`): an evaluator's result is a constant or a
set value, well typed at the instantiated result type, whose operator annotations are consistent
with the factory, and which has no free variables. It keeps short-circuit functions, and every
function that is not a `Set` operation, as they are.

Key theorems: `withSetLit_wf`, `withSetLit_extends`, `withSetLit_extends_of_constrs`,
`withSetLit_bindsTo`, `opsConsistent_withSetLit`, `setLitFree_opsIn`, `withSetLitChecked_bindsTo`,
`withSetLitChecked_extends`, `setsFunc_wf`, `extendSets_wf`,
`extendSets_evalSoundWF`, `extendSets_shortCircuitAnnotates`, `extendSets_bindsTo`,
`Interp.ofExtendSets`. -/

namespace Core
open Lambda

public section

/-- **Adding the constructor of set values keeps a factory well-formed.** -/
theorem withSetLit_wf {F : @Lambda.Factory CoreLParams} (h : FactoryWF F) :
    FactoryWF (withSetLit F) :=
  ⟨fun lf hlf => (FactoryG.mem_pushIfNew hlf).elim (h.lfuncs_wf lf) fun he => by
    subst he
    repeat constructor <;>
      simp! [setLitFunc, constrFunc, setLitConstr, setDatatype, dataDefault, data]⟩

/-- **`withSetLit F` extends `F`** when no constructor of `F` produces a `Set` sort: it keeps
    the functions of `F` and adds a constructor of the sorts `Set τ`, none a datatype sort of
    `F`. -/
theorem withSetLit_extends {F : @Lambda.Factory CoreLParams}
    (hS : ∀ f ∈ F.toArray, f.isConstr = true → ∀ vt as,
      LMonoTy.substTyVars vt f.output ≠ .tcons "Set" as) : F.Extends (withSetLit F) := by
  refine ⟨fun f hf => ?_, fun f hf hc vt hs => ?_⟩
  · rw [withSetLit, FactoryG.toArray_pushIfNew]
    split
    · exact hf
    · exact Array.mem_push_of_mem _ hf
  · rcases FactoryG.mem_pushIfNew hf with h | rfl
    · exact h
    · obtain ⟨g, hg, hgc, vt', hvt⟩ := hs
      exact (hS g hg hgc vt' [vt "a"] hvt).elim

/-- `withSetLit F` finds a name as `F` does, and `setLitFunc` under its name when `F` has no
    function of that name. -/
private theorem getElem?_withSetLit (F : @Lambda.Factory CoreLParams) (n : String) :
    (withSetLit F)[n]? = (F[n]?).or (if setLitName = n then some setLitFunc else none) :=
  FactoryG.getElem?_pushIfNew F setLitFunc n

/-- **`withSetLit F` keeps the bindings of `F`.** -/
theorem withSetLit_bindsTo {F : @Lambda.Factory CoreLParams} {n : String} {f : LFunc CoreLParams}
    (h : F.BindsTo n f) : (withSetLit F).BindsTo n f := by
  unfold FactoryG.BindsTo at h ⊢
  rw [getElem?_withSetLit, h, Option.some_or]

/-- **Operator annotations consistent with `F` are consistent with `withSetLit F`** in an
    expression that has no operator named `Set#lit` (`setLitName`): `withSetLit F` finds every
    other name as `F` does, and keeps the constructors of `F`. -/
theorem opsConsistent_withSetLit {F : @Lambda.Factory CoreLParams} {e : LExprM CoreLParams}
    (h : OpsConsistent F e) (hn : e.OpsIn fun o => o.name ≠ setLitName) :
    OpsConsistent (withSetLit F) e := by
  induction e with
  | op m o ty =>
    unfold OpsConsistent at h ⊢
    rw [getElem?_withSetLit]
    cases hF : F[o.name]? with
    | none =>
      simp [Ne.symm (hn o (by simp))]
    | some f => rw [hF] at h; exact h
  | const m c =>
    refine LConst.ctorsIn_mono (fun n as s hc => ?_) c h
    unfold FactoryG.isGroundConstr at hc ⊢
    rw [getElem?_withSetLit]
    cases hF : F[n]? with
    | none => rw [hF] at hc; cases hc
    | some f => rw [hF] at hc; exact hc
  | _ => simp_all [OpsConsistent, LExpr.OpsIn]

/-- **`withSetLit F` extends `F`** when every constructor of `F` is the function of a constructor
    of a datatype not named `Set` (`Lambda.constrFunc`). -/
theorem withSetLit_extends_of_constrs {F : @Lambda.Factory CoreLParams}
    (hc : ∀ f ∈ F.toArray, f.isConstr = true →
      ∃ (d : LDatatype CoreLParams.IDMeta) (c : LConstr CoreLParams.IDMeta),
        d.name ≠ setDatatype.name ∧ f = constrFunc c d) :
    F.Extends (withSetLit F) :=
  withSetLit_extends fun f hf hfc vt as => by
    obtain ⟨d, c, hd, rfl⟩ := hc f hf hfc
    simp only [setDatatype, ne_eq, constrFunc, dataDefault, data, LMonoTy.substTyVars,
      LSort.tcons.injEq, not_and] at hd ⊢
    exact fun h _ => hd h

/-- **`setLitFree F` holds only when no function body of `F` has an operator named `Set#lit`**
    (`setLitName`). -/
theorem setLitFree_opsIn {F : @Lambda.Factory CoreLParams} (h : setLitFree F = true) :
    ∀ fn ∈ F.toArray, ∀ body, fn.body = some body → body.OpsIn fun o => o.name ≠ setLitName := by
  intro fn hfn body hb o ho
  have hf := Array.all_eq_true_iff_forall_mem.1 h fn hfn
  rw [hb, Option.all_some, List.all_eq_true] at hf
  exact bne_iff_ne.1 (hf o ho)

/-- **`withSetLitChecked F` keeps the bindings of `F`.** -/
theorem withSetLitChecked_bindsTo {F : @Lambda.Factory CoreLParams} {n : String}
    {f : LFunc CoreLParams} (h : F.BindsTo n f) : (withSetLitChecked F).BindsTo n f := by
  unfold withSetLitChecked
  split
  · exact withSetLit_bindsTo h
  · exact h

/-- **`withSetLitChecked F` extends `F`** when every constructor of `F` is the function of a
    constructor of a datatype not named `Set` (`Lambda.constrFunc`). -/
theorem withSetLitChecked_extends {F : @Lambda.Factory CoreLParams}
    (hc : ∀ f ∈ F.toArray, f.isConstr = true →
      ∃ (d : LDatatype CoreLParams.IDMeta) (c : LConstr CoreLParams.IDMeta),
        d.name ≠ setDatatype.name ∧ f = constrFunc c d) :
    F.Extends (withSetLitChecked F) := by
  unfold withSetLitChecked
  split
  · exact withSetLit_extends_of_constrs hc
  · exact FactoryG.Extends.refl F

variable {G : @Lambda.Factory CoreLParams}

/-! ## The results of `setEval` -/

/-- A successful `setEval` run is on `n` arguments at an annotation `t`, and is the expression of
    the result `setOpE` gives on the arguments with their metadata erased, which may be the result
    of the call at the result type of `t` after `n` arguments. -/
private theorem setEval_some {name : String} {n : Nat} {md : CoreExprMetadata}
    {ty : Option LMonoTy} {args : List (LExprM CoreLParams)} {r : LExprM CoreLParams}
    (h : setEval G name n md ty args = some r) :
    args.length = n ∧ ∃ t x, ty = some t ∧
      setOpE G name ty ((setArgs G name args).map LExpr.eraseMetadata) = some x ∧
      x.ok G (t.arrowResult n) = true ∧ r = x.toLExpr md := by
  unfold setEval at h
  split at h
  · rename_i hlen
    split at h
    · rename_i t x hx
      split at h
      · exact ⟨hlen, t, x, rfl, hx, ‹_›, (Option.some.inj h).symm⟩
      · cases h
    · cases h
  · cases h

/-- `setArgs G name` keeps the equality of arguments up to metadata. -/
private theorem setArgs_eraseMetadata {name : String} {args₁ args₂ : List (LExprM CoreLParams)}
    (h : args₁.map LExpr.eraseMetadata = args₂.map LExpr.eraseMetadata) :
    (setArgs G name args₁).map LExpr.eraseMetadata =
      (setArgs G name args₂).map LExpr.eraseMetadata := by
  rcases args₁ with _ | ⟨s₁, _ | ⟨t₁, _ | ⟨u₁, r₁⟩⟩⟩ <;>
    rcases args₂ with _ | ⟨s₂, _ | ⟨t₂, _ | ⟨u₂, r₂⟩⟩⟩ <;>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_true, and_false] at h
  case cons.cons.nil.cons.cons.nil =>
    simp only [setArgs]
    split
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      refine ⟨h.1, ?_⟩
      have hc : t₁.toConst? G = t₂.toConst? G := by
        simp only [LExpr.toConst?, toConstAux_eraseMetadata h.2]
      simp only [dataLitsArg, hc]
      split
      · rfl
      · exact h.2
    · simp only [List.map_cons, List.map_nil, h.1, h.2]
  all_goals simp only [setArgs, List.map_cons, List.map_nil, h]

/-- A `SetResult` that may be the result of a call of type `rty` has an expression of type
    `rty`. -/
private theorem SetResult.hasTypeA {x : SetResult} {rty : LMonoTy} (md : CoreExprMetadata)
    (h : x.ok G rty = true) : LExpr.HasTypeA [] (x.toLExpr md) rty := by
  cases x with
  | set a m =>
    simp only [SetResult.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hw, hm⟩, rfl⟩, -⟩, -⟩ := h
    exact .app .op (hm ▸ .const hw)
  | val c =>
    simp only [SetResult.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hw, rfl⟩, -⟩ := h
    exact .const hw

/-- The instance of a function's type `LFuncG.opTypeSubst` finds does not depend on the
    metadata and name of the operator. -/
private theorem opTypeSubst_op (f : LFunc CoreLParams) (m₁ m₂ : CoreExprMetadata)
    (o₁ o₂ : CoreLParams.Identifier) (ty : Option LMonoTy) :
    f.opTypeSubst (.op m₁ o₁ ty : LExprM CoreLParams) = f.opTypeSubst (.op m₂ o₂ ty) := rfl

/-- The expression of a `SetResult` that may be the result of a call has operator annotations
    consistent with `G`. -/
private theorem SetResult.opsConsistent {x : SetResult} {rty : LMonoTy} (md : CoreExprMetadata)
    (h : x.ok G rty = true) : OpsConsistent G (x.toLExpr md) := by
  cases x with
  | set a m =>
    simp only [SetResult.ok, Bool.and_eq_true] at h
    obtain ⟨⟨-, hc⟩, hann⟩ := h
    refine OpsConsistent.app ?_ (OpsConsistent.const hc)
    unfold setLitAnnOk at hann
    unfold OpsConsistent
    split at hann
    · rename_i f hf
      simp only [hf]
      rw [opTypeSubst_op f md default _ ⟨setLitName, ()⟩]
      cases hS : f.opTypeSubst (.op default ⟨setLitName, ()⟩ (some (setLitTy a))) with
      | some S => simp only [hS] at hann ⊢; exact of_decide_eq_true hann
      | none => simp [hS] at hann
    · cases hann
  | val c =>
    simp only [SetResult.ok, Bool.and_eq_true] at h
    exact OpsConsistent.const h.2

/-- The expression of a `SetResult` has no free variables. -/
private theorem SetResult.getVars (x : SetResult) (md : CoreExprMetadata) :
    LExpr.LExpr.getVars (x.toLExpr md) = [] := by
  cases x <;> simp [SetResult.toLExpr]

/-- The expression of a `SetResult` does not depend on its metadata, up to metadata. -/
private theorem SetResult.eraseMetadata (x : SetResult) (md₁ md₂ : CoreExprMetadata) :
    (x.toLExpr md₁).eraseMetadata = (x.toLExpr md₂).eraseMetadata := by
  cases x <;> rfl

/-! ## `setsFunc` -/

/-- `setsFunc G f` is `f`, or, for a `Set` operation `name` without evaluator or body that is
    neither a constructor nor short-circuit, `f` with the evaluator `setEval G name`. -/
private theorem setsFunc_cases (f : LFunc CoreLParams) :
    setsFunc G f = f ∨ ∃ name, setsFunc G f =
      { f with concreteEval := some (setEval G name f.inputs.length) } ∧
      f.concreteEval = none ∧ f.body = none ∧ f.isConstr = false ∧
      Strata.DL.Util.FuncAttr.hasShortCircuit f.attr = false := by
  unfold setsFunc
  split
  · split
    · rename_i name _ hc
      exact .inr ⟨name, rfl, hc⟩
    · exact .inl rfl
  · exact .inl rfl

/-- `setsFunc G f` differs from `f` in its concrete evaluator only. -/
private theorem setsFunc_eq (f : LFunc CoreLParams) :
    setsFunc G f = { f with concreteEval := (setsFunc G f).concreteEval } := by
  rcases setsFunc_cases (G := G) f with h | ⟨_, h, -⟩ <;> rw [h]

/-- `setsFunc G` keeps a constructor or a short-circuit function as it is. -/
private theorem setsFunc_of_not {f : LFunc CoreLParams}
    (h : f.isConstr = true ∨ Strata.DL.Util.FuncAttr.hasShortCircuit f.attr = true) :
    setsFunc G f = f := by
  rcases setsFunc_cases (G := G) f with he | ⟨_, -, -, -, hc, hs⟩
  · exact he
  · simp_all

/-- **`setsFunc` keeps a function well-formed**: the evaluator it adds answers on as many
    arguments as the function has inputs, depends on the arguments only up to their metadata, and
    returns no free variables. -/
theorem setsFunc_wf {f : LFunc CoreLParams} (h : LFuncWF f) : LFuncWF (setsFunc G f) := by
  rcases setsFunc_cases (G := G) f with he | ⟨name, he, hce, hb, hcon, hsc⟩
  · rw [he]; exact h
  rw [he]
  exact {
    toFuncWF := h.toFuncWF
    constr_no_eval := by simp [hcon]
    typeArgs_no_gen_prefix := h.typeArgs_no_gen_prefix
    concreteEval_argmatch := by
      intro fn md opTy args res hfn hres
      cases hfn
      exact (setEval_some hres).1
    body_or_concreteEval := by simp [hb]
    concreteEval_eraseMetadata := by
      intro fn hfn md1 md2 opTy args1 args2 res1 he hres
      cases hfn
      obtain ⟨hlen, t, x, rfl, hx, hok, rfl⟩ := setEval_some hres
      have hlen2 : args2.length = f.inputs.length := by
        rw [← hlen, ← List.length_map (f := LExpr.eraseMetadata) (as := args2), ← he,
          List.length_map]
      refine ⟨x.toLExpr md2, ?_, x.eraseMetadata md1 md2⟩
      have hx₂ : setOpE G name (some t) ((setArgs G name args2).map LExpr.eraseMetadata) =
          some x := by rw [← setArgs_eraseMetadata he]; exact hx
      simp [setEval, hlen2, hx₂, hok]
    concreteEval_freeVars := by
      intro fn hfn md opTy args res hres z hz
      cases hfn
      obtain ⟨-, t, x, -, -, -, rfl⟩ := setEval_some hres
      simp [x.getVars md] at hz
    shortCircuit_substFvars := by intro hs; simp [hsc] at hs }

/-! ## `extendSets` -/

/-- `setsFunc G` keeps signatures. -/
private theorem setsFunc_sig : LFuncG.SigPreserving (setsFunc G) :=
  LFuncG.EvalOnly.sigPreserving setsFunc_eq

/-- Under each name, `extendSets G` holds `setsFunc G` of the function `G` holds. -/
private theorem getElem_extendSets {n : String} (h : n ∈ extendSets G) :
    (extendSets G)[n]'h = setsFunc G (G[n]'h) :=
  FactoryG.getElem_map h

/-- Looking a name up in `extendSets G` gives `setsFunc G` of the function `G` holds under it. -/
private theorem getElem?_extendSets (n : String) :
    (extendSets G)[n]? = (G[n]?).map (setsFunc G) :=
  FactoryG.getElem?_map n

/-- **Extending a well-formed factory with set evaluators keeps it well-formed.** -/
theorem extendSets_wf (h : FactoryWF G) : FactoryWF (extendSets G) :=
  ⟨fun lf hlf => by
    simp only [extendSets, FactoryG.map] at hlf
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.1 hlf
    exact setsFunc_wf (h.lfuncs_wf g hg)⟩

/-- **Extending a factory with set evaluators keeps the conditions under which evaluation
    preserves denotation** (`FactoryG.EvalSoundWF`): an added result is a constant or a set value
    well typed at the instantiated output type, whose operator annotations are consistent with
    the factory, and which has no free variables. -/
theorem extendSets_evalSoundWF (h : FactoryG.EvalSoundWF G) :
    FactoryG.EvalSoundWF (extendSets G) := by
  obtain ⟨⟨tf, hwf⟩, hstep⟩ : Lambda.FactoryG.EvalSoundWFS G := h
  refine ⟨⟨tf, extendSets_wf hwf.factoryWF,
    fun f hf hc => hwf.constrWF f ((FactoryG.constr_mem_map setsFunc_sig
      (fun _ hc => setsFunc_of_not (.inl hc)) hc).1 hf) hc, hwf.tfWF⟩,
    fun tyMap => ?_⟩
  obtain ⟨hwt, hewt, hbops, heops, hbann, heann⟩ := hstep tyMap
  refine ⟨fun n hn body hb => ?_, fun n hn ce' hce' md args r' S hr ha => ?_,
    fun n hn body callee args S hb hS => ?_, fun n hn ce' md opTy args r' hce' hr ha => ?_,
    fun n hn body S args hb hlen ha => ?_, fun n hn ce' md opTy args r' hce' hr ha => ?_⟩
  · rw [getElem_extendSets (G := G) hn, setsFunc_eq] at hb ⊢
    exact hwt n hn body hb
  · rw [getElem_extendSets (G := G) hn] at hce' hr ha ⊢
    rcases setsFunc_cases (G := G) (G[n]'hn) with he | ⟨name, he, -⟩ <;> rw [he] at hce' hr ha ⊢
    · exact hewt n hn ce' hce' md args r' S hr ha
    · cases hce'
      obtain ⟨-, t, x, ht, -, hok, rfl⟩ := setEval_some hr
      cases ht
      exact SetResult.hasTypeA md (arrowResult_instTy (G[n]'hn) S ▸ hok)
  · rw [getElem_extendSets (G := G) hn, setsFunc_eq] at hb hS
    exact (opsConsistent_map setsFunc_sig _).2 (hbops n hn body callee args S hb hS)
  · rw [getElem_extendSets (G := G) hn] at hce'
    have haG : ∀ a ∈ args, OpsConsistent G a :=
      fun a h => (opsConsistent_map setsFunc_sig a).1 (ha a h)
    refine (opsConsistent_map setsFunc_sig _).2 ?_
    rcases setsFunc_cases (G := G) (G[n]'hn) with he | ⟨name, he, -⟩ <;> rw [he] at hce'
    · exact heops n hn ce' md opTy args r' hce' hr haG
    · cases hce'
      obtain ⟨-, t, x, -, -, hok, rfl⟩ := setEval_some hr.symm
      exact SetResult.opsConsistent md hok
  · rw [getElem_extendSets (G := G) hn, setsFunc_eq] at hb hlen ⊢
    exact hbann n hn body S args hb hlen ha
  · rw [getElem_extendSets (G := G) hn] at hce'
    rcases setsFunc_cases (G := G) (G[n]'hn) with he | ⟨name, he, -⟩ <;> rw [he] at hce'
    · exact heann n hn ce' md opTy args r' hce' hr ha
    · cases hce'
      obtain ⟨-, t, x, -, -, -, rfl⟩ := setEval_some hr.symm
      exact fvars_annotated_by_of_getVars tyMap _ (x.getVars md)

/-- Extending a factory with set evaluators keeps its short-circuit functions as they are, so it
    keeps `FactoryG.ShortCircuitAnnotates`. -/
theorem extendSets_shortCircuitAnnotates (h : FactoryG.ShortCircuitAnnotates G) :
    FactoryG.ShortCircuitAnnotates (extendSets G) :=
  FactoryG.shortCircuitAnnotates_map setsFunc_eq (fun _ hs => setsFunc_of_not (.inr hs)) h

/-- Extending a factory with set evaluators keeps a binding to a function that has an evaluator. -/
theorem extendSets_bindsTo {n : String} {f : LFunc CoreLParams} (h : G.BindsTo n f)
    (hf : f.concreteEval.isSome = true) : (extendSets G).BindsTo n f := by
  unfold FactoryG.BindsTo at h ⊢
  rw [getElem?_extendSets, h, Option.map_some]
  rcases setsFunc_cases (G := G) f with he | ⟨_, -, hce, -⟩
  · rw [he]
  · simp [hce] at hf

/-- **A model of `extendSets G` is a model of `G`**, with the same interpretation: `setsFunc G`
    adds an evaluator only to a function without one. -/
def Interp.ofExtendSets (M : Interp (extendSets G)) : Interp G :=
  Interp.ofMap setsFunc_eq (fun _ hc => setsFunc_of_not (.inl hc)) (fun f _ ce hce => by
    rcases setsFunc_cases (G := G) f with he | ⟨_, -, hce', -⟩
    · exact ⟨ce, by rw [he]; exact hce, fun _ _ _ _ h => h⟩
    · exact nomatch hce.symm.trans hce') M

end -- public section
end Core
