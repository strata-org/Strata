/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LangDef
import Strata.Languages.Cortex.HeapProps
import Strata.Languages.Cortex.SemanticsProps
import Strata.Languages.Core.InstExprTyping
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.LExprWFProps
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprAnnotated
import all Strata.Languages.Cortex.Module
import all Strata.DL.Lambda.Denote.LExprDenoteTySubst
import all Strata.Util.ListMapProps
import all Strata.Languages.Cortex.LowerDynamic

/-! # Every reference of a Cortex run is `Null` or allocated

The relation steps only with writes of values whose references, nested ones in datatype values
included, are `Null` or allocated in the current heap (`SafeRef`): field and element writes and
`throw` carry it as a premise, and a call gives the callee an entry store of such values. A base
command may also write an object (`WriteSafe`): a nondeterministic write may choose an object
whose reference is not allocated, the constraint of its class, checked right after it, assumes
the reference allocated, and a later write may copy the object. This file proves that, from an
initial environment satisfying `CortexInitEnvWF` in which the run starts with safe references
(`SafeStart`), every configuration a run reaches has a store of safe values or objects
(`StoreSafeComposite`) and a closed heap (`HeapClosed`), so that the heap never holds a
dangling reference. The proof is a preservation argument over the mutually inductive command,
call and body relations: an allocation keeps every allocated reference and changes no field and
no element, the allocation of an array gives a closed heap, a field or element write of a safe
reference keeps the allocated references and the other fields and elements, and a call returns
a heap that keeps the caller's allocated references.

The heap laws of `HeapApiModel` are stated over terms in which some arguments are variables;
the proof moves between such terms by evaluating API operations argument by argument
(`apiCall_inv`, `apiCall_typed`, `apiCall_of`).

## Key results

- `cortex_reachable_safe`: every reachable configuration is safe (`ProcConfig.Safe`).
- `eval_safe`: in a model whose destructors project (`DataModel`), an expression that passes
  `exprSafeOps` evaluates, from a store of safe values none of which is a function, to a safe
  value, so the premises of the relation's writes cut no such evaluation.
- `SafeRef.self`, `safeRef_of_ref`, `safeRef_of_isOfTy`, `SafeRef.mono`: a safe reference is
  `Null` or allocated, such a reference is safe, a value of no datatype sort that is no
  reference is safe, and safety survives a heap that keeps the allocated references.
- `allocGrows_newObj`, `read_newObj`: an allocation keeps the allocated references and every
  field.
- `allocGrows_write`, `heapClosed_write`, `allocGrows_writeElem`, `heapClosed_writeElem`: a field
  or element write of a safe reference keeps the allocated references and a closed heap.
- `read_write_other`: a field write leaves every other location as it was.
- `heapClosed_newObj`, `allocGrows_newArr`, `heapClosed_newArr`: an allocation keeps a closed heap
  and the allocated references.
- `apiCall_inv`, `apiCall_typed`, `apiCall_of`: the evaluation of an API operation from the
  values of its arguments.

## Key definitions

- `AllocGrows`: a heap keeps the references allocated in another.
- `CState.Safe`, `CConfig.Safe`, `ProcConfig.Safe`: the invariant of states and
  configurations.
-/

namespace Cortex.Sem

open Imperative Lambda

public section

/-! ## Evaluation of applications -/

section Eval

variable {M : Fac}

/-- The annotation of an application is the application of the annotations. -/
private theorem annotateFvars_app (ann : Core.Expression.Ident → Option LMonoTy) (m) (f a : Expr) :
    (LExpr.app m f a).annotateFvars ann = .app m (f.annotateFvars ann) (a.annotateFvars ann) :=
  rfl

/-- A store that defines an application defines its function and its argument. -/
private theorem defines_app {σ : Store} {tc} {m} {f a : Expr} :
    ValStore.Defines (T := Core.CoreLParams) σ tc (.app m f a) ↔
      ValStore.Defines (T := Core.CoreLParams) σ tc f ∧
        ValStore.Defines (T := Core.CoreLParams) σ tc a := by
  simp only [ValStore.Defines, getVars_eq_freeVars_idents, LExpr.freeVars, List.map_append,
    List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

/-- The components of a ground arrow type are ground. -/
private theorem isGround_arrow {a b : LMonoTy} (h : (LMonoTy.arrow a b).IsGround) :
    a.IsGround ∧ b.IsGround := by
  simp only [LMonoTy.IsGround, LMonoTy.arrow, LMonoTy.substTyVars, LMonoTy.substTyVars.map,
    LSort.toMonoTy, LSort.toMonoTy.map, LMonoTy.tcons.injEq, List.cons.injEq, true_and,
    and_true] at h
  exact h

/-- An evaluated expression has a ground type whose sort is its value's. -/
private theorem eval_typed {σ : Store} {e : Expr} {v : SemValue}
    (h : e.denoteEval M σ = some v) :
    ∃ τ, (e.annotateFvars (ValStore.ann (T := Core.CoreLParams) σ)).HasTypeA [] τ ∧
      τ.IsGround ∧ v.sort = τ.substTyVars M.tyVarVal := by
  obtain ⟨-, τ, hτ, hg, rfl⟩ := (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).mp h
  exact ⟨τ, hτ, hg, rfl⟩

/-- A value is of a ground type exactly when its interpretation is the model's and its sort is
the type's. -/
private theorem isOfTy_iff {v : SemValue} {τ : LMonoTy} (hg : τ.IsGround) :
    IsOfTy M v τ ↔ v.tc = M.model.tcInterp ∧ v.sort = τ.substTyVars M.tyVarVal := by
  simp only [IsOfTy, HasVal.valueOfTy, LTy.toMonoType?, Option.some.injEq]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, LSort.toMonoTy_substTyVars]
  · rw [h, ← hg.substTyVars_eq refTyVarVal M.tyVarVal, hg]

/-- An evaluated expression's value is of the expression's type. -/
private theorem isOfTy_of_eval {σ : Store} {e : Expr} {v : SemValue} {τ : LMonoTy}
    (h : e.denoteEval M σ = some v)
    (hτ : (e.annotateFvars (ValStore.ann (T := Core.CoreLParams) σ)).HasTypeA [] τ) :
    IsOfTy M v τ := by
  obtain ⟨τ', hτ', hg, hs⟩ := eval_typed h
  obtain rfl := HasTypeA_unique hτ hτ'
  exact (isOfTy_iff hg).2 ⟨LExpr.denoteEval_tc h, hs⟩

/-- The denotation of an annotated application applies the denotation of its function to that
of its argument. -/
private theorem denote_app_ann {tc : TyConstrInterp} {op : OpInterp tc}
    {fv : FreeVarVal Core.CoreLParams tc} {vt : TyVarVal} {ann} {m} {f a : Expr} {aty τ : LMonoTy}
    (hF : (f.annotateFvars ann).HasTypeA [] (.arrow aty τ))
    (hA : (a.annotateFvars ann).HasTypeA [] aty)
    {h : ((LExpr.app m f a).annotateFvars ann).HasTypeA [] τ} :
    LExpr.denote tc op fv vt .nil ((LExpr.app m f a).annotateFvars ann) τ h =
      LExpr.denote tc op fv vt .nil (f.annotateFvars ann) _ hF
        (LExpr.denote tc op fv vt .nil (a.annotateFvars ann) aty hA) :=
  denote_app .nil hF hA h

/-- An application of a function and an argument with given values evaluates, in another store,
to the same value when the function and the argument do. -/
private theorem eval_app_of {σ σ' : Store} {m m' : Core.ExpressionMetadata} {f f' a a' : Expr}
    {u w v : SemValue} (h : (LExpr.app m f a).denoteEval M σ = some v)
    (hf : f.denoteEval M σ = some u) (hf' : f'.denoteEval M σ' = some u)
    (ha : a.denoteEval M σ = some w) (ha' : a'.denoteEval M σ' = some w) :
    (LExpr.app m' f' a').denoteEval M σ' = some v := by
  letI := M.model.allInhabited
  obtain ⟨-, τ, hτ, hg, rfl⟩ := (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).mp h
  obtain ⟨aty, hF, hA⟩ := HasTypeA.app_inv hτ
  obtain ⟨-, τf, hτf, hgf, rfl⟩ := (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).mp hf
  obtain ⟨hdf', τf', hτf', hgf', hu⟩ :=
    (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).mp hf'
  obtain ⟨-, τa, hτa, hga, rfl⟩ := (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).mp ha
  obtain ⟨hda', τa', hτa', hga', hw⟩ :=
    (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).mp ha'
  obtain rfl := HasTypeA_unique hτf hF
  obtain rfl := HasTypeA_unique hτa hA
  obtain rfl : τf' = .arrow τa τ :=
    hgf'.eq_of_substTyVars_eq hgf (congrArg SemValue.sort hu).symm
  obtain rfl : τa' = τa := hga'.eq_of_substTyVars_eq hga (congrArg SemValue.sort hw).symm
  have hfu := eq_of_heq (SemValue.mk.inj hu).2.2
  have hwu := eq_of_heq (SemValue.mk.inj hw).2.2
  refine (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).mpr
    ⟨defines_app.2 ⟨hdf', hda'⟩, τ, .app hτf' hτa', hg, ?_⟩
  unfold LExpr.denoteEvalResult
  congr 1
  exact (denote_app_ann hF hA).trans ((congr hfu hwu).trans (denote_app_ann hτf' hτa').symm)

/-- The type of a value is ground. -/
private theorem isGround_of_isOfTy {v : SemValue} {τ : LMonoTy} (hv : IsOfTy M v τ) :
    τ.IsGround := by
  have hτ : τ = v.sort.toMonoTy := by simpa [IsOfTy, HasVal.valueOfTy, LTy.toMonoType?] using hv.2
  exact hτ ▸ LSort.toMonoTy_isGround _

/-- The type of an evaluated expression is the type its value has. -/
private theorem hasType_of_isOfTy {σ : Store} {e : Expr} {v : SemValue} {τ : LMonoTy}
    (h : e.denoteEval M σ = some v) (hv : IsOfTy M v τ) :
    (e.annotateFvars (ValStore.ann (T := Core.CoreLParams) σ)).HasTypeA [] τ := by
  obtain ⟨τ', hτ', hg, hs⟩ := eval_typed h
  have hτ : τ = v.sort.toMonoTy := by simpa [IsOfTy, HasVal.valueOfTy, LTy.toMonoType?] using hv.2
  rw [hτ, hs, ← hg.substTyVars_eq refTyVarVal M.tyVarVal, hg]
  exact hτ'

/-- A variable of the function of an application chain is a variable of the chain. -/
private theorem mem_freeVars_mkApp {x} :
    ∀ (es : List Expr) {g : Expr}, x ∈ g.freeVars → x ∈ (mkApp g es).freeVars
  | [], _, h => h
  | e :: es, g, h => mem_freeVars_mkApp es (g := .app Core.coreLoc g e) (by
      simp only [LExpr.freeVars, List.mem_append]
      exact .inl h)

/-- The function of a well-typed application chain is well typed. -/
private theorem mkApp_spine {ann : Core.Expression.Ident → Option LMonoTy} :
    ∀ (es : List Expr) {g : Expr} {τ}, ((mkApp g es).annotateFvars ann).HasTypeA [] τ →
      ∃ τg, (g.annotateFvars ann).HasTypeA [] τg
  | [], _, _, h => ⟨_, h⟩
  | _ :: es, _, _, h => by
    obtain ⟨_, h1⟩ := mkApp_spine es h
    obtain ⟨_, hF, -⟩ := HasTypeA.app_inv h1
    exact ⟨_, hF⟩

/-- In an evaluated application chain whose function evaluates, the application of the function
to the first argument evaluates, and so does that argument. -/
private theorem eval_mkApp_head {σ : Store} {e g : Expr} {es : List Expr} {u v : SemValue}
    (h : (mkApp g (e :: es)).denoteEval M σ = some v) (hg : g.denoteEval M σ = some u) :
    ∃ aty τ1 u1 w, (LExpr.app Core.coreLoc g e).denoteEval M σ = some u1 ∧
      e.denoteEval M σ = some w ∧ IsOfTy M u (.arrow aty τ1) ∧ IsOfTy M w aty ∧
      IsOfTy M u1 τ1 := by
  obtain ⟨hd, τ, hτ, -, -⟩ := (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).mp h
  obtain ⟨τ1, h1⟩ := mkApp_spine es hτ
  obtain ⟨aty, hF, hA⟩ := HasTypeA.app_inv h1
  obtain ⟨τg, hτg, hgg, -⟩ := eval_typed hg
  obtain rfl := HasTypeA_unique hτg hF
  obtain ⟨hga, hg1⟩ := isGround_arrow hgg
  have hd1 : ValStore.Defines (T := Core.CoreLParams) σ M.model.tcInterp
      (.app Core.coreLoc g e) := hd.mono fun _ ty hx => ⟨ty, mem_freeVars_mkApp es hx⟩
  have ha := LExpr.denoteEval_of_hasTypeA (defines_app.1 hd1).2 hA hga
  have h1e := LExpr.denoteEval_of_hasTypeA hd1 h1 hg1
  exact ⟨aty, τ1, _, _, h1e, ha, isOfTy_of_eval hg hτg, isOfTy_of_eval ha hA,
    isOfTy_of_eval h1e h1⟩

/-- An application chain evaluates, in another store, to the same value when its function
and each of its arguments do. -/
private theorem eval_mkApp_of {σ σ' : Store} :
    ∀ {es es' : List Expr} {g g' : Expr} {u v : SemValue},
      List.Rel₂ (fun e e' => ∀ w, e.denoteEval M σ = some w → e'.denoteEval M σ' = some w)
        es es' →
      (mkApp g es).denoteEval M σ = some v → g.denoteEval M σ = some u →
      g'.denoteEval M σ' = some u → (mkApp g' es').denoteEval M σ' = some v
  | _, _, _, _, _, _, .nil, h, hg, hg' => hg'.trans (hg.symm.trans h)
  | _, _, _, _, _, _, .cons he hes, h, hg, hg' => by
    obtain ⟨_, _, _, _, h1, ha, -⟩ := eval_mkApp_head h hg
    exact eval_mkApp_of (g := .app Core.coreLoc _ _) (g' := .app Core.coreLoc _ _) hes h h1
      (eval_app_of h1 hg hg' ha (he _ ha))

/-- An application chain whose function and arguments evaluate to values of the function's
argument types evaluates to a value of its result type. -/
private theorem eval_mkApp_typed {σ : Store} :
    ∀ {es : List Expr} {ts : List LMonoTy} {g : Expr} {u : SemValue} {res : LMonoTy},
      List.Rel₂ (fun e t => ∃ w, e.denoteEval M σ = some w ∧ IsOfTy M w t) es ts →
      g.denoteEval M σ = some u → IsOfTy M u (ts.foldr LMonoTy.arrow res) →
      ∃ v, (mkApp g es).denoteEval M σ = some v ∧ IsOfTy M v res
  | _, _, _, u, _, .nil, hg, hu => ⟨u, hg, hu⟩
  | _, _, _, _, _, .cons ⟨_, he, hw⟩ hes, hg, hu => by
    have hF := hasType_of_isOfTy hg hu
    have hA := hasType_of_isOfTy he hw
    have hd : ValStore.Defines (T := Core.CoreLParams) σ M.model.tcInterp
        (.app Core.coreLoc _ _) := defines_app.2 ⟨LExpr.denoteEval_defines hg,
          LExpr.denoteEval_defines he⟩
    have h1 := LExpr.denoteEval_of_hasTypeA hd (.app hF hA)
      (isGround_arrow (isGround_of_isOfTy hu)).2
    exact eval_mkApp_typed (g := .app Core.coreLoc _ _) hes h1 (isOfTy_of_eval h1 (.app hF hA))

/-- A value has one type. -/
private theorem isOfTy_unique {v : SemValue} {τ τ' : LMonoTy} (h : IsOfTy M v τ)
    (h' : IsOfTy M v τ') : τ = τ' := by
  have hτ : τ = v.sort.toMonoTy := by simpa [IsOfTy, HasVal.valueOfTy, LTy.toMonoType?] using h.2
  have hτ' : τ' = v.sort.toMonoTy := by
    simpa [IsOfTy, HasVal.valueOfTy, LTy.toMonoType?] using h'.2
  exact hτ.trans hτ'.symm

/-- The arguments of an evaluated application chain, as many as the argument types of a
function that evaluates, evaluate to values of those types, and the chain to a value of the
result type. -/
private theorem eval_mkApp_inv {σ : Store} :
    ∀ {es : List Expr} {ts : List LMonoTy} {g : Expr} {u v : SemValue} {res : LMonoTy},
      es.length = ts.length → (mkApp g es).denoteEval M σ = some v →
      g.denoteEval M σ = some u → IsOfTy M u (ts.foldr LMonoTy.arrow res) →
      List.Rel₂ (fun e t => ∃ w, e.denoteEval M σ = some w ∧ IsOfTy M w t) es ts ∧
        IsOfTy M v res
  | [], [], _, _, _, _, _, h, hg, hu => ⟨.nil, Option.some.inj (hg.symm.trans h) ▸ hu⟩
  | _ :: _, _ :: _, _, _, _, _, hl, h, hg, hu => by
    obtain ⟨_, _, _, w, h1, ha, hu', hw, hu1⟩ := eval_mkApp_head h hg
    have harr := isOfTy_unique hu hu'
    simp only [List.foldr_cons, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq,
      and_true, true_and] at harr
    obtain ⟨rfl, rfl⟩ := harr
    obtain ⟨hes, hv⟩ := eval_mkApp_inv (g := .app Core.coreLoc _ _) (Nat.succ.inj hl) h h1 hu1
    exact ⟨.cons ⟨w, ha, hw⟩ hes, hv⟩

/-- A ground type of a function from ground types is ground. -/
private theorem isGround_foldr {res : LMonoTy} (hres : res.IsGround) :
    ∀ {ts : List LMonoTy}, (∀ t ∈ ts, t.IsGround) → (ts.foldr LMonoTy.arrow res).IsGround
  | [], _ => hres
  | t :: ts, h => by
    have ht := h t (List.mem_cons_self ..)
    have hr := isGround_foldr hres fun t' ht' => h t' (List.mem_cons_of_mem _ ht')
    simp only [LMonoTy.IsGround, List.foldr_cons, LMonoTy.arrow, LMonoTy.substTyVars,
      LMonoTy.substTyVars.map, LSort.toMonoTy, LSort.toMonoTy.map] at ht hr ⊢
    rw [ht, hr]

/-- An operator at a ground annotation evaluates to its interpretation at that sort. -/
private theorem eval_op_val {n : String} {ty : LMonoTy} (hg : ty.IsGround) (σ : Store) :
    (LExpr.op Core.coreLoc ⟨n, ()⟩ (some ty) : Expr).denoteEval M σ =
      some ⟨M.model.tcInterp, ty.substTyVars M.tyVarVal,
        M.model.opInterp n (ty.substTyVars M.tyVarVal)⟩ := by
  rw [LExpr.denoteEval_of_hasTypeA (T := Core.CoreLParams) (fun x hx => by
    simp [getVars_eq_freeVars_idents, LExpr.freeVars] at hx) .op hg]
  rfl

/-- An operator with a ground type evaluates, in every store, to one value of that type. -/
private theorem eval_op {n : String} {ty : LMonoTy} (hg : ty.IsGround) :
    ∃ v, IsOfTy M v ty ∧
      ∀ σ : Store, (LExpr.op Core.coreLoc ⟨n, ()⟩ (some ty) : Expr).denoteEval M σ = some v :=
  ⟨_, (isOfTy_iff hg).2 ⟨rfl, rfl⟩, eval_op_val hg⟩

/-- A variable of an API term evaluates to the value its binding gives it, when that value
belongs to the model. -/
private theorem eval_var {bs : List (String × SemValue)} {n : String} {v : SemValue} :
    (apiVar n).denoteEval M (bindStore bs) = some v ↔
      bs.lookup n = some v ∧ v.tc = M.model.tcInterp := by
  refine ⟨fun h => ?_, fun h => LExpr.denoteEval_fvar h.1 h.2⟩
  obtain ⟨w, hw, htc⟩ := LExpr.denoteEval_defines h ⟨n, ()⟩
    (by simp [apiVar, mkFvar, getVars_eq_freeVars_idents, LExpr.freeVars])
  obtain rfl := Option.some.inj ((LExpr.denoteEval_fvar hw htc).symm.trans h)
  exact ⟨hw, htc⟩

/-- The type of an application chain, of as many arguments as its function has argument types,
is the function's result type. -/
private theorem mkApp_type {ann : Core.Expression.Ident → Option LMonoTy} :
    ∀ {es : List Expr} {ts : List LMonoTy} {g : Expr} {res τ : LMonoTy}, es.length = ts.length →
      (g.annotateFvars ann).HasTypeA [] (ts.foldr LMonoTy.arrow res) →
      ((mkApp g es).annotateFvars ann).HasTypeA [] τ → τ = res
  | [], [], _, _, _, _, hg, h => HasTypeA_unique h hg
  | _ :: es, _ :: _, _, _, _, hl, hg, h => by
    obtain ⟨_, h1⟩ := mkApp_spine es h
    obtain ⟨_, hF, -⟩ := HasTypeA.app_inv h1
    have harr := HasTypeA_unique hF hg
    simp only [List.foldr_cons, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq,
      and_true, true_and] at harr
    exact mkApp_type (g := .app Core.coreLoc _ _) (Nat.succ.inj hl) (harr.2 ▸ h1) h

end Eval

/-! ## Evaluation of API terms -/

section Api

variable {f : Fac} {bs bs' : List (String × SemValue)}

/-- The result type of an evaluated API operation is ground. -/
private theorem apiCall_res_ground {n : String} {ts : List LMonoTy} {res : LMonoTy}
    {es : List Expr} {v : SemValue} (h : apiEval f bs (apiCall n ts res es) = some v)
    (hl : es.length = ts.length) : res.IsGround := by
  obtain ⟨τ, hτ, hg, -⟩ := eval_typed h
  exact mkApp_type hl .op hτ ▸ hg

/-- The arguments of an evaluated API operation with ground argument types evaluate to values
of those types, and the operation to a value of its result type. -/
theorem apiCall_inv {n : String} {ts : List LMonoTy} {res : LMonoTy} {es : List Expr}
    {v : SemValue} (h : apiEval f bs (apiCall n ts res es) = some v)
    (hts : ∀ t ∈ ts, t.IsGround) (hl : es.length = ts.length) :
    List.Rel₂ (fun e t => ∃ w, apiEval f bs e = some w ∧ IsOfTy f w t) es ts ∧
      IsOfTy f v res := by
  obtain ⟨u, hu, hop⟩ := eval_op (M := f) (n := n) (isGround_foldr (apiCall_res_ground h hl) hts)
  exact eval_mkApp_inv hl h (hop _) hu

/-- An API operation whose arguments evaluate to values of its argument types evaluates to a
value of its result type, when that is ground. -/
theorem apiCall_typed {n : String} {ts : List LMonoTy} {res : LMonoTy} {es : List Expr}
    (hes : List.Rel₂ (fun e t => ∃ w, apiEval f bs e = some w ∧ IsOfTy f w t) es ts)
    (hres : res.IsGround) :
    ∃ v, apiEval f bs (apiCall n ts res es) = some v ∧ IsOfTy f v res := by
  have hts : ∀ t ∈ ts, t.IsGround := by
    clear hres
    induction hes with
    | nil => nofun
    | cons ht _ ih =>
      obtain ⟨_, -, hw⟩ := ht
      exact fun t h => (List.mem_cons.1 h).elim (· ▸ isGround_of_isOfTy hw) (ih t)
  obtain ⟨u, hu, hop⟩ := eval_op (M := f) (n := n) (isGround_foldr hres hts)
  exact eval_mkApp_typed hes (hop _) hu

/-- An evaluated API operation with ground argument types evaluates, under other bindings, to
the same value when each argument does. -/
theorem apiCall_of {n : String} {ts : List LMonoTy} {res : LMonoTy} {es es' : List Expr}
    {v : SemValue} (h : apiEval f bs (apiCall n ts res es) = some v)
    (hts : ∀ t ∈ ts, t.IsGround) (hl : es.length = ts.length)
    (hes : List.Rel₂ (fun e e' => ∀ w, apiEval f bs e = some w → apiEval f bs' e' = some w)
      es es') :
    apiEval f bs' (apiCall n ts res es') = some v := by
  obtain ⟨_, -, hop⟩ := eval_op (M := f) (n := n) (isGround_foldr (apiCall_res_ground h hl) hts)
  exact eval_mkApp_of hes h (hop _) (hop _)

/-- A variable of an API term evaluates to its binding, when that belongs to the model. -/
private theorem apiEval_var {n : String} {v : SemValue} :
    apiEval f bs (apiVar n) = some v ↔ bs.lookup n = some v ∧ v.tc = f.model.tcInterp :=
  eval_var

/-- A variable evaluates under other bindings to the value it evaluates to, when they bind a
variable to the same value. -/
private theorem var_to {a b : String} (h : bs'.lookup b = bs.lookup a) :
    ∀ w, apiEval f bs (apiVar a) = some w → apiEval f bs' (apiVar b) = some w := fun _ hw =>
  have hw := apiEval_var.1 hw
  apiEval_var.2 ⟨h.trans hw.1, hw.2⟩

/-- A term evaluates under other bindings to a variable bound to its value. -/
private theorem to_var {e : Expr} {b : String} {w₀ : SemValue} (he : apiEval f bs e = some w₀)
    (hb : bs'.lookup b = some w₀) :
    ∀ w, apiEval f bs e = some w → apiEval f bs' (apiVar b) = some w := fun _ hw =>
  Option.some.inj (he.symm.trans hw) ▸ apiEval_var.2 ⟨hb, LExpr.denoteEval_tc he⟩

/-- A variable bound to a value evaluates under other bindings to a term with that value. -/
private theorem var_from {e : Expr} {a : String} {w₀ : SemValue} (he : apiEval f bs' e = some w₀)
    (ha : bs.lookup a = some w₀) :
    ∀ w, apiEval f bs (apiVar a) = some w → apiEval f bs' e = some w := fun _ hw =>
  Option.some.inj ((apiEval_var.1 hw).1.symm.trans ha) ▸ he

/-- A term without variables evaluates to the same value under all bindings. -/
private theorem closed_to {e : Expr} (he : e.freeVars = []) :
    ∀ w, apiEval f bs e = some w → apiEval f bs' e = some w := fun _ hw =>
  (LExpr.denoteEval_congr (M := f) e fun _ _ hx => by simp [he] at hx).symm.trans hw

/-- A Boolean value of an API term makes the term hold or fail. -/
private theorem holds_or_fails {e : Expr} {v : SemValue} (h : apiEval f bs e = some v)
    (hv : IsOfTy f v .bool) : apiHolds f bs e ∨ apiFails f bs e :=
  (Core.valueOfTy_bool f v hv).imp (h.trans <| congrArg some ·) (h.trans <| congrArg some ·)

/-- An equality of two variables holds only when they are bound to the same value. -/
private theorem eq_of_holds {a b : String} {x y : SemValue} (hx : bs.lookup a = some x)
    (hy : bs.lookup b = some y) (h : apiHolds f bs (.eq Core.coreLoc (apiVar a) (apiVar b))) :
    x = y := by
  obtain ⟨-, τ, hτ, -, -⟩ := (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).mp h
  obtain ⟨ty, -, ha, hb⟩ := HasTypeA.eq_inv hτ
  have hxt : x.tc = f.model.tcInterp := (LExpr.denoteEval_defines h ⟨a, ()⟩ (by
    simp [apiVar, mkFvar, getVars_eq_freeVars_idents, LExpr.freeVars])).elim
      fun w ⟨hw, htc⟩ => (Option.some.inj (hw.symm.trans hx)) ▸ htc
  have hyt : y.tc = f.model.tcInterp := (LExpr.denoteEval_defines h ⟨b, ()⟩ (by
    simp [apiVar, mkFvar, getVars_eq_freeVars_idents, LExpr.freeVars])).elim
      fun w ⟨hw, htc⟩ => (Option.some.inj (hw.symm.trans hy)) ▸ htc
  have hex := apiEval_var (f := f) (bs := bs) |>.2 ⟨hx, hxt⟩
  have hey := apiEval_var (f := f) (bs := bs) |>.2 ⟨hy, hyt⟩
  have hs : x.sort = y.sort := LSort.toMonoTy_injective <|
    (isOfTy_unique (isOfTy_of_eval hex ha) ((isOfTy_iff (LSort.toMonoTy_isGround _)).2
      ⟨hxt, (LSort.toMonoTy_substTyVars _ _).symm⟩)).symm.trans
    (isOfTy_unique (isOfTy_of_eval hey hb) ((isOfTy_iff (LSort.toMonoTy_isGround _)).2
      ⟨hyt, (LSort.toMonoTy_substTyVars _ _).symm⟩))
  refine Classical.byContradiction fun hne => ?_
  exact HasBool.ttVal_ne_ffVal (P := Core.Expression) f
    (Option.some.inj (h.symm.trans (LExpr.denoteEval_eq_false hex hey hs hne)))

end Api

/-! ## Safe references -/

section Safe

variable {Γ : UnorderedProgram} {f : Fac}

/-- The sort of location sets is a ground type. -/
private theorem locsTy_ground : locsTy.IsGround := rfl
/-- The sort of field identities is a ground type. -/
private theorem fieldIdTy_ground : fieldIdTy.IsGround := rfl
/-- The Boolean type is ground. -/
private theorem bool_ground : LMonoTy.bool.IsGround := rfl

/-- The sort of the fields of a ground type is ground. -/
private theorem fieldTy_ground {t : LMonoTy} (ht : t.IsGround) : (fieldTy t).IsGround := by
  simp only [LMonoTy.IsGround, fieldTy, LMonoTy.substTyVars, LMonoTy.substTyVars.map,
    LSort.toMonoTy, LSort.toMonoTy.map] at ht ⊢
  rw [ht]

/-- The two components of a relation between two lists of two elements. -/
private theorem rel₂_two {α β} {R : α → β → Prop} {a b : α} {s t : β}
    (h : List.Rel₂ R [a, b] [s, t]) : R a s ∧ R b t := by
  cases h with | cons h1 h => cases h with | cons h2 _ => exact ⟨h1, h2⟩

/-- The three components of a relation between two lists of three elements. -/
private theorem rel₂_three {α β} {R : α → β → Prop} {a b c : α} {s t u : β}
    (h : List.Rel₂ R [a, b, c] [s, t, u]) : R a s ∧ R b t ∧ R c u := by
  cases h with | cons h1 h => cases h with | cons h2 h => cases h with | cons h3 _ =>
    exact ⟨h1, h2, h3⟩

/-- A variable evaluates to its binding. -/
private theorem var_val {bs : List (String × SemValue)} {n : String} {v w : SemValue}
    (hl : bs.lookup n = some w) (h : apiEval f bs (apiVar n) = some v) : v = w :=
  Option.some.inj ((apiEval_var.1 h).1.symm.trans hl)

/-- An evaluated test of allocation binds a heap and a reference. -/
private theorem allocated_typed {h o b : SemValue}
    (ha : apiEval f [("$h", h), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) = some b) :
    IsOfTy f h heapTy ∧ IsOfTy f o refTy := by
  obtain ⟨⟨_, hh, th⟩, ⟨_, ho, tho⟩⟩ :=
    rel₂_two (apiCall_inv ha (by simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, nofun⟩) rfl).1
  exact ⟨var_val rfl hh ▸ th, var_val rfl ho ▸ tho⟩

/-- The sort of a value of the type `t` is the sort `t` denotes. -/
private theorem sort_eq_of_isOfTy {v : SemValue} {t : LMonoTy} (hv : IsOfTy f v t) :
    v.sort = t.substTyVars refTyVarVal := by
  have ht : t = v.sort.toMonoTy := by simpa [IsOfTy, HasVal.valueOfTy, LTy.toMonoType?] using hv.2
  rw [ht, LSort.toMonoTy_substTyVars]

/-- A value of a sort that is no datatype sort is no constructor application. -/
private theorem not_constrOf {v : SemValue} (hd : IsDataSort v.sort = false)
    (as : List SemValue) : ¬ ConstrOf f v as := by
  rintro (hc | ⟨c, -, -, -, t, vt, x, -, rfl, -⟩)
  · exact absurd (hd.symm.trans hc.1) Bool.false_ne_true
  · exact absurd hd (by simp only; decide)

/-- A reference is of no datatype sort. -/
private theorem isDataSort_ref {v : SemValue} (hv : IsOfTy f v refTy) :
    IsDataSort v.sort = false := by
  rw [sort_eq_of_isOfTy hv]; decide

/-- A safe reference is `Null` or allocated. -/
theorem SafeRef.self {h v : SemValue} (hs : SafeRef f h v) (hv : IsOfTy f v refTy) :
    apiHolds f [("$o", v)] (.eq Core.coreLoc (apiVar "$o") nullRef) ∨
      apiHolds f [("$h", h), ("$o", v)] (allocatedT (apiVar "$h") (apiVar "$o")) := by
  cases hs with
  | atom _ hr _ => exact hr hv
  | constr hc _ => exact absurd hc (not_constrOf (isDataSort_ref hv) _)

/-- A reference that is `Null` or allocated is safe. -/
theorem safeRef_of_ref {h v : SemValue} (hv : IsOfTy f v refTy)
    (hs : apiHolds f [("$o", v)] (.eq Core.coreLoc (apiVar "$o") nullRef) ∨
      apiHolds f [("$h", h), ("$o", v)] (allocatedT (apiVar "$h") (apiVar "$o"))) :
    SafeRef f h v :=
  .atom (not_constrOf (isDataSort_ref hv)) (fun _ => hs)
    fun ho => absurd (isOfTy_unique hv ho) (by decide)

/-- An object is of no datatype sort. -/
private theorem isDataSort_composite {v : SemValue} (hv : IsOfTy f v compositeTy) :
    IsDataSort v.sort = false := by
  rw [sort_eq_of_isOfTy hv]; decide

/-- An object whose reference is allocated is safe. -/
theorem safeRef_of_compositeRef {h v r : SemValue} (hr : CompositeRef f v r)
    (ha : apiHolds f [("$h", h), ("$o", r)] (allocatedT (apiVar "$h") (apiVar "$o"))) :
    SafeRef f h v := by
  obtain ⟨hl, -⟩ := apiCall_inv hr (by simp only [List.forall_mem_cons]; exact ⟨rfl, nofun⟩) rfl
  cases hl with
  | cons h1 _ =>
    obtain ⟨w, hw, tw⟩ := h1
    have hv : IsOfTy f v compositeTy := var_val rfl hw ▸ tw
    exact .atom (not_constrOf (isDataSort_composite hv)) (fun hr' => absurd (isOfTy_unique hv hr')
      (by decide)) fun _ => ⟨r, hr, ha⟩

/-- A value of no datatype sort that is no reference and no object is safe. -/
private theorem safeRef_of_sort {h v : SemValue} (hd : IsDataSort v.sort = false)
    (hr : v.sort ≠ refTy.substTyVars refTyVarVal)
    (ho : v.sort ≠ compositeTy.substTyVars refTyVarVal) :
    SafeRef f h v :=
  .atom (not_constrOf hd) (fun hv => absurd (sort_eq_of_isOfTy hv) hr)
    fun hv => absurd (sort_eq_of_isOfTy hv) ho

/-- A value of another type than `Ref` and `Composite` that denotes no datatype sort is safe. -/
theorem safeRef_of_isOfTy {h v : SemValue} {t : LMonoTy} (hv : IsOfTy f v t) (ht : t ≠ refTy)
    (ho : t ≠ compositeTy) (hd : IsDataSort (t.substTyVars refTyVarVal) = false) : SafeRef f h v :=
  .atom (not_constrOf (sort_eq_of_isOfTy hv ▸ hd)) (fun hr => absurd (isOfTy_unique hv hr) ht)
    fun hr => absurd (isOfTy_unique hv hr) ho

/-- A Boolean is a safe reference. -/
private theorem safeRef_ofBool {h : SemValue} (b : Bool) :
    SafeRef f h (SemValue.ofBool f.model.tcInterp b) :=
  safeRef_of_isOfTy (t := .bool) ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)

/-- The references allocated in `h` are allocated in `h'`. -/
@[expose] def AllocGrows (f : Fac) (h h' : SemValue) : Prop :=
  ∀ o, IsOfTy f o refTy →
    apiHolds f [("$h", h), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) →
    apiHolds f [("$h", h'), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o"))

/-- A safe reference stays safe in a heap that keeps the allocated references. -/
theorem SafeRef.mono {h h' v : SemValue} (hg : AllocGrows f h h') (hs : SafeRef f h v) :
    SafeRef f h' v := by
  induction hs with
  | atom hn hr ho =>
    exact .atom hn (fun hv => (hr hv).imp id (hg _ hv)) fun hv =>
      let ⟨r, h1, h2⟩ := ho hv; ⟨r, h1, hg r (allocated_typed h2).2 h2⟩
  | constr hc _ ih => exact .constr hc ih

/-- A store of safe references stays one in a heap that keeps the allocated references. -/
theorem StoreSafe.mono {h h' : SemValue} {σ : Store} (hg : AllocGrows f h h')
    (hs : StoreSafe f h σ) : StoreSafe f h' σ := fun x v hx => (hs x v hx).mono hg

/-- The field declaration a field access reads is one of the program's fields. -/
theorem findField?_mem {r : FieldRef} {d : FieldDecl} (h : Γ.findField? r = some d) :
    (r, d) ∈ programFields Γ := by
  simp only [UnorderedProgram.findField?, UnorderedProgram.findComposite?,
    Option.bind_eq_some_iff] at h
  obtain ⟨c, hc, hd⟩ := h
  have hcn : c.name = r.owner := by simpa using List.find?_some hc
  have hdn : d.name = r.field := by simpa using List.find?_some hd
  simp only [programFields, List.mem_flatMap, List.mem_map]
  exact ⟨c, List.mem_of_find?_eq_some hc, d, List.mem_of_find?_eq_some hd, by
    rw [hcn, hdn]⟩

end Safe

/-! ## The heap commands keep the references safe -/

section Heap

variable {Γ : UnorderedProgram} {f : Fac}

/-- An operator of a ground type evaluates to one value of that type under all bindings. -/
private theorem apiEval_op {n : String} {ty : LMonoTy} (hg : ty.IsGround) :
    ∃ v, IsOfTy f v ty ∧
      ∀ bs, apiEval f bs (LExpr.op Core.coreLoc ⟨n, ()⟩ (some ty)) = some v :=
  (eval_op hg).imp fun _ ⟨hv, h⟩ => ⟨hv, fun _ => h _⟩

/-- Closes the groundness of the argument types of an API operation. -/
local macro "grounds" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
  (repeat' constructor) <;>
    first
    | rfl
    | exact fun _ h => nomatch h
    | assumption
    | (apply fieldTy_ground; assumption)))

/-- The identity of a field of a ground type evaluates, under all bindings, to one value. -/
private theorem fieldId_eval (r : FieldRef) {t : LMonoTy} (ht : t.IsGround) :
    ∃ k, IsOfTy f k fieldIdTy ∧ ∀ bs, apiEval f bs (fieldIdT t (fieldConst r t)) = some k := by
  obtain ⟨c, hc, hce⟩ := apiEval_op (f := f) (n := s!"{r.owner}.{r.field}") (fieldTy_ground ht)
  obtain ⟨k, hke, hk⟩ := apiCall_typed (f := f) (bs := []) (n := "Field.id")
    (.cons ⟨c, hce _, hc⟩ .nil) fieldIdTy_ground
  exact ⟨k, hk, fun _ => closed_to rfl _ hke⟩

/-- An allocation keeps the allocated references. -/
theorem allocGrows_newObj (hm : HeapApiModel Γ f) {h v r h' : SemValue} {ty : TypeName}
    (hn : NewObj f h ty v r h') : AllocGrows f h h' := by
  obtain ⟨-, hfresh, halloc, -, -, hgrows, -⟩ := hn
  exact (hm.grows h h' (allocated_typed hfresh).1 (allocated_typed halloc).1).1 hgrows

/-- An allocation changes no field: a field of a reference reads after it what it read
before. -/
theorem read_newObj (hm : HeapApiModel Γ f) {h v p h' o w : SemValue} {ty : TypeName}
    (hn : NewObj f h ty v p h') {r : FieldRef} {d : FieldDecl} (hd : Γ.findField? r = some d)
    (ho : IsOfTy f o refTy)
    (hr : apiEval f [("$h", h'), ("$o", o)]
      (readT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d))) =
      some w) :
    apiEval f [("$h", h), ("$o", o)]
      (readT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d))) =
      some w := by
  obtain ⟨-, hfresh, halloc, -, -, -, hmod⟩ := hn

  have ht := apiCall_res_ground hr rfl
  obtain ⟨L, hL, hLe⟩ := apiEval_op (f := f) (n := "Locs.none") locsTy_ground
  obtain ⟨k, hk, hke⟩ := fieldId_eval (f := f) r ht
  have hmod' : apiHolds f [("$h", h), ("$h'", h'), ("$L", L)]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'") (apiVar "$L")) :=
    apiCall_of hmod (by grounds) rfl
      (.cons (var_to rfl) (.cons (var_to rfl) (.cons (to_var (hLe _) rfl) .nil)))
  have hmem : apiFails f [("$L", L), ("$o", o)] (locsMemT (apiVar "$L") (apiVar "$o")
      (fieldIdT (fieldMonoTy Γ d) (fieldConst r (fieldMonoTy Γ d)))) :=
    apiCall_of (hm.memNone o k ho hk) (by grounds) rfl
      (.cons (to_var (hLe _) rfl) (.cons (var_to rfl) (.cons (var_from (hke _) rfl) .nil)))
  exact (hm.frame r d (findField?_mem hd) h h' L o (allocated_typed hfresh).1
    (allocated_typed halloc).1 hL ho hmod' hmem).symm.trans hr

/-- A field write keeps the allocated references. -/
theorem allocGrows_write (hm : HeapApiModel Γ f) {h v w h' : SemValue} {r : FieldRef}
    {d : FieldDecl} (hd : Γ.findField? r = some d) (hh : IsOfTy f h heapTy)
    (hv : IsOfTy f v refTy) (hw : IsOfTy f w (fieldMonoTy Γ d))
    (hwr : apiEval f [("$h", h), ("$o", v), ("$w", w)]
      (writeT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d))
        (apiVar "$w")) = some h') :
    AllocGrows f h h' := fun p hp ha =>
  (hm.writeKeepsAllocated r d (findField?_mem hd) h v w h' p hh hv hw hp hwr).trans ha

/-- A field write leaves every other location as it was: after writing `w` at the field `r` of
`v`, the field `r'` of `o'` reads what it read before, when `r'` is not `r` or `o'` is not `v`. -/
theorem read_write_other (hm : HeapApiModel Γ f) {h v w h' o' : SemValue} {r r' : FieldRef}
    {d d' : FieldDecl} (hrd : (r, d) ∈ programFields Γ) (hrd' : (r', d') ∈ programFields Γ)
    (hh : IsOfTy f h heapTy) (hv : IsOfTy f v refTy) (hw : IsOfTy f w (fieldMonoTy Γ d))
    (ho' : IsOfTy f o' refTy) (ht' : (fieldMonoTy Γ d').IsGround)
    (hwr : apiEval f [("$h", h), ("$o", v), ("$w", w)]
      (writeT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d))
        (apiVar "$w")) = some h')
    (hne : r' ≠ r ∨ o' ≠ v) :
    apiEval f [("$h", h'), ("$o", o')]
        (readT (fieldMonoTy Γ d') (apiVar "$h") (apiVar "$o") (fieldConst r' (fieldMonoTy Γ d'))) =
      apiEval f [("$h", h), ("$o", o')]
        (readT (fieldMonoTy Γ d') (apiVar "$h") (apiVar "$o")
          (fieldConst r' (fieldMonoTy Γ d'))) := by
  have ht := isGround_of_isOfTy hw
  have hh' := (apiCall_inv hwr (by grounds) rfl).2
  have hmod := hm.writeOnlyModifies r d hrd h v w h' hh hv hw hwr
  obtain ⟨-, -, L, hLe, hL⟩ := rel₂_three (apiCall_inv hmod (by grounds) rfl).1
  have hmod' : apiHolds f [("$h", h), ("$h'", h'), ("$L", L)]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'") (apiVar "$L")) :=
    apiCall_of hmod (by grounds) rfl
      (.cons (var_to rfl) (.cons (var_to rfl) (.cons (to_var hLe rfl) .nil)))
  obtain ⟨j, hj, hje⟩ := fieldId_eval (f := f) r ht
  obtain ⟨k', hk', hke'⟩ := fieldId_eval (f := f) r' ht'
  obtain ⟨b, hbe, hb⟩ := apiCall_typed (f := f) (bs := [("$L", L), ("$o", o')])
    (n := "Locs.mem") (es := [apiVar "$L", apiVar "$o",
      fieldIdT (fieldMonoTy Γ d') (fieldConst r' (fieldMonoTy Γ d'))])
    (.cons ⟨L, apiEval_var.2 ⟨rfl, hL.1⟩, hL⟩
      (.cons ⟨o', apiEval_var.2 ⟨rfl, ho'.1⟩, ho'⟩ (.cons ⟨k', hke' _, hk'⟩ .nil))) bool_ground
  refine (holds_or_fails hbe hb).elim (fun hmem => ?_)
    (hm.frame r' d' hrd' h h' L o' hh hh' hL ho' hmod')
  have hat : apiEval f [("$p", v), ("$j", j), ("$o", o'), ("$k", k')]
      (locsAtT (apiVar "$p") (apiVar "$j")) = some L :=
    apiCall_of hLe (by grounds) rfl (.cons (var_to rfl) (.cons (to_var (hje _) rfl) .nil))
  have hmem4 : apiHolds f [("$p", v), ("$j", j), ("$o", o'), ("$k", k')]
      (locsMemT (locsAtT (apiVar "$p") (apiVar "$j")) (apiVar "$o") (apiVar "$k")) :=
    apiCall_of hmem (by grounds) rfl
      (.cons (var_from hat rfl) (.cons (var_to rfl) (.cons (to_var (hke' _) rfl) .nil)))
  obtain ⟨heo, hek⟩ := (hm.memAt v j o' k' hv hj ho' hk').1 hmem4
  obtain rfl := eq_of_holds rfl rfl heo
  obtain rfl := eq_of_holds rfl rfl hek
  refine hne.elim (fun hrr => absurd (LExpr.denoteEval_eq_true (hke' []) (hje []))
    (not_holds_of_fails (hm.fieldIdsDistinct r' d' hrd' r d hrd hrr))) fun hov => absurd rfl hov

/-- The identity of the element at the index bound to `x`, at a ground type, evaluates, under
all bindings of `x` to the index, to one value. -/
private theorem elemId_eval {t : LMonoTy} (ht : t.IsGround) (x : String) {i : SemValue}
    (hi : IsOfTy f i .int) :
    ∃ k, IsOfTy f k fieldIdTy ∧ ∀ bs : List (String × SemValue), bs.lookup x = some i →
      apiEval f bs (elemIdT t (apiVar x)) = some k := by
  obtain ⟨e, hee, he⟩ := apiCall_typed (f := f) (bs := [(x, i)]) (n := "Array.elem")
    (es := [apiVar x]) (.cons ⟨i, apiEval_var.2 ⟨by simp, hi.1⟩, hi⟩ .nil) (fieldTy_ground ht)
  obtain ⟨k, hke, hk⟩ := apiCall_typed (f := f) (bs := [(x, i)]) (n := "Field.id")
    (.cons ⟨e, hee, he⟩ .nil) fieldIdTy_ground
  exact ⟨k, hk, fun bs hb => apiCall_of hke (by grounds) rfl (.cons (fun w hw =>
    apiCall_of hw (by grounds) rfl (.cons (var_to (by simp [hb])) .nil)) .nil)⟩

/-- The identity of an element evaluates to the same value under another binding of its index
variable to the same index. -/
private theorem elemId_rename {t : LMonoTy} {x y : String} {bs bs' : List (String × SemValue)}
    (h : bs'.lookup y = bs.lookup x) {k : SemValue}
    (he : apiEval f bs (elemIdT t (apiVar x)) = some k) (ht : t.IsGround) :
    apiEval f bs' (elemIdT t (apiVar y)) = some k :=
  apiCall_of he (by grounds) rfl
    (.cons (fun _ hw => apiCall_of hw (by grounds) rfl (.cons (var_to h) .nil)) .nil)

/-- A read binds a heap and a reference. -/
theorem read_typed {h o w : SemValue} {bs : List (String × SemValue)} {t : LMonoTy}
    {fld : Expr}
    (hr : apiEval f (("$h", h) :: ("$o", o) :: bs) (readT t (apiVar "$h") (apiVar "$o") fld) =
      some w) :
    IsOfTy f h heapTy ∧ IsOfTy f o refTy ∧ IsOfTy f w t := by
  have ht := apiCall_res_ground hr rfl
  obtain ⟨hargs, hw⟩ := apiCall_inv hr (by grounds) rfl
  obtain ⟨⟨_, hh, th⟩, ⟨_, ho, tho⟩, -⟩ := rel₂_three hargs
  exact ⟨var_val rfl hh ▸ th, var_val rfl ho ▸ tho, hw⟩

/-- A write of a value of a ground type binds a heap and a reference. -/
theorem write_typed {h o h' : SemValue} {bs : List (String × SemValue)} {t : LMonoTy}
    {fld v : Expr} (ht : t.IsGround)
    (hr : apiEval f (("$h", h) :: ("$o", o) :: bs) (writeT t (apiVar "$h") (apiVar "$o") fld v) =
      some h') :
    IsOfTy f h heapTy ∧ IsOfTy f o refTy ∧ IsOfTy f h' heapTy := by
  obtain ⟨hargs, hh'⟩ := apiCall_inv hr (by grounds) rfl
  cases hargs with | cons h1 hargs => cases hargs with | cons h2 _ =>
  obtain ⟨_, hh, th⟩ := h1
  obtain ⟨_, ho, tho⟩ := h2
  exact ⟨var_val rfl hh ▸ th, var_val rfl ho ▸ tho, hh'⟩

/-- The erased element type of an array type of `Γ` is one of `elemTys Γ`. -/
theorem mem_elemTys {t : LMonoTy} (h : arrayTy t ∈ arrayTys Γ) : eraseMono Γ t ∈ elemTys Γ :=
  List.mem_filterMap.2 ⟨_, h, rfl⟩

/-- An allocation changes no element: an element of a reference reads after it what it read
before. -/
theorem readElem_newObj (hm : HeapApiModel Γ f) {h v p h' o i w : SemValue} {ty : TypeName}
    (hn : NewObj f h ty v p h') {t : LMonoTy} (ht : t ∈ elemTys Γ) (ho : IsOfTy f o refTy)
    (hi : IsOfTy f i .int)
    (hr : apiEval f [("$h", h'), ("$o", o), ("$i", i)] (elemReadT t) = some w) :
    apiEval f [("$h", h), ("$o", o), ("$i", i)] (elemReadT t) = some w := by
  obtain ⟨-, hfresh, halloc, -, -, -, hmod⟩ := hn
  have htg := apiCall_res_ground hr rfl
  obtain ⟨L, hL, hLe⟩ := apiEval_op (f := f) (n := "Locs.none") locsTy_ground
  obtain ⟨k, hk, hke⟩ := elemId_eval (f := f) htg "$i" hi
  have hmod' : apiHolds f [("$h", h), ("$h'", h'), ("$L", L)]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'") (apiVar "$L")) :=
    apiCall_of hmod (by grounds) rfl
      (.cons (var_to rfl) (.cons (var_to rfl) (.cons (to_var (hLe _) rfl) .nil)))
  have hmem : apiFails f [("$L", L), ("$o", o), ("$i", i)]
      (locsMemT (apiVar "$L") (apiVar "$o") (elemIdT t (apiVar "$i"))) :=
    apiCall_of (hm.memNone o k ho hk) (by grounds) rfl
      (.cons (to_var (hLe _) rfl) (.cons (var_to rfl) (.cons (var_from (hke _ rfl) rfl) .nil)))
  exact (hm.elemFrame t ht h h' L o i (allocated_typed hfresh).1 (allocated_typed halloc).1 hL
    ho hi hmod' hmem).symm.trans hr

/-- An allocation keeps a heap closed. -/
theorem heapClosed_newObj (hm : HeapApiModel Γ f) {h v r h' : SemValue} {ty : TypeName}
    (hn : NewObj f h ty v r h') (hc : HeapClosed Γ f h) : HeapClosed Γ f h' :=
  have hg := allocGrows_newObj hm hn
  ⟨fun r d hd o w ho hr => (hc.1 r d hd o w ho (read_newObj hm hn hd ho hr)).mono hg,
    fun t ht o i w ho hi hr => (hc.2 t ht o i w ho hi (readElem_newObj hm hn ht ho hi hr)).mono hg⟩

/-- An allocation of an array keeps the allocated references. -/
theorem allocGrows_newArr (hm : HeapApiModel Γ f) {h v r h' n : SemValue}
    {t : LMonoTy} (hn : NewArr f h t n v r h') : AllocGrows f h h' := by
  obtain ⟨-, hfresh, halloc, -, -, hgrows, -⟩ := hn
  exact (hm.grows h h' (allocated_typed hfresh).1 (allocated_typed halloc).1).1 hgrows

/-- The heap after an allocation of an array is closed. -/
theorem heapClosed_newArr (hm : HeapApiModel Γ f) {h v r h' n : SemValue}
    {t : LMonoTy} (hn : NewArr f h t n v r h') : HeapClosed Γ f h' :=
  (hm.closed h' (allocated_typed hn.2.2.1).1).1 hn.2.2.2.2.2.2.2.2

/-- A field write of a safe reference keeps a heap closed: the written field reads the written
value, and every other field and every element of every reference reads what it read before. -/
theorem heapClosed_write (hm : HeapApiModel Γ f) {h v w h' : SemValue} {r : FieldRef}
    {d : FieldDecl} (hd : Γ.findField? r = some d) (hh : IsOfTy f h heapTy)
    (hv : IsOfTy f v refTy) (hw : IsOfTy f w (fieldMonoTy Γ d))
    (hwr : apiEval f [("$h", h), ("$o", v), ("$w", w)]
      (writeT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d))
        (apiVar "$w")) = some h')
    (hsw : SafeRef f h w) (hc : HeapClosed Γ f h) : HeapClosed Γ f h' := by
  have hrd := findField?_mem hd
  have hgr := allocGrows_write hm hd hh hv hw hwr
  refine ⟨fun r' d' hd' o' w' ho' hr' => ?_, fun t' ht' o' i' w' ho' hi' hr' => ?_⟩
  · by_cases hrr : r' = r ∧ o' = v
    · obtain ⟨rfl, rfl⟩ := hrr
      obtain rfl : d' = d := Option.some.inj (hd'.symm.trans hd)
      obtain rfl :=
        Option.some.inj ((hm.readWriteSame r' d' hrd h o' w h' hh hv hw hwr).symm.trans hr')
      exact hsw.mono hgr
    · have hne : r' ≠ r ∨ o' ≠ v :=
        (Classical.em (r' = r)).elim (fun e => .inr (hrr ⟨e, ·⟩)) .inl
      have hfr := read_write_other hm hrd (findField?_mem hd') hh hv hw ho'
        (apiCall_res_ground hr' rfl) hwr hne
      exact (hc.1 r' d' hd' o' w' ho' (hfr.symm.trans hr')).mono hgr
  have ht := isGround_of_isOfTy hw
  have hh' := (apiCall_inv hwr (by grounds) rfl).2
  have hmod := hm.writeOnlyModifies r d hrd h v w h' hh hv hw hwr
  obtain ⟨-, -, L, hLe, hL⟩ := rel₂_three (apiCall_inv hmod (by grounds) rfl).1
  have hmod' : apiHolds f [("$h", h), ("$h'", h'), ("$L", L)]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'") (apiVar "$L")) :=
    apiCall_of hmod (by grounds) rfl
      (.cons (var_to rfl) (.cons (var_to rfl) (.cons (to_var hLe rfl) .nil)))
  obtain ⟨j, hj, hje⟩ := fieldId_eval (f := f) r ht
  have hat : ∀ o' k', apiEval f [("$p", v), ("$j", j), ("$o", o'), ("$k", k')]
      (locsAtT (apiVar "$p") (apiVar "$j")) = some L := fun _ _ =>
    apiCall_of hLe (by grounds) rfl (.cons (var_to rfl) (.cons (to_var (hje _) rfl) .nil))
  have ht'g := apiCall_res_ground hr' rfl
  obtain ⟨k', hk', hke'⟩ := elemId_eval (f := f) ht'g "$i" hi'
  obtain ⟨b, hbe, hb⟩ := apiCall_typed (f := f) (bs := [("$L", L), ("$o", o'), ("$i", i')])
    (n := "Locs.mem") (es := [apiVar "$L", apiVar "$o", elemIdT t' (apiVar "$i")])
    (.cons ⟨L, apiEval_var.2 ⟨rfl, hL.1⟩, hL⟩
      (.cons ⟨o', apiEval_var.2 ⟨rfl, ho'.1⟩, ho'⟩ (.cons ⟨k', hke' _ rfl, hk'⟩ .nil)))
    bool_ground
  rcases holds_or_fails hbe hb with hmem | hmem
  · have hmem4 : apiHolds f [("$p", v), ("$j", j), ("$o", o'), ("$k", k')]
        (locsMemT (locsAtT (apiVar "$p") (apiVar "$j")) (apiVar "$o") (apiVar "$k")) :=
      apiCall_of hmem (by grounds) rfl
        (.cons (var_from (hat o' k') rfl) (.cons (var_to rfl)
          (.cons (to_var (hke' _ rfl) rfl) .nil)))
    obtain ⟨-, hek⟩ := (hm.memAt v j o' k' hv hj ho' hk').1 hmem4
    obtain rfl := eq_of_holds rfl rfl hek
    exact absurd (LExpr.denoteEval_eq_true (hke' [("$i", i')] rfl) (hje [("$i", i')]))
      (not_holds_of_fails (hm.elemFieldIdsDistinct t' ht' r d hrd i' hi'))
  · exact (hc.2 t' ht' o' i' w' ho' hi' ((hm.elemFrame t' ht' h h' L o' i' hh hh' hL ho' hi'
      hmod' hmem).symm.trans hr')).mono hgr

/-- An element write keeps the allocated references. -/
theorem allocGrows_writeElem (hm : HeapApiModel Γ f) {h a i w h' : SemValue} {t : LMonoTy}
    (ht : t ∈ elemTys Γ) (hh : IsOfTy f h heapTy) (ha : IsOfTy f a refTy) (hi : IsOfTy f i .int)
    (hw : IsOfTy f w t)
    (hwr : apiEval f [("$h", h), ("$o", a), ("$i", i), ("$w", w)] (elemWriteT t) = some h') :
    AllocGrows f h h' := fun p hp hal =>
  (hm.elemWriteKeepsAllocated t ht h a i w h' p hh ha hi hw hp hwr).trans hal

/-- An element write of a safe reference keeps a heap closed: the written element reads the
written value, and every field and every other element of every reference reads what it read
before. -/
theorem heapClosed_writeElem (hm : HeapApiModel Γ f) {h a i w h' : SemValue} {t : LMonoTy}
    (ht : t ∈ elemTys Γ) (hh : IsOfTy f h heapTy) (ha : IsOfTy f a refTy) (hi : IsOfTy f i .int)
    (hw : IsOfTy f w t)
    (hwr : apiEval f [("$h", h), ("$o", a), ("$i", i), ("$w", w)] (elemWriteT t) = some h')
    (hsw : SafeRef f h w) (hc : HeapClosed Γ f h) : HeapClosed Γ f h' := by
  have htg := isGround_of_isOfTy hw
  have hgr := allocGrows_writeElem hm ht hh ha hi hw hwr
  have hh' := (apiCall_inv hwr (by grounds) rfl).2
  have hmod := hm.elemWriteOnlyModifies t ht h a i w h' hh ha hi hw hwr
  obtain ⟨-, -, L, hLe, hL⟩ := rel₂_three (apiCall_inv hmod (by grounds) rfl).1
  have hmod' : apiHolds f [("$h", h), ("$h'", h'), ("$L", L)]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'") (apiVar "$L")) :=
    apiCall_of hmod (by grounds) rfl
      (.cons (var_to rfl) (.cons (var_to rfl) (.cons (to_var hLe rfl) .nil)))
  obtain ⟨j, hj, hje⟩ := elemId_eval (f := f) htg "$i" hi
  have hat : ∀ o' k', apiEval f [("$p", a), ("$j", j), ("$o", o'), ("$k", k')]
      (locsAtT (apiVar "$p") (apiVar "$j")) = some L := fun _ _ =>
    apiCall_of hLe (by grounds) rfl (.cons (var_to rfl) (.cons (to_var (hje _ rfl) rfl) .nil))
  refine ⟨fun r' d' hd' o' w' ho' hr' => ?_, fun t' ht' o' i' w' ho' hi' hr' => ?_⟩
  · have ht' := apiCall_res_ground hr' rfl
    obtain ⟨k', hk', hke'⟩ := fieldId_eval (f := f) r' ht'
    obtain ⟨b, hbe, hb⟩ := apiCall_typed (f := f) (bs := [("$L", L), ("$o", o')])
      (n := "Locs.mem") (es := [apiVar "$L", apiVar "$o",
        fieldIdT (fieldMonoTy Γ d') (fieldConst r' (fieldMonoTy Γ d'))])
      (.cons ⟨L, apiEval_var.2 ⟨rfl, hL.1⟩, hL⟩
        (.cons ⟨o', apiEval_var.2 ⟨rfl, ho'.1⟩, ho'⟩ (.cons ⟨k', hke' _, hk'⟩ .nil))) bool_ground
    rcases holds_or_fails hbe hb with hmem | hmem
    · have hmem4 : apiHolds f [("$p", a), ("$j", j), ("$o", o'), ("$k", k')]
          (locsMemT (locsAtT (apiVar "$p") (apiVar "$j")) (apiVar "$o") (apiVar "$k")) :=
        apiCall_of hmem (by grounds) rfl
          (.cons (var_from (hat o' k') rfl) (.cons (var_to rfl) (.cons (to_var (hke' _) rfl) .nil)))
      obtain ⟨-, hek⟩ := (hm.memAt a j o' k' ha hj ho' hk').1 hmem4
      obtain rfl := eq_of_holds rfl rfl hek
      exact absurd (LExpr.denoteEval_eq_true (hje [("$i", i)] rfl) (hke' [("$i", i)]))
        (not_holds_of_fails (hm.elemFieldIdsDistinct t ht r' d' (findField?_mem hd') i hi))
    · have hfr := hm.frame r' d' (findField?_mem hd') h h' L o' hh hh' hL ho' hmod' hmem
      exact (hc.1 r' d' hd' o' w' ho' (hfr.symm.trans hr')).mono hgr
  · have ht'g := apiCall_res_ground hr' rfl
    obtain ⟨k', hk', hke'⟩ := elemId_eval (f := f) ht'g "$i" hi'
    obtain ⟨b, hbe, hb⟩ := apiCall_typed (f := f) (bs := [("$L", L), ("$o", o'), ("$i", i')])
      (n := "Locs.mem") (es := [apiVar "$L", apiVar "$o", elemIdT t' (apiVar "$i")])
      (.cons ⟨L, apiEval_var.2 ⟨rfl, hL.1⟩, hL⟩
        (.cons ⟨o', apiEval_var.2 ⟨rfl, ho'.1⟩, ho'⟩ (.cons ⟨k', hke' _ rfl, hk'⟩ .nil)))
      bool_ground
    rcases holds_or_fails hbe hb with hmem | hmem
    · have hmem4 : apiHolds f [("$p", a), ("$j", j), ("$o", o'), ("$k", k')]
          (locsMemT (locsAtT (apiVar "$p") (apiVar "$j")) (apiVar "$o") (apiVar "$k")) :=
        apiCall_of hmem (by grounds) rfl
          (.cons (var_from (hat o' k') rfl) (.cons (var_to rfl)
            (.cons (to_var (hke' _ rfl) rfl) .nil)))
      obtain ⟨heo, hek⟩ := (hm.memAt a j o' k' ha hj ho' hk').1 hmem4
      have hoa : o' = a := eq_of_holds rfl rfl heo
      have hkj : k' = j := eq_of_holds rfl rfl hek
      by_cases hti : t' = t ∧ i' = i
      · obtain ⟨htt, hii⟩ := hti
        subst htt hii hoa
        obtain rfl := Option.some.inj
          ((hm.elemReadWriteSame _ ht h _ _ w h' hh ha hi hw hwr).symm.trans hr')
        exact hsw.mono hgr
      · refine absurd (LExpr.denoteEval_eq_true (hje [("$i", i), ("$j", i')] rfl)
          (elemId_rename (x := "$i") (y := "$j") (bs := [("$i", i')])
            (bs' := [("$i", i), ("$j", i')]) rfl (hkj ▸ hke' [("$i", i')] rfl) ht'g))
          (not_holds_of_fails (hm.elemIdsDistinct t ht t' ht' i i' hi hi' ?_))
        exact Classical.byContradiction fun hne => hti
          ⟨(Classical.not_not.1 (not_or.1 hne).1).symm, (Classical.not_not.1 (not_or.1 hne).2).symm⟩
    · exact (hc.2 t' ht' o' i' w' ho' hi' ((hm.elemFrame t' ht' h h' L o' i' hh hh' hL ho' hi'
        hmod' hmem).symm.trans hr')).mono hgr

/-- The writes of a `new` keep a closed heap closed and keep the allocated references: each
writes a value that is safe in the heap `h` before the allocation, which the heap after the
allocation keeps. -/
theorem newWrites_safe (hm : HeapApiModel Γ f) {σ : Store} {h o : SemValue}
    {inits : List (FieldRef × Expr)} (ho : IsOfTy f o refTy) :
    ∀ {fs : List (FieldRef × FieldDecl)} {h₁ h' : SemValue}, IsOfTy f h₁ heapTy →
      AllocGrows f h h₁ → HeapClosed Γ f h₁ → NewWrites Γ f σ h o inits fs h₁ h' →
      HeapClosed Γ f h' ∧ AllocGrows f h₁ h'
  | [], _, _, _, _, hc, hw => by cases hw; exact ⟨hc, fun _ _ ha => ha⟩
  | (r, d) :: fs, h₁, h', hh, hg, hc, ⟨_, w, h₂, hd, _, _, hsw, hw, hwr, hrest⟩ => by
    have ht := isGround_of_isOfTy hw
    have hg₂ := allocGrows_write hm hd hh ho hw hwr
    obtain ⟨hc', hg'⟩ := newWrites_safe hm ho (apiCall_inv hwr (by grounds) rfl).2
      (fun p hp ha => hg₂ p hp (hg p hp ha)) (heapClosed_write hm hd hh ho hw hwr (hsw.mono hg) hc)
      hrest
    exact ⟨hc', fun p hp ha => hg' p hp (hg₂ p hp ha)⟩

end Heap

/-! ## Stores of safe references -/

section Store

variable {f : Fac} {h : SemValue}

/-- The values read from a store of safe references are safe references. -/
theorem StoreSafe.readValues {σ : Store} {xs vs} (hs : StoreSafe f h σ)
    (hr : ReadValues f σ xs vs) : ∀ v ∈ vs, SafeRef f h v := by
  induction hr with
  | read_none => nofun
  | read_some hx _ _ ih =>
    exact fun v hv => (List.mem_cons.1 hv).elim (· ▸ hs _ _ hx) (ih v)

/-- Binding a safe reference keeps a store of safe references. -/
theorem StoreSafe.update {σ : Store} {x v} (hs : StoreSafe f h σ) (hv : SafeRef f h v) :
    StoreSafe f h (σ.update x v) := fun y u hy => by
  simp only [SemanticStore.update] at hy
  split at hy
  · exact Option.some.inj hy ▸ hv
  · exact hs y u hy

/-- The values an initialization binds differently are the initialized value. -/
theorem safe_writes_initState {σ σ' : Store} {x v} (hi : InitState Core.Expression σ x v σ')
    (hv : SafeRef f h v) : ∀ y u, σ' y = some u → σ y ≠ some u → SafeRef f h u := by
  obtain ⟨-, hx, hy⟩ := hi
  intro y u hu hne
  by_cases hxy : x = y
  · subst hxy
    exact Option.some.inj (hx.symm.trans hu) ▸ hv
  · exact absurd ((hy y hxy).symm.trans hu) hne

/-- The values an update binds differently are the updated value. -/
theorem safe_writes_updateState {σ σ' : Store} {x v} (hi : UpdateState Core.Expression σ x v σ')
    (hv : SafeRef f h v) : ∀ y u, σ' y = some u → σ y ≠ some u → SafeRef f h u := by
  obtain ⟨-, hx, hy⟩ := hi
  intro y u hu hne
  by_cases hxy : x = y
  · subst hxy
    exact Option.some.inj (hx.symm.trans hu) ▸ hv
  · exact absurd ((hy y hxy).symm.trans hu) hne

/-- The values a point update binds differently are the bound value. -/
theorem safe_writes_update {σ : Store} {x v} (hv : SafeRef f h v) :
    ∀ y u, σ.update x v y = some u → σ y ≠ some u → SafeRef f h u := fun y u hu hne => by
  simp only [SemanticStore.update] at hu
  split at hu
  · exact Option.some.inj hu ▸ hv
  · exact absurd hu hne

/-- The empty store holds only safe references. -/
theorem storeSafe_empty : StoreSafe f h emptyStore := fun _ _ h => nomatch h

/-- A value of a class type whose reference is allocated is safe. -/
theorem safeRef_of_refOf {v r : SemValue} (hr : RefOf f v r)
    (ha : apiHolds f [("$h", h), ("$o", r)] (allocatedT (apiVar "$h") (apiVar "$o"))) :
    SafeRef f h v := by
  rcases hr with hr | ⟨hv, rfl⟩
  · exact safeRef_of_compositeRef hr ha
  · exact safeRef_of_ref hv (.inr ha)

/-- Every value the store `σ` binds is safe in the heap `h` or an object (`WriteSafe`). -/
@[expose] def StoreSafeComposite (f : Fac) (h : SemValue) (σ : Store) : Prop :=
  ∀ x v, σ x = some v → WriteSafe f h v

/-- A store of safe references binds values that are safe or objects. -/
theorem StoreSafe.composite {σ : Store} (hs : StoreSafe f h σ) : StoreSafeComposite f h σ :=
  fun x v hx => .inl (hs x v hx)

/-- A value of type `Ref` that is safe or an object is safe. -/
theorem WriteSafe.ref {v : SemValue} (hs : WriteSafe f h v) (hv : IsOfTy f v refTy) :
    SafeRef f h v :=
  hs.elim id fun ho => absurd (isOfTy_unique hv ho) (by decide)

/-- A store of safe values or objects stays one in a heap that keeps the allocated
references. -/
theorem StoreSafeComposite.mono {h' : SemValue} {σ : Store} (hg : AllocGrows f h h')
    (hs : StoreSafeComposite f h σ) : StoreSafeComposite f h' σ :=
  fun x v hx => (hs x v hx).imp_left (·.mono hg)

/-- An update by a safe value or an object keeps a store of safe values or objects. -/
private theorem StoreSafeComposite.updateState {σ σ' : Store} {x v}
    (hs : StoreSafeComposite f h σ) (hu : UpdateState Core.Expression σ x v σ')
    (hv : WriteSafe f h v) : StoreSafeComposite f h σ' := by
  obtain ⟨-, hx, hy⟩ := hu
  intro y u hyu
  by_cases hxy : x = y
  · subst hxy
    exact Option.some.inj (hx.symm.trans hyu) ▸ hv
  · exact hs y u ((hy y hxy).symm.trans hyu)

/-- An update by safe values or objects keeps a store of safe values or objects. -/
private theorem StoreSafeComposite.updateStates {σ σ' : Store} {xs vs}
    (hs : StoreSafeComposite f h σ) (hu : UpdateStates σ xs vs σ')
    (hv : ∀ v ∈ vs, WriteSafe f h v) : StoreSafeComposite f h σ' := by
  induction hu with
  | update_none => exact hs
  | update_some h1 _ ih =>
    exact ih (hs.updateState h1 (hv _ (List.mem_cons_self ..)))
      fun v hv' => hv v (List.mem_cons_of_mem _ hv')

/-- The values read from a store of safe values or objects are safe values or objects. -/
private theorem StoreSafeComposite.readValues {σ : Store} {xs vs} (hs : StoreSafeComposite f h σ)
    (hr : ReadValues f σ xs vs) : ∀ v ∈ vs, WriteSafe f h v := by
  induction hr with
  | read_none => nofun
  | read_some hx _ _ ih =>
    exact fun v hv => (List.mem_cons.1 hv).elim (· ▸ hs _ _ hx) (ih v)

/-- Copying the globals back from a store of safe values or objects keeps a store of safe values
or objects. -/
private theorem StoreSafeComposite.globalsBack {Γ : UnorderedProgram} {p : Procedure}
    {σ σE σ' : Store} (hs : StoreSafeComposite f h σ) (hE : StoreSafeComposite f h σE)
    (hg : GlobalsBack Γ f p σ σE σ') : StoreSafeComposite f h σ' :=
  have ⟨_, hr, hu⟩ := hg
  hs.updateStates hu (hE.readValues hr)

/-- Binding a safe value or an object keeps a store of safe values or objects. -/
private theorem StoreSafeComposite.update {σ : Store} {x v} (hs : StoreSafeComposite f h σ)
    (hv : WriteSafe f h v) : StoreSafeComposite f h (σ.update x v) := fun y u hy => by
  simp only [SemanticStore.update] at hy
  split at hy
  · exact Option.some.inj hy ▸ hv
  · exact hs y u hy

end Store

/-! ## The invariant -/

section Invariant

variable {Γ : UnorderedProgram} {f : Fac}

/-- The state `s` has the factory `f`, a store of safe values or objects in its heap
(`StoreSafeComposite`), and a closed heap. -/
@[expose] def CState.Safe (Γ : UnorderedProgram) (f : Fac) (s : CState) : Prop :=
  s.env.factory = f ∧ StoreSafeComposite f s.heap s.env.store ∧ HeapClosed Γ f s.heap

/-- The state of the configuration `c` is safe (`CState.Safe`), and so is the exception of a
`raised` configuration. -/
@[expose] def CConfig.Safe (Γ : UnorderedProgram) (f : Fac) : CConfig → Prop
  | .atBlock _ _ s | .inBlock _ _ _ _ s | .returned s => s.Safe Γ f
  | .raised s v => s.Safe Γ f ∧ SafeRef f s.heap v

/-- The body configuration of a running procedure is safe (`CConfig.Safe`); the environment
of a procedure that returned has the factory `f` and a store of safe values or objects
(`StoreSafeComposite`) in a closed heap. -/
@[expose] def ProcConfig.Safe (Γ : UnorderedProgram) (f : Fac) : ProcConfig → Prop
  | .running _ _ _ _ c => c.Safe Γ f
  | .done ρ => ρ.factory = f ∧ ∃ h, StoreSafeComposite f h ρ.store ∧ HeapClosed Γ f h

/-- The heap of a configuration. -/
private def CConfig.heap : CConfig → SemValue
  | .atBlock _ _ s | .inBlock _ _ _ _ s | .returned s | .raised s _ => s.heap

/-- The heap of `c'` keeps the references allocated in the heap of `c`. -/
private def CConfig.Grows (f : Fac) (c c' : CConfig) : Prop :=
  AllocGrows f c.heap c'.heap

/-- The exception recorded in a state, if any, is a safe reference in `h`. -/
private def OutSafe (f : Fac) (h : SemValue) : Option SemValue → Prop
  | none => True
  | some v => SafeRef f h v

/-- No exception is a safe exception. -/
private theorem OutSafe.of_none {h : SemValue} {o : Option SemValue} (hn : o = none) :
    OutSafe f h o := hn ▸ trivial

/-- The result of a body run from a state whose heap is `h₀` is safe and keeps the references
allocated in `h₀`. -/
private def ResultSafe (Γ : UnorderedProgram) (f : Fac) (h₀ : SemValue) : RunResult → Prop
  | .returned s => s.Safe Γ f ∧ AllocGrows f h₀ s.heap
  | .raised s v => s.Safe Γ f ∧ SafeRef f s.heap v ∧ AllocGrows f h₀ s.heap

/-- A heap keeps its own allocated references. -/
private theorem AllocGrows.refl {h : SemValue} : AllocGrows f h h := fun _ _ ha => ha

/-- Keeping the allocated references composes. -/
private theorem AllocGrows.trans {h h' h'' : SemValue} (g : AllocGrows f h h')
    (g' : AllocGrows f h' h'') : AllocGrows f h h'' := fun o ho ha => g' o ho (g o ho ha)

/-- Two configurations, the heap of the second keeping the references allocated in the heap of
the first. -/
private theorem CConfig.Grows.of {c c' : CConfig} {h h' : SemValue} (g : AllocGrows f h h')
    (hc : c.heap = h) (hc' : c'.heap = h') : CConfig.Grows f c c' := by
  subst hc hc'; exact g

/-- A configuration keeps its own allocated references. -/
private theorem CConfig.Grows.refl {c : CConfig} : CConfig.Grows f c c := AllocGrows.refl

/-- Keeping the allocated references composes along configurations. -/
private theorem CConfig.Grows.trans {c c₁ c' : CConfig} (g : CConfig.Grows f c c₁)
    (g' : CConfig.Grows f c₁ c') : CConfig.Grows f c c' :=
  AllocGrows.trans g g'

/-- Every configuration a run of the relation reaches from a safe configuration is safe, and
its heap keeps the references allocated in the heap of the start: by induction over the
mutually inductive command, call and body relations, each command keeps the state safe and the
allocated references, from a configuration that records no exception (`CConfig.NoExn`), which
every configuration it reaches records neither (`ReflTransTrace.noExn_of_stepCortex`). -/
private theorem trace_safe (hm : HeapApiModel Γ f) {c evs c'}
    (h : ReflTransTrace (StepCortex Γ (EvalIRCmd Γ)) c evs c') :
    c.Safe Γ f → c.NoExn → c'.Safe Γ f ∧ c'.NoExn ∧ CConfig.Grows f c c' := by
  intro hs hn
  refine (fun ⟨hs', hg⟩ => ⟨hs', ReflTransTrace.noExn_of_stepCortex h hn, hg⟩) (EvalIRCmd.rec_1
    (motive_1 := fun s _ s' _ _ => s.Safe Γ f → s.exn = none →
      s'.Safe Γ f ∧ AllocGrows f s.heap s'.heap ∧ OutSafe f s'.heap s'.exn)
    (motive_2 := fun s _ _ _ _ s' _ _ => s.Safe Γ f → s.exn = none →
      s'.Safe Γ f ∧ AllocGrows f s.heap s'.heap ∧ OutSafe f s'.heap s'.exn)
    (motive_3 := fun _ s₀ _ r _ => s₀.Safe Γ f → s₀.exn = none → ResultSafe Γ f s₀.heap r)
    (motive_4 := fun c _ c' _ => c.Safe Γ f → c.NoExn → c'.Safe Γ f ∧ CConfig.Grows f c c')
    (motive_5 := fun c _ c' _ => c.Safe Γ f → c.NoExn → c'.Safe Γ f ∧ CConfig.Grows f c c')
    (motive_6 := fun c _ c' _ => c.Safe Γ f → c.NoExn → c'.Safe Γ f ∧ CConfig.Grows f c c')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    h hs hn)
  · rintro s c s' evs hev hw - ⟨hf, hs, hc⟩ hn
    obtain ⟨σ', -, rfl⟩ := evalCState_iff.1 hev
    refine ⟨⟨hf, fun x v hx => ?_, hc⟩, AllocGrows.refl, .of_none hn⟩
    by_cases hold : s.env.store x = some v
    · exact hs x v hold
    · exact hf ▸ hw x v hx hold
  · exact fun _ _ hs hne => ⟨hs, AllocGrows.refl, .of_none hne⟩
  · rintro s x ty inits md cd v r h₁ h' σ' - hn hws - hu ⟨rfl, hs, hc⟩ hne
    have hg := allocGrows_newObj hm hn
    obtain ⟨hh₁, hr⟩ := allocated_typed hn.2.2.1
    obtain ⟨hc', hg'⟩ := newWrites_safe hm hr hh₁ hg (heapClosed_newObj hm hn hc) hws
    exact ⟨⟨rfl, ((hs.mono hg).mono hg').updateState hu
      (.inl <| safeRef_of_refOf hn.1 (hg' _ hr hn.2.2.1)), hc'⟩, hg.trans hg', .of_none hne⟩
  · rintro s x obj r md v o d w σ' - - ha hd hr - hu ⟨rfl, hs, hc⟩ hne
    exact ⟨⟨rfl, hs.updateState hu (.inl <| hc.1 r d hd o w (allocated_typed ha).2 hr), hc⟩,
      AllocGrows.refl, .of_none hne⟩
  · rintro s obj r rhs md o v w d h' - - ha - hsw hd hw hwr ⟨rfl, hs, hc⟩ hne
    obtain ⟨hh, hv⟩ := allocated_typed ha
    have hg := allocGrows_write hm hd hh hv hw hwr
    exact ⟨⟨rfl, hs.mono hg, heapClosed_write hm hd hh hv hw hwr hsw hc⟩, hg, .of_none hne⟩
  · rintro s x obj ty md v mty b σ' - - - - hu ⟨rfl, hs, hc⟩ hne
    exact ⟨⟨rfl, hs.updateState hu (.inl <| safeRef_ofBool _), hc⟩, AllocGrows.refl,
      .of_none hne⟩
  · rintro s x ety len md t n v r h' σ' - - - - - hn - hu ⟨rfl, hs, -⟩ hne
    have hg := allocGrows_newArr hm hn
    exact ⟨⟨rfl, (hs.mono hg).updateState hu (.inl <| safeRef_of_refOf hn.1 hn.2.2.1),
      heapClosed_newArr hm hn⟩, hg, .of_none hne⟩
  · rintro s x arr idx ety md a r i t w σ' - - - - hi - hat hr - hu ⟨rfl, hs, hc⟩ hne
    exact ⟨⟨rfl, hs.updateState hu
      (.inl <| hc.2 _ (mem_elemTys hat) r i w (read_typed hr).2.1 hi hr),
      hc⟩, AllocGrows.refl, .of_none hne⟩
  · rintro s arr idx rhs ety md a r i w t h' - - - - hi - hsw - hat hw hwr ⟨rfl, hs, hc⟩ hne
    obtain ⟨hh, ha, -⟩ := write_typed (isGround_of_isOfTy hw) hwr
    have hg := allocGrows_writeElem hm (mem_elemTys hat) hh ha hi hw hwr
    exact ⟨⟨rfl, hs.mono hg, heapClosed_writeElem hm (mem_elemTys hat) hh ha hi hw hwr hsw hc⟩,
      hg, .of_none hne⟩
  · rintro s x arr md a r n σ' - - - hr - hu ⟨rfl, hs, hc⟩ hne
    exact ⟨⟨rfl, hs.updateState hu (.inl <| safeRef_of_isOfTy (read_typed hr).2.2 (by decide)
      (by decide) (by decide)), hc⟩, AllocGrows.refl, .of_none hne⟩
  · rintro s x obj arr md v a b σ' - - - - hu ⟨rfl, hs, hc⟩ hne
    exact ⟨⟨rfl, hs.updateState hu (.inl <| safeRef_ofBool _), hc⟩, AllocGrows.refl,
      .of_none hne⟩
  · rintro s e md v - hv ⟨rfl, hs, hc⟩ -
    exact ⟨⟨rfl, hs, hc⟩, AllocGrows.refl, hv⟩
  · exact fun _ ih => ih
  · exact fun _ _ _ ih => ih
  · rintro s lhs n args md p σ₀ evs sE outs σG σ' - - - hσ₀ - - - hrd hgb - hup ih ⟨rfl, hs, hc⟩
      hne
    obtain ⟨⟨-, hsE, hcE⟩, hg⟩ := ih ⟨rfl, hσ₀.composite, hc⟩ rfl
    exact ⟨⟨rfl, ((hs.mono hg).globalsBack hsE hgb).updateStates hup (hsE.readValues hrd), hcE⟩,
      hg, .of_none hne⟩
  · rintro s lhs n args md p σ₀ evs sE v σG - - - hσ₀ - - - hgb ih ⟨rfl, hs, hc⟩ -
    obtain ⟨⟨-, hsE, hcE⟩, hv, hg⟩ := ih ⟨rfl, hσ₀.composite, hc⟩ rfl
    exact ⟨⟨rfl, (hs.mono hg).globalsBack hsE hgb, hcE⟩, hg, hv⟩
  · rintro s lhs n args md p σ₀ σ₁ outs σG σ' h' - - - - - - - hg hs₁ hcl - hrd hgb - hup
      ⟨rfl, hs, -⟩ hne
    exact ⟨⟨rfl, ((hs.mono hg).globalsBack hs₁.composite hgb).updateStates hup
      (fun v hv => .inl (hs₁.readValues hrd v hv)), hcl⟩, hg, .of_none hne⟩
  · rintro p b s₀ evs sE - - ih hs hne
    obtain ⟨hsE, hg⟩ := ih hs hne
    exact ⟨hsE, hg⟩
  · rintro p b s₀ evs sE v - - ih hs hne
    obtain ⟨⟨hsE, hv⟩, hg⟩ := ih hs hne
    exact ⟨hsE, hv, hg⟩
  · exact fun _ hc _ => ⟨hc, .refl⟩
  · intro _ _ _ _ _ hst _ ih ih' hc hn
    obtain ⟨hc₁, g⟩ := ih hc hn
    obtain ⟨hc', g'⟩ := ih' hc₁ hst.noExn
    exact ⟨hc', g.trans g'⟩
  · exact fun _ ih => ih
  · intro _ _ _ _ _ _ _ _ _ _ h _ _ hx _ _ _ ih hs hn
    obtain ⟨⟨hf, hs', hc'⟩, hg, hv⟩ := ih hs hn
    rw [hx] at hv
    exact ⟨⟨hf, hs'.update (.inl hv), hc'⟩, .of hg rfl rfl⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ hx _ _ _ _ ih hs hn
    obtain ⟨hs', hg, hv⟩ := ih hs hn
    rw [hx] at hv
    exact ⟨⟨hs', hv⟩, .of hg rfl rfl⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih hs hn
    obtain ⟨hs', hg, -⟩ := ih hs hn
    exact ⟨hs', .of hg rfl rfl⟩
  · intros
    rename_i hw hu hs hn
    obtain ⟨hf, hs', hc'⟩ := hs
    exact ⟨⟨hf, hs'.updateState hu (hf ▸ hw), hc'⟩, .of .refl rfl rfl⟩
  · exact fun _ hs _ => ⟨hs, .of .refl rfl rfl⟩
  · intro _ _ _ _ _ _ _ _ _ _ ih hs _
    obtain ⟨hs', hg, -⟩ := ih hs rfl
    exact ⟨hs', .of hg rfl rfl⟩
  · exact fun _ hs _ => ⟨hs, .of .refl rfl rfl⟩
  · exact fun _ hs _ => ⟨hs, .of .refl rfl rfl⟩
  · exact fun hs _ => ⟨hs, .of .refl rfl rfl⟩
  · exact fun hs _ => ⟨hs, .of .refl rfl rfl⟩
  · exact fun hs _ => ⟨hs, .of .refl rfl rfl⟩

/-- **Every reference is `Null` or allocated.** In every configuration that a Cortex run reaches
from an initial environment satisfying `CortexInitEnvWF` in which it starts with safe references
(`SafeStart`), the state has the run's factory, its store holds only values whose references are
`Null` or allocated in its heap, or objects (`StoreSafeComposite`), its heap is closed
(`HeapClosed`), and the exception of a `raised` configuration is a safe reference. -/
theorem cortex_reachable_safe {prog : Program} {params : Core.Logic.InitEnvWFParams}
    {st : Entry} {ρ : Imperative.Env Core.Expression}
    (hwf : CortexInitEnvWF prog.ctx params st.frame ρ) (hs : SafeStart prog st.frame ρ)
    {τ : Trace Core.Expression} {c : ProcConfig}
    (h : (EventLang.cortex prog).traceStar ((EventLang.cortex prog).stmtCfg st ρ) τ c) :
    c.Safe prog.ctx ρ.factory := by
  have hs₀ : (st.frame.entryCfg prog.ctx ρ).Safe prog.ctx ρ.factory := by
    refine ⟨rfl, fun x v hx => ?_, hs.heapClosed⟩
    by_cases hxe : x = entryHeapVar
    · subst hxe
      have hv : entryHeap ρ.factory ρ.store = v := by
        simp only [entryHeap, show ρ.store entryHeapVar = some v from hx, Option.getD_some]
      exact .inl (safeRef_of_isOfTy (hv ▸ (entryHeap_spec hwf).1) (by decide) (by decide)
        (by decide))
    · exact .inl (hs.storeSafe x v hxe hx)
  rcases StepProc.run_cases h with ⟨c', rfl, h'⟩ | ⟨s, _, rfl, h', -⟩
  · exact (trace_safe hwf.heapApi h' hs₀ rfl).1
  · obtain ⟨hf, hss, hcl⟩ := (trace_safe hwf.heapApi h' hs₀ rfl).1
    exact ⟨hf, s.heap, hss, hcl⟩

end Invariant

/-! ## Evaluation keeps references safe

A function value cannot be checked by `SafeRef`; the proof reads it through a logical relation
over sorts (`SafeAt`): a function is safe when it maps safe arguments to safe results. -/

section EvalSafe

variable {f : Fac} {h : SemValue}

/-- The value `x` of the sort `s` is safe in the heap `h`: a function maps safe arguments to
safe results, and a value of another sort holds only safe references (`SafeRef`). -/
private def SafeAt (f : Fac) (h : SemValue) : (s : LSort) → SortDenote f.model.tcInterp s → Prop
  | .tcons "arrow" [a, b], g =>
    ∀ y, SafeAt f h a y → SafeAt f h b ((g : SortDenote _ a → SortDenote _ b) y)
  | s, x => SafeRef f h ⟨f.model.tcInterp, s, x⟩

/-- A function is safe when it maps safe arguments to safe results. -/
private theorem safeAt_arrow {a b : LSort}
    {g : SortDenote f.model.tcInterp (.tcons "arrow" [a, b])} :
    SafeAt f h (.tcons "arrow" [a, b]) g ↔
      ∀ y, SafeAt f h a y → SafeAt f h b ((g : SortDenote _ a → SortDenote _ b) y) := by
  rw [SafeAt]

/-- A value of a sort that is no function sort is safe when it holds only safe references. -/
private theorem safeAt_iff {s : LSort} {x : SortDenote f.model.tcInterp s}
    (hs : ∀ a b, s ≠ .tcons "arrow" [a, b]) :
    SafeAt f h s x ↔ SafeRef f h ⟨f.model.tcInterp, s, x⟩ := by
  unfold SafeAt
  split
  · exact absurd rfl (hs _ _)
  · rfl

/-- A safe value holds only safe references. -/
private theorem SafeAt.safeRef {s : LSort} {x : SortDenote f.model.tcInterp s}
    (hl : SafeAt f h s x) : SafeRef f h ⟨f.model.tcInterp, s, x⟩ := by
  by_cases hs : ∃ a b, s = .tcons "arrow" [a, b]
  · obtain ⟨a, b, rfl⟩ := hs
    exact safeRef_of_sort (by simp [IsDataSort, LSort.isDataSort])
      (by simp [refTy, LMonoTy.substTyVars]) (by simp [compositeTy, LMonoTy.substTyVars])
  · exact (safeAt_iff fun a b he => hs ⟨a, b, he⟩).1 hl

/-- Every value of a sort whose results hold no reference (`TrivSort`) is safe. -/
private theorem safeAt_triv {s : LSort} (hs : TrivSort s = true)
    (x : SortDenote f.model.tcInterp s) :
    SafeAt f h s x := by
  fun_induction TrivSort s with
  | case1 a b ih => exact safeAt_arrow.2 fun y _ => ih hs _
  | case2 s hna =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs
    exact (safeAt_iff hna).2
      (safeRef_of_sort hs.1.1 (fun he => hs.1.2 (by simp only at he; rw [he]; rfl))
        fun he => hs.2 (by simp only at he; rw [he]; rfl))


/-- A curried function is safe when its applications to safe arguments are. -/
private theorem safeAt_mkArrow {out : LSort} :
    ∀ {ins : List LSort} (g : SortDenote f.model.tcInterp (LSort.mkArrow out ins)),
      (∀ args : HList (SortDenote f.model.tcInterp) ins, HList.All (SafeAt f h) args →
        SafeAt f h out (SortDenote.applyArgs _ g args)) →
      SafeAt f h (LSort.mkArrow out ins) g
  | [], _, hg => hg .nil trivial
  | _ :: _, g, hg => safeAt_arrow.2 fun y hy =>
    safeAt_mkArrow (g y) fun args ha => hg (.cons y args) (show _ ∧ _ from ⟨hy, ha⟩)

/-- The components of a list of safe values are safe. -/
private theorem safe_semValues :
    ∀ {ss : List LSort} (args : HList (SortDenote f.model.tcInterp) ss),
    HList.All (SafeAt f h) args → ∀ a ∈ semValues _ args, SafeRef f h a
  | [], .nil, _, _, ha => nomatch ha
  | _ :: _, .cons _ xs, hall, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hall.1.safeRef
    · exact safe_semValues xs hall.2 a ha

/-- A component of a list whose components satisfy `P` satisfies `P`. -/
private theorem all_get {α : Type} {F : α → Type} {P : (a : α) → F a → Prop} :
    ∀ {as : List α} {τ : α} (bv : HList F as) (i : Nat) (hi : as[i]? = some τ),
      HList.All P bv → P τ (bv.get i hi)
  | [], _, .nil, _, hi, _ => by simp at hi
  | _ :: _, _, .cons _ _, 0, hi, hall => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    simpa using hall.1
  | _ :: _, _, .cons _ xs, n + 1, hi, hall => by
    simpa using all_get xs n (by simpa using hi) hall.2

/-- The result sort of a constructor of a datatype sort is a datatype sort at every instance. -/
private theorem isDataSort_output {c : LFunc Core.CoreLParams} (vt : TyVarVal)
    (hc : (match c.output with | .tcons n _ => IsDataSort (.tcons n []) | _ => false) = true) :
    IsDataSort (c.output.substTyVars vt) = true := by
  revert hc
  cases c.output with
  | tcons n args => simp [LMonoTy.substTyVars, IsDataSort, LSort.isDataSort]
  | _ => simp

/-- A datatype sort is no function sort. -/
private theorem ne_arrow_of_isDataSort {s : LSort} (hs : IsDataSort s = true) (a b : LSort) :
    s ≠ .tcons "arrow" [a, b] := by
  rintro rfl
  simp [IsDataSort, LSort.isDataSort] at hs

/-- A constructor annotated at an instance of its type is safe: it maps safe arguments to a
constructor application of them. -/
private theorem safeAt_constr {c : LFunc Core.CoreLParams} {ty : LMonoTy}
    (hm : c ∈ f.factory.toArray) (hc : constrAnn c ty = true) :
    SafeAt f h (ty.substTyVars f.tyVarVal)
      (f.model.opInterp c.name.name (ty.substTyVars f.tyVarVal)) := by
  simp only [constrAnn, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hcon, hout⟩, hty⟩ := hc
  generalize Subst.ofZip _ _ = S at hty
  subst hty
  have hsort : (c.instTy S).substTyVars f.tyVarVal =
      LSort.mkArrow (c.output.substTyVars (fun x => match S.find? x with
        | some t => t.substTyVars f.tyVarVal | none => f.tyVarVal x))
        (c.inputs.values.map (LMonoTy.substTyVars (fun x => match S.find? x with
          | some t => t.substTyVars f.tyVarVal | none => f.tyVarVal x))) := by
    rw [LFunc.instTy, substTyVars_mkArrow', substTyVars_subst, List.map_map,
      ListMap.values_eq_map_snd]
    congr 1
    exact List.map_congr_left fun t _ => substTyVars_subst _ _ t
  rw [hsort]
  refine safeAt_mkArrow _ fun args ha => ?_
  have hd := isDataSort_output (c := c) (fun x => match S.find? x with
    | some t => t.substTyVars f.tyVarVal | none => f.tyVarVal x) hout
  exact (safeAt_iff (ne_arrow_of_isDataSort hd)).2
    (.constr (.inl ⟨hd, c, hm, hcon, _, args, rfl, rfl⟩) (safe_semValues args ha))

/-- The field type of a destructor that `destrAnn` admits is no function type. -/
private theorem destrAnn_field {F : Array (LFunc Core.CoreLParams)} {o : String} {tin t : LMonoTy}
    (h : destrAnn F o (.tcons "arrow" [tin, t]) = true) : ∀ a, t ≠ .tcons "arrow" a := by
  rintro a rfl
  cases tin <;> simp only [destrAnn, reduceCtorEq] at h
  split at h <;> simp at h

/-- A destructor that `destrAnn` admits, in a model whose destructors project, is safe: it maps
a safe value to one of its arguments. -/
private theorem safeAt_destr (hdm : DataModel f) {o : String} {ty : LMonoTy}
    (hg : ty.IsGround) (hc : destrAnn f.factory.toArray o ty = true) :
    SafeAt f h (ty.substTyVars refTyVarVal) (f.model.opInterp o (ty.substTyVars refTyVarVal)) := by
  have hc0 := hc
  unfold destrAnn at hc
  split at hc
  · rename_i d args t
    have hp := hdm.proj o (.tcons d args) t hc0 hg
    have hnt := destrAnn_field hc0
    have ht : ∀ a b, t.substTyVars refTyVarVal ≠ .tcons "arrow" [a, b] := by
      intro a b he
      cases t with
      | tcons n ts =>
        simp only [LMonoTy.substTyVars, LSort.tcons.injEq] at he
        obtain ⟨rfl, -⟩ := he
        exact hnt ts rfl
      | ftvar => simp [LMonoTy.substTyVars, refTyVarVal] at he
      | bitvec => simp [LMonoTy.substTyVars] at he
    refine safeAt_arrow.2 fun y hy => (safeAt_iff ht).2 ?_
    obtain ⟨⟨as, has⟩, hmem⟩ := hp y
    have hna : ∀ a b, (LMonoTy.tcons d args).substTyVars refTyVarVal ≠ .tcons "arrow" [a, b] := by
      rcases has with hd | ⟨c, -, -, -, t, vt, x, -, he, -⟩
      · exact ne_arrow_of_isDataSort hd.1
      · intro a b ha
        have hs := congrArg SemValue.sort he
        simp only at hs
        rw [hs] at ha
        simp [LowerDynamic.dynamicTy] at ha
    have hs := (safeAt_iff hna).1 hy
    cases hs with
    | atom hn _ => exact absurd has (hn as)
    | constr hcs hall => exact hall _ (hmem _ hcs)
  · exact absurd hc Bool.false_ne_true

/-- An operator that `safeOp` admits is safe. -/
private theorem safeAt_op (hdm : DataModel f) {o : String} {ty : LMonoTy}
    (hc : safeOp f.factory.toArray o ty = true) :
    SafeAt f h (ty.substTyVars f.tyVarVal) (f.model.opInterp o (ty.substTyVars f.tyVarVal)) := by
  simp only [safeOp, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  rcases hc with (⟨rfl, rfl⟩ | hc) | ⟨hg, hc⟩
  · refine (safeAt_iff (by simp [refTy, LMonoTy.substTyVars])).2
      (safeRef_of_ref ((isOfTy_iff rfl).2 ⟨rfl, rfl⟩) (.inl ?_))
    exact LExpr.denoteEval_eq_true (apiEval_var.2 ⟨rfl, rfl⟩) (eval_op_val rfl _)
  · cases hf : f.factory.toArray.find? (·.name.name == o) with
    | none => simp [hf] at hc
    | some c =>
      simp only [hf, Option.any_some] at hc
      have hn : c.name.name = o := by simpa using Array.find?_some hf
      subst hn
      exact safeAt_constr (Array.mem_of_find?_eq_some hf) hc
  · rw [hg.substTyVars_eq f.tyVarVal refTyVarVal]
    rcases hc with hc | hc
    · exact safeAt_destr hdm hg hc
    · exact safeAt_triv hc _

/-- Evaluation keeps the check: annotating the free variables changes no operator. -/
private theorem exprSafeOps_annotateFvars (ann : Core.Expression.Ident → Option LMonoTy) :
    ∀ e : Expr,
      exprSafeOps f.factory.toArray (e.annotateFvars ann) = exprSafeOps f.factory.toArray e
  | .const .. | .op _ _ none | .op _ _ (some _) | .bvar .. | .fvar .. => rfl
  | .abs _ _ _ e => exprSafeOps_annotateFvars ann e
  | .quant _ _ _ _ tr e => by
    simp only [LExpr.annotateFvars, exprSafeOps, exprSafeOps_annotateFvars ann tr,
      exprSafeOps_annotateFvars ann e]
  | .app _ g a => by
    simp only [LExpr.annotateFvars, exprSafeOps, exprSafeOps_annotateFvars ann g,
      exprSafeOps_annotateFvars ann a]
  | .ite _ c t e => by
    simp only [LExpr.annotateFvars, exprSafeOps, exprSafeOps_annotateFvars ann c,
      exprSafeOps_annotateFvars ann t, exprSafeOps_annotateFvars ann e]
  | .eq _ a b => by
    simp only [LExpr.annotateFvars, exprSafeOps, exprSafeOps_annotateFvars ann a,
      exprSafeOps_annotateFvars ann b]

/-- The denotation of an expression that passes `exprSafeOps`, under safe free and bound
variables, is safe. -/
private theorem denotes_safeAt (hdm : DataModel f)
    {fv : FreeVarVal Core.CoreLParams f.model.tcInterp} {Δ : List LMonoTy}
    {bv : BVarVal f.model.tcInterp f.tyVarVal Δ} {e : Expr} {τ : LMonoTy} {ht} {x}
    (hd : Denotes f.model.tcInterp f.model.opInterp fv f.tyVarVal bv e τ ht x) :
    exprSafeOps f.factory.toArray e = true →
    (∀ y ty, (y, some ty) ∈ e.freeVars →
      SafeAt f h (ty.substTyVars f.tyVarVal) (fv y (ty.substTyVars f.tyVarVal))) →
    HList.All (fun τ y => SafeAt f h (τ.substTyVars f.tyVarVal) y) bv →
    SafeAt f h (τ.substTyVars f.tyVarVal) x := by
  induction hd with
  | const =>
    intro hc _ _
    exact safeAt_triv
      (by rw [(LConst.ty_isGround _).substTyVars_eq f.tyVarVal refTyVarVal]; exact hc) _
  | op => exact fun hc _ _ => safeAt_op hdm hc
  | fvar => exact fun _ hfv _ => hfv _ _ (List.mem_singleton_self _)
  | bvar => exact fun _ _ hbv => all_get _ _ _ hbv
  | abs _ _ ih =>
    exact fun hc hfv hbv => safeAt_arrow.2 fun y hy => ih y hc hfv (show _ ∧ _ from ⟨hy, hbv⟩)
  | app _ _ _ ihf iha =>
    intro hc hfv hbv
    simp only [exprSafeOps, Bool.and_eq_true] at hc
    exact safeAt_arrow.1
      (ihf hc.1 (fun y ty hy => hfv y ty (List.mem_append_left _ hy)) hbv) _
      (iha hc.2 (fun y ty hy => hfv y ty (List.mem_append_right _ hy)) hbv)
  | ite_true _ _ _ _ ih =>
    intro hc hfv hbv
    simp only [exprSafeOps, Bool.and_eq_true] at hc
    exact ih hc.1.2 (fun y ty hy => hfv y ty (by simp [LExpr.freeVars, hy])) hbv
  | ite_false _ _ _ _ ih =>
    intro hc hfv hbv
    simp only [exprSafeOps, Bool.and_eq_true] at hc
    exact ih hc.2 (fun y ty hy => hfv y ty (by simp [LExpr.freeVars, hy])) hbv
  | eq_true | eq_false | quant_all_true | quant_all_false | quant_exist_true
    | quant_exist_false =>
    exact fun _ _ _ => safeAt_triv (show TrivSort (.tcons "bool" []) = true by decide) _

/-- Evaluation keeps references safe: in a model whose destructors project (`DataModel`), an
expression whose operators keep references safe (`exprSafeOps`) evaluates, from a store of
values that hold only safe references in the heap `h` and of which none is a function, to a
value that holds only safe references in `h`. A function in the store could return a reference
that no check reads. -/
theorem eval_safe (hdm : DataModel f) {σ : Store} {e : Expr} {v : SemValue}
    (hc : exprSafeOps f.factory.toArray e = true) (hσ : StoreSafe f h σ)
    (hfn : ∀ x w a b, σ x = some w → w.sort ≠ .tcons "arrow" [a, b])
    (he : Core.Expression.eval f σ e = some v) : SafeRef f h v := by
  letI := f.model.allInhabited
  obtain ⟨hdef, τ, hty, -, rfl⟩ := (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).1 he
  refine SafeAt.safeRef (denotes_safeAt hdm (denote_Denotes _ _ _ _ .nil _ τ hty)
    (by rwa [exprSafeOps_annotateFvars]) (fun y ty hy => ?_) trivial)
  obtain ⟨⟨ty', hy'⟩, hann⟩ := LExpr.mem_freeVars_annotateFvars hy
  obtain ⟨⟨wtc, ws, wv⟩, hw, hwtc⟩ := hdef y (by
    rw [getVars_eq_freeVars_idents]; exact List.mem_map_of_mem (f := Prod.fst) hy')
  subst hwtc
  have hty' : ty = ws.toMonoTy := Option.some.inj (hann _ (by simp [ValStore.ann, hw]))
  subst hty'
  rw [LSort.toMonoTy_substTyVars]
  refine (safeAt_iff fun a b => hfn y _ a b hw).2 ?_
  simpa [ValStore.fvarVal, hw, SemValue.read] using hσ y _ hw

end EvalSafe

end -- public section

end Cortex.Sem
