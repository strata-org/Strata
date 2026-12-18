/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Semantics
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalMeta
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalCall
import all Strata.DL.Lambda.LExprWFProps
import all Strata.DL.Lambda.LExpr

/-! # Time binders as renamings of the store

The erasure of a time binder `e@t` (`Location.stateAt e t`) is the erasure of `e` at the stamp
`t`: every time-free read of `e` reads the name of its variable, or of the heap, at `t`
(`StateLabel.ident`), and every read bound inside `e` keeps its own binder. This file shows that
this is a renaming of the store, and that binders push to the leaves. A call of a state-reading
function `f` is the call of its Core function `f$heap` (`StateFunc.toFunc`) on the heap and the
globals `f` reads, at the call's stamp, and on its arguments.

Key theorems:
- `ceval_rename`: evaluating an expression with its free names renamed by `g` is evaluating it
  in the store read through `g`;
- `LocExpr.mapFvarNames_lower`: renaming the erasure of `e` at one stamp gives its erasure at
  another, for a renaming that maps the time-free reads and fixes the bound ones; its time-pure
  case `LocExpr.lower_stamp`;
- `ceval_stamp`: a time-pure `e` at the stamp `t` evaluates as `e` in the store read through
  `t.ident`; `ceval_stamp_of` is the general form, for a renaming that agrees with `t.ident` on
  the time-free reads of `e` and fixes the names read under the binders inside `e`;
- the push laws `push_app`, `push_binop`, `push_eq`, `push_ite`, `push_field`, `push_elem` and
  `push_stateAt`, and `push_bvar`, `push_abs`, `push_quant` for bound variables;
- `ceval_var_stamp`: a binder on a variable with the same value at both stamps changes nothing;
- `ceval_elem_eq_readElem`: a read of an element in an expression has the value that the
  `readElem` command reads;
- `push_call`: a binder on a call of a state-reading function binds the heap, the globals and
  the arguments of the call of `f$heap`;
- `ceval_call`: a call of a state-reading function evaluates as its body, with the formals bound
  to the values of the actuals.

Key definitions: `LocExpr.freeReads` (the variables and heap of the time-free reads) and
`LocExpr.boundNames` (the names read under the binders inside an expression); `StateFunc.toFunc`
(the Core function `f$heap` of a state-reading function), with its body `StateFunc.bodyT` and
the actuals of a call `StateFunc.callArgs`.
-/

namespace Cortex

open Lambda Sem

public section

mutual
/-- The variables of the time-free reads of a Cortex expression, with the heap variable for
each time-free read of a field or of an element. -/
@[expose] def LocExpr.freeReads : LocExpr → List Core.CoreIdent
  | .const _ _ => []
  | .op _ _ _ => []
  | .bvar _ _ => []
  | .read _ l _ => Location.freeReads l
  | .abs _ _ _ e => LocExpr.freeReads e
  | .quant _ _ _ _ tr e => LocExpr.freeReads tr ++ LocExpr.freeReads e
  | .app _ f e => LocExpr.freeReads f ++ LocExpr.freeReads e
  | .ite _ c t e => LocExpr.freeReads c ++ LocExpr.freeReads t ++ LocExpr.freeReads e
  | .eq _ a b => LocExpr.freeReads a ++ LocExpr.freeReads b
/-- The variables of the time-free reads of the read of a location. -/
@[expose] def Location.freeReads : Location → List Core.CoreIdent
  | .var x => [x]
  | .field r _ => heapIdent :: LocExpr.freeReads r
  | .elem a i => heapIdent :: (LocExpr.freeReads a ++ LocExpr.freeReads i)
  | .stateAt _ _ => []
end

mutual
/-- The names that the erasure of a Cortex expression reads under the time binders it contains:
for each outermost binder `e@t`, the names `LocExpr.hfvs e t`. -/
@[expose] def LocExpr.boundNames : LocExpr → List Core.CoreIdent
  | .const _ _ => []
  | .op _ _ _ => []
  | .bvar _ _ => []
  | .read _ l _ => Location.boundNames l
  | .abs _ _ _ e => LocExpr.boundNames e
  | .quant _ _ _ _ tr e => LocExpr.boundNames tr ++ LocExpr.boundNames e
  | .app _ f e => LocExpr.boundNames f ++ LocExpr.boundNames e
  | .ite _ c t e => LocExpr.boundNames c ++ LocExpr.boundNames t ++ LocExpr.boundNames e
  | .eq _ a b => LocExpr.boundNames a ++ LocExpr.boundNames b
/-- The names that the erasure of the read of a location reads under the time binders it
contains. -/
@[expose] def Location.boundNames : Location → List Core.CoreIdent
  | .var _ => []
  | .field r _ => LocExpr.boundNames r
  | .elem a i => LocExpr.boundNames a ++ LocExpr.boundNames i
  | .stateAt e t => LocExpr.hfvs e t
end

mutual
/-- The name at the stamp `s` of a time-free read of an expression is a name its erasure at `s`
reads. -/
private theorem LocExpr.ident_mem_hfvs_of_freeReads :
    ∀ (e : LocExpr) (s : StateLabel) (x : Core.CoreIdent),
    x ∈ e.freeReads → s.ident x ∈ LocExpr.hfvs e s
  | .const _ _, _, _, h => by simp [LocExpr.freeReads] at h
  | .op _ _ _, _, _, h => by simp [LocExpr.freeReads] at h
  | .bvar _ _, _, _, h => by simp [LocExpr.freeReads] at h
  | .read _ l _, s, x, h => Location.ident_mem_hfvs_of_freeReads l s x h
  | .abs _ _ _ e, s, x, h => LocExpr.ident_mem_hfvs_of_freeReads e s x h
  | .quant _ _ _ _ tr e, s, x, h => by
    simp only [LocExpr.freeReads, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    exact h.imp (LocExpr.ident_mem_hfvs_of_freeReads tr s x)
      (LocExpr.ident_mem_hfvs_of_freeReads e s x)
  | .app _ f e, s, x, h => by
    simp only [LocExpr.freeReads, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    exact h.imp (LocExpr.ident_mem_hfvs_of_freeReads f s x)
      (LocExpr.ident_mem_hfvs_of_freeReads e s x)
  | .ite _ c t e, s, x, h => by
    simp only [LocExpr.freeReads, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    exact h.imp (Or.imp (LocExpr.ident_mem_hfvs_of_freeReads c s x)
      (LocExpr.ident_mem_hfvs_of_freeReads t s x))
      (LocExpr.ident_mem_hfvs_of_freeReads e s x)
  | .eq _ a b, s, x, h => by
    simp only [LocExpr.freeReads, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    exact h.imp (LocExpr.ident_mem_hfvs_of_freeReads a s x)
      (LocExpr.ident_mem_hfvs_of_freeReads b s x)
/-- The name at the stamp `s` of a time-free read of a location's read is a name its erasure at
`s` reads. -/
private theorem Location.ident_mem_hfvs_of_freeReads :
    ∀ (l : Location) (s : StateLabel) (x : Core.CoreIdent),
    x ∈ l.freeReads → s.ident x ∈ Location.hfvs l s
  | .var _, _, _, h => by simp_all [Location.freeReads, Location.hfvs]
  | .field r _, s, x, h => by
    simp only [Location.freeReads, List.mem_cons] at h
    simp only [Location.hfvs, List.mem_cons]
    exact h.imp (congrArg s.ident) (LocExpr.ident_mem_hfvs_of_freeReads r s x)
  | .elem a i, s, x, h => by
    simp only [Location.freeReads, List.mem_cons, List.mem_append] at h
    simp only [Location.hfvs, List.mem_cons, List.mem_append]
    exact h.imp (congrArg s.ident) (Or.imp (LocExpr.ident_mem_hfvs_of_freeReads a s x)
      (LocExpr.ident_mem_hfvs_of_freeReads i s x))
  | .stateAt _ _, _, _, h => by simp [Location.freeReads] at h
end

mutual
/-- A name read under a time binder of an expression is a name its erasure reads, at every
ambient stamp. -/
private theorem LocExpr.mem_hfvs_of_boundNames :
    ∀ (e : LocExpr) (s : StateLabel) (x : Core.CoreIdent),
    x ∈ e.boundNames → x ∈ LocExpr.hfvs e s
  | .const _ _, _, _, h => by simp [LocExpr.boundNames] at h
  | .op _ _ _, _, _, h => by simp [LocExpr.boundNames] at h
  | .bvar _ _, _, _, h => by simp [LocExpr.boundNames] at h
  | .read _ l _, s, x, h => Location.mem_hfvs_of_boundNames l s x h
  | .abs _ _ _ e, s, x, h => LocExpr.mem_hfvs_of_boundNames e s x h
  | .quant _ _ _ _ tr e, s, x, h => by
    simp only [LocExpr.boundNames, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    exact h.imp (LocExpr.mem_hfvs_of_boundNames tr s x) (LocExpr.mem_hfvs_of_boundNames e s x)
  | .app _ f e, s, x, h => by
    simp only [LocExpr.boundNames, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    exact h.imp (LocExpr.mem_hfvs_of_boundNames f s x) (LocExpr.mem_hfvs_of_boundNames e s x)
  | .ite _ c t e, s, x, h => by
    simp only [LocExpr.boundNames, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    exact h.imp (Or.imp (LocExpr.mem_hfvs_of_boundNames c s x)
      (LocExpr.mem_hfvs_of_boundNames t s x)) (LocExpr.mem_hfvs_of_boundNames e s x)
  | .eq _ a b, s, x, h => by
    simp only [LocExpr.boundNames, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    exact h.imp (LocExpr.mem_hfvs_of_boundNames a s x) (LocExpr.mem_hfvs_of_boundNames b s x)
/-- A name read under a time binder of a location's read is a name its erasure reads, at every
ambient stamp. -/
private theorem Location.mem_hfvs_of_boundNames :
    ∀ (l : Location) (s : StateLabel) (x : Core.CoreIdent),
    x ∈ l.boundNames → x ∈ Location.hfvs l s
  | .var _, _, _, h => by simp [Location.boundNames] at h
  | .field r _, s, x, h => List.mem_cons_of_mem _ (LocExpr.mem_hfvs_of_boundNames r s x h)
  | .elem a i, s, x, h => by
    simp only [Location.boundNames, List.mem_append] at h
    simp only [Location.hfvs, List.mem_cons, List.mem_append]
    exact .inr (h.imp (LocExpr.mem_hfvs_of_boundNames a s x) (LocExpr.mem_hfvs_of_boundNames i s x))
  | .stateAt _ _, _, _, h => h
end

mutual
/-- A time-pure expression reads no name under a time binder. -/
theorem LocExpr.boundNames_of_timePure : ∀ e : LocExpr, e.timePure = true → e.boundNames = []
  | .const _ _, _ => rfl
  | .op _ _ _, _ => rfl
  | .bvar _ _, _ => rfl
  | .read _ l _, h => Location.boundNames_of_timePure l h
  | .abs _ _ _ e, h => LocExpr.boundNames_of_timePure e h
  | .quant _ _ _ _ tr e, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    simp only [LocExpr.boundNames, List.append_nil, LocExpr.boundNames_of_timePure tr h.1,
      LocExpr.boundNames_of_timePure e h.2]
  | .app _ f e, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    simp only [LocExpr.boundNames, List.append_nil, LocExpr.boundNames_of_timePure f h.1,
      LocExpr.boundNames_of_timePure e h.2]
  | .ite _ c t e, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    simp only [LocExpr.boundNames, List.append_nil, LocExpr.boundNames_of_timePure c h.1.1,
      LocExpr.boundNames_of_timePure t h.1.2, LocExpr.boundNames_of_timePure e h.2]
  | .eq _ a b, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    simp only [LocExpr.boundNames, List.append_nil, LocExpr.boundNames_of_timePure a h.1,
      LocExpr.boundNames_of_timePure b h.2]
/-- A time-pure location's read reads no name under a time binder. -/
theorem Location.boundNames_of_timePure : ∀ l : Location, l.timePure = true → l.boundNames = []
  | .var _, _ => rfl
  | .field r _, h => LocExpr.boundNames_of_timePure r h
  | .elem a i, h => by
    simp only [Location.timePure, Bool.and_eq_true] at h
    simp only [Location.boundNames, List.append_nil, LocExpr.boundNames_of_timePure a h.1,
      LocExpr.boundNames_of_timePure i h.2]
  | .stateAt _ _, h => by simp [Location.timePure] at h
end

mutual
/-- In a program without state-reading functions, renaming the free names of the erasure of `e`
at the stamp `s` by `g` gives its erasure at the stamp `t`, when `g` sends the name at `s` of each
time-free read of `e` to its name at `t` and fixes every name read under a binder inside `e`. -/
theorem LocExpr.mapFvarNames_lower (Γ : UnorderedProgram) (hS : Γ.stateFunctions = [])
    (g : Core.CoreIdent → Core.CoreIdent) :
    ∀ (e : LocExpr) (s t : StateLabel), (∀ x ∈ e.freeReads, g (s.ident x) = t.ident x) →
    (∀ x ∈ e.boundNames, g x = x) →
    LExpr.mapFvarNames (T := Core.CoreLParams) g (LocExpr.lower Γ e s) = LocExpr.lower Γ e t
  | .const _ _, _, _, _, _ => by simp only [LocExpr.lower, LExpr.mapFvarNames_const]
  | .op _ _ _, _, _, _, _ => by
    simp only [LocExpr.lower, UnorderedProgram.findStateFunc?_eq_none hS, LExpr.mapFvarNames_op]
  | .bvar _ _, _, _, _, _ => by simp only [LocExpr.lower, LExpr.mapFvarNames_bvar]
  | .read m l ty, s, t, hf, hb => Location.mapFvarNames_lower Γ hS g m ty l s t hf hb
  | .abs _ _ _ e, s, t, hf, hb => by
    simp only [LocExpr.lower, LExpr.mapFvarNames_abs,
      LocExpr.mapFvarNames_lower Γ hS g e s t hf hb]
  | .quant _ _ _ _ tr e, s, t, hf, hb => by
    simp only [LocExpr.freeReads, LocExpr.boundNames, List.mem_append] at hf hb
    simp only [LocExpr.lower, LExpr.mapFvarNames_quant,
      LocExpr.mapFvarNames_lower Γ hS g tr s t (fun x h => hf x (.inl h))
        (fun x h => hb x (.inl h)),
      LocExpr.mapFvarNames_lower Γ hS g e s t (fun x h => hf x (.inr h)) (fun x h => hb x (.inr h))]
  | .app _ f e, s, t, hf, hb => by
    simp only [LocExpr.freeReads, LocExpr.boundNames, List.mem_append] at hf hb
    simp only [LocExpr.lower, LExpr.mapFvarNames_app,
      LocExpr.mapFvarNames_lower Γ hS g f s t (fun x h => hf x (.inl h)) (fun x h => hb x (.inl h)),
      LocExpr.mapFvarNames_lower Γ hS g e s t (fun x h => hf x (.inr h)) (fun x h => hb x (.inr h))]
  | .ite _ c a b, s, t, hf, hb => by
    simp only [LocExpr.freeReads, LocExpr.boundNames, List.mem_append] at hf hb
    simp only [LocExpr.lower, LExpr.mapFvarNames_ite,
      LocExpr.mapFvarNames_lower Γ hS g c s t (fun x h => hf x (.inl (.inl h)))
        (fun x h => hb x (.inl (.inl h))),
      LocExpr.mapFvarNames_lower Γ hS g a s t (fun x h => hf x (.inl (.inr h)))
        (fun x h => hb x (.inl (.inr h))),
      LocExpr.mapFvarNames_lower Γ hS g b s t (fun x h => hf x (.inr h)) (fun x h => hb x (.inr h))]
  | .eq _ a b, s, t, hf, hb => by
    simp only [LocExpr.freeReads, LocExpr.boundNames, List.mem_append] at hf hb
    simp only [LocExpr.lower, LExpr.mapFvarNames_eq,
      LocExpr.mapFvarNames_lower Γ hS g a s t (fun x h => hf x (.inl h)) (fun x h => hb x (.inl h)),
      LocExpr.mapFvarNames_lower Γ hS g b s t (fun x h => hf x (.inr h)) (fun x h => hb x (.inr h))]
/-- In a program without state-reading functions, renaming the free names of the erasure of a
location's read at the stamp `s` by `g` gives its erasure at the stamp `t`, under the conditions
of `LocExpr.mapFvarNames_lower`. -/
theorem Location.mapFvarNames_lower (Γ : UnorderedProgram) (hS : Γ.stateFunctions = [])
    (g : Core.CoreIdent → Core.CoreIdent)
    (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ (l : Location) (s t : StateLabel), (∀ x ∈ l.freeReads, g (s.ident x) = t.ident x) →
    (∀ x ∈ l.boundNames, g x = x) →
    LExpr.mapFvarNames (T := Core.CoreLParams) g (Location.lower Γ m ty l s) =
      Location.lower Γ m ty l t
  | .var x, s, t, hf, _ => by
    simp [Location.lower, hf x (List.mem_singleton_self x)]
  | .field r f, s, t, hf, hb => by
    simp only [Location.freeReads, List.mem_cons] at hf
    have hh := hf heapIdent (.inl rfl)
    have hr := LocExpr.mapFvarNames_lower Γ hS g r s t (fun x h => hf x (.inr h)) hb
    simp only [Location.lower]
    split <;> simp [readT, apiCall, fieldConst, unsupportedRead, unsupportedTerm, LExpr.mkApp,
      hh, hr]
  | .elem a i, s, t, hf, hb => by
    simp only [Location.freeReads, Location.boundNames, List.mem_cons, List.mem_append] at hf hb
    have hh := hf heapIdent (.inl rfl)
    have ha := LocExpr.mapFvarNames_lower Γ hS g a s t (fun x h => hf x (.inr (.inl h)))
      (fun x h => hb x (.inl h))
    have hi := LocExpr.mapFvarNames_lower Γ hS g i s t (fun x h => hf x (.inr (.inr h)))
      (fun x h => hb x (.inr h))
    simp only [Location.lower]
    split <;> simp [elemAtT, selectT, readT, apiCall, elemsField, unsupportedRead,
      unsupportedTerm, LExpr.mkApp, hh, ha, hi]
  | .stateAt e u, _, _, _, hb => by
    simp only [Location.lower]
    exact LocExpr.mapFvarNames_lower Γ hS g e u u
      (fun x h => hb _ (LocExpr.ident_mem_hfvs_of_freeReads e u x h))
      (fun x h => hb x (LocExpr.mem_hfvs_of_boundNames e u x h))
end

/-- In a program without state-reading functions, the erasure of a time-pure expression at the
stamp `t` is its erasure at the current stamp with every free name `x` renamed to `t.ident x`. -/
theorem LocExpr.lower_stamp (Γ : UnorderedProgram) (hS : Γ.stateFunctions = [])
    (e : LocExpr) (t : StateLabel)
    (he : e.timePure = true) :
    LocExpr.lower Γ e t = LExpr.mapFvarNames (T := Core.CoreLParams) t.ident (LocExpr.lower Γ e) :=
  (LocExpr.mapFvarNames_lower Γ hS t.ident e .current t (fun _ _ => rfl)
    (by simp [LocExpr.boundNames_of_timePure e he])).symm

end

end Cortex

namespace Cortex.Sem

open Lambda

public section

/-- Evaluating a Core expression with its free names renamed by `g` is evaluating the expression
in the store read through `g`. -/
theorem ceval_rename (f : Fac) (σ : Store) (g : Core.CoreIdent → Core.CoreIdent)
    (e : Core.Expression.Expr) :
    Core.Expression.eval f σ (LExpr.mapFvarNames (T := Core.CoreLParams) g e) =
      Core.Expression.eval f (σ ∘ g) e :=
  LExpr.denoteEval_mapFvarNames (T := Core.CoreLParams) g e

/-- In a program without state-reading functions, a time binder `e@t` evaluates as `e` in the
store read through a renaming `g` that sends each time-free read of `e` to its name at `t` and
fixes every name read under a binder inside `e`. -/
theorem ceval_stamp_of (Γ : UnorderedProgram) (hS : Γ.stateFunctions = [])
    (f : Fac) (σ : Store) (m : Core.ExpressionMetadata)
    (ty : Option LMonoTy) (e : LocExpr) (t : StateLabel) (g : Core.CoreIdent → Core.CoreIdent)
    (hf : ∀ x ∈ e.freeReads, g x = t.ident x) (hb : ∀ x ∈ e.boundNames, g x = x) :
    ceval Γ f σ (.read m (.stateAt e t) ty) = ceval Γ f (σ ∘ g) e := by
  show Core.Expression.eval f σ (LocExpr.lower Γ e t) = _
  rw [← LocExpr.mapFvarNames_lower Γ hS g e .current t hf hb]
  exact ceval_rename f σ g _

/-- In a program without state-reading functions, a time binder `e@t` on a time-pure expression
evaluates as `e` in the store read through `t.ident`: every read of `e` reads the name of its
variable, or of the heap, at `t`. -/
theorem ceval_stamp (Γ : UnorderedProgram) (hS : Γ.stateFunctions = [])
    (f : Fac) (σ : Store) (m : Core.ExpressionMetadata)
    (ty : Option LMonoTy) (e : LocExpr) (t : StateLabel) (he : e.timePure = true) :
    ceval Γ f σ (.read m (.stateAt e t) ty) = ceval Γ f (σ ∘ t.ident) e :=
  ceval_stamp_of Γ hS f σ m ty e t t.ident (fun _ _ => rfl)
    (by simp [LocExpr.boundNames_of_timePure e he])

/-- In a program without state-reading functions, a time binder on a variable that has the same
value at the stamp `t` as now changes nothing: `x@t` and `x` evaluate alike. -/
theorem ceval_var_stamp (Γ : UnorderedProgram) (hS : Γ.stateFunctions = [])
    (f : Fac) (σ : Store)
    (m mx : Core.ExpressionMetadata) (ty tx : Option LMonoTy) (x : Core.CoreIdent) (t : StateLabel)
    (hx : σ (t.ident x) = σ x) :
    ceval Γ f σ (.read m (.stateAt (.read mx (.var x) tx) t) ty) =
      ceval Γ f σ (.read mx (.var x) tx) := by
  rw [ceval_stamp Γ hS f σ m ty _ t rfl]
  refine LExpr.denoteEval_congr _ fun y _ hy => ?_
  simp only [eraseExpr, LocExpr.lower, Location.lower, StateLabel.ident_current,
    LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at hy
  exact hy.1 ▸ hx

/-! ### Pushing a time binder to the reads

Each law is an equality of erasures at every ambient stamp `s`, so it holds under every
evaluation. -/

/-- A time binder on an application is the application of the bound function to the bound
argument. -/
theorem push_app (Γ : UnorderedProgram) (s t : StateLabel) (m ma : Core.ExpressionMetadata)
    (ty : Option LMonoTy) (fn a : LocExpr) :
    LocExpr.lower Γ (.read m (.stateAt (.app ma fn a) t) ty) s =
      LocExpr.lower Γ (.app ma (.read m (.stateAt fn t) ty) (.read m (.stateAt a t) ty)) s :=
  rfl

/-- A time binder on a binary operation `e₁ op e₂`, where `op` is no state-reading function, is
the operation of the bound operands `e₁@t op e₂@t`. -/
theorem push_binop (Γ : UnorderedProgram) (s t : StateLabel) (m m₁ m₂ mo : Core.ExpressionMetadata)
    (ty oty : Option LMonoTy) (o : Core.CoreIdent) (e₁ e₂ : LocExpr)
    (ho : Γ.findStateFunc? o.name = none) :
    LocExpr.lower Γ (.read m (.stateAt (.app m₂ (.app m₁ (.op mo o oty) e₁) e₂) t) ty) s =
      LocExpr.lower Γ (.app m₂ (.app m₁ (.op mo o oty) (.read m (.stateAt e₁ t) ty))
        (.read m (.stateAt e₂ t) ty)) s := by
  simp only [LocExpr.lower, Location.lower, ho]

/-- A time binder on an equality is the equality of the bound sides. -/
theorem push_eq (Γ : UnorderedProgram) (s t : StateLabel) (m me : Core.ExpressionMetadata)
    (ty : Option LMonoTy) (a b : LocExpr) :
    LocExpr.lower Γ (.read m (.stateAt (.eq me a b) t) ty) s =
      LocExpr.lower Γ (.eq me (.read m (.stateAt a t) ty) (.read m (.stateAt b t) ty)) s :=
  rfl

/-- A time binder on a conditional is the conditional of the bound condition and branches. -/
theorem push_ite (Γ : UnorderedProgram) (s t : StateLabel) (m mi : Core.ExpressionMetadata)
    (ty : Option LMonoTy) (c a b : LocExpr) :
    LocExpr.lower Γ (.read m (.stateAt (.ite mi c a b) t) ty) s =
      LocExpr.lower Γ (.ite mi (.read m (.stateAt c t) ty) (.read m (.stateAt a t) ty)
        (.read m (.stateAt b t) ty)) s :=
  rfl

/-- A time binder on a field read `r.f` binds the receiver and the heap: `(r@t).f@t`. -/
theorem push_field (Γ : UnorderedProgram) (s t : StateLabel) (m mf : Core.ExpressionMetadata)
    (ty tf : Option LMonoTy) (r : LocExpr) (fr : FieldRef) :
    LocExpr.lower Γ (.read m (.stateAt (.read mf (.field r fr) tf) t) ty) s =
      LocExpr.lower Γ (.read m (.stateAt (.read mf (.field (.read m (.stateAt r t) ty) fr) tf) t)
        ty) s :=
  rfl

/-- A time binder on an element read `a[i]` binds the array, the index and the heap:
`(a@t)[i@t]@t`. -/
theorem push_elem (Γ : UnorderedProgram) (s t : StateLabel) (m me : Core.ExpressionMetadata)
    (ty te : Option LMonoTy) (a i : LocExpr) :
    LocExpr.lower Γ (.read m (.stateAt (.read me (.elem a i) te) t) ty) s =
      LocExpr.lower Γ (.read m (.stateAt (.read me (.elem (.read m (.stateAt a t) ty)
        (.read m (.stateAt i t) ty)) te) t) ty) s :=
  rfl

/-- The innermost time binder wins: `(e@t')@t` is `e@t'`. -/
theorem push_stateAt (Γ : UnorderedProgram) (s t t' : StateLabel) (m m' : Core.ExpressionMetadata)
    (ty ty' : Option LMonoTy) (e : LocExpr) :
    LocExpr.lower Γ (.read m (.stateAt (.read m' (.stateAt e t') ty') t) ty) s =
      LocExpr.lower Γ (.read m' (.stateAt e t') ty') s :=
  rfl

/-- A bound variable (a de Bruijn index) is no read: a time binder leaves it unchanged. -/
theorem push_bvar (Γ : UnorderedProgram) (s t : StateLabel) (m mb : Core.ExpressionMetadata)
    (ty : Option LMonoTy) (i : Nat) :
    LocExpr.lower Γ (.read m (.stateAt (.bvar mb i) t) ty) s = LocExpr.lower Γ (.bvar mb i) s :=
  rfl

/-- A time binder on an abstraction binds its body, whose bound variables it leaves
unchanged. -/
theorem push_abs (Γ : UnorderedProgram) (s t : StateLabel) (m ma : Core.ExpressionMetadata)
    (ty : Option LMonoTy) (n : String) (aty : Option LMonoTy) (e : LocExpr) :
    LocExpr.lower Γ (.read m (.stateAt (.abs ma n aty e) t) ty) s =
      LocExpr.lower Γ (.abs ma n aty (.read m (.stateAt e t) ty)) s :=
  rfl

/-- A time binder on a quantifier binds its trigger and its body, whose bound variables it
leaves unchanged. -/
theorem push_quant (Γ : UnorderedProgram) (s t : StateLabel) (m mq : Core.ExpressionMetadata)
    (ty : Option LMonoTy) (k : QuantifierKind) (n : String) (qty : Option LMonoTy)
    (tr e : LocExpr) :
    LocExpr.lower Γ (.read m (.stateAt (.quant mq k n qty tr e) t) ty) s =
      LocExpr.lower Γ (.quant mq k n qty (.read m (.stateAt tr t) ty)
        (.read m (.stateAt e t) ty)) s :=
  rfl

/-- The substitution of the heap, the array and the index of an element read for the variables
`$h`, `$o` and `$i` of `elemReadT`. -/
private def elemLook (H A I : Core.Expression.Expr) :
    Core.CoreIdent → Option Core.Expression.Expr :=
  fun x => if x.name = "$h" then some H else if x.name = "$o" then some A
    else if x.name = "$i" then some I else none

/-- A read of the element at index `idx` of the array `arr` in an expression has the value that
the `readElem` command reads: the value of `elemReadT` with the heap, the array and the index
bound to their values. The read is total, so it needs no bound on the index. -/
theorem ceval_elem_eq_readElem (Γ : UnorderedProgram) (f : Fac) (σ : Store)
    (m : Core.ExpressionMetadata) (arr idx : LocExpr) (t : LMonoTy) {h a i w : SemValue}
    (hh : σ heapIdent = some h) (ha : ceval Γ f σ arr = some a) (hi : ceval Γ f σ idx = some i)
    (hw : apiEval f [("$h", h), ("$o", a), ("$i", i)] (elemReadT (eraseMono Γ t)) = some w) :
    ceval Γ f σ (.read m (.elem arr idx) (some t)) = some w := by
  have hfv : ∀ x ty, (x, ty) ∈ (elemReadT (eraseMono Γ t)).freeVars →
      x = ⟨"$h", ()⟩ ∨ x = ⟨"$o", ()⟩ ∨ x = ⟨"$i", ()⟩ := fun x ty hx => by
    simp only [elemReadT, elemAtT, selectT, apiCall, LExpr.mkApp, List.foldr_cons,
      List.foldr_nil, readT, apiVar, elemsField, LExpr.freeVars_app, LExpr.freeVars_op,
      LExpr.freeVars_read, LocShape.toVar?_identifier, Option.toList_some, List.map_cons,
      List.map_nil, LocShape.children_identifier, List.flatMap_nil, List.append_nil,
      List.nil_append, List.cons_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at hx
    exact hx.imp And.left (Or.imp And.left And.left)
  obtain ⟨h', hh', htc⟩ := LExpr.denoteEval_defines hw ⟨"$h", ()⟩ (by simp [elemReadT, elemAtT,
    selectT, readT, apiCall, apiVar, elemsField, LExpr.mkApp, LocShape.vars])
  cases hh'
  refine (LExpr.denoteEval_eqModuloMeta (T := Core.CoreLParams)
    ((LExpr.eqModuloMeta_iff (T := Core.CoreLParams)).2 ?_)).trans
    (.trans (LExpr.denoteEval_substFvarsBy_eval (T := Core.CoreLParams) (M := f)
      (σ' := σ) (elemLook (.read Core.coreLoc heapIdent none) (eraseExpr Γ arr)
        (eraseExpr Γ idx)) _ (fun x ty r hx hr => ?_) (fun x ty hx hr => ?_)) hw)
  · have hr (e : Core.Expression.Expr) := LExpr.eraseMetadata_replaceMetadata1 Core.coreLoc e
    simp only [LExpr.eraseMetadata] at hr
    simp [eraseExpr, LocExpr.lower, Location.lower, elemReadT, elemAtT, selectT, readT, apiCall,
      apiVar, elemsField, LExpr.mkApp, elemLook, LExpr.eraseMetadata, LExpr.replaceMetadata, hr]
  · rcases hfv x ty hx with rfl | rfl | rfl <;>
      simp only [elemLook, ↓reduceIte, Option.some.injEq, String.reduceEq] at hr <;> subst hr
    · exact ⟨_, rfl, LExpr.denoteEval_fvar hh htc⟩
    · exact ⟨a, rfl, ha⟩
    · exact ⟨i, rfl, hi⟩
  · rcases hfv x ty hx with rfl | rfl | rfl <;>
      simp only [elemLook, ↓reduceIte, String.reduceEq, reduceCtorEq] at hr

/-! ### Calls of state-reading functions -/

/-- The erasure of an application of `fn` to `args` is the application of the erasure of `fn`
to the erasures of `args`, at one stamp. -/
theorem _root_.Cortex.LocExpr.lower_mkApp (Γ : UnorderedProgram) (m : Core.ExpressionMetadata)
    (s : StateLabel) : ∀ (fn : LocExpr) (args : List LocExpr),
    LocExpr.lower Γ (LExpr.mkApp m fn args) s =
      LExpr.mkApp m (LocExpr.lower Γ fn s) (args.map (LocExpr.lower Γ · s))
  | _, [] => rfl
  | fn, a :: as => LocExpr.lower_mkApp Γ m s (.app m fn a) as

/-- A time binder on a call of the state-reading function `f` is the call of `f$heap` on the heap
and the globals `f` reads at the binder's stamp `t`, and on the arguments at `t`. -/
theorem push_call (Γ : UnorderedProgram) (s t : StateLabel) (m ma mo : Core.ExpressionMetadata)
    (ty oty : Option LMonoTy) (o : Core.CoreIdent) {f : StateFunc}
    (hf : Γ.findStateFunc? o.name = some f) (args : List LocExpr) :
    LocExpr.lower Γ (.read m (.stateAt (LExpr.mkApp ma (.op mo o oty) args) t) ty) s =
      LExpr.mkApp ma (f.callT Γ t) (args.map (LocExpr.lower Γ · t)) := by
  simp only [LocExpr.lower, Location.lower, LocExpr.lower_mkApp, hf]

/-- The body of the Core function `f$heap` of the state-reading function `f`: the erasure of the
body of `f`, each free variable annotated at its type among the formals (`StateFunc.formals`). -/
@[expose] def _root_.Cortex.StateFunc.bodyT (Γ : UnorderedProgram) (f : StateFunc) :
    Core.Expression.Expr :=
  (LocExpr.lower Γ f.body).annotateFvars fun x => (f.formals Γ).lookup x

/-- The Core function `f$heap` of the state-reading function `f`: the formals
`StateFunc.formals`, the erased output type of `f`, and the body `StateFunc.bodyT`. -/
@[expose] def _root_.Cortex.StateFunc.toFunc (Γ : UnorderedProgram) (f : StateFunc) :
    LFunc Core.CoreLParams :=
  LFuncG.mk ⟨f.heapName, ()⟩ (inputs := f.formals Γ) (output := eraseMono Γ f.output)
    (body := some (f.bodyT Γ))

/-- The actuals of `f$heap` at a call of the state-reading function `f` on `args`, now: the heap
variable, the globals `f` reads and the erased arguments. -/
@[expose] def _root_.Cortex.StateFunc.callArgs (Γ : UnorderedProgram) (f : StateFunc)
    (args : List LocExpr) : List Core.Expression.Expr :=
  (heapIdent :: f.globals.map (·.1)).map (fun g => .read Core.coreLoc g none) ++
    args.map (LocExpr.lower Γ ·)

/-- **A call of a state-reading function evaluates as its body.** Where the model interprets
`f$heap` as its body (`LFuncG.InterpConsistentBody`), the body is typed at the ground erased
output of `f`, the formals of `f$heap` are distinct and the body's free variables are formals
annotated at their types, and the actuals (the heap, the globals `f` reads and the arguments)
evaluate to values at the formals' types: the call of `f` on `args` evaluates to what the body
evaluates to with each formal bound to the value of its actual. -/
theorem ceval_call (Γ : UnorderedProgram) {f : StateFunc} {o : Core.CoreIdent}
    (hf : Γ.findStateFunc? o.name = some f) {M : Fac} {σ : Store} (m mo : Core.ExpressionMetadata)
    (oty : Option LMonoTy) (args : List LocExpr) {w : SemValue}
    (hc : (f.toFunc Γ).InterpConsistentBody M.model.tcInterp M.model.opInterp (f.bodyT Γ))
    (ht : (f.bodyT Γ).HasTypeA [] (f.toFunc Γ).output) (hg : (f.toFunc Γ).output.IsGround)
    (hn : ((f.toFunc Γ).inputs.map (·.1)).Nodup)
    (hb : ∀ x ty, (x, ty) ∈ (f.bodyT Γ).freeVars →
      ∃ τ, (x, τ) ∈ (f.toFunc Γ).inputs.toList ∧ ty = some τ)
    (ha : List.Rel₂ (fun u (p : Core.CoreIdent × LMonoTy) => ∃ v, u.denoteEval M σ = some v ∧
      v.tc = M.model.tcInterp ∧ v.sort.toMonoTy = p.2) (f.callArgs Γ args) (f.toFunc Γ).inputs)
    (he : (f.bodyT Γ).denoteEval M (fun z =>
      (Map.find? (((f.toFunc Γ).inputs.map (·.1)).zip (f.callArgs Γ args)) z).bind
        (·.denoteEval M σ)) = some w) :
    ceval Γ M σ (LExpr.mkApp m (.op mo o oty) args) = some w := by
  refine (LExpr.denoteEval_eqModuloMeta (T := Core.CoreLParams)
    ((LExpr.eqModuloMeta_iff (T := Core.CoreLParams)).2 ?_)).trans
    (LExpr.denoteEval_call_of_interpConsistentBody (m := Core.coreLoc) (m' := Core.coreLoc)
      hc ht hg hn hb ha he)
  simp only [eraseExpr, LocExpr.lower_mkApp, LocExpr.lower, hf, StateFunc.callT,
    StateFunc.callArgs, LExpr.eraseMetadata_mkApp, List.map_append, LExpr.mkApp_append]
  rfl

end

end Cortex.Sem
