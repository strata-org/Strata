/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Semantics
public import Strata.Languages.Cortex.SemanticsProps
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
  `quantRange_mapFvarNames` renames the range of a quantifier, which reads only the heap;
- the push laws `push_app`, `push_binop`, `push_eq`, `push_ite`, `push_field`, `push_elem` and
  `push_stateAt`, and `push_bvar`, `push_abs`, `push_quant` for bound variables (`push_quant`
  for a binder without tags whose range is the same at both stamps);
- `ceval_var_stamp`: a binder on a variable with the same value at both stamps changes nothing;
- `ceval_elem_eq_readElem`: a read of an element in an expression has the value that the
  `readElem` command reads;
- `push_call`: a binder on a call of a state-reading function binds the heap, the globals and
  the arguments of the call of `f$heap`;
- `ceval_call`: a call of a state-reading function evaluates as its body, with the formals bound
  to the values of the actuals.

Key definitions: `LocExpr.freeReads` (the variables and heap of the time-free reads) and
`LocExpr.boundNames` (the names read under the binders inside an expression); `StateFunc.toFunc`
(the Core function `f$heap` of a state-reading function, in `Semantics`), with its body
`StateFunc.bodyT` and the actuals of a call `StateFunc.callArgs`.
-/

namespace Cortex

open Lambda Sem

public section

mutual
/-- The variables of the time-free reads of a Cortex expression, with the heap variable for
each time-free read of a field or of an element. -/
@[expose] def LocExpr.freeReads : LocExpr → (rd : ReadsOf := noReads) → List Core.CoreIdent
  | .const _ _, _ => []
  | .op _ o _, rd => rd (.op o.name)
  | .bvar _ _, _ => []
  | .read _ l _, rd => Location.freeReads l rd
  | .abs _ _ _ e, rd => LocExpr.freeReads e rd
  | .quant _ _ _ ty tr e, rd =>
    LocExpr.freeReads tr rd ++ rd (.binder ty) ++ LocExpr.freeReads e rd
  | .app _ f e, rd => LocExpr.freeReads f rd ++ LocExpr.freeReads e rd
  | .ite _ c t e, rd => LocExpr.freeReads c rd ++ LocExpr.freeReads t rd ++ LocExpr.freeReads e rd
  | .eq _ a b, rd => LocExpr.freeReads a rd ++ LocExpr.freeReads b rd
/-- The variables of the time-free reads of the read of a location. -/
@[expose] def Location.freeReads : Location → (rd : ReadsOf := noReads) → List Core.CoreIdent
  | .var x, _ => [x]
  | .field r _, rd => heapIdent :: LocExpr.freeReads r rd
  | .elem a i, rd => heapIdent :: (LocExpr.freeReads a rd ++ LocExpr.freeReads i rd)
  | .stateAt _ _, _ => []
end

mutual
/-- The names that the erasure of a Cortex expression reads under the time binders it contains:
for each outermost binder `e@t`, the names `LocExpr.hfvs e t`. -/
@[expose] def LocExpr.boundNames : LocExpr → (rd : ReadsOf := noReads) → List Core.CoreIdent
  | .const _ _, _ => []
  | .op _ _ _, _ => []
  | .bvar _ _, _ => []
  | .read _ l _, rd => Location.boundNames l rd
  | .abs _ _ _ e, rd => LocExpr.boundNames e rd
  | .quant _ _ _ _ tr e, rd => LocExpr.boundNames tr rd ++ LocExpr.boundNames e rd
  | .app _ f e, rd => LocExpr.boundNames f rd ++ LocExpr.boundNames e rd
  | .ite _ c t e, rd =>
    LocExpr.boundNames c rd ++ LocExpr.boundNames t rd ++ LocExpr.boundNames e rd
  | .eq _ a b, rd => LocExpr.boundNames a rd ++ LocExpr.boundNames b rd
/-- The names that the erasure of the read of a location reads under the time binders it
contains. -/
@[expose] def Location.boundNames : Location → (rd : ReadsOf := noReads) → List Core.CoreIdent
  | .var _, _ => []
  | .field r _, rd => LocExpr.boundNames r rd
  | .elem a i, rd => LocExpr.boundNames a rd ++ LocExpr.boundNames i rd
  | .stateAt e t, rd => LocExpr.hfvs e t rd
end

mutual
/-- The name at the stamp `s` of a time-free read of an expression is a name its erasure at `s`
reads. -/
private theorem LocExpr.ident_mem_hfvs_of_freeReads (rd : ReadsOf) :
    ∀ (e : LocExpr) (s : StateLabel) (x : Core.CoreIdent),
    x ∈ e.freeReads rd → s.ident x ∈ LocExpr.hfvs e s rd
  | .const _ _, _, _, h => by simp [LocExpr.freeReads] at h
  | .op _ _ _, _, _, h => by
    simp only [LocExpr.freeReads, LocExpr.hfvs] at h ⊢; exact List.mem_map_of_mem h
  | .bvar _ _, _, _, h => by simp [LocExpr.freeReads] at h
  | .read _ l _, s, x, h => Location.ident_mem_hfvs_of_freeReads rd l s x h
  | .abs _ _ _ e, s, x, h => LocExpr.ident_mem_hfvs_of_freeReads rd e s x h
  | .quant _ _ _ _ tr e, s, x, h => by
    simp only [LocExpr.freeReads, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    exact h.imp (Or.imp (LocExpr.ident_mem_hfvs_of_freeReads rd tr s x) List.mem_map_of_mem)
      (LocExpr.ident_mem_hfvs_of_freeReads rd e s x)
  | .app _ f e, s, x, h => by
    simp only [LocExpr.freeReads, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    exact h.imp (LocExpr.ident_mem_hfvs_of_freeReads rd f s x)
      (LocExpr.ident_mem_hfvs_of_freeReads rd e s x)
  | .ite _ c t e, s, x, h => by
    simp only [LocExpr.freeReads, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    exact h.imp (Or.imp (LocExpr.ident_mem_hfvs_of_freeReads rd c s x)
      (LocExpr.ident_mem_hfvs_of_freeReads rd t s x))
      (LocExpr.ident_mem_hfvs_of_freeReads rd e s x)
  | .eq _ a b, s, x, h => by
    simp only [LocExpr.freeReads, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    exact h.imp (LocExpr.ident_mem_hfvs_of_freeReads rd a s x)
      (LocExpr.ident_mem_hfvs_of_freeReads rd b s x)
/-- The name at the stamp `s` of a time-free read of a location's read is a name its erasure at
`s` reads. -/
private theorem Location.ident_mem_hfvs_of_freeReads (rd : ReadsOf) :
    ∀ (l : Location) (s : StateLabel) (x : Core.CoreIdent),
    x ∈ l.freeReads rd → s.ident x ∈ Location.hfvs l s rd
  | .var _, _, _, h => by simp_all [Location.freeReads, Location.hfvs]
  | .field r _, s, x, h => by
    simp only [Location.freeReads, List.mem_cons] at h
    simp only [Location.hfvs, List.mem_cons]
    exact h.imp (congrArg s.ident) (LocExpr.ident_mem_hfvs_of_freeReads rd r s x)
  | .elem a i, s, x, h => by
    simp only [Location.freeReads, List.mem_cons, List.mem_append] at h
    simp only [Location.hfvs, List.mem_cons, List.mem_append]
    exact h.imp (congrArg s.ident) (Or.imp (LocExpr.ident_mem_hfvs_of_freeReads rd a s x)
      (LocExpr.ident_mem_hfvs_of_freeReads rd i s x))
  | .stateAt _ _, _, _, h => by simp [Location.freeReads] at h
end

mutual
/-- A name read under a time binder of an expression is a name its erasure reads, at every
ambient stamp. -/
private theorem LocExpr.mem_hfvs_of_boundNames (rd : ReadsOf) :
    ∀ (e : LocExpr) (s : StateLabel) (x : Core.CoreIdent),
    x ∈ e.boundNames rd → x ∈ LocExpr.hfvs e s rd
  | .const _ _, _, _, h => by simp [LocExpr.boundNames] at h
  | .op _ _ _, _, _, h => by simp [LocExpr.boundNames] at h
  | .bvar _ _, _, _, h => by simp [LocExpr.boundNames] at h
  | .read _ l _, s, x, h => Location.mem_hfvs_of_boundNames rd l s x h
  | .abs _ _ _ e, s, x, h => LocExpr.mem_hfvs_of_boundNames rd e s x h
  | .quant _ _ _ _ tr e, s, x, h => by
    simp only [LocExpr.boundNames, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    exact h.imp (.inl ∘ LocExpr.mem_hfvs_of_boundNames rd tr s x)
      (LocExpr.mem_hfvs_of_boundNames rd e s x)
  | .app _ f e, s, x, h => by
    simp only [LocExpr.boundNames, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    exact h.imp (LocExpr.mem_hfvs_of_boundNames rd f s x) (LocExpr.mem_hfvs_of_boundNames rd e s x)
  | .ite _ c t e, s, x, h => by
    simp only [LocExpr.boundNames, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    exact h.imp (Or.imp (LocExpr.mem_hfvs_of_boundNames rd c s x)
      (LocExpr.mem_hfvs_of_boundNames rd t s x)) (LocExpr.mem_hfvs_of_boundNames rd e s x)
  | .eq _ a b, s, x, h => by
    simp only [LocExpr.boundNames, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    exact h.imp (LocExpr.mem_hfvs_of_boundNames rd a s x) (LocExpr.mem_hfvs_of_boundNames rd b s x)
/-- A name read under a time binder of a location's read is a name its erasure reads, at every
ambient stamp. -/
private theorem Location.mem_hfvs_of_boundNames (rd : ReadsOf) :
    ∀ (l : Location) (s : StateLabel) (x : Core.CoreIdent),
    x ∈ l.boundNames rd → x ∈ Location.hfvs l s rd
  | .var _, _, _, h => by simp [Location.boundNames] at h
  | .field r _, s, x, h => List.mem_cons_of_mem _ (LocExpr.mem_hfvs_of_boundNames rd r s x h)
  | .elem a i, s, x, h => by
    simp only [Location.boundNames, List.mem_append] at h
    simp only [Location.hfvs, List.mem_cons, List.mem_append]
    exact .inr (h.imp (LocExpr.mem_hfvs_of_boundNames rd a s x) (LocExpr.mem_hfvs_of_boundNames rd
        i s x))
  | .stateAt _ _, _, _, h => h
end

mutual
/-- A time-pure expression reads no name under a time binder. -/
theorem LocExpr.boundNames_of_timePure (rd : ReadsOf) : ∀ e : LocExpr, e.timePure = true →
    e.boundNames rd = []
  | .const _ _, _ => rfl
  | .op _ _ _, _ => rfl
  | .bvar _ _, _ => rfl
  | .read _ l _, h => Location.boundNames_of_timePure rd l h
  | .abs _ _ _ e, h => LocExpr.boundNames_of_timePure rd e h
  | .quant _ _ _ _ tr e, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    simp only [LocExpr.boundNames, List.append_nil, LocExpr.boundNames_of_timePure rd tr h.1,
      LocExpr.boundNames_of_timePure rd e h.2]
  | .app _ f e, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    simp only [LocExpr.boundNames, List.append_nil, LocExpr.boundNames_of_timePure rd f h.1,
      LocExpr.boundNames_of_timePure rd e h.2]
  | .ite _ c t e, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    simp only [LocExpr.boundNames, List.append_nil, LocExpr.boundNames_of_timePure rd c h.1.1,
      LocExpr.boundNames_of_timePure rd t h.1.2, LocExpr.boundNames_of_timePure rd e h.2]
  | .eq _ a b, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    simp only [LocExpr.boundNames, List.append_nil, LocExpr.boundNames_of_timePure rd a h.1,
      LocExpr.boundNames_of_timePure rd b h.2]
/-- A time-pure location's read reads no name under a time binder. -/
theorem Location.boundNames_of_timePure (rd : ReadsOf) : ∀ l : Location, l.timePure = true →
    l.boundNames rd = []
  | .var _, _ => rfl
  | .field r _, h => LocExpr.boundNames_of_timePure rd r h
  | .elem a i, h => by
    simp only [Location.timePure, Bool.and_eq_true] at h
    simp only [Location.boundNames, List.append_nil, LocExpr.boundNames_of_timePure rd a h.1,
      LocExpr.boundNames_of_timePure rd i h.2]
  | .stateAt _ _, h => by simp [Location.timePure] at h
end

/-- Renaming the free names of an application renames the function and the arguments. -/
theorem mapFvarNames_mkApp (g : Core.CoreIdent → Core.CoreIdent)
    (m : Core.ExpressionMetadata) : ∀ (fn : Core.Expression.Expr) (as : List Core.Expression.Expr),
    LExpr.mapFvarNames (T := Core.CoreLParams) g (LExpr.mkApp m fn as) =
      LExpr.mkApp m (LExpr.mapFvarNames g fn) (as.map (LExpr.mapFvarNames g))
  | _, [] => rfl
  | fn, a :: as => by simp only [LExpr.mkApp, List.map_cons, mapFvarNames_mkApp g m (.app m fn a)
      as, LExpr.mapFvarNames_app]

/-- Renaming the free names of a fold of disjunctions renames each disjunct. -/
theorem mapFvarNames_foldl_orT (g : Core.CoreIdent → Core.CoreIdent) :
    ∀ (es : List CExpr) (e : CExpr),
    LExpr.mapFvarNames (T := Core.CoreLParams) g (es.foldl (boolOpT "Bool.Or") e) =
      (es.map (LExpr.mapFvarNames g)).foldl (boolOpT "Bool.Or") (LExpr.mapFvarNames g e)
  | [], _ => rfl
  | a :: es, e => by
    simp only [List.foldl_cons, List.map_cons, mapFvarNames_foldl_orT g es]
    simp [boolOpT]

/-- Renaming the free names of a tag test renames those of the tested object. -/
theorem mapFvarNames_tagInT (g : Core.CoreIdent → Core.CoreIdent) (o : CExpr) (ns : List String) :
    LExpr.mapFvarNames (T := Core.CoreLParams) g (tagInT o ns) =
      tagInT (LExpr.mapFvarNames g o) ns := by
  cases ns with
  | nil => simp [tagInT]
  | cons n ns =>
    simp only [tagInT, List.map_cons, mapFvarNames_foldl_orT, List.map_map]
    simp [Function.comp_def, tagOfT, tagNameT, apiCall, LExpr.mkApp]

section GuardMap
variable {L : Type} (F : GExpr L → GExpr L)
  (hop : ∀ m o ty, F (.op m o ty) = .op m o ty)
  (hc : ∀ m c, F (.const m c) = .const m c)
  (heq : ∀ m a b, F (.eq m a b) = .eq m (F a) (F b))
  (h1 : ∀ m m' o ty a, F (.app m (.op m' o ty) a) = .app m (.op m' o ty) (F a))
  (h2 : ∀ m m' m'' o ty a b,
    F (.app m (.app m' (.op m'' o ty) a) b) = .app m (.app m' (.op m'' o ty) (F a)) (F b))
include hop hc heq h1 h2

/-- A map of terms that keeps operators and constants and maps the arguments of equations and of
operators applied to one or two arguments maps the guard of a quantifier body (`guardObj`)
through its heap, its object and its body. -/
theorem guardObj_map (Γ : UnorderedProgram) (ty : Option LMonoTy) (k : Lambda.QuantifierKind)
    (h o b : GExpr L) : F (guardObj Γ ty k h o b) = guardObj Γ ty k (F h) (F o) (F b) := by
  have hor : ∀ (es : List (GExpr L)) (e : GExpr L),
      F (es.foldl (boolOpT "Bool.Or") e) = (es.map F).foldl (boolOpT "Bool.Or") (F e) := by
    intro es; induction es with
    | nil => intro e; rfl
    | cons a es ih =>
      intro e
      simp only [List.foldl_cons, List.map_cons, ih]
      exact congrArg (List.foldl (boolOpT "Bool.Or") · _) (h2 ..)
  have htag : ∀ ns, F (tagInT o ns) = tagInT (F o) ns := by
    intro ns; cases ns with
    | nil => exact hc ..
    | cons n ns =>
      simp only [tagInT, List.map_cons, hor, List.map_map]
      congr 1
      · simp only [heq, tagOfT, apiCall, LExpr.mkApp, h1, hop,
          tagNameT]
      · apply List.map_congr_left; intro n _
        simp only [Function.comp_apply, heq, tagOfT, apiCall, LExpr.mkApp,
          h1, hop, tagNameT]
  have hb : ∀ n a b, F (boolOpT n a b) = boolOpT n (F a) (F b) := fun _ _ _ => h2 ..
  have hal : ∀ a b, F (allocatedT a b) = allocatedT (F a) (F b) := fun _ _ => h2 ..
  unfold guardObj
  split
  · cases k <;> simp only [guardQ, hb, hal, htag]
  · rfl
end GuardMap

/-- The guard of a quantifier body (`guardObj`) determines the body. -/
theorem guardObj_inj {L : Type} {Γ : UnorderedProgram} {ty : Option LMonoTy}
    {k : Lambda.QuantifierKind} {h o b b' : GExpr L} :
    guardObj Γ ty k h o b = guardObj Γ ty k h o b' ↔ b = b' := by
  unfold guardObj
  split
  · cases k <;> simp [guardQ, boolOpT]
  · rfl

section GuardAll
variable {L : Type} (P : GExpr L → Bool)
  (hop : ∀ m o ty, P (.op m o ty) = true)
  (hc : ∀ m c, P (.const m c) = true)
  (heq : ∀ m a b, P (.eq m a b) = (P a && P b))
  (h1 : ∀ m m' o ty a, P (.app m (.op m' o ty) a) = P a)
  (h2 : ∀ m m' m'' o ty a b, P (.app m (.app m' (.op m'' o ty) a) b) = (P a && P b))
include hop hc heq h1 h2

/-- A test of terms that holds of operators and constants and of equations and operators applied
to one or two arguments when it holds of their arguments holds of the guard of a quantifier body
(`guardObj`) when it holds of its heap, its object and its body. -/
theorem guardObj_all (Γ : UnorderedProgram) (ty : Option LMonoTy) (k : Lambda.QuantifierKind)
    {h o b : GExpr L} (hh : P h = true) (ho : P o = true) (hb : P b = true) :
    P (guardObj Γ ty k h o b) = true := by
  have hor : ∀ (es : List (GExpr L)) (e : GExpr L), P e = true → (∀ a ∈ es, P a = true) →
      P (es.foldl (boolOpT "Bool.Or") e) = true := by
    intro es; induction es with
    | nil => intro e he _; exact he
    | cons a es ih =>
      intro e he ha
      exact ih _ ((h2 ..).trans (by simp [he, ha a (.head _)])) fun x hx => ha x (.tail _ hx)
  have heqt : ∀ n, P (.eq Core.coreLoc (tagOfT o) (tagNameT n)) = true := fun n =>
    (heq ..).trans (by
      rw [show P (tagOfT o) = P o from h1 .., show P (tagNameT n : GExpr L) = true from hop ..]
      simp [ho])
  have htag : ∀ ns, P (tagInT o ns) = true := by
    intro ns; cases ns with
    | nil => exact hc ..
    | cons n ns =>
      simp only [tagInT, List.map_cons]
      exact hor _ _ (heqt n) fun a ha => by
        obtain ⟨n', -, rfl⟩ := List.mem_map.1 ha; exact heqt n'
  have hal : P (allocatedT h o) = true := (h2 ..).trans (by simp [hh, ho])
  have hand : ∀ ns, P (boolOpT "Bool.And" (allocatedT h o) (tagInT o ns)) = true := fun ns =>
    (h2 ..).trans (by simp [hal, htag])
  unfold guardObj
  split
  · cases k
    · exact (h2 ..).trans (by simp [hand, hb])
    · exact (h2 ..).trans (by simp [hand, hb])
  · exact hb
end GuardAll

/-- Renaming the free names of a guarded quantifier body renames those of the heap, the object
and the body. -/
theorem mapFvarNames_guardObj (g : Core.CoreIdent → Core.CoreIdent) (Γ : UnorderedProgram)
    (ty : Option LMonoTy) (k : QuantifierKind) (h o b : CExpr) :
    LExpr.mapFvarNames (T := Core.CoreLParams) g (guardObj Γ ty k h o b) =
      guardObj Γ ty k (LExpr.mapFvarNames g h) (LExpr.mapFvarNames g o)
        (LExpr.mapFvarNames g b) := by
  unfold guardObj
  split
  · cases k <;>
      simp [guardQ, boolOpT, allocatedT, apiCall, LExpr.mkApp, mapFvarNames_tagInT]
  · rfl

/-- Renaming the free names of a constraint part of a closed term (`conAt`) renames its heap. -/
theorem mapFvarNames_conAt (g : Core.CoreIdent → Core.CoreIdent) {c : CExpr}
    (hc : c.freeVars = []) (red : Bool) (h : CExpr) :
    LExpr.mapFvarNames (T := Core.CoreLParams) g (conAt c red h) =
      conAt c red (LExpr.mapFvarNames (T := Core.CoreLParams) g h) := by
  have hfix := mapFvarNames_of_fixed g c fun x ty hx => by rw [hc] at hx; cases hx
  cases red <;> simp [conAt, hfix]

/-- **Renaming a range**: a renaming that sends the heap at the stamp `s` to the heap at `t`,
when the range reads the heap (`rangeReadsHeap`), sends the range at `s` (`quantRange`) to the
range at `t`: a range reads only the heap at its stamp. -/
theorem quantRange_mapFvarNames (g : Core.CoreIdent → Core.CoreIdent) {Γ : UnorderedProgram}
    {ty : Option LMonoTy} {s t : StateLabel}
    (hh : rangeReadsHeap Γ ty = true → g (s.ident heapIdent) = t.ident heapIdent) :
    (quantRange Γ ty s).map (LExpr.mapFvarNames (T := Core.CoreLParams) g) =
      quantRange Γ ty t := by
  have hrr : ∀ r, quantRange Γ ty .current = some r → (heapIdent, none) ∈ r.freeVars →
      g (s.ident heapIdent) = t.ident heapIdent := fun r hr hm =>
    hh (by simp only [rangeReadsHeap, hr, Option.any_some, List.any_eq_true, beq_iff_eq]
           exact ⟨_, hm, rfl⟩)
  cases hs : quantRange Γ ty s with
  | none =>
    cases ht : quantRange Γ ty t with
    | none => rfl
    | some r =>
      rcases quantRange_cases ht with ⟨u, hu⟩ | ⟨b, c, red, -, hu⟩ | ⟨c, red, -, hu⟩ <;>
        rw [hu s] at hs <;> cases hs
  | some r =>
    rcases quantRange_cases hs with ⟨u, hu⟩ | ⟨b, c, red, hc, hu⟩ | ⟨c, red, hc, hu⟩
    · have hg := hrr _ (hu .current) (by rw [freeVars_nullRangeT_bvar]; simp [StateLabel.ident_current])
      rw [hu s, Option.some.injEq] at hs; subst hs
      rw [hu t]
      simp [nullRangeT, boolOpT, isNullT, allocatedT, nullableValueT, apiCall, LExpr.mkApp, hg]
    · have hg := hrr _ (hu .current) (by
        simp [boolOpT, freeVars_classRange_bvar, StateLabel.ident_current])
      rw [hu s, Option.some.injEq] at hs; subst hs
      rw [hu t]
      simp [boolOpT, classRange, allocatedT, apiCall, LExpr.mkApp, mapFvarNames_tagInT, hg,
        mapFvarNames_conAt g hc]
    · rw [hu s, Option.some.injEq] at hs; subst hs
      rw [hu t, Option.map_some, mapFvarNames_conAt g hc]
      cases red with
      | false => rfl
      | true =>
        have hg := hrr _ (hu .current) (by simp [freeVars_conAt hc, StateLabel.ident_current])
        simp [hg]

/-- A renaming that keeps the heap variable keeps the guard of a range at `current`. -/
theorem guardRange_mapFix {Γ : UnorderedProgram} {R : Core.CoreIdent → Core.CoreIdent}
    (hR : R heapIdent = heapIdent) (ty : Option LMonoTy) (k : QuantifierKind) (b : CExpr) :
    LExpr.mapFvarNames (T := Core.CoreLParams) R (guardRange Γ ty k .current b) =
      guardRange Γ ty k .current (LExpr.mapFvarNames R b) := by
  have h := quantRange_mapFvarNames R (Γ := Γ) (ty := ty) (s := .current) (t := .current)
    (fun _ => by simpa [StateLabel.ident] using hR)
  rw [mapFvarNames_guardRange]
  unfold guardRange
  cases hq : quantRange Γ ty .current with
  | none => rfl
  | some r =>
    rw [hq] at h
    simp only [Option.map_some, Option.some.injEq] at h
    simp only [Option.elim, h]

mutual
/-- Renaming the free names of the erasure of `e`
at the stamp `s` by `g` gives its erasure at the stamp `t`, when `g` sends the name at `s` of each
time-free read of `e` to its name at `t` and fixes every name read under a binder inside `e`. -/
theorem LocExpr.mapFvarNames_lower (Γ : UnorderedProgram)
    (g : Core.CoreIdent → Core.CoreIdent) :
    ∀ (e : LocExpr) (s t : StateLabel), (∀ x ∈ e.freeReads Γ.sfReads, g (s.ident x) = t.ident x) →
    (∀ x ∈ e.boundNames Γ.sfReads, g x = x) →
    LExpr.mapFvarNames (T := Core.CoreLParams) g (LocExpr.lower Γ e s) = LocExpr.lower Γ e t
  | .const _ _, _, _, _, _ => by simp only [LocExpr.lower, LExpr.mapFvarNames_const]
  | .op _ o _, s, t, hf, _ => by
    simp only [LocExpr.lower]
    cases h : Γ.findStateFunc? o.name with
    | none => simp only [LExpr.mapFvarNames_op]
    | some f =>
      simp only [LocExpr.freeReads, UnorderedProgram.sfReads, h, Option.map_some,
        Option.getD_some] at hf
      simp only [StateFunc.callT, mapFvarNames_mkApp, LExpr.mapFvarNames_op, List.map_map]
      congr 1
      exact List.map_congr_left fun x hx => by simp [hf x hx]
  | .bvar _ _, _, _, _, _ => by simp only [LocExpr.lower, LExpr.mapFvarNames_bvar]
  | .read m l ty, s, t, hf, hb => Location.mapFvarNames_lower Γ g m ty l s t hf hb
  | .abs _ _ _ e, s, t, hf, hb => by
    simp only [LocExpr.lower, LExpr.mapFvarNames_abs,
      LocExpr.mapFvarNames_lower Γ g e s t hf hb]
  | .quant _ k _ ty tr e, s, t, hf, hb => by
    simp only [LocExpr.freeReads, LocExpr.boundNames, List.mem_append] at hf hb
    have ihe := LocExpr.mapFvarNames_lower Γ g e s t (fun x h => hf x (.inr h))
      (fun x h => hb x (.inr h))
    have hrq := quantRange_mapFvarNames g (Γ := Γ) (ty := ty) (s := s) (t := t) fun hrr =>
      hf heapIdent (.inl (.inr (by simp [UnorderedProgram.sfReads, hrr])))
    have hr : LExpr.mapFvarNames (T := Core.CoreLParams) g
        (guardRange Γ ty k s (LocExpr.lower Γ e s)) = guardRange Γ ty k t (LocExpr.lower Γ e t) := by
      rw [mapFvarNames_guardRange, ihe, guardRange, ← hrq]
      cases quantRange Γ ty s <;> simp
    simp only [LocExpr.lower, LExpr.mapFvarNames_quant, mapFvarNames_guardObj,
      LocExpr.mapFvarNames_lower Γ g tr s t (fun x h => hf x (.inl (.inl h)))
        (fun x h => hb x (.inl h)),
      hr, LExpr.mapFvarNames_bvar, LExpr.mapFvarNames_read]
    unfold guardObj
    split
    · rename_i hty
      have hh : g (s.ident heapIdent) = t.ident heapIdent :=
        hf heapIdent (.inl (.inr (by simp [UnorderedProgram.sfReads, hty])))
      simp [hh]
    · rfl
  | .app _ f e, s, t, hf, hb => by
    simp only [LocExpr.freeReads, LocExpr.boundNames, List.mem_append] at hf hb
    simp only [LocExpr.lower, LExpr.mapFvarNames_app,
      LocExpr.mapFvarNames_lower Γ g f s t (fun x h => hf x (.inl h)) (fun x h => hb x (.inl h)),
      LocExpr.mapFvarNames_lower Γ g e s t (fun x h => hf x (.inr h)) (fun x h => hb x (.inr h))]
  | .ite _ c a b, s, t, hf, hb => by
    simp only [LocExpr.freeReads, LocExpr.boundNames, List.mem_append] at hf hb
    simp only [LocExpr.lower, LExpr.mapFvarNames_ite,
      LocExpr.mapFvarNames_lower Γ g c s t (fun x h => hf x (.inl (.inl h)))
        (fun x h => hb x (.inl (.inl h))),
      LocExpr.mapFvarNames_lower Γ g a s t (fun x h => hf x (.inl (.inr h)))
        (fun x h => hb x (.inl (.inr h))),
      LocExpr.mapFvarNames_lower Γ g b s t (fun x h => hf x (.inr h)) (fun x h => hb x (.inr h))]
  | .eq _ a b, s, t, hf, hb => by
    simp only [LocExpr.freeReads, LocExpr.boundNames, List.mem_append] at hf hb
    simp only [LocExpr.lower, LExpr.mapFvarNames_eq,
      LocExpr.mapFvarNames_lower Γ g a s t (fun x h => hf x (.inl h)) (fun x h => hb x (.inl h)),
      LocExpr.mapFvarNames_lower Γ g b s t (fun x h => hf x (.inr h)) (fun x h => hb x (.inr h))]
/-- Renaming the free names of the erasure of a
location's read at the stamp `s` by `g` gives its erasure at the stamp `t`, under the conditions
of `LocExpr.mapFvarNames_lower`. -/
theorem Location.mapFvarNames_lower (Γ : UnorderedProgram)
    (g : Core.CoreIdent → Core.CoreIdent)
    (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ (l : Location) (s t : StateLabel), (∀ x ∈ l.freeReads Γ.sfReads, g (s.ident x) = t.ident x) →
    (∀ x ∈ l.boundNames Γ.sfReads, g x = x) →
    LExpr.mapFvarNames (T := Core.CoreLParams) g (Location.lower Γ m ty l s) =
      Location.lower Γ m ty l t
  | .var x, s, t, hf, _ => by
    simp [Location.lower, hf x (List.mem_singleton_self x)]
  | .field r f, s, t, hf, hb => by
    simp only [Location.freeReads, List.mem_cons] at hf
    have hh := hf heapIdent (.inl rfl)
    have hr := LocExpr.mapFvarNames_lower Γ g r s t (fun x h => hf x (.inr h)) hb
    simp only [Location.lower]
    split <;> simp [readT, apiCall, fieldConst, unsupportedRead, unsupportedTerm, LExpr.mkApp,
      hh, hr]
  | .elem a i, s, t, hf, hb => by
    simp only [Location.freeReads, Location.boundNames, List.mem_cons, List.mem_append] at hf hb
    have hh := hf heapIdent (.inl rfl)
    have ha := LocExpr.mapFvarNames_lower Γ g a s t (fun x h => hf x (.inr (.inl h)))
      (fun x h => hb x (.inl h))
    have hi := LocExpr.mapFvarNames_lower Γ g i s t (fun x h => hf x (.inr (.inr h)))
      (fun x h => hb x (.inr h))
    simp only [Location.lower]
    split <;> simp [elemAtT, selectT, readT, apiCall, elemsField, unsupportedRead,
      unsupportedTerm, LExpr.mkApp, hh, ha, hi]
  | .stateAt e u, _, _, _, hb => by
    simp only [Location.lower]
    exact LocExpr.mapFvarNames_lower Γ g e u u
      (fun x h => hb _ (LocExpr.ident_mem_hfvs_of_freeReads Γ.sfReads e u x h))
      (fun x h => hb x (LocExpr.mem_hfvs_of_boundNames Γ.sfReads e u x h))
end

/-- The erasure of a time-pure expression at the
stamp `t` is its erasure at the current stamp with every free name `x` renamed to `t.ident x`. -/
theorem LocExpr.lower_stamp (Γ : UnorderedProgram)
    (e : LocExpr) (t : StateLabel)
    (he : e.timePure = true) :
    LocExpr.lower Γ e t = LExpr.mapFvarNames (T := Core.CoreLParams) t.ident (LocExpr.lower Γ e) :=
  (LocExpr.mapFvarNames_lower Γ t.ident e .current t (fun _ _ => rfl)
    (by simp [LocExpr.boundNames_of_timePure Γ.sfReads e he])).symm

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

/-- A time binder `e@t` evaluates as `e` in the
store read through a renaming `g` that sends each time-free read of `e` to its name at `t` and
fixes every name read under a binder inside `e`. -/
theorem ceval_stamp_of (Γ : UnorderedProgram)
    (f : Fac) (σ : Store) (m : Core.ExpressionMetadata)
    (ty : Option LMonoTy) (e : LocExpr) (t : StateLabel) (g : Core.CoreIdent → Core.CoreIdent)
    (hf : ∀ x ∈ e.freeReads Γ.sfReads, g x = t.ident x) (hb : ∀ x ∈ e.boundNames
        Γ.sfReads, g x = x) :
    ceval Γ f σ (.read m (.stateAt e t) ty) = ceval Γ f (σ ∘ g) e := by
  show Core.Expression.eval f σ (LocExpr.lower Γ e t) = _
  rw [← LocExpr.mapFvarNames_lower Γ g e .current t hf hb]
  exact ceval_rename f σ g _

/-- A time binder `e@t` on a time-pure expression
evaluates as `e` in the store read through `t.ident`: every read of `e` reads the name of its
variable, or of the heap, at `t`. -/
theorem ceval_stamp (Γ : UnorderedProgram)
    (f : Fac) (σ : Store) (m : Core.ExpressionMetadata)
    (ty : Option LMonoTy) (e : LocExpr) (t : StateLabel) (he : e.timePure = true) :
    ceval Γ f σ (.read m (.stateAt e t) ty) = ceval Γ f (σ ∘ t.ident) e :=
  ceval_stamp_of Γ f σ m ty e t t.ident (fun _ _ => rfl)
    (by simp [LocExpr.boundNames_of_timePure Γ.sfReads e he])

/-- A time binder on a variable that has the same
value at the stamp `t` as now changes nothing: `x@t` and `x` evaluate alike. -/
theorem ceval_var_stamp (Γ : UnorderedProgram)
    (f : Fac) (σ : Store)
    (m mx : Core.ExpressionMetadata) (ty tx : Option LMonoTy) (x : Core.CoreIdent) (t : StateLabel)
    (hx : σ (t.ident x) = σ x) :
    ceval Γ f σ (.read m (.stateAt (.read mx (.var x) tx) t) ty) =
      ceval Γ f σ (.read mx (.var x) tx) := by
  have hs : ceval Γ f σ (.read m (.stateAt (.read mx (.var x) tx) t) ty) =
      ceval Γ f (σ ∘ t.ident) (.read mx (.var x) tx) := by
    show Core.Expression.eval f σ (LocExpr.lower Γ (.read mx (.var x) tx) t) =
      Core.Expression.eval f (σ ∘ t.ident) (LocExpr.lower Γ (.read mx (.var x) tx))
    rw [← ceval_rename]
    simp [LocExpr.lower, Location.lower]
  rw [hs]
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

/-- A time binder on a quantifier whose binder type is not over objects (`binderTags`) binds its
trigger and its body, whose bound variables it leaves unchanged, when the binder ranges over the
same values at both stamps (`quantRange`). A quantifier over objects reads the heap at its own
stamp, which the time binder sets, and so does a range that reads the heap. -/
theorem push_quant (Γ : UnorderedProgram) (s t : StateLabel) (m mq : Core.ExpressionMetadata)
    (ty : Option LMonoTy) (k : QuantifierKind) (n : String) (qty : Option LMonoTy)
    (tr e : LocExpr) (hq : binderTags Γ qty = none)
    (hr : quantRange Γ qty t = quantRange Γ qty s) :
    LocExpr.lower Γ (.read m (.stateAt (.quant mq k n qty tr e) t) ty) s =
      LocExpr.lower Γ (.quant mq k n qty (.read m (.stateAt tr t) ty)
        (.read m (.stateAt e t) ty)) s := by
  simp [LocExpr.lower, Location.lower, guardObj, hq, guardRange, hr]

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
