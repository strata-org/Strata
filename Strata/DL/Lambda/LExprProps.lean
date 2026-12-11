/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import all Strata.DL.Lambda.LExprWFProps

public import Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryProps
public import Strata.DL.Lambda.FactoryWF
import Strata.Util.PtrCacheProps

/-!
## Basic `LExpr.getVars` properties

Structural lemmas relating `LExpr.getVars` (the free variables of an expression)
to the various substitution and decomposition operations on `LExpr`. These are
factored out of `LExprEvalProps` so they can be reused independently of the
evaluator. Also: the type of a constant has no free type variables
(`LConst.ty_freeVars`), and the literals of a list of arguments (`LExpr.constArgs?`) do not
depend on metadata (`LExpr.constArgs?_eraseMetadata`). Renaming operators leaves an expression
unchanged when the renaming keeps its operators and those of its datatype values
(`LExpr.renameOps_eq_self`, `LConst.renameData_eq_self`, `LExpr.renameOps_id`, with
`dataRen_of_keep`), and keeps the literals of a list of arguments
(`LExpr.constArgs?_renameOps`).
-/

namespace Lambda
open Strata

variable {Tbase : LExprParams}
  [DecidableEq Tbase.IDMeta]

/-- Every `LExpr` has strictly positive `sizeOf`. -/
theorem LExpr.sizeOf_pos {T} (e : LExpr T) : 0 < sizeOf e := by
  cases e <;> simp <;> omega

omit [DecidableEq Tbase.IDMeta] in
/-- Rewriting annotations by `f` rewrites each binder annotation by `f`. -/
theorem binderAnnotations_replaceUserProvidedType (e : LExpr Tbase.mono)
    (f : LMonoTy → LMonoTy) :
    LExpr.binderAnnotations (LExpr.replaceUserProvidedType e f) =
      (LExpr.binderAnnotations e).map f := by
  induction e with
  | const | op | bvar | fvar => rfl
  | abs _ _ ty _ ih =>
    cases ty <;> simp [LExpr.replaceUserProvidedType, LExpr.binderAnnotations, ih]
  | quant _ _ _ ty _ _ iht ihb =>
    cases ty <;> simp [LExpr.replaceUserProvidedType, LExpr.binderAnnotations, iht, ihb]
  | app _ _ _ ih1 ih2 =>
    simp only [LExpr.replaceUserProvidedType, LExpr.binderAnnotations, ih1, ih2,
      List.map_append]
  | ite _ _ _ _ ih1 ih2 ih3 =>
    simp only [LExpr.replaceUserProvidedType, LExpr.binderAnnotations, ih1, ih2, ih3,
      List.map_append]
  | eq _ _ _ ih1 ih2 =>
    simp only [LExpr.replaceUserProvidedType, LExpr.binderAnnotations, ih1, ih2,
      List.map_append]

omit [DecidableEq Tbase.IDMeta] in
/-- Rewriting annotations by `f` rewrites each free-variable annotation by `f`. -/
theorem fvarAnnotations_replaceUserProvidedType (e : LExpr Tbase.mono)
    (f : LMonoTy → LMonoTy) :
    LExpr.fvarAnnotations (LExpr.replaceUserProvidedType e f) =
      (LExpr.fvarAnnotations e).map f := by
  induction e with
  | const | op | bvar => rfl
  | fvar _ _ ty =>
    cases ty <;> simp [LExpr.replaceUserProvidedType, LExpr.fvarAnnotations]
  | abs _ _ _ _ ih =>
    simp only [LExpr.replaceUserProvidedType, LExpr.fvarAnnotations, ih]
  | quant _ _ _ _ _ _ iht ihb =>
    simp only [LExpr.replaceUserProvidedType, LExpr.fvarAnnotations, iht, ihb,
      List.map_append]
  | app _ _ _ ih1 ih2 =>
    simp only [LExpr.replaceUserProvidedType, LExpr.fvarAnnotations, ih1, ih2,
      List.map_append]
  | ite _ _ _ _ ih1 ih2 ih3 =>
    simp only [LExpr.replaceUserProvidedType, LExpr.fvarAnnotations, ih1, ih2, ih3,
      List.map_append]
  | eq _ _ _ ih1 ih2 =>
    simp only [LExpr.replaceUserProvidedType, LExpr.fvarAnnotations, ih1, ih2,
      List.map_append]

/-- `substFvarsLifting.go` depends only on the substitution map's values at the
    free variables of `e`. -/
theorem substFvarsLifting_go_congr
    (sm₁ sm₂ : Map Tbase.Identifier (LExpr Tbase.mono))
    (e : LExpr Tbase.mono) (depth : Nat)
    (h : ∀ x ∈ LExpr.LExpr.getVars e, Map.find? sm₁ x = Map.find? sm₂ x) :
    LExpr.substFvarsLifting.go sm₁ e depth = LExpr.substFvarsLifting.go sm₂ e depth := by
  suffices H : ∀ (e : LExpr Tbase.mono) (depth : Nat),
      (∀ x ∈ LExpr.LExpr.getVars e, Map.find? sm₁ x = Map.find? sm₂ x) →
      LExpr.substFvarsLifting.go sm₁ e depth = LExpr.substFvarsLifting.go sm₂ e depth from
    H e depth h
  intro e
  induction e with
  | const _ _ => intro depth _; rfl
  | op _ _ _ => intro depth _; rfl
  | bvar _ _ => intro depth _; rfl
  | fvar m name ty =>
    intro depth hh
    simp only [LExpr.substFvarsLifting.go]
    rw [hh name (by simp [LExpr.LExpr.getVars])]
  | abs m nm ty body ih =>
    intro depth hh
    simp only [LExpr.substFvarsLifting.go]
    rw [ih (depth+1) (by intro x hx; exact hh x hx)]
  | quant m qk nm ty tr body iht ihb =>
    intro depth hh
    simp only [LExpr.substFvarsLifting.go]
    rw [iht (depth+1) (by intro x hx; exact hh x (by simp only [LExpr.LExpr.getVars, List.mem_append]; exact Or.inl hx)),
        ihb (depth+1) (by intro x hx; exact hh x (by simp only [LExpr.LExpr.getVars, List.mem_append]; exact Or.inr hx))]
  | app m fn e' ihf ihe =>
    intro depth hh
    simp only [LExpr.substFvarsLifting.go]
    rw [ihf depth (by intro x hx; exact hh x (by simp only [LExpr.LExpr.getVars, List.mem_append]; exact Or.inl hx)),
        ihe depth (by intro x hx; exact hh x (by simp only [LExpr.LExpr.getVars, List.mem_append]; exact Or.inr hx))]
  | eq m e1 e2 ih1 ih2 =>
    intro depth hh
    simp only [LExpr.substFvarsLifting.go]
    rw [ih1 depth (by intro x hx; exact hh x (by simp only [LExpr.LExpr.getVars, List.mem_append]; exact Or.inl hx)),
        ih2 depth (by intro x hx; exact hh x (by simp only [LExpr.LExpr.getVars, List.mem_append]; exact Or.inr hx))]
  | ite m c t f ihc iht ihf =>
    intro depth hh
    simp only [LExpr.substFvarsLifting.go]
    rw [ihc depth (by intro x hx; exact hh x (by simp only [LExpr.LExpr.getVars, List.mem_append]; exact Or.inl (Or.inl hx))),
        iht depth (by intro x hx; exact hh x (by simp only [LExpr.LExpr.getVars, List.mem_append]; exact Or.inl (Or.inr hx))),
        ihf depth (by intro x hx; exact hh x (by simp only [LExpr.LExpr.getVars, List.mem_append]; exact Or.inr hx))]

/-- `substFvarsLifting` depends only on the substitution map's values at the free
    variables of `e` (given the maps are simultaneously empty or not). -/
theorem substFvarsLifting_congr
    (sm₁ sm₂ : Map Tbase.Identifier (LExpr Tbase.mono))
    (e : LExpr Tbase.mono)
    (hempty : sm₁.isEmpty = sm₂.isEmpty)
    (h : ∀ x ∈ LExpr.LExpr.getVars e, Map.find? sm₁ x = Map.find? sm₂ x) :
    LExpr.substFvarsLifting e sm₁ = LExpr.substFvarsLifting e sm₂ := by
  unfold LExpr.substFvarsLifting
  rw [hempty]
  split
  · rfl
  · exact substFvarsLifting_go_congr sm₁ sm₂ e 0 h

namespace LExpr
open Strata.PtrCache

/-- The pointer-address hash cache is a *transparent* optimization: it computes
    exactly the pure structural hash `hashExpr`, on the nose, for every
    expression. A one-line corollary of the generic `run'_output_eq` — the cache
    is functionally indistinguishable from `hashExpr`. -/
theorem hashExprCached_eq {T : LExprParamsT} [Hashable T.TypeType] (e : LExpr T) :
    hashExprCached e = hashExpr e :=
  run'_output_eq (hashExprPtrCache e) PtrCache.empty

/-- The pointer-address `hasBVar` cache is a *transparent* optimization: it
    computes exactly `hasBVar`, on the nose, for every expression. A one-line
    corollary of the generic `run'_output_eq`. -/
theorem hasBVarCached_eq {T : LExprParamsT} (e : LExpr T) :
    hasBVarCached e = hasBVar e :=
  run'_output_eq (hasBVarPtrCache e) PtrCache.empty

/-- The pointer-address-memoized `sizeCached` computes exactly the tree size `size`. -/
theorem sizeCached_eq {T : LExprParamsT} (e : LExpr T) : sizeCached e = size T e :=
  run'_output_eq (sizePtrCache e) PtrCache.empty

/-- Every expression equals itself when metadata is ignored. -/
theorem beqIgnoringMetadata_refl {T : LExprParamsT} [BEq T.TypeType] [LawfulBEq T.TypeType]
    [BEq (Identifier T.base.IDMeta)] [LawfulBEq (Identifier T.base.IDMeta)] (e : LExpr T) :
    LExpr.beqIgnoringMetadata e e = true := by
  induction e <;> simp_all [LExpr.beqIgnoringMetadata]

/-- Expressions equal when metadata is ignored (`LExpr.beqIgnoringMetadata`) have equal
    metadata erasures. -/
theorem eraseMetadata_eq_of_beqIgnoringMetadata {T : LExprParamsT} [BEq T.TypeType]
    [LawfulBEq T.TypeType] [BEq (Identifier T.base.IDMeta)] [LawfulBEq (Identifier T.base.IDMeta)] :
    ∀ {a b : LExpr T}, a.beqIgnoringMetadata b = true →
      a.eraseMetadata = b.eraseMetadata := by
  intro a
  induction a with
  | const | op | bvar | fvar =>
    intro b h
    cases b <;>
      simp_all [LExpr.beqIgnoringMetadata, LExpr.eraseMetadata, LExpr.replaceMetadata]
  | abs m n ty e ih =>
    intro b h
    cases b <;> simp only [LExpr.beqIgnoringMetadata, Bool.and_eq_true, beq_iff_eq,
      reduceCtorEq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    have := ih h; simp only [LExpr.eraseMetadata] at this
    simp [LExpr.eraseMetadata, LExpr.replaceMetadata, this]
  | quant m k n ty tr e iht ihe =>
    intro b h
    cases b <;> simp only [LExpr.beqIgnoringMetadata, Bool.and_eq_true, beq_iff_eq,
      reduceCtorEq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h1⟩, h2⟩ := h
    have h1 := iht h1; have h2 := ihe h2; simp only [LExpr.eraseMetadata] at h1 h2
    simp [LExpr.eraseMetadata, LExpr.replaceMetadata, h1, h2]
  | app m f x ihf ihx =>
    intro b h
    cases b <;> simp only [LExpr.beqIgnoringMetadata, Bool.and_eq_true, reduceCtorEq] at h
    have h1 := ihf h.1; have h2 := ihx h.2; simp only [LExpr.eraseMetadata] at h1 h2
    simp [LExpr.eraseMetadata, LExpr.replaceMetadata, h1, h2]
  | ite m c t e ihc iht ihe =>
    intro b h
    cases b <;> simp only [LExpr.beqIgnoringMetadata, Bool.and_eq_true, reduceCtorEq] at h
    have h1 := ihc h.1.1; have h2 := iht h.1.2; have h3 := ihe h.2
    simp only [LExpr.eraseMetadata] at h1 h2 h3
    simp [LExpr.eraseMetadata, LExpr.replaceMetadata, h1, h2, h3]
  | eq m x y ihx ihy =>
    intro b h
    cases b <;> simp only [LExpr.beqIgnoringMetadata, Bool.and_eq_true, reduceCtorEq] at h
    have h1 := ihx h.1; have h2 := ihy h.2; simp only [LExpr.eraseMetadata] at h1 h2
    simp [LExpr.eraseMetadata, LExpr.replaceMetadata, h1, h2]

end LExpr

/-- Two lists are pointwise equal up to metadata iff their metadata erasures are equal. -/
theorem forall₂_iff_map_eraseMetadata_eq {T : LExprParams} (a₁ a₂ : List (LExpr T.mono)) :
    List.Rel₂ (fun x y => LExpr.eraseMetadata x = LExpr.eraseMetadata y) a₁ a₂ ↔
    a₁.map LExpr.eraseMetadata = a₂.map LExpr.eraseMetadata := by
  constructor
  · intro hfa
    induction hfa with
    | nil => rfl
    | cons hxy _ ih => rw [List.map_cons, List.map_cons, hxy, ih]
  · intro hmap
    induction a₁ generalizing a₂ with
    | nil =>
      cases a₂ with
      | nil => exact List.Rel₂.nil
      | cons y ys => exact absurd hmap (by simp)
    | cons x xs ih =>
      cases a₂ with
      | nil => exact absurd hmap (by simp)
      | cons y ys =>
        rw [List.map_cons, List.map_cons, List.cons.injEq] at hmap
        exact List.Rel₂.cons hmap.1 (ih ys hmap.2)

/-! ### Expressions that differ only in metadata -/

/-- Erasing metadata preserves whether an expression is an operator reference, and which
    operator at which type it names. -/
theorem eraseMetadata_op_cases {T : LExprParams} (a b : LExpr T.mono)
    (h : a.eraseMetadata = b.eraseMetadata) :
    (∃ (m₁ m₂ : T.Metadata) (o : T.Identifier) (ty : Option LMonoTy),
        a = .op m₁ o ty ∧ b = .op m₂ o ty)
    ∨ ((∀ m o ty, a ≠ .op m o ty) ∧ (∀ m o ty, b ≠ .op m o ty)) := by
  cases a
  case op m₁ o ty =>
    cases b
    case op m₂ o₂ ty₂ =>
      refine Or.inl ⟨m₁, m₂, o, ty, rfl, ?_⟩
      have hinj := h
      simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, LExpr.op.injEq] at hinj
      grind
    all_goals exact absurd h (by simp [LExpr.eraseMetadata, LExpr.replaceMetadata])
  all_goals
    refine Or.inr ⟨by intro m o ty; simp, ?_⟩
    intro m o ty hb
    subst hb
    exact absurd h (by simp [LExpr.eraseMetadata, LExpr.replaceMetadata])

/-- `constArgs?` is insensitive to metadata. -/
public theorem LExpr.constArgs?_eraseMetadata {T : LExprParams}
    {args1 args2 : List (LExpr T.mono)}
    (h : args1.map LExpr.eraseMetadata = args2.map LExpr.eraseMetadata) :
    LExpr.constArgs? args1 = LExpr.constArgs? args2 := by
  induction args1 generalizing args2 with
  | nil => cases args2 <;> simp_all
  | cons a as ih =>
    cases args2 with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hab, hrest⟩ := h
      cases a with
      | const m c =>
        cases b with
        | const m' c' =>
          simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, LExpr.const.injEq,
            true_and] at hab
          subst hab
          simp only [LExpr.constArgs?, ih hrest]
        | _ => simp [LExpr.eraseMetadata, LExpr.replaceMetadata] at hab
      | _ =>
        cases b with
        | const => simp [LExpr.eraseMetadata, LExpr.replaceMetadata] at hab
        | _ => simp [LExpr.constArgs?]

/-- Two lists that differ only in metadata have entries that differ only in metadata. -/
theorem getElem?_of_map_eraseMetadata_eq {T : LExprParams}
    (a₁ a₂ : List (LExpr T.mono))
    (h : a₁.map LExpr.eraseMetadata = a₂.map LExpr.eraseMetadata) (idx : Nat)
    (r₁ : LExpr T.mono) (h₁ : a₁[idx]? = some r₁) :
    ∃ r₂, a₂[idx]? = some r₂ ∧ r₁.eraseMetadata = r₂.eraseMetadata := by
  have hg : (a₁.map LExpr.eraseMetadata)[idx]? = (a₂.map LExpr.eraseMetadata)[idx]? := by rw [h]
  rw [List.getElem?_map, List.getElem?_map, h₁] at hg
  cases h₂ : a₂[idx]? with
  | none => rw [h₂] at hg; exact absurd hg (by simp)
  | some r₂ =>
    refine ⟨r₂, rfl, ?_⟩
    rw [h₂] at hg
    simpa only [Option.map_some, Option.some.injEq] using hg

/-! ### Free variables, metadata, and fresh annotations -/

/-- Applying a function to arguments introduces no variables beyond those of the function and
    of the arguments. -/
theorem getVars_mkApp {T : LExprParams} (m : T.Metadata) (f : LExpr T.mono)
    (args : List (LExpr T.mono)) :
    ∀ y ∈ LExpr.LExpr.getVars (LExpr.mkApp m f args),
      y ∈ LExpr.LExpr.getVars f ∨ ∃ a ∈ args, y ∈ LExpr.LExpr.getVars a := by
  induction args generalizing f with
  | nil => intro y hy; exact Or.inl (by simpa only [LExpr.mkApp] using hy)
  | cons a rest ih =>
    intro y hy
    simp only [LExpr.mkApp] at hy
    rcases ih (.app m f a) y hy with h1 | ⟨b, hb, hby⟩
    · simp only [LExpr.LExpr.getVars, List.mem_append] at h1
      rcases h1 with h2 | h3
      · exact Or.inl h2
      · exact Or.inr ⟨a, by simp, h3⟩
    · exact Or.inr ⟨b, by simp [hb], hby⟩

/-- An iterated lambda has exactly the free variables of its body. -/
theorem getVars_absMulti {T : LExprParams} (m : T.Metadata) (tys : List LMonoTy)
    (body : LExpr T.mono) :
    LExpr.LExpr.getVars (LExpr.absMulti m tys body) = LExpr.LExpr.getVars body := by
  induction tys with
  | nil => rfl
  | cons t rest ih =>
    show LExpr.LExpr.getVars
      (LExpr.abs m "" (some t) (LExpr.absMulti m rest body)) = LExpr.LExpr.getVars body
    simpa only [LExpr.LExpr.getVars] using ih

/-- Erasing metadata reaches under an iterated lambda. -/
theorem eraseMetadata_absMulti {T : LExprParams} (m : T.Metadata) (tys : List LMonoTy)
    (body : LExpr T.mono) :
    (LExpr.absMulti m tys body).eraseMetadata = LExpr.absMulti () tys body.eraseMetadata := by
  induction tys with
  | nil => rfl
  | cons t rest ih =>
    show (LExpr.abs m "" (some t) (LExpr.absMulti m rest body)).eraseMetadata
      = LExpr.abs () "" (some t) (LExpr.absMulti () rest body.eraseMetadata)
    simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, LExpr.abs.injEq, true_and]
    simpa only [LExpr.eraseMetadata] using ih

/-- A type variable can be chosen fresh for an expression and outside a specified list of names. -/
theorem exists_fresh_ftvar_avoiding {T : LExprParams}
    (y : Identifier T.IDMeta) (e : LExpr T.mono) (vs : List TyIdentifier) :
    ∃ v : TyIdentifier,
      LExpr.fresh ((y, some (LMonoTy.ftvar v)) : IdentT LMonoTy T.IDMeta) e ∧ v ∉ vs := by
  obtain ⟨v, hv⟩ := String.exists_notMem_strings
    ((LExpr.freeVars e).filterMap
        (fun p => match p.2 with | some (.ftvar w) => some w | _ => none) ++ vs)
  refine ⟨v, ?_, fun hmem => hv (List.mem_append_right _ hmem)⟩
  simp only [LExpr.fresh]
  intro hmem
  exact hv (List.mem_append_left _
    (List.mem_filterMap.mpr ⟨(y, some (LMonoTy.ftvar v)), hmem, rfl⟩))

/-- Some type-variable annotation of `y` is fresh for any expression. -/
theorem exists_fresh_ftvar {T : LExprParams}
    (y : Identifier T.IDMeta) (e : LExpr T.mono) :
    ∃ v : TyIdentifier, LExpr.fresh ((y, some (LMonoTy.ftvar v)) : IdentT LMonoTy T.IDMeta) e :=
  let ⟨v, hv, _⟩ := exists_fresh_ftvar_avoiding y e []
  ⟨v, hv⟩

/-! ### Types of constants -/

public section

/-- The type of a constant has no free type variables: it names the sort the constant declares,
    or is `bool` for a collection literal or datatype value that is not well typed. -/
theorem LConst.ty_freeVars (c : LConst) : LMonoTy.freeVars c.ty = [] := by
  cases c
  case mapConst k v d es =>
    simp only [LConst.ty]
    cases (LConst.mapConst k v d es).wt <;>
      simp [LMonoTy.freeVars, LMonoTys.freeVars, LSort.toMonoTy_freeVars]
  case sequenceConst a es =>
    simp only [LConst.ty]
    cases (LConst.sequenceConst a es).wt <;>
      simp [LMonoTy.freeVars, LMonoTys.freeVars, LSort.toMonoTy_freeVars]
  case dataConst n as s es =>
    simp only [LConst.ty]
    cases (LConst.dataConst n as s es).wt <;>
      simp [LMonoTy.freeVars, LMonoTys.freeVars, LSort.toMonoTy_freeVars]
  all_goals simp [LConst.ty, LMonoTy.int, LMonoTy.bool, LMonoTy.real, LMonoTy.strOf,
    LMonoTy.freeVars, LMonoTys.freeVars]


/-- Expressions equal up to metadata are equal after giving every node one metadata `d`. -/
theorem LExpr.replaceMetadata_const_of_beq {T : LExprParams} [DecidableEq T.IDMeta] {N : Type}
    (d : N) : ∀ {a b : LExpr T.mono}, a.beqIgnoringMetadata b = true →
      a.replaceMetadata (fun _ => d) = b.replaceMetadata (fun _ => d) := by
  intro a
  induction a with
  | const | op | bvar | fvar =>
    intro b h; cases b <;> simp_all [LExpr.beqIgnoringMetadata, LExpr.replaceMetadata]
  | abs _ _ _ _ ih =>
    intro b h; cases b <;> simp only [LExpr.beqIgnoringMetadata, Bool.false_eq_true,
      Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    simp [LExpr.replaceMetadata, ih h]
  | quant _ _ _ _ _ _ iht ihe =>
    intro b h; cases b <;> simp only [LExpr.beqIgnoringMetadata, Bool.false_eq_true,
      Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, ht⟩, he⟩ := h
    simp [LExpr.replaceMetadata, iht ht, ihe he]
  | app _ _ _ ihf iha =>
    intro b h; cases b <;> simp only [LExpr.beqIgnoringMetadata, Bool.false_eq_true,
      Bool.and_eq_true] at h
    simp [LExpr.replaceMetadata, ihf h.1, iha h.2]
  | ite _ _ _ _ ihc iht ihe =>
    intro b h; cases b <;> simp only [LExpr.beqIgnoringMetadata, Bool.false_eq_true,
      Bool.and_eq_true] at h
    simp [LExpr.replaceMetadata, ihc h.1.1, iht h.1.2, ihe h.2]
  | eq _ _ _ iha ihb =>
    intro b h; cases b <;> simp only [LExpr.beqIgnoringMetadata, Bool.false_eq_true,
      Bool.and_eq_true] at h
    simp [LExpr.replaceMetadata, iha h.1, ihb h.2]

/-! ### Substituting sorts for opaque types -/

section
variable {T : LExprParams} (σ : OpaqueTypeSubst)

/-- Substitution distributes over `LExpr.mkApp`. -/
theorem LExpr.mkApp_substOpaque (m : T.Metadata) (f : LExpr T.mono) (args : List (LExpr T.mono)) :
    (LExpr.mkApp m f args).substOpaque σ =
      LExpr.mkApp m (f.substOpaque σ) (args.map (LExpr.substOpaque σ)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a rest ih => simp only [LExpr.mkApp, List.map_cons, ih, LExpr.substOpaque]

/-- Substitution distributes over `LExpr.absMulti`. -/
theorem LExpr.absMulti_substOpaque (m : T.Metadata) (tys : List LMonoTy) (body : LExpr T.mono) :
    (LExpr.absMulti m tys body).substOpaque σ =
      LExpr.absMulti m (tys.map (LMonoTy.substOpaque σ)) (body.substOpaque σ) := by
  induction tys with
  | nil => rfl
  | cons t rest ih => simp only [LExpr.absMulti, List.foldr_cons, List.map_cons, LExpr.substOpaque,
      Option.map_some] at ih ⊢; rw [ih]

end

section
variable {T : LExprParams} (σ : OpaqueTypeSubst)
variable {σ}

/-- Substitution maps the sort of a literal to the substituted sort. -/
theorem LConst.sort_substOpaque (h : σ.AvoidsBuiltins) (c : LConst) :
    (c.substOpaque σ).sort = c.sort.substOpaque σ := by
  have hb : ∀ n, (LSort.tcons n []).isDataSort = false →
      (LSort.tcons n []).substOpaque σ = .tcons n [] := fun n hn => by
    simp [LSort.substOpaque, h.eq_none hn]
  cases c with
  | intConst => exact (hb "int" (by decide)).symm
  | rationalConst => exact (hb "real" (by decide)).symm
  | boolConst => exact (hb "bool" (by decide)).symm
  | strConst cr x =>
    cases cr
    · exact (hb "u8String" (by decide)).symm
    · exact (hb "u16String" (by decide)).symm
    · exact (hb "u32String" (by decide)).symm
    · exact (hb "cpString" (by decide)).symm
    · exact (hb "string" (by decide)).symm
  | bitvecConst | sequenceConst | mapConst | dataConst =>
    simp [LConst.substOpaque, LConst.sort, LSort.substOpaque, LSort.substOpaque.map]

mutual
/-- Substitution keeps a literal's size, whether it holds a datatype value, and whether it holds
    a map literal. -/
theorem LConst.substOpaque_shape : ∀ c : LConst,
    (c.substOpaque σ).size = c.size ∧ (c.substOpaque σ).hasData = c.hasData ∧
      (c.substOpaque σ).hasMapLit = c.hasMapLit
  | .intConst _ | .strConst _ _ | .rationalConst _ | .bitvecConst _ _ | .boolConst _ =>
    ⟨rfl, rfl, rfl⟩
  | .mapConst k v d ⟨es⟩ => by
    obtain ⟨h1, h2, -⟩ := LConst.substOpaque_shape d
    obtain ⟨h3, h4⟩ := LConst.substOpaqueEntries_shape es
    simp only [LConst.substOpaque, LConst.size, LConst.hasData, LConst.hasMapLit, h1, h2, h3,
      h4, and_self]
  | .sequenceConst a ⟨es⟩ => by
    obtain ⟨h1, h2, h3⟩ := LConst.substOpaqueElems_shape es
    simp only [LConst.substOpaque, LConst.size, LConst.hasData, LConst.hasMapLit, h1, h2, h3,
      and_self]
  | .dataConst n as s ⟨es⟩ => by
    obtain ⟨h1, -, h3⟩ := LConst.substOpaqueElems_shape es
    simp only [LConst.substOpaque, LConst.size, LConst.hasData, LConst.hasMapLit, h1, h3,
      and_self]
/-- `LConst.substOpaque_shape` for map entries. -/
theorem LConst.substOpaqueEntries_shape : ∀ es : List (LConst × LConst),
    LConst.sizeEntries (LConst.substOpaqueEntries σ es) = LConst.sizeEntries es ∧
      LConst.hasDataEntries (LConst.substOpaqueEntries σ es) = LConst.hasDataEntries es
  | [] => ⟨rfl, rfl⟩
  | (a, b) :: rest => by
    obtain ⟨ha1, ha2, -⟩ := LConst.substOpaque_shape a
    obtain ⟨hb1, hb2, -⟩ := LConst.substOpaque_shape b
    obtain ⟨hr1, hr2⟩ := LConst.substOpaqueEntries_shape rest
    simp only [LConst.substOpaqueEntries, LConst.sizeEntries, LConst.hasDataEntries, ha1, ha2,
      hb1, hb2, hr1, hr2, and_self]
/-- `LConst.substOpaque_shape` for lists of literals. -/
theorem LConst.substOpaqueElems_shape : ∀ es : List LConst,
    LConst.sizeElems (LConst.substOpaqueElems σ es) = LConst.sizeElems es ∧
      LConst.hasDataElems (LConst.substOpaqueElems σ es) = LConst.hasDataElems es ∧
      LConst.hasMapLitElems (LConst.substOpaqueElems σ es) = LConst.hasMapLitElems es
  | [] => ⟨rfl, rfl, rfl⟩
  | a :: rest => by
    obtain ⟨ha1, ha2, ha3⟩ := LConst.substOpaque_shape a
    obtain ⟨hr1, hr2, hr3⟩ := LConst.substOpaqueElems_shape rest
    simp only [LConst.substOpaqueElems, LConst.sizeElems, LConst.hasDataElems,
      LConst.hasMapLitElems, ha1, ha2, ha3, hr1, hr2, hr3, and_self]
end

mutual
/-- **Substitution is injective on well-typed literals of one sort holding no datatype value**:
    two of them with the same substitution are the same literal. -/
theorem LConst.substOpaque_inj : ∀ c₁ c₂ : LConst, c₁.wt = true → c₂.wt = true →
    c₁.sort = c₂.sort → c₁.hasData = false → c₁.substOpaque σ = c₂.substOpaque σ → c₁ = c₂
  | .mapConst k v d ⟨es⟩, c₂, hw₁, hw₂, hs, hd, he => by
    cases c₂ with
    | mapConst k' v' d' es' =>
      obtain ⟨es'⟩ := es'
      simp only [LConst.sort, LSort.tcons.injEq, List.cons.injEq, and_true, true_and] at hs
      obtain ⟨rfl, rfl⟩ := hs
      simp only [LConst.wt, Bool.and_eq_true, decide_eq_true_eq] at hw₁ hw₂
      simp only [LConst.hasData, Bool.or_eq_false_iff] at hd
      simp only [LConst.substOpaque, LConst.mapConst.injEq, Array.mk.injEq] at he
      obtain ⟨-, -, hdd, hee⟩ := he
      rw [LConst.substOpaque_inj d d' hw₁.1.1 hw₂.1.1 (hw₁.1.2.trans hw₂.1.2.symm) hd.1 hdd,
        LConst.substOpaqueEntries_inj k v es es' hw₁.2 hw₂.2 hd.2 hee]
    | dataConst n as s es' =>
      simp only [LConst.sort] at hs; subst hs
      simp [LConst.wt, LSort.isDataSort] at hw₂
    | _ => simp [LConst.sort] at hs
  | .sequenceConst a ⟨es⟩, c₂, hw₁, hw₂, hs, hd, he => by
    cases c₂ with
    | sequenceConst a' es' =>
      obtain ⟨es'⟩ := es'
      simp only [LConst.sort, LSort.tcons.injEq, List.cons.injEq, and_true, true_and] at hs
      subst hs
      simp only [LConst.wt] at hw₁ hw₂
      simp only [LConst.hasData] at hd
      simp only [LConst.substOpaque, LConst.sequenceConst.injEq, Array.mk.injEq] at he
      rw [LConst.substOpaqueElems_inj a es es' hw₁ hw₂ hd he.2]
    | dataConst n as s es' =>
      simp only [LConst.sort] at hs; subst hs
      simp [LConst.wt, LSort.isDataSort] at hw₂
    | _ => simp [LConst.sort] at hs
  | .dataConst .., _, _, _, _, hd, _ => by simp [LConst.hasData] at hd
  | .intConst _, c₂, _, hw₂, hs, _, he
  | .rationalConst _, c₂, _, hw₂, hs, _, he
  | .boolConst _, c₂, _, hw₂, hs, _, he
  | .bitvecConst _ _, c₂, _, hw₂, hs, _, he => by
    cases c₂ <;> simp_all [LConst.sort, LConst.substOpaque, LConst.wt, LSort.isDataSort]
  | .strConst cr _, c₂, _, hw₂, hs, _, he => by
    cases c₂ with
    | strConst cr' _ =>
      simp only [LConst.substOpaque, LConst.strConst.injEq] at he
      obtain ⟨rfl, he⟩ := he
      rw [eq_of_heq he]
    | dataConst n as s es' =>
      simp only [LConst.sort] at hs; subst hs
      cases cr <;> simp [LConst.wt, LSort.isDataSort, strTyName] at hw₂
    | _ => cases cr <;> simp [LConst.sort, strTyName] at hs
/-- `LConst.substOpaque_inj` for map entries of one key and value sort. -/
theorem LConst.substOpaqueEntries_inj (k v : LSort) : ∀ es₁ es₂ : List (LConst × LConst),
    LConst.wtEntries k v es₁ = true → LConst.wtEntries k v es₂ = true →
    LConst.hasDataEntries es₁ = false →
    LConst.substOpaqueEntries σ es₁ = LConst.substOpaqueEntries σ es₂ → es₁ = es₂
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, he | _ :: _, [], _, _, _, he => by simp [LConst.substOpaqueEntries] at he
  | (a, b) :: r, (a', b') :: r', hw₁, hw₂, hd, he => by
    simp only [LConst.wtEntries, Bool.and_eq_true, decide_eq_true_eq] at hw₁ hw₂
    simp only [LConst.hasDataEntries, Bool.or_eq_false_iff] at hd
    simp only [LConst.substOpaqueEntries, List.cons.injEq, Prod.mk.injEq] at he
    rw [LConst.substOpaque_inj a a' hw₁.1.1.1.1 hw₂.1.1.1.1
        (hw₁.1.1.1.2.trans hw₂.1.1.1.2.symm) hd.1.1 he.1.1,
      LConst.substOpaque_inj b b' hw₁.1.1.2 hw₂.1.1.2 (hw₁.1.2.trans hw₂.1.2.symm) hd.1.2 he.1.2,
      LConst.substOpaqueEntries_inj k v r r' hw₁.2 hw₂.2 hd.2 he.2]
/-- `LConst.substOpaque_inj` for lists of literals of one sort. -/
theorem LConst.substOpaqueElems_inj (s : LSort) : ∀ es₁ es₂ : List LConst,
    LConst.wtElems s es₁ = true → LConst.wtElems s es₂ = true → LConst.hasDataElems es₁ = false →
    LConst.substOpaqueElems σ es₁ = LConst.substOpaqueElems σ es₂ → es₁ = es₂
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, he | _ :: _, [], _, _, _, he => by simp [LConst.substOpaqueElems] at he
  | a :: r, a' :: r', hw₁, hw₂, hd, he => by
    simp only [LConst.wtElems, Bool.and_eq_true, decide_eq_true_eq] at hw₁ hw₂
    simp only [LConst.hasDataElems, Bool.or_eq_false_iff] at hd
    simp only [LConst.substOpaqueElems, List.cons.injEq] at he
    rw [LConst.substOpaque_inj a a' hw₁.1.1 hw₂.1.1 (hw₁.1.2.trans hw₂.1.2.symm) hd.1 he.1,
      LConst.substOpaqueElems_inj s r r' hw₁.2 hw₂.2 hd.2 he.2]
end

mutual
/-- **A well-typed literal stays well typed** under a substitution that keeps the sorts of its
    datatype values datatype sorts. -/
theorem LConst.wt_substOpaque (h : σ.AvoidsBuiltins) : ∀ c : LConst, c.wt = true →
    c.dataSortsKept σ = true → (c.substOpaque σ).wt = true
  | .intConst _, _, _ | .strConst _ _, _, _ | .rationalConst _, _, _
  | .bitvecConst _ _, _, _ | .boolConst _, _, _ => rfl
  | .mapConst k v d ⟨es⟩, hw, hk => by
    simp only [LConst.wt, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [LConst.dataSortsKept, Bool.and_eq_true] at hk
    simp only [LConst.substOpaque, LConst.wt, Bool.and_eq_true, decide_eq_true_eq,
      LConst.sort_substOpaque h, hw.1.2]
    exact ⟨⟨LConst.wt_substOpaque h d hw.1.1 hk.1, trivial⟩,
      LConst.wtEntries_substOpaque h k v es hw.2 hk.2⟩
  | .sequenceConst a ⟨es⟩, hw, hk => by
    simp only [LConst.wt] at hw
    simp only [LConst.dataSortsKept] at hk
    simp only [LConst.substOpaque, LConst.wt]
    exact LConst.wtElems_substOpaque h a es hw hk
  | .dataConst n as s ⟨es⟩, hw, hk => by
    simp only [LConst.wt, Bool.and_eq_true] at hw
    simp only [LConst.dataSortsKept, Bool.and_eq_true] at hk
    simp only [LConst.substOpaque, LConst.wt, Bool.and_eq_true]
    exact ⟨hk.1, LConst.wtArgs_substOpaque h as es hw.2 hk.2⟩
/-- `LConst.wt_substOpaque` for map entries. -/
theorem LConst.wtEntries_substOpaque (h : σ.AvoidsBuiltins) (k v : LSort) :
    ∀ es : List (LConst × LConst), LConst.wtEntries k v es = true →
    LConst.dataSortsKeptEntries σ es = true →
    LConst.wtEntries (k.substOpaque σ) (v.substOpaque σ) (LConst.substOpaqueEntries σ es) = true
  | [], _, _ => rfl
  | (a, b) :: rest, hw, hk => by
    simp only [LConst.wtEntries, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [LConst.dataSortsKeptEntries, Bool.and_eq_true] at hk
    simp only [LConst.substOpaqueEntries, LConst.wtEntries, Bool.and_eq_true, decide_eq_true_eq,
      LConst.sort_substOpaque h, hw.1.1.1.2, hw.1.2]
    exact ⟨⟨⟨⟨LConst.wt_substOpaque h a hw.1.1.1.1 hk.1.1, trivial⟩,
      LConst.wt_substOpaque h b hw.1.1.2 hk.1.2⟩, trivial⟩,
      LConst.wtEntries_substOpaque h k v rest hw.2 hk.2⟩
/-- `LConst.wt_substOpaque` for sequence elements. -/
theorem LConst.wtElems_substOpaque (h : σ.AvoidsBuiltins) (s : LSort) :
    ∀ es : List LConst, LConst.wtElems s es = true → LConst.dataSortsKeptElems σ es = true →
    LConst.wtElems (s.substOpaque σ) (LConst.substOpaqueElems σ es) = true
  | [], _, _ => rfl
  | a :: rest, hw, hk => by
    simp only [LConst.wtElems, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [LConst.dataSortsKeptElems, Bool.and_eq_true] at hk
    simp only [LConst.substOpaqueElems, LConst.wtElems, Bool.and_eq_true, decide_eq_true_eq,
      LConst.sort_substOpaque h, hw.1.2]
    exact ⟨⟨LConst.wt_substOpaque h a hw.1.1 hk.1, trivial⟩,
      LConst.wtElems_substOpaque h s rest hw.2 hk.2⟩
/-- `LConst.wt_substOpaque` for the arguments of a datatype value. -/
theorem LConst.wtArgs_substOpaque (h : σ.AvoidsBuiltins) :
    ∀ (ss : List LSort) (es : List LConst), LConst.wtArgs ss es = true →
    LConst.dataSortsKeptElems σ es = true →
    LConst.wtArgs (LSort.substOpaque.map σ ss) (LConst.substOpaqueElems σ es) = true
  | [], [], _, _ => rfl
  | [], _ :: _, hw, _ | _ :: _, [], hw, _ => by simp [LConst.wtArgs] at hw
  | s :: ss, a :: rest, hw, hk => by
    simp only [LConst.wtArgs, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [LConst.dataSortsKeptElems, Bool.and_eq_true] at hk
    simp only [LSort.substOpaque.map, LConst.substOpaqueElems, LConst.wtArgs, Bool.and_eq_true,
      decide_eq_true_eq, LConst.sort_substOpaque h, hw.1.2]
    exact ⟨⟨LConst.wt_substOpaque h a hw.1.1 hk.1, trivial⟩,
      LConst.wtArgs_substOpaque h ss rest hw.2 hk.2⟩
end

/-- The literals of substituted arguments are the substituted literals. -/
theorem LExpr.constArgs?_substOpaque {T : LExprParams} :
    ∀ args : List (LExpr T.mono), LExpr.constArgs? (args.map (LExpr.substOpaque σ)) =
      (LExpr.constArgs? args).map (List.map (LConst.substOpaque σ))
  | [] => rfl
  | a :: rest => by
    cases a <;> simp [LExpr.constArgs?, LExpr.substOpaque, LExpr.constArgs?_substOpaque rest,
      Option.map_map, Function.comp_def]

/-- `LConst.substOpaqueElems` is `List.map`. -/
theorem LConst.substOpaqueElems_eq_map :
    ∀ es : List LConst, LConst.substOpaqueElems σ es = es.map (LConst.substOpaque σ)
  | [] => rfl
  | a :: rest => by simp [LConst.substOpaqueElems, LConst.substOpaqueElems_eq_map rest]

/-- `LConst.substOpaqueEntries` is `List.map`. -/
theorem LConst.substOpaqueEntries_eq_map : ∀ es : List (LConst × LConst),
    LConst.substOpaqueEntries σ es = es.map (fun p => (p.1.substOpaque σ, p.2.substOpaque σ))
  | [] => rfl
  | (a, b) :: rest => by simp [LConst.substOpaqueEntries, LConst.substOpaqueEntries_eq_map rest]

/-- `LConst.dataSortsKeptElems` is `List.all`. -/
theorem LConst.dataSortsKeptElems_eq_all :
    ∀ es : List LConst, LConst.dataSortsKeptElems σ es = es.all (LConst.dataSortsKept σ)
  | [] => rfl
  | a :: rest => by simp [LConst.dataSortsKeptElems, LConst.dataSortsKeptElems_eq_all rest]

/-- `LConst.dataSortsKeptEntries` is `List.all`. -/
theorem LConst.dataSortsKeptEntries_eq_all : ∀ es : List (LConst × LConst),
    LConst.dataSortsKeptEntries σ es = es.all (fun p => p.1.dataSortsKept σ && p.2.dataSortsKept σ)
  | [] => rfl
  | (a, b) :: rest => by
    simp [LConst.dataSortsKeptEntries, LConst.dataSortsKeptEntries_eq_all rest, Bool.and_assoc]

/-- A property of every literal of the arguments holds of the literals of literal arguments. -/
theorem LExpr.constArgs?_forall {T : LExprParams} {P : LConst → Prop} :
    ∀ {args : List (LExpr T.mono)} {cs : List LConst}, LExpr.constArgs? args = some cs →
      (∀ a ∈ args, ∀ c ∈ LExpr.getConsts a, P c) → ∀ c ∈ cs, P c
  | [], cs, h, _ => by
    simp only [LExpr.constArgs?, Option.some.injEq] at h; subst h; intro c hc; cases hc
  | a :: rest, cs, h, hP => by
    cases a <;> simp only [LExpr.constArgs?, reduceCtorEq] at h
    obtain ⟨cs', h', rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hP _ List.mem_cons_self _ (by simp [LExpr.getConsts])
    · exact LExpr.constArgs?_forall h' (fun a ha => hP a (List.mem_cons_of_mem _ ha)) c hc

/-- Substitution leaves an integer literal alone. -/
@[simp] theorem LConst.substOpaque_intConst (i : Int) :
    (LConst.intConst i).substOpaque σ = .intConst i :=
  rfl

/-- Substitution leaves a Boolean literal alone. -/
@[simp] theorem LConst.substOpaque_boolConst (b : Bool) :
    (LConst.boolConst b).substOpaque σ = .boolConst b :=
  rfl

/-- Substitution on a sequence literal maps its elements. -/
@[simp] theorem LConst.substOpaque_sequenceConst (a : LSort) (xs : Array LConst) :
    (LConst.sequenceConst a xs).substOpaque σ =
      .sequenceConst (a.substOpaque σ) (xs.map (LConst.substOpaque σ)) := by
  obtain ⟨xs⟩ := xs
  simp [LConst.substOpaque, LConst.substOpaqueElems_eq_map]

/-- Substitution on a map literal maps its default and entries. -/
@[simp] theorem LConst.substOpaque_mapConst (k v : LSort) (d : LConst)
    (xs : Array (LConst × LConst)) :
    (LConst.mapConst k v d xs).substOpaque σ =
      .mapConst (k.substOpaque σ) (v.substOpaque σ) (d.substOpaque σ)
        (xs.map (fun p => (p.1.substOpaque σ, p.2.substOpaque σ))) := by
  obtain ⟨xs⟩ := xs
  simp [LConst.substOpaque, LConst.substOpaqueEntries_eq_map]

/-- A sequence literal keeps the sorts of its datatype values when its elements do. -/
theorem LConst.dataSortsKept_sequenceConst (a : LSort) (xs : Array LConst) :
    (LConst.sequenceConst a xs).dataSortsKept σ = xs.toList.all (LConst.dataSortsKept σ) := by
  obtain ⟨xs⟩ := xs
  simp [LConst.dataSortsKept, LConst.dataSortsKeptElems_eq_all]

/-- A map literal keeps the sorts of its datatype values when its default and entries do. -/
theorem LConst.dataSortsKept_mapConst (k v : LSort) (d : LConst) (xs : Array (LConst × LConst)) :
    (LConst.mapConst k v d xs).dataSortsKept σ =
      (d.dataSortsKept σ &&
        xs.toList.all (fun p => p.1.dataSortsKept σ && p.2.dataSortsKept σ)) := by
  obtain ⟨xs⟩ := xs
  simp [LConst.dataSortsKept, LConst.dataSortsKeptEntries_eq_all]

/-- Renaming free variables keeps which arguments are literals. -/
theorem LExpr.constArgs?_relabelFvars {T : LExprParams}
    (ρ : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta) :
    ∀ args : List (LExpr T.mono),
      LExpr.constArgs? (args.map (LExpr.relabelFvars ρ)) = LExpr.constArgs? args
  | [] => rfl
  | a :: rest => by
    cases a <;> simp [LExpr.constArgs?, LExpr.relabelFvars, LExpr.constArgs?_relabelFvars ρ rest]

end

/-! ### Renaming operators that a renaming keeps -/

mutual
/-- Renaming the datatype operators of a constant by `f` leaves it unchanged when `f` keeps the
    name of each of them. -/
theorem LConst.renameData_eq_self (f : String → LSort → String) :
    ∀ c : LConst, (∀ n ∈ c.dataOps, f n.1 n.2 = n.1) → c.renameData f = c
  | .intConst _, _ | .strConst _ _, _ | .rationalConst _, _ | .bitvecConst _ _, _
  | .boolConst _, _ => rfl
  | .mapConst k v d ⟨es⟩, h => by
    simp only [LConst.dataOps, List.mem_append] at h
    simp only [LConst.renameData, LConst.renameData_eq_self f d fun n hn => h n (.inl hn),
      LConst.renameDataEntries_eq_self f es fun n hn => h n (.inr hn)]
  | .sequenceConst a ⟨es⟩, h => by
    simp only [LConst.dataOps] at h
    simp only [LConst.renameData, LConst.renameDataElems_eq_self f es h]
  | .dataConst n as s ⟨es⟩, h => by
    simp only [LConst.dataOps, List.mem_cons] at h
    simp only [LConst.renameData, h _ (.inl rfl),
      LConst.renameDataElems_eq_self f es fun m hm => h m (.inr hm)]
/-- `LConst.renameData_eq_self` for map entries. -/
theorem LConst.renameDataEntries_eq_self (f : String → LSort → String) :
    ∀ es, (∀ n ∈ LConst.dataOpsEntries es, f n.1 n.2 = n.1) → LConst.renameDataEntries f es = es
  | [], _ => rfl
  | (a, b) :: rest, h => by
    simp only [LConst.dataOpsEntries, List.mem_append] at h
    simp only [LConst.renameDataEntries,
      LConst.renameData_eq_self f a fun n hn => h n (.inl (.inl hn)),
      LConst.renameData_eq_self f b fun n hn => h n (.inl (.inr hn)),
      LConst.renameDataEntries_eq_self f rest fun n hn => h n (.inr hn)]
/-- `LConst.renameData_eq_self` for lists of constants. -/
theorem LConst.renameDataElems_eq_self (f : String → LSort → String) :
    ∀ es, (∀ n ∈ LConst.dataOpsElems es, f n.1 n.2 = n.1) → LConst.renameDataElems f es = es
  | [], _ => rfl
  | a :: rest, h => by
    simp only [LConst.dataOpsElems, List.mem_append] at h
    simp only [LConst.renameDataElems, LConst.renameData_eq_self f a fun n hn => h n (.inl hn),
      LConst.renameDataElems_eq_self f rest fun n hn => h n (.inr hn)]
end

section
variable {T : LExprParams} [Inhabited T.IDMeta]
  {g : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta} {keep : String → Prop}

/-- A renaming that keeps every operator named as `keep` admits keeps the name of every datatype
    operator named so (`dataRen`). -/
theorem dataRen_of_keep (hg : ∀ o ty, keep o.name → g o ty = o) {n : String} (hn : keep n)
    (srt : LSort) : dataRen g n srt = n := by
  simp only [dataRen, hg ⟨n, default⟩ _ hn]

/-- **Renaming operators leaves an expression unchanged** when the renaming keeps each of its
    operators and the operator of each datatype value in its constants. -/
theorem LExpr.renameOps_eq_self (hg : ∀ o ty, keep o.name → g o ty = o) :
    ∀ e : LExpr T.mono, (∀ o ∈ e.getOps, keep o.name) →
      (∀ c ∈ e.getConsts, ∀ n ∈ c.dataOps, keep n.1) → e.renameOps g = e
  | .const m c, _, hc => by
    simp only [LExpr.renameOps,
      LConst.renameData_eq_self _ c fun n hn =>
        dataRen_of_keep hg (hc c (by simp [LExpr.getConsts]) n hn) n.2]
  | .op m o ty, ho, _ => by
    simp only [LExpr.renameOps, hg o ty (ho o (by simp [LExpr.getOps]))]
  | .bvar _ _, _, _ | .fvar _ _ _, _, _ => rfl
  | .abs m n ty b, ho, hc => by
    simp only [LExpr.renameOps, LExpr.renameOps_eq_self hg b ho hc]
  | .quant m k n ty tr b, ho, hc => by
    simp only [LExpr.getOps, LExpr.getConsts, List.mem_append] at ho hc
    simp only [LExpr.renameOps,
      LExpr.renameOps_eq_self hg tr (fun o h => ho o (.inl h)) (fun c h => hc c (.inl h)),
      LExpr.renameOps_eq_self hg b (fun o h => ho o (.inr h)) (fun c h => hc c (.inr h))]
  | .app m a b, ho, hc | .eq m a b, ho, hc => by
    simp only [LExpr.getOps, LExpr.getConsts, List.mem_append] at ho hc
    simp only [LExpr.renameOps,
      LExpr.renameOps_eq_self hg a (fun o h => ho o (.inl h)) (fun c h => hc c (.inl h)),
      LExpr.renameOps_eq_self hg b (fun o h => ho o (.inr h)) (fun c h => hc c (.inr h))]
  | .ite m c t f, ho, hc => by
    simp only [LExpr.getOps, LExpr.getConsts, List.mem_append] at ho hc
    simp only [LExpr.renameOps,
      LExpr.renameOps_eq_self hg c (fun o h => ho o (.inl (.inl h)))
        (fun x h => hc x (.inl (.inl h))),
      LExpr.renameOps_eq_self hg t (fun o h => ho o (.inl (.inr h)))
        (fun x h => hc x (.inl (.inr h))),
      LExpr.renameOps_eq_self hg f (fun o h => ho o (.inr h)) (fun x h => hc x (.inr h))]

/-- Renaming every operator to itself leaves an expression unchanged. -/
theorem LExpr.renameOps_id : ∀ e : LExpr T.mono, e.renameOps (fun o _ => o) = e := fun e =>
  LExpr.renameOps_eq_self (keep := fun _ => True) (fun _ _ _ => rfl) e (fun _ _ => trivial)
    (fun _ _ _ _ => trivial)

/-- Renaming operators keeps which arguments are constants, and their constants, when the
    renaming keeps the operator of every datatype value in them. -/
theorem LExpr.constArgs?_renameOps (hg : ∀ o ty, keep o.name → g o ty = o) :
    ∀ args : List (LExpr T.mono), (∀ a ∈ args, ∀ c ∈ a.getConsts, ∀ n ∈ c.dataOps, keep n.1) →
      LExpr.constArgs? (args.map (LExpr.renameOps g)) = LExpr.constArgs? args
  | [], _ => rfl
  | a :: rest, h => by
    have hrest := LExpr.constArgs?_renameOps hg rest fun x hx => h x (.tail _ hx)
    cases a with
    | const m c =>
      have hc : (LExpr.const m c : LExpr T.mono).renameOps g = .const m c :=
        LExpr.renameOps_eq_self hg _ (by simp [LExpr.getOps]) (h _ (.head _))
      simp only [List.map_cons, hc, LExpr.constArgs?, hrest]
    | _ => simp [LExpr.constArgs?, LExpr.renameOps]

end

section
variable {T : LExprParams} (σ : OpaqueTypeSubst)
variable {σ}
variable {T : LExprParams} (ρ : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta)

/-- Renaming distributes over `LExpr.mkApp`. -/
theorem LExpr.mkApp_relabelFvars (m : T.Metadata) (f : LExpr T.mono) (args : List (LExpr T.mono)) :
    (LExpr.mkApp m f args).relabelFvars ρ =
      LExpr.mkApp m (f.relabelFvars ρ) (args.map (LExpr.relabelFvars ρ)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a rest ih => simp only [LExpr.mkApp, List.map_cons, ih, LExpr.relabelFvars]

/-- Renaming distributes over `LExpr.absMulti`. -/
theorem LExpr.absMulti_relabelFvars (m : T.Metadata) (tys : List LMonoTy) (body : LExpr T.mono) :
    (LExpr.absMulti m tys body).relabelFvars ρ = LExpr.absMulti m tys (body.relabelFvars ρ) := by
  induction tys with
  | nil => rfl
  | cons t rest ih =>
    simp only [LExpr.absMulti, List.foldr_cons, LExpr.relabelFvars] at ih ⊢; rw [ih]

end

section
variable {T : LExprParams} (σ : OpaqueTypeSubst)
variable {σ}
variable {p : String → Bool}

mutual
/-- `σ` leaves alone a constant all of whose type constructor names satisfy `p`, when it maps
    no name satisfying `p`; and if the constant is well typed, its datatype values keep their
    datatype sorts. -/
theorem LConst.substOpaque_eq_self_of_allTyNames
    (hp : ∀ n s, σ n = some s → p n = false) :
    ∀ c : LConst, c.allTyNames p = true →
      c.substOpaque σ = c ∧ (c.wt = true → c.dataSortsKept σ = true)
  | .intConst _, _ | .strConst _ _, _ | .rationalConst _, _ | .bitvecConst _ _, _
  | .boolConst _, _ => ⟨rfl, fun _ => rfl⟩
  | .mapConst k v d ⟨es⟩, h => by
    simp only [LConst.allTyNames, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hk, hv⟩, hd⟩, hes⟩ := h
    obtain ⟨hd1, hd2⟩ := LConst.substOpaque_eq_self_of_allTyNames hp d hd
    obtain ⟨he1, he2⟩ := LConst.substOpaque_eq_self_of_allTyNamesEntries hp es hes
    refine ⟨?_, fun hw => ?_⟩
    · simp only [LConst.substOpaque, LSort.substOpaque_eq_self_of_allTyNames hp k hk,
        LSort.substOpaque_eq_self_of_allTyNames hp v hv, hd1, he1]
    · simp only [LConst.wt, Bool.and_eq_true] at hw
      simp only [LConst.dataSortsKept, hd2 hw.1.1, he2 k v hw.2, Bool.and_self]
  | .sequenceConst a ⟨es⟩, h => by
    simp only [LConst.allTyNames, Bool.and_eq_true] at h
    obtain ⟨he1, he2⟩ := LConst.substOpaque_eq_self_of_allTyNamesElems hp es h.2
    refine ⟨?_, fun hw => ?_⟩
    · simp only [LConst.substOpaque, LSort.substOpaque_eq_self_of_allTyNames hp a h.1, he1]
    · simp only [LConst.wt] at hw
      simp only [LConst.dataSortsKept, he2.1 a hw]
  | .dataConst n as s ⟨es⟩, h => by
    simp only [LConst.allTyNames, Bool.and_eq_true] at h
    obtain ⟨⟨has, hs⟩, hes⟩ := h
    obtain ⟨he1, he2⟩ := LConst.substOpaque_eq_self_of_allTyNamesElems hp es hes
    have hs' := LSort.substOpaque_eq_self_of_allTyNames hp s hs
    refine ⟨?_, fun hw => ?_⟩
    · simp only [LConst.substOpaque, LSort.substOpaque_map_eq_self_of_allTyNames hp as has, hs',
        he1]
    · simp only [LConst.wt, Bool.and_eq_true] at hw
      simp only [LConst.dataSortsKept, hs', hw.1, he2.2 as hw.2, Bool.and_self]
/-- `LConst.substOpaque_eq_self_of_allTyNames` on map entries. -/
theorem LConst.substOpaque_eq_self_of_allTyNamesEntries
    (hp : ∀ n s, σ n = some s → p n = false) :
    ∀ es : List (LConst × LConst), LConst.allTyNamesEntries p es = true →
      LConst.substOpaqueEntries σ es = es ∧
        ∀ k v, LConst.wtEntries k v es = true → LConst.dataSortsKeptEntries σ es = true
  | [], _ => ⟨rfl, fun _ _ _ => rfl⟩
  | (a, b) :: rest, h => by
    simp only [LConst.allTyNamesEntries, Bool.and_eq_true] at h
    obtain ⟨⟨ha, hb⟩, hr⟩ := h
    obtain ⟨ha1, ha2⟩ := LConst.substOpaque_eq_self_of_allTyNames hp a ha
    obtain ⟨hb1, hb2⟩ := LConst.substOpaque_eq_self_of_allTyNames hp b hb
    obtain ⟨hr1, hr2⟩ := LConst.substOpaque_eq_self_of_allTyNamesEntries hp rest hr
    refine ⟨by simp only [LConst.substOpaqueEntries, ha1, hb1, hr1], fun k v hw => ?_⟩
    simp only [LConst.wtEntries, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [LConst.dataSortsKeptEntries, ha2 hw.1.1.1.1, hb2 hw.1.1.2, hr2 k v hw.2,
      Bool.and_self]
/-- `LConst.substOpaque_eq_self_of_allTyNames` on lists. -/
theorem LConst.substOpaque_eq_self_of_allTyNamesElems
    (hp : ∀ n s, σ n = some s → p n = false) :
    ∀ es : List LConst, LConst.allTyNamesElems p es = true →
      LConst.substOpaqueElems σ es = es ∧
        (∀ a, LConst.wtElems a es = true → LConst.dataSortsKeptElems σ es = true) ∧
        ∀ ss, LConst.wtArgs ss es = true → LConst.dataSortsKeptElems σ es = true
  | [], _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | a :: rest, h => by
    simp only [LConst.allTyNamesElems, Bool.and_eq_true] at h
    obtain ⟨ha1, ha2⟩ := LConst.substOpaque_eq_self_of_allTyNames hp a h.1
    obtain ⟨hr1, hr2, hr3⟩ := LConst.substOpaque_eq_self_of_allTyNamesElems hp rest h.2
    refine ⟨by simp only [LConst.substOpaqueElems, ha1, hr1], fun s hw => ?_, fun ss hw => ?_⟩
    · simp only [LConst.wtElems, Bool.and_eq_true] at hw
      simp only [LConst.dataSortsKeptElems, ha2 hw.1.1, hr2 s hw.2, Bool.and_self]
    · cases ss with
      | nil => simp [LConst.wtArgs] at hw
      | cons s ss =>
        simp only [LConst.wtArgs, Bool.and_eq_true] at hw
        simp only [LConst.dataSortsKeptElems, ha2 hw.1.1, hr3 ss hw.2, Bool.and_self]
end

/-- `σ` leaves alone an expression all of whose type constructor names satisfy `p`, when it
    maps no name satisfying `p`. -/
theorem LExpr.substOpaque_eq_self_of_allTyNames
    (hp : ∀ n s, σ n = some s → p n = false) :
    ∀ e : LExpr T.mono, e.allTyNames p = true → e.substOpaque σ = e := by
  intro e
  induction e with
  | const m c =>
    intro h
    simp [LExpr.substOpaque, (LConst.substOpaque_eq_self_of_allTyNames hp c h).1]
  | op m o ty | fvar m o ty =>
    intro h
    cases ty with
    | none => rfl
    | some t =>
      simp only [LExpr.allTyNames, Option.all_some] at h
      simp [LExpr.substOpaque, LMonoTy.substOpaque_eq_self_of_allTyNames hp t h]
  | bvar => intro _; rfl
  | abs m n ty e ih =>
    intro h
    simp only [LExpr.allTyNames, Bool.and_eq_true] at h
    cases ty with
    | none => simp [LExpr.substOpaque, ih h.2]
    | some t =>
      simp only [Option.all_some] at h
      simp [LExpr.substOpaque, LMonoTy.substOpaque_eq_self_of_allTyNames hp t h.1, ih h.2]
  | quant m k n ty tr e ihtr ihe =>
    intro h
    simp only [LExpr.allTyNames, Bool.and_eq_true] at h
    cases ty with
    | none => simp [LExpr.substOpaque, ihtr h.1.2, ihe h.2]
    | some t =>
      simp only [Option.all_some] at h
      simp [LExpr.substOpaque, LMonoTy.substOpaque_eq_self_of_allTyNames hp t h.1.1, ihtr h.1.2,
        ihe h.2]
  | app m f a ihf iha =>
    intro h
    simp only [LExpr.allTyNames, Bool.and_eq_true] at h
    simp [LExpr.substOpaque, ihf h.1, iha h.2]
  | ite m c t e ihc iht ihe =>
    intro h
    simp only [LExpr.allTyNames, Bool.and_eq_true] at h
    simp [LExpr.substOpaque, ihc h.1.1, iht h.1.2, ihe h.2]
  | eq m a b iha ihb =>
    intro h
    simp only [LExpr.allTyNames, Bool.and_eq_true] at h
    simp [LExpr.substOpaque, iha h.1, ihb h.2]

/-- The constants of an expression all of whose type constructor names satisfy `p` have type
    constructor names satisfying `p`. -/
theorem LExpr.allTyNames_getConsts :
    ∀ e : LExpr T.mono, e.allTyNames p = true → ∀ c ∈ e.getConsts, c.allTyNames p = true := by
  intro e
  induction e with
  | const m c =>
    intro h c' hc
    simp only [LExpr.getConsts, List.mem_singleton] at hc
    subst hc; exact h
  | op | fvar | bvar => intro _ c hc; simp [LExpr.getConsts] at hc
  | abs m n ty e ih =>
    intro h c hc
    simp only [LExpr.allTyNames, Bool.and_eq_true] at h
    exact ih h.2 c (by simpa [LExpr.getConsts] using hc)
  | quant m k n ty tr e ihtr ihe =>
    intro h c hc
    simp only [LExpr.allTyNames, Bool.and_eq_true] at h
    simp only [LExpr.getConsts, List.mem_append] at hc
    exact hc.elim (ihtr h.1.2 c) (ihe h.2 c)
  | app m f a ihf iha =>
    intro h c hc
    simp only [LExpr.allTyNames, Bool.and_eq_true] at h
    simp only [LExpr.getConsts, List.mem_append] at hc
    exact hc.elim (ihf h.1 c) (iha h.2 c)
  | ite m c t e ihc iht ihe =>
    intro h x hx
    simp only [LExpr.allTyNames, Bool.and_eq_true] at h
    simp only [LExpr.getConsts, List.mem_append] at hx
    exact hx.elim (fun hx => hx.elim (ihc h.1.1 x) (iht h.1.2 x)) (ihe h.2 x)
  | eq m a b iha ihb =>
    intro h c hc
    simp only [LExpr.allTyNames, Bool.and_eq_true] at h
    simp only [LExpr.getConsts, List.mem_append] at hc
    exact hc.elim (iha h.1 c) (ihb h.2 c)

end

end -- public section

end Lambda
