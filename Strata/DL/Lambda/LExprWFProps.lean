/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExpr
public import Strata.Util.ListUtilsProps
import Strata.Util.StringProps

/-!
## Properties of Well-formed Lambda Expressions

Theorems about the well-formedness predicates, substitution operations, and
beta reduction defined in `Strata.DL.Lambda.LExprWF` (`freeVars`, `varOpen`,
`varClose`, `lcAt`, `WF`, `liftBVars`, `substFvar(s)`, `substFvarsBy`, `substK`,
`betaReduce(K)`, `betaReduceRedexesFuel` and its wrappers).

### Local closedness (`varOpen` / `varClose` / `lcAt`)
`varOpen` preserves `sizeOf`, `varClose`/`varOpen` are mutually inverse on fresh
and locally-closed terms (`varClose_of_varOpen`, `varOpen_varClose_when_lcAt`,
`varOpen_of_varClose`), and `lcAt` is reflected through opening under binders
(`lcAt_substK_inv`, `lcAt_varOpen_inv`, `lcAt_varOpen_abs`, `lcAt_varOpen_quant`).

### `liftBVars` / `substFvars`: bvar handling
`liftBVars` is the identity on locally-closed terms (`liftBVars_eq_of_lcAt`), and
`substFvars` coincides with its lifting variant when every replacement is locally
closed (`substFvars_eq_substFvarsLifting_of_lcAt`).

### `substFvars` unfolding
`substFvars_unfold` rewrites `substFvars` to a single structural recursion
(bypassing the `isEmpty` guard); the `@[simp]` per-constructor corollaries
(`substFvars_const'`, `substFvars_app`, `substFvars_abs`, …) follow from it.

### `substFvars` and `eraseMetadata`
`freeVars` and `substFvars` commute with `eraseMetadata` (`freeVars_eraseMetadata`,
`substFvars_eraseMetadata_congr`, `substFvars_eraseMetadata_values_congr`), and
`substFvars` depends only on `Map.find?` (`substFvars_congr_find`).

### `liftBVars` / `substK` and `eraseMetadata`
`liftBVars`, `substK`, and `varOpen` each preserve `eraseMetadata` equality. Replacing metadata
twice is replacing it once (`replaceMetadata_replaceMetadata`).

### `getVars` and `freeVars`
`getVars` is the identifier projection of `freeVars` (`getVars_eq_freeVars_idents`),
so closed terms have no `getVars` (`closed_implies_getVars_nil`).
Opening a binder keeps the operators, constants and binder annotations
(`getOps_varOpen`, `getConsts_varOpen`, `binderAnnotations_varOpen`) and adds
at most the opened variable to `freeVars` (`varOpen_freeVars_subset`); every
free variable of `substK` comes from the base or the substituted term
(`freeVars_substK_mem`, `getVars_substK_mem`); some identifier is always fresh
(`exists_notMem_getVars`, `fresh_of_notMem_getVars`); a name is a variable exactly when it
occurs free (`mem_getVars_iff`).

### Beta reduction (`betaReduce` / `betaReduceRedexes*`)
On a locally-closed redex, the lifting/decrementing reduction coincides with
plain `subst` (`betaReduceWith_eq_subst_of_lc` for any metadata-indexed
replacement family; `betaReduce_eq_subst_of_lc` for the single-argument case).
The non-erasing redex walker preserves every operator occurrence — the
call-preservation statement `getOps_subset_betaReduceRedexesPreservingArgs`
(via `getOps_subset_betaReduceRedexesFuel`, at every fuel budget); the
analogous statement for the erasing walker is provably false, because a
constant-lambda redex erases its argument's operators
(`getOps_betaReduce_of_not_bvarUsed`; alias redexes preserve them,
`getOps_body_subset_betaReduce` / `getOps_arg_subset_betaReduce`).
The free variables and the operators of `betaReduceRedexes e` are among those of `e`
(`getVars_betaReduceRedexes_subset`, `getOps_betaReduceRedexes_subset`), and under any metadata
combinator so are its binder annotations, operator annotations, constants and annotation types
(`binderAnnotations_`, `opAnnots_`, `getConsts_`, `exprAnnotTys_betaReduceRedexesWith_subset`).

### Substitution by a lookup function (`substFvarsBy`)
`substFvars` is `substFvarsBy` at the map's lookup (`substFvars_eq_substFvarsBy`).
`substFvarsBy` depends only on the lookup at the free variables (`substFvarsBy_congr`),
two substitutions compose into one (`substFvarsBy_comp`), and substituting expressions
without operators adds no operator (`getOps_substFvarsBy`); in general an operator of a
substitution is one of the expression or of a substituted expression (`getOps_substFvarsBy_mem`).
`freeVars_substFvars` says where each free variable of a substitution's result comes from.

### Fully annotated expressions
In a fully annotated expression every free variable and every operator carries an
annotation (`freeVars_isSome_of_fullyAnnotated`, `exists_opAnnots_of_fullyAnnotated`).

### Rewriting annotations (`replaceUserProvidedType`)
Rewriting annotations keeps the operators (`getOps_replaceUserProvidedType`), rewrites the
annotations of free variables and operators (`freeVars_replaceUserProvidedType`,
`opAnnots_replaceUserProvidedType`), and is the identity at the identity
(`replaceUserProvidedType_id`, `mapExprTys_id`). `mapExprTys_fvar_none`, `mapExprTys_fvar_some`,
`mapExprTys_op_none` and `mapExprTys_op_some` give the effect on a free variable and an operator
without and with an annotation.
-/

namespace Lambda
open Std (ToFormat Format format)

namespace LExpr

variable {T : LExprParams} [DecidableEq T.IDMeta]

/-- Replacing the root metadata and then erasing all metadata is the same as
erasing directly: `replaceMetadata1` only touches the root, which erasure
overwrites. The substitution functions keep each occurrence's root metadata via
`replaceMetadata1`, so proofs up to `eraseMetadata` use this to discharge it. -/
theorem eraseMetadata_replaceMetadata1 {T : LExprParamsT} {L : Type} (m : T.base.Metadata) (e : LExpr T L) :
    (replaceMetadata1 m e).eraseMetadata = e.eraseMetadata := by
  cases e <;> simp [replaceMetadata1, eraseMetadata, replaceMetadata]

/-- Replacing an expression's metadata twice is replacing it once by the composite. -/
public theorem replaceMetadata_replaceMetadata {T : LExprParamsT} {L : Type} {N₁ N₂ : Type}
    (e : LExpr T L) (g : T.base.Metadata → N₁) (f : N₁ → N₂) :
    (e.replaceMetadata g).replaceMetadata f = e.replaceMetadata (f ∘ g) := by
  induction e <;> simp_all [LExpr.replaceMetadata]

/-- `replaceMetadata1` changes only the root metadata, not the operator occurrences. -/
private theorem getOps_replaceMetadata1 {T : LExprParamsT} (m : T.base.Metadata) (e : LExprId T) :
    getOps (replaceMetadata1 m e) = getOps e := by
  cases e <;> simp [replaceMetadata1]

/-! ### Local closedness: `varOpen` / `varClose` / `lcAt` -/

theorem varOpen_sizeOf {T} {L : Type} [LocShape ⟨T, GenericTy⟩ L T.IDMeta] [LawfulLocShape ⟨T, GenericTy⟩ L T.IDMeta] :
  ∀ (x:IdentT GenericTy T.IDMeta) (e : LExpr ⟨T, GenericTy⟩ L) k,
    (varOpen (T := T) k x e).sizeOf = e.sizeOf := by
  intros x e
  induction e
  case const _ _ | op _ _ _ | read _ _ _ =>
    unfold varOpen substK; solve | simp
  case bvar _ n =>
    intro k
    unfold varOpen substK
    split <;> solve | simp
  case abs _ ty e IH =>
    unfold varOpen substK
    intro k
    simp only [sizeOf]
    unfold varOpen at IH
    grind
  case quant _ ty e trigger x_IH trigger_IH =>
    unfold varOpen substK
    intro k
    simp only [sizeOf]
    unfold varOpen at x_IH trigger_IH
    grind
  case app _ _ lhs_IH rhs_IH  | eq _ _ lhs_IH rhs_IH =>
    unfold varOpen substK
    unfold varOpen at lhs_IH rhs_IH
    simp only [sizeOf]
    grind
  case ite _ _ c_IH then_IH else_IH =>
    unfold varOpen substK
    unfold varOpen at c_IH then_IH else_IH
    simp only [sizeOf]
    grind

/-- Closing a variable at the index it was opened at gives back the expression, when the
    variable is not free in it. -/
theorem varClose_of_varOpen [LawfulBEq T.IDMeta] [BEq GenericTy] [ReflBEq GenericTy]
    [LawfulBEq GenericTy] {x : IdentT GenericTy T.IDMeta} {e : LExprG T GenericTy} {i : Nat}
    (h : fresh x e) :
  varClose (T := T) (GenericTy := GenericTy) i x (varOpen i x e) = e := by
  induction e generalizing i x
  all_goals try simp_all [fresh, varOpen, varClose]
  case bvar _ j =>
    by_cases hi : j = i <;>
    simp_all [varClose]
  case read m name ty =>
    obtain ⟨x1, x2⟩ := x
    simp only [Prod.mk.injEq, not_and] at h
    have hb : (name == x1 && ty == x2) = false := by
      by_cases h1 : name = x1
      · have h2 : ¬ ty = x2 := fun e => h h1.symm e.symm
        simp [h1, h2]
      · simp [h1]
    simp only
    exact fun h1 h2 => h h1 h2.symm
  done

---------------------------------------------------------------------

theorem varOpen_varClose_when_lcAt [DecidableEq GenericTy] [BEq T.Metadata] [LawfulBEq T.Metadata]
  {k i : Nat} {x : IdentT GenericTy T.IDMeta} {e : LExprG T GenericTy}
  (h1 : lcAt k e) (h2 : k <= i) :
  (varOpen i x (varClose (T := T) (GenericTy := GenericTy) i x e)) = e := by
  induction e generalizing k i x
  case const c ty =>
    simp [varOpen, varClose]
  case op o ty =>
    simp [varOpen, varClose]
  case bvar j =>
    simp_all [lcAt, varOpen, varClose]; omega
  case read name ty =>
    simp_all [lcAt, varOpen, varClose]
    by_cases hx: x.fst = name <;> simp_all
    by_cases ht: ty = x.snd <;> simp_all
  case abs e e_ih =>
    simp_all [lcAt, varOpen, varClose]
    simp_all [@e_ih (k + 1) (i + 1) x.fst]
  case quant qk e tr_ih e_ih =>
    simp_all [lcAt, varOpen, varClose]
    simp_all [@e_ih (k + 1) (i + 1) x.fst, @tr_ih (k + 1) (i + 1) x.fst]
  case app fn e fn_ih e_ih =>
    simp_all [lcAt, varOpen, varClose]
    simp_all [@e_ih k i x.fst, @fn_ih k i x.fst]
  case ite c t e c_ih t_ih e_ih =>
    simp_all [lcAt, varOpen, varClose]
    simp_all [@e_ih k i x.fst, @c_ih k i x.fst, @t_ih k i x.fst]
  case eq e1 e2 e1_ih e2_ih =>
    simp_all [lcAt, varOpen, varClose]
    simp_all [@e1_ih k i x.fst, @e2_ih k i x.fst]
  done

/-- The free variables of `e` with `x` closed: those of `e` but `x`. -/
theorem mem_freeVars_varClose {k : Nat} {x : Identifier T.IDMeta} {τ : LMonoTy}
    {e : LExprM T} {y : Identifier T.IDMeta} {ty : Option LMonoTy} :
    (y, ty) ∈ (varClose k (x, some τ) e).freeVars ↔
      (y, ty) ∈ e.freeVars ∧ ¬(y = x ∧ ty = some τ) := by
  induction e generalizing k with
  | read m z zty =>
    by_cases hz : z = x ∧ zty = some τ
    · obtain ⟨rfl, rfl⟩ := hz; simp [varClose]
    · have hb : ((x == z) && (zty == some τ)) = false := by
        by_cases h1 : z = x
        · subst h1; simpa using hz
        · simp [Ne.symm h1]
      simp only [varClose, LocShape.toVar?_identifier, hb, Bool.false_eq_true, ↓reduceIte, freeVars,
        Option.toList_some, List.map_cons, List.map_nil, LocShape.children_identifier,
        List.attach_nil, List.flatMap_nil, List.append_nil, List.mem_cons, Prod.mk.injEq,
        List.not_mem_nil, or_false, not_and, iff_self_and, and_imp]
      exact fun h1 h2 h3 h4 => hz ⟨h1.symm.trans h3, h2.symm.trans h4⟩
  | _ => simp_all [varClose, or_and_right]

/-- Annotating the free variables commutes with closing a variable `x` that every occurrence
    annotates with the annotation `ann` gives it. -/
theorem annotateFvars_varClose {ann : Identifier T.IDMeta → Option LMonoTy} {k : Nat}
    {x : Identifier T.IDMeta} {τ : LMonoTy} {e : LExprM T}
    (hann : ∀ ty, (x, ty) ∈ e.freeVars → ty = some τ) (hx : ann x = some τ) :
    (varClose k (x, some τ) e).annotateFvars ann =
      varClose k (x, some τ) (e.annotateFvars ann) := by
  induction e generalizing k with
  | read m z zty =>
    by_cases hz : z = x
    · subst hz
      obtain rfl := hann zty (by simp)
      simp [varClose, hx]
    · have hb : ∀ t : Option LMonoTy, ((x == z) && (t == some τ)) = false := fun t => by
        simp [Ne.symm hz]
      simp [varClose, hb]
  | _ => simp_all [varClose]

omit [DecidableEq T.IDMeta] in
/-- Annotating the free variables keeps local closedness. -/
theorem lcAt_annotateFvars {ann : Identifier T.IDMeta → Option LMonoTy} {k : Nat}
    {e : LExprM T} : (e.annotateFvars ann).lcAt k = e.lcAt k := by
  induction e generalizing k <;> simp_all [lcAt]

/-- Closing a variable into the bound variable `k` of an expression without loose bound
    variables past `k` leaves none past `k + 1`. -/
theorem lcAt_varClose {k : Nat} {x : Identifier T.IDMeta} {τ : LMonoTy} {e : LExprM T}
    (h : e.lcAt k = true) : (varClose k (x, some τ) e).lcAt (k + 1) = true := by
  induction e generalizing k with
  | read m z zty =>
    simp only [varClose, LocShape.toVar?_identifier]
    split <;> simp [lcAt]
  | bvar m i => simp only [varClose, lcAt, decide_eq_true_eq] at h ⊢; omega
  | _ => simp_all [varClose, lcAt]

omit [DecidableEq T.IDMeta] in
theorem lcAt_substK_inv {GenericTy : Type} {k i : Nat} {s : T.Metadata → LExprG T GenericTy}
    {e : LExprG T GenericTy} (he: lcAt k (substK i s e)) (hik: k ≤ i) : lcAt (i + 1) e := by
  induction e generalizing i k s <;> simp_all[lcAt] <;> try grind
  case bvar id j =>
    by_cases j = i
    case pos hji => omega
    case neg hji => rw [ite_eq_right hji] at he; simp [lcAt] at he; omega

omit [DecidableEq T.IDMeta] in
theorem lcAt_varOpen_inv {GenericTy : Type} {k i : Nat} {x : IdentT GenericTy T.IDMeta}
    {e : LExprG T GenericTy} (hs: lcAt k (varOpen i x e)) (hik: k ≤ i) : lcAt (i + 1) e := by
  unfold varOpen at hs; exact (lcAt_substK_inv hs hik)

omit [DecidableEq T.IDMeta] in
theorem lcAt_varOpen_abs {GenericTy : Type} {k i : Nat} {x : IdentT GenericTy T.IDMeta}
  {y : LExprG T GenericTy} {m : T.Metadata} {name : String} {ty : Option GenericTy}
  (h1 : lcAt k (varOpen i x y)) (h2 : k <= i) :
  lcAt i (abs m name ty y) := by
  simp only [lcAt]; apply (lcAt_varOpen_inv (k := k) (i := i))<;> assumption

omit [DecidableEq T.IDMeta] in
theorem lcAt_varOpen_quant {GenericTy : Type} {k i : Nat} {x : IdentT GenericTy T.IDMeta}
  {y tr : LExprG T GenericTy} {m : T.Metadata} {qk : QuantifierKind} {name : String} {ty : Option GenericTy}
  (hy : lcAt k (varOpen i x y)) (hki : k <= i)
  (htr: lcAt k (varOpen i x tr)) :
  lcAt i (quant m qk name ty tr y) := by
  simp only [lcAt, Bool.and_eq_true]; constructor<;> apply (lcAt_varOpen_inv (k := k) (i := i)) <;> assumption

theorem varOpen_of_varClose {T} {GenericTy} [BEq T.Metadata] [LawfulBEq T.Metadata] [DecidableEq T.IDMeta] [DecidableEq GenericTy] {i : Nat} {x : IdentT GenericTy T.IDMeta} {e : LExprG T GenericTy} (h : LExpr.WF e) :
  varOpen i x (varClose i x e) = e := by
  simp_all only [WF]
  rename_i r1 r2 r3
  have c := varOpen_varClose_when_lcAt (GenericTy:=GenericTy) (k:=0) (e:=e) (i:=i) (x:=x) h
  simp only [Nat.zero_le, forall_const] at c
  exact c

---------------------------------------------------------------------

/-! ### `liftBVars` / `substFvars`: bvar handling -/

omit [DecidableEq T.IDMeta] in
/-- `liftBVars` is the identity on expressions with no dangling bvars at or above `cutoff`. -/
theorem liftBVars_eq_of_lcAt
    {e : LExprM T} {cutoff : Nat}
    (h : lcAt cutoff e = true) (n : Nat)
    : liftBVars n e cutoff = e := by
  induction e generalizing cutoff with
  | const | op | read => simp [liftBVars]
  | bvar => simp [liftBVars, lcAt] at h ⊢; omega
  | abs _ _ _ _ ih => simp only [lcAt, liftBVars, abs.injEq, true_and] at h ⊢; exact ih h
  | quant _ _ _ _ _ _ ih_tr ih_body => simp only [lcAt, Bool.and_eq_true, liftBVars, quant.injEq, true_and] at h ⊢; exact ⟨ih_tr h.1, ih_body h.2⟩
  | app _ _ _ ih1 ih2 => simp only [lcAt, Bool.and_eq_true, liftBVars, app.injEq, true_and] at h ⊢; exact ⟨ih1 h.1, ih2 h.2⟩
  | ite _ _ _ _ ih1 ih2 ih3 => simp only [lcAt, Bool.and_eq_true, liftBVars, ite.injEq, true_and] at h ⊢; exact ⟨ih1 h.1.1, ih2 h.1.2, ih3 h.2⟩
  | eq _ _ _ ih1 ih2 => simp only [lcAt, Bool.and_eq_true, liftBVars, eq.injEq, true_and] at h ⊢; exact ⟨ih1 h.1, ih2 h.2⟩

private theorem substFvarsAux_eq_go_of_lcAt
    (e : LExprM T) (sm : Map T.Identifier (LExprM T)) (depth : Nat)
    (h : ∀ (k : T.Identifier) (v : LExprM T), Map.find? sm k = some v → lcAt 0 v = true)
    : substFvars.substFvarsAux e sm = substFvarsLifting.go sm e depth := by
  induction e generalizing depth with
  | const | op | bvar => simp
  | read m name ty =>
    simp only [substFvars.substFvarsAux, substFvarsLifting.go, LocShape.toVar?_identifier]
    cases hfind : sm.find? name with
    | some to => simp only; rw [liftBVars_eq_of_lcAt (h name to hfind)]
    | none => simp
  | abs _ _ _ _ ih =>
    simp only [substFvars.substFvarsAux, substFvarsLifting.go]
    exact congrArg _ (ih (depth + 1))
  | quant _ _ _ _ _ _ ih_tr ih_body =>
    simp only [substFvars.substFvarsAux, substFvarsLifting.go]
    rw [ih_tr (depth + 1), ih_body (depth + 1)]
  | app _ _ _ ih1 ih2 =>
    simp only [substFvars.substFvarsAux, substFvarsLifting.go]
    rw [ih1 depth, ih2 depth]
  | ite _ _ _ _ ih1 ih2 ih3 =>
    simp only [substFvars.substFvarsAux, substFvarsLifting.go]
    rw [ih1 depth, ih2 depth, ih3 depth]
  | eq _ _ _ ih1 ih2 =>
    simp only [substFvars.substFvarsAux, substFvarsLifting.go]
    rw [ih1 depth, ih2 depth]

/-- `substFvars` and `substFvarsLifting` coincide when all replacement values are locally closed. -/
theorem substFvars_eq_substFvarsLifting_of_lcAt
    {e : LExprM T} {sm : Map T.Identifier (LExprM T)}
    (h : ∀ (k : T.Identifier) (v : LExprM T), Map.find? sm k = some v → lcAt 0 v = true)
    : substFvars e sm = substFvarsLifting e sm := by
  simp only [substFvars, substFvarsLifting]
  split
  · rfl
  · exact substFvarsAux_eq_go_of_lcAt e sm 0 h

---------------------------------------------------------------------

/-! ### `substFvars` unfolding -/

/-- `substFvars` unfolds to a structural recursion, bypassing the `isEmpty` guard.
    The `isEmpty` check is an optimization; when `sm` is empty, `substFvarsAux`
    is the identity anyway. This single lemma subsumes the per-constructor
    unfolding lemmas (`substFvars_const'`, `substFvars_app`, etc.). -/
theorem substFvars_unfold
    (e : LExprM T) (sm : Map T.Identifier (LExprM T)) :
    LExpr.substFvars e sm = match e with
      | .const _ _ => e | .bvar _ _ => e | .op _ _ _ => e
      | .read m name _ => match sm.find? name with | some to => replaceMetadata1 m to | none => e
      | .abs m name ty e' => .abs m name ty (LExpr.substFvars e' sm)
      | .quant m qk name ty tr' e' =>
          .quant m qk name ty (LExpr.substFvars tr' sm) (LExpr.substFvars e' sm)
      | .app m fn e' => .app m (LExpr.substFvars fn sm) (LExpr.substFvars e' sm)
      | .ite m c t e' =>
          .ite m (LExpr.substFvars c sm) (LExpr.substFvars t sm) (LExpr.substFvars e' sm)
      | .eq m e1 e2 => .eq m (LExpr.substFvars e1 sm) (LExpr.substFvars e2 sm) := by
  simp only [LExpr.substFvars]; split
  · -- sm.isEmpty = true: both sides reduce to e (with recursive substFvars = id)
    rename_i h_empty
    have h_find_none : ∀ (n : T.Identifier), sm.find? n = none := by
      intro n; cases sm with | nil => rfl | cons _ _ => simp [Map.isEmpty] at h_empty
    cases e with
    | _ => simp [h_find_none]
  · -- sm.isEmpty = false: substFvars = substFvarsAux, structurally matching the RHS
    rename_i h_ne
    cases e with
    | read m name ty =>
      cases hf : sm.find? name <;> simp [hf]
    | _ => simp

@[simp] theorem substFvars_const' (m : T.Metadata) (c : LConst) (sm : Map T.Identifier (LExprM T)) :
    LExpr.substFvars (LExpr.const m c) sm = LExpr.const m c := by rw [substFvars_unfold]
@[simp] theorem substFvars_op' (m : T.Metadata) (n : Identifier T.IDMeta) (t : Option T.mono.TypeType) (sm : Map T.Identifier (LExprM T)) :
    LExpr.substFvars (LExpr.op m n t) sm = LExpr.op m n t := by rw [substFvars_unfold]
@[simp] theorem substFvars_bvar (m : T.Metadata) (i : Nat) (sm : Map T.Identifier (LExprM T)) :
    LExpr.substFvars (LExpr.bvar m i) sm = LExpr.bvar m i := by rw [substFvars_unfold]
@[simp] theorem substFvars_ite (m : T.Metadata) (c t f : LExprM T) (sm : Map T.Identifier (LExprM T)) :
    LExpr.substFvars (LExpr.ite m c t f) sm =
      LExpr.ite m (LExpr.substFvars c sm) (LExpr.substFvars t sm) (LExpr.substFvars f sm) := by rw [substFvars_unfold]
@[simp] theorem substFvars_eq (m : T.Metadata) (e1 e2 : LExprM T) (sm : Map T.Identifier (LExprM T)) :
    LExpr.substFvars (LExpr.eq m e1 e2) sm =
      LExpr.eq m (LExpr.substFvars e1 sm) (LExpr.substFvars e2 sm) := by rw [substFvars_unfold]
@[simp] theorem substFvars_app (m : T.Metadata) (e1 e2 : LExprM T) (sm : Map T.Identifier (LExprM T)) :
    LExpr.substFvars (LExpr.app m e1 e2) sm =
      LExpr.app m (LExpr.substFvars e1 sm) (LExpr.substFvars e2 sm) := by rw [substFvars_unfold]
@[simp] theorem substFvars_abs (m : T.Metadata) (name : String) (ty : Option LMonoTy) (body : LExprM T) (sm : Map T.Identifier (LExprM T)) :
    LExpr.substFvars (.abs m name ty body) sm = .abs m name ty (LExpr.substFvars body sm) := by rw [substFvars_unfold]
@[simp] theorem substFvars_quant (m : T.Metadata) (qk : QuantifierKind) (name : String) (ty : Option LMonoTy) (tr body : LExprM T) (sm : Map T.Identifier (LExprM T)) :
    LExpr.substFvars (.quant m qk name ty tr body) sm =
      .quant m qk name ty (LExpr.substFvars tr sm) (LExpr.substFvars body sm) := by rw [substFvars_unfold]

omit [DecidableEq T.IDMeta] in
/-- A property closed under application holds of a function applied to arguments
    (`LExpr.mkApp`) when it holds of the function and the arguments. -/
theorem mkApp_closed {L : Type} (P : LExpr T.mono L → Prop)
    (happ : ∀ m a b, P a → P b → P (.app m a b)) (m : T.Metadata) :
    ∀ {f : LExpr T.mono L} {as : List (LExpr T.mono L)}, P f → (∀ a ∈ as, P a) → P (f.mkApp m as)
  | _, [], hf, _ => hf
  | f, a :: as, hf, has => mkApp_closed P happ m (f := .app m f a) (as := as)
      (happ m f a hf (has a List.mem_cons_self)) fun b hb => has b (List.mem_cons_of_mem _ hb)

omit [DecidableEq T.IDMeta] in
/-- A property closed under abstraction holds of an abstraction over several arguments
    (`LExpr.absMulti`) when it holds of the body. -/
theorem absMulti_closed {L : Type} (P : LExpr T.mono L → Prop)
    (habs : ∀ m n t b, P b → P (.abs m n t b)) (m : T.Metadata) :
    ∀ (tys : List LMonoTy) {b : LExpr T.mono L}, P b → P (LExpr.absMulti m tys b)
  | [], _, hb => hb
  | _ :: tys, _, hb => habs _ _ _ _ (absMulti_closed P habs m tys hb)

/-- Free-variable substitution (`LExpr.substFvars`) distributes over `LExpr.mkApp`. -/
theorem substFvars_mkApp (B : Map T.Identifier (LExprM T))
    (m : T.Metadata) : ∀ (f : LExprM T) (as : List (LExprM T)),
    (f.mkApp m as).substFvars B = (f.substFvars B).mkApp m (as.map (·.substFvars B))
  | _, [] => rfl
  | f, a :: as => by
    simp only [LExpr.mkApp, List.map_cons]
    rw [substFvars_mkApp B m, LExpr.substFvars_app]

/-! ### `substFvars` and `eraseMetadata` -/

/-- freeVars is invariant under eraseMetadata. -/
theorem freeVars_eraseMetadata {T : LExprParamsT}
    (e : LExprId T) :
    LExpr.freeVars e.eraseMetadata = LExpr.freeVars e := by
  induction e <;>
    simp_all [LExpr.eraseMetadata, LExpr.replaceMetadata]

/-- If two expressions have the same eraseMetadata, they have the same freeVars. -/
theorem freeVars_of_eraseMetadata_eq {T : LExprParamsT}
    (e₁ e₂ : LExprId T) (h : e₁.eraseMetadata = e₂.eraseMetadata) :
    LExpr.freeVars e₁ = LExpr.freeVars e₂ := by
  have h1 := freeVars_eraseMetadata e₁
  have h2 := freeVars_eraseMetadata e₂
  rw [h] at h1; rw [← h1, h2]

/-- substFvars preserves eraseMetadata equality. -/
theorem substFvars_eraseMetadata_congr
    (e₁ e₂ : LExprM T)
    (sm : Map T.Identifier (LExprM T))
    (h : e₁.eraseMetadata = e₂.eraseMetadata) :
    (LExpr.substFvars e₁ sm).eraseMetadata = (LExpr.substFvars e₂ sm).eraseMetadata := by
  cases sm with
  | nil => simp only [substFvars, Map.isEmpty, ↓reduceIte]; exact h
  | cons p rest =>
  -- sm is nonempty, so substFvars = substFvarsAux
  suffices hsuff : ∀ (e₁ e₂ : LExprM T) (sm : Map T.Identifier (LExprM T)),
      e₁.eraseMetadata = e₂.eraseMetadata →
      (LExpr.substFvars.substFvarsAux e₁ sm).eraseMetadata =
      (LExpr.substFvars.substFvarsAux e₂ sm).eraseMetadata by
    change (LExpr.substFvars.substFvarsAux e₁ (p :: rest)).eraseMetadata =
           (LExpr.substFvars.substFvarsAux e₂ (p :: rest)).eraseMetadata
    exact hsuff e₁ e₂ (p :: rest) h
  intro e₁ e₂ sm h
  induction e₁ generalizing e₂ sm with
  | const m c =>
    cases e₂ <;> delta LExpr.eraseMetadata LExpr.replaceMetadata at h <;> try contradiction
    injection h; subst_vars
    simp [LExpr.eraseMetadata, LExpr.replaceMetadata]
  | op m n t =>
    cases e₂ <;> delta LExpr.eraseMetadata LExpr.replaceMetadata at h <;> try contradiction
    injection h; subst_vars
    simp [LExpr.eraseMetadata, LExpr.replaceMetadata]
  | bvar m i =>
    cases e₂ <;> delta LExpr.eraseMetadata LExpr.replaceMetadata at h <;> try contradiction
    injection h; subst_vars
    simp [LExpr.eraseMetadata, LExpr.replaceMetadata]
  | read m x ty =>
    cases e₂ <;> delta LExpr.eraseMetadata LExpr.replaceMetadata at h <;> try contradiction
    rename_i m₂; injection h; subst_vars
    simp only [LExpr.substFvars.substFvarsAux, LocShape.toVar?_identifier]
    split <;> (first | rfl | simp [eraseMetadata_replaceMetadata1] | simp [LExpr.eraseMetadata, LExpr.replaceMetadata])
  | abs m n t b ih =>
    cases e₂ <;> delta LExpr.eraseMetadata LExpr.replaceMetadata at h <;> try contradiction
    rename_i m₂ n₂ t₂ b₂; injection h; subst_vars
    simp only [LExpr.substFvars.substFvarsAux, LExpr.eraseMetadata, LExpr.replaceMetadata]
    congr 1; exact ih b₂ sm (by delta LExpr.eraseMetadata LExpr.replaceMetadata; assumption)
  | app m f a ihf iha =>
    cases e₂ <;> delta LExpr.eraseMetadata LExpr.replaceMetadata at h <;> try contradiction
    rename_i m₂ f₂ a₂; injection h
    simp only [LExpr.substFvars.substFvarsAux, LExpr.eraseMetadata, LExpr.replaceMetadata]
    exact congr (congrArg _ (ihf f₂ sm (by delta LExpr.eraseMetadata LExpr.replaceMetadata; assumption)))
                (iha a₂ sm (by delta LExpr.eraseMetadata LExpr.replaceMetadata; assumption))
  | eq m l r ihl ihr =>
    cases e₂ <;> delta LExpr.eraseMetadata LExpr.replaceMetadata at h <;> try contradiction
    rename_i m₂ l₂ r₂; injection h
    simp only [LExpr.substFvars.substFvarsAux, LExpr.eraseMetadata, LExpr.replaceMetadata]
    exact congr (congrArg _ (ihl l₂ sm (by delta LExpr.eraseMetadata LExpr.replaceMetadata; assumption)))
                (ihr r₂ sm (by delta LExpr.eraseMetadata LExpr.replaceMetadata; assumption))
  | quant m qk n ty tr b iht ihb =>
    cases e₂ <;> delta LExpr.eraseMetadata LExpr.replaceMetadata at h <;> try contradiction
    rename_i m₂ qk₂ n₂ ty₂ tr₂ b₂; injection h; subst_vars
    simp only [LExpr.substFvars.substFvarsAux, LExpr.eraseMetadata, LExpr.replaceMetadata]
    exact congr (congrArg _ (iht tr₂ sm (by delta LExpr.eraseMetadata LExpr.replaceMetadata; assumption)))
                (ihb b₂ sm (by delta LExpr.eraseMetadata LExpr.replaceMetadata; assumption))
  | ite m c t f ihc iht ihf =>
    cases e₂ <;> delta LExpr.eraseMetadata LExpr.replaceMetadata at h <;> try contradiction
    rename_i m₂ c₂ t₂ f₂; injection h
    simp only [LExpr.substFvars.substFvarsAux, LExpr.eraseMetadata, LExpr.replaceMetadata]
    exact congr (congr (congrArg _ (ihc c₂ sm (by delta LExpr.eraseMetadata LExpr.replaceMetadata; assumption)))
                       (iht t₂ sm (by delta LExpr.eraseMetadata LExpr.replaceMetadata; assumption)))
                (ihf f₂ sm (by delta LExpr.eraseMetadata LExpr.replaceMetadata; assumption))

/-- substFvars with eraseMetadata-equivalent values gives eraseMetadata-equivalent results.
If two substitution maps have the same keys and their values have the same eraseMetadata,
then substFvars produces the same eraseMetadata. -/
theorem substFvars_eraseMetadata_values_congr
    (e : LExprM T)
    (sm₁ sm₂ : Map T.Identifier (LExprM T))
    (h_len : sm₁.length = sm₂.length)
    (h_keys : sm₁.map Prod.fst = sm₂.map Prod.fst)
    (h_vals : sm₁.map (fun p => p.2.eraseMetadata) = sm₂.map (fun p => p.2.eraseMetadata)) :
    (LExpr.substFvars e sm₁).eraseMetadata = (LExpr.substFvars e sm₂).eraseMetadata := by
  -- Helper: Map.find? on maps with same keys and eM-equiv values
  have find_congr : ∀ (x : T.Identifier),
      (Map.find? sm₁ x).map LExpr.eraseMetadata = (Map.find? sm₂ x).map LExpr.eraseMetadata := by
    intro x
    induction sm₁ generalizing sm₂ with
    | nil => cases sm₂ <;> simp_all [Map.find?]
    | cons p₁ rest₁ ih =>
      cases sm₂ with
      | nil => simp at h_len
      | cons p₂ rest₂ =>
        simp only [List.map_cons, List.cons.injEq] at h_keys h_vals
        simp only [Map.find?]
        rw [h_keys.1]
        split
        · simp [h_vals.1]
        · exact ih rest₂ (by simp only [List.length_cons, Nat.add_right_cancel_iff] at h_len; exact h_len) h_keys.2 h_vals.2
  -- Main proof: structural induction on e
  have hemp : sm₁.isEmpty = sm₂.isEmpty := by
    cases sm₁ <;> cases sm₂ <;> simp_all [Map.isEmpty]
  suffices hsuff : ∀ (e : LExprM T),
      (LExpr.substFvars.substFvarsAux e sm₁).eraseMetadata =
      (LExpr.substFvars.substFvarsAux e sm₂).eraseMetadata by
    unfold LExpr.substFvars
    rw [hemp]
    split
    · rfl
    · exact hsuff e
  intro e
  induction e with
  | const m c => simp [LExpr.eraseMetadata, LExpr.replaceMetadata]
  | op m n t => simp [LExpr.eraseMetadata, LExpr.replaceMetadata]
  | bvar m i => simp [LExpr.eraseMetadata, LExpr.replaceMetadata]
  | read m x ty =>
    have hfc := find_congr x
    simp only [substFvarsAux_read_identifier]
    cases h1 : Map.find? sm₁ x with
    | none =>
      cases h2 : Map.find? sm₂ x with
      | none => simp [LExpr.eraseMetadata, LExpr.replaceMetadata]
      | some v₂ => simp [h1, h2] at hfc
    | some v₁ =>
      cases h2 : Map.find? sm₂ x with
      | none => simp [h1, h2] at hfc
      | some v₂ =>
        simp only [h1, Option.map_some, h2, Option.some.injEq] at hfc
        simp only [eraseMetadata_replaceMetadata1]; exact hfc
  | abs m n t b ih =>
    simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, substFvarsAux_abs] at ih ⊢
    rw [ih]
  | app m f a ihf iha =>
    simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, substFvarsAux_app] at ihf iha ⊢
    rw [ihf, iha]
  | eq m l r ihl ihr =>
    simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, substFvarsAux_eq] at ihl ihr ⊢
    rw [ihl, ihr]
  | quant m qk n ty tr b iht ihb =>
    simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, substFvarsAux_quant] at iht ihb ⊢
    rw [iht, ihb]
  | ite m c t f ihc iht ihf =>
    simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, substFvarsAux_ite] at ihc iht ihf ⊢
    rw [ihc, iht, ihf]

/-- `substFvars` depends only on `Map.find?`, so maps with the same `find?` give the same result. -/
theorem substFvars_congr_find
    (e : LExprM T) (m₁ m₂ : Map T.Identifier (LExprM T))
    (h : ∀ k, Map.find? m₁ k = Map.find? m₂ k)
    : LExpr.substFvars e m₁ = LExpr.substFvars e m₂ := by
  induction e <;> rw [substFvars_unfold, substFvars_unfold] <;> grind

/-! ### `liftBVars` / `substK` and `eraseMetadata` -/

omit [DecidableEq T.IDMeta] in
/-- `liftBVars` preserves `eraseMetadata` equality. -/
theorem liftBVars_eraseMetadata_congr
    (n : Nat) (e₁ e₂ : LExprM T) (cutoff : Nat)
    (h : e₁.eraseMetadata = e₂.eraseMetadata) :
    (LExpr.liftBVars n e₁ cutoff).eraseMetadata = (LExpr.liftBVars n e₂ cutoff).eraseMetadata := by
  induction e₁ generalizing e₂ cutoff with
  | const m c =>
    cases e₂ <;> delta LExpr.eraseMetadata LExpr.replaceMetadata at h <;> try contradiction
    injection h; subst_vars; simp [LExpr.liftBVars, LExpr.eraseMetadata, LExpr.replaceMetadata]
  | op m nm t =>
    cases e₂ <;> delta LExpr.eraseMetadata LExpr.replaceMetadata at h <;> try contradiction
    injection h; subst_vars; simp [LExpr.liftBVars, LExpr.eraseMetadata, LExpr.replaceMetadata]
  | bvar m i =>
    cases e₂ <;> delta LExpr.eraseMetadata LExpr.replaceMetadata at h <;> try contradiction
    injection h; subst_vars
    simp only [LExpr.liftBVars]; split <;> simp [LExpr.eraseMetadata, LExpr.replaceMetadata]
  | read m x ty =>
    cases e₂ <;> delta LExpr.eraseMetadata LExpr.replaceMetadata at h <;> try contradiction
    injection h; subst_vars; simp [LExpr.liftBVars, LExpr.eraseMetadata, LExpr.replaceMetadata]
  | abs m nm t b ih =>
    cases e₂ <;> delta LExpr.eraseMetadata LExpr.replaceMetadata at h <;> try contradiction
    rename_i m₂ nm₂ t₂ b₂; injection h; subst_vars
    simp only [LExpr.liftBVars, LExpr.eraseMetadata, LExpr.replaceMetadata]
    exact congrArg _ (ih b₂ _ (by delta LExpr.eraseMetadata LExpr.replaceMetadata; assumption))
  | app m f a ihf iha =>
    cases e₂ <;> delta LExpr.eraseMetadata LExpr.replaceMetadata at h <;> try contradiction
    rename_i m₂ f₂ a₂; injection h
    simp only [LExpr.liftBVars, LExpr.eraseMetadata, LExpr.replaceMetadata]
    exact congr (congrArg _ (ihf f₂ _ (by delta LExpr.eraseMetadata LExpr.replaceMetadata; assumption)))
      (iha a₂ _ (by delta LExpr.eraseMetadata LExpr.replaceMetadata; assumption))
  | eq m l r ihl ihr =>
    cases e₂ <;> delta LExpr.eraseMetadata LExpr.replaceMetadata at h <;> try contradiction
    rename_i m₂ l₂ r₂; injection h
    simp only [LExpr.liftBVars, LExpr.eraseMetadata, LExpr.replaceMetadata]
    exact congr (congrArg _ (ihl l₂ _ (by delta LExpr.eraseMetadata LExpr.replaceMetadata; assumption)))
      (ihr r₂ _ (by delta LExpr.eraseMetadata LExpr.replaceMetadata; assumption))
  | quant m qk n ty tr b iht ihb =>
    cases e₂ <;> delta LExpr.eraseMetadata LExpr.replaceMetadata at h <;> try contradiction
    rename_i m₂ qk₂ n₂ ty₂ tr₂ b₂; injection h; subst_vars
    simp only [LExpr.liftBVars, LExpr.eraseMetadata, LExpr.replaceMetadata]
    exact congr (congrArg _ (iht tr₂ _ (by delta LExpr.eraseMetadata LExpr.replaceMetadata; assumption)))
      (ihb b₂ _ (by delta LExpr.eraseMetadata LExpr.replaceMetadata; assumption))
  | ite m c t f ihc iht ihf =>
    cases e₂ <;> delta LExpr.eraseMetadata LExpr.replaceMetadata at h <;> try contradiction
    rename_i m₂ c₂ t₂ f₂; injection h
    simp only [LExpr.liftBVars, LExpr.eraseMetadata, LExpr.replaceMetadata]
    exact congr (congr (congrArg _ (ihc c₂ _ (by delta LExpr.eraseMetadata LExpr.replaceMetadata; assumption)))
      (iht t₂ _ (by delta LExpr.eraseMetadata LExpr.replaceMetadata; assumption)))
      (ihf f₂ _ (by delta LExpr.eraseMetadata LExpr.replaceMetadata; assumption))

---------------------------------------------------------------------

omit [DecidableEq T.IDMeta] in
/-- substK commutes with eraseMetadata: if two expressions have the same
eraseMetadata and the substitution function produces the same eraseMetadata
regardless of its metadata argument, then substK preserves eraseMetadata equality. -/
theorem substK_eraseMetadata_congr
    (e₁ : LExprM T) (e₂ : LExprM T) (k : Nat)
    (s : T.Metadata → LExprM T)
    (h_eM : e₁.eraseMetadata = e₂.eraseMetadata)
    (h_s : ∀ m₁ m₂, (s m₁).eraseMetadata = (s m₂).eraseMetadata) :
    (LExpr.substK k s e₁).eraseMetadata = (LExpr.substK k s e₂).eraseMetadata := by
  -- The result follows from: substK preserves the structural shape (same eraseMetadata).
  -- Proof by structural induction on e₁, matching on e₂.
  induction e₁ generalizing e₂ k with
  | const m₁ c =>
    cases e₂ <;> simp [LExpr.eraseMetadata, LExpr.replaceMetadata] at h_eM <;> try contradiction
    rename_i c'; subst_vars
    simp [LExpr.eraseMetadata, LExpr.replaceMetadata]
  | op m₁ n t =>
    cases e₂ <;> simp only [eraseMetadata, replaceMetadata, op.injEq, true_and] at h_eM <;> try contradiction
    have ⟨hn, ht⟩ := h_eM; subst_vars
    simp [LExpr.eraseMetadata, LExpr.replaceMetadata]
  | bvar m₁ i =>
    cases e₂ <;> simp only [eraseMetadata, replaceMetadata, bvar.injEq, true_and] at h_eM <;> try contradiction
    rename_i m₂ i'; subst i'
    simp only [LExpr.substK]
    split
    · simp only [eraseMetadata]; exact h_s _ _
    · simp [LExpr.eraseMetadata, LExpr.replaceMetadata]
  | read m₁ x ty =>
    cases e₂ <;> simp only [eraseMetadata, replaceMetadata, read.injEq, true_and] at h_eM <;> try contradiction
    have ⟨hx, hty⟩ := h_eM; subst_vars
    simp [LExpr.eraseMetadata, LExpr.replaceMetadata]
  | abs m₁ n t b ih =>
    cases e₂ <;> simp only [eraseMetadata, replaceMetadata, abs.injEq, true_and] at h_eM <;> try contradiction
    rename_i m₂ n₂ t₂ b₂
    have ⟨hn, ht, hb⟩ := h_eM; subst_vars
    simp only [LExpr.substK, LExpr.eraseMetadata, LExpr.replaceMetadata]
    congr 1; apply ih; exact hb
  | quant m₁ qk n ty tr b ihtr ihb =>
    cases e₂ <;> simp only [eraseMetadata, replaceMetadata, quant.injEq, true_and] at h_eM <;> try contradiction
    rename_i m₂ qk₂ n₂ ty₂ tr₂ b₂
    have ⟨hqk, hn, hty, htr, hb⟩ := h_eM; subst_vars
    simp only [LExpr.substK, LExpr.eraseMetadata, LExpr.replaceMetadata]
    congr 1
    · apply ihtr; exact htr
    · apply ihb; exact hb
  | app m₁ f a ihf iha =>
    cases e₂ <;> simp only [eraseMetadata, replaceMetadata, app.injEq, true_and] at h_eM <;> try contradiction
    rename_i m₂ f₂ a₂
    have ⟨hf, ha⟩ := h_eM
    simp only [LExpr.substK, LExpr.eraseMetadata, LExpr.replaceMetadata]
    congr 1
    · apply ihf; exact hf
    · apply iha; exact ha
  | ite m₁ c t f ihc iht ihf =>
    cases e₂ <;> simp only [eraseMetadata, replaceMetadata, ite.injEq, true_and] at h_eM <;> try contradiction
    rename_i m₂ c₂ t₂ f₂
    have ⟨hc, ht, hf⟩ := h_eM
    simp only [LExpr.substK, LExpr.eraseMetadata, LExpr.replaceMetadata]
    congr 1
    · apply ihc; exact hc
    · apply iht; exact ht
    · apply ihf; exact hf
  | eq m₁ l r ihl ihr =>
    cases e₂ <;> simp only [eraseMetadata, replaceMetadata, eq.injEq, true_and] at h_eM <;> try contradiction
    rename_i m₂ l₂ r₂
    have ⟨hl, hr⟩ := h_eM
    simp only [LExpr.substK, LExpr.eraseMetadata, LExpr.replaceMetadata]
    congr 1
    · apply ihl; exact hl
    · apply ihr; exact hr

omit [DecidableEq T.IDMeta] in
/-- varOpen preserves eraseMetadata equality. -/
theorem varOpen_eraseMetadata_congr
    {e₁ e₂ : LExprM T} {k : Nat}
    {x : T.Identifier × Option LMonoTy}
    (h_eM : e₁.eraseMetadata = e₂.eraseMetadata) :
    (LExpr.varOpen k x e₁).eraseMetadata = (LExpr.varOpen k x e₂).eraseMetadata := by
  simp only [LExpr.varOpen]
  exact substK_eraseMetadata_congr _ _ _ _ h_eM (fun _ _ => by simp [LExpr.eraseMetadata, LExpr.replaceMetadata])

---------------------------------------------------------------------

/-- Substituting `r` for one free variable `x` is the `substFvarsBy` that maps `x` to `r`. -/
theorem substFvar_eq_substFvarsBy (x : Identifier T.IDMeta) (r e : LExprM T) :
    e.substFvar x r = e.substFvarsBy (fun y => if y = x then some r else none) := by
  induction e with
  | read m y ty =>
    by_cases h : y = x
    · simp [h]
    · simp [h]
  | app m f a ihf iha => simp only [substFvar, substFvarsBy, ihf, iha]
  | ite m c t f ihc iht ihf => simp only [substFvar, substFvarsBy, ihc, iht, ihf]
  | eq m a b iha ihb => simp only [substFvar, substFvarsBy, iha, ihb]
  | abs m n ty b ih => simp only [substFvar, substFvarsBy, ih]
  | quant m k n ty tr b ihtr ihb => simp only [substFvar, substFvarsBy, ihtr, ihb]
  | _ => simp

end LExpr

/-! ### `getVars` and `freeVars` -/

public theorem getVars_eq_freeVars_idents {T : LExprParams} (e : LExprM T) :
    LExpr.LExpr.getVars e = (LExpr.freeVars e).map Prod.fst := by
  induction e with
  | const => simp
  | bvar => simp
  | op => simp
  | read => simp [LocShape.vars]
  | abs _ _ _ _ ih => simp [ih]
  | quant _ _ _ _ _ _ trih eih => simp [trih, eih, List.map_append]
  | app _ _ _ ih1 ih2 => simp [ih1, ih2, List.map_append]
  | ite _ _ _ _ cih tih eih => simp [cih, tih, eih, List.map_append]
  | eq _ _ _ ih1 ih2 => simp [ih1, ih2, List.map_append]

theorem closed_implies_getVars_nil {T : LExprParams} (e : LExprM T)
    (hc : LExpr.closed e = true) :
    LExpr.LExpr.getVars e = [] := by
  rw [getVars_eq_freeVars_idents]
  simp [LExpr.closed, List.isEmpty_iff] at hc
  simp [hc]

/-- A name is a variable of `e` exactly when some occurrence of it is free in `e`. -/
public theorem mem_getVars_iff {T : LExprParams} {e : LExprM T} {y : Identifier T.IDMeta} :
    y ∈ LExpr.LExpr.getVars e ↔ ∃ t, (y, t) ∈ LExpr.freeVars e := by
  rw [getVars_eq_freeVars_idents, List.mem_map]
  constructor
  · rintro ⟨⟨y', t⟩, h, rfl⟩; exact ⟨t, h⟩
  · rintro ⟨t, h⟩; exact ⟨(y, t), h, rfl⟩

/-- If every user-provided annotation of an expression satisfies `p`, so does each of its binder
    annotations. -/
theorem allUserProvidedTypes_binderAnnotations {T : LExprParamsT} {p : T.TypeType → Bool} :
    ∀ (e : LExprId T), LExpr.allUserProvidedTypes e p = true →
      ∀ t ∈ LExpr.binderAnnotations e, p t = true := by
  intro e
  induction e <;> simp_all [or_imp,
    Option.all_eq_true]

/-- If every user-provided annotation of an expression satisfies `p`, so does every free-variable
    annotation. -/
theorem allUserProvidedTypes_fvarAnnotations {T : LExprParamsT} {p : T.TypeType → Bool} :
    ∀ (e : LExprId T), LExpr.allUserProvidedTypes e p = true →
      ∀ t ∈ LExpr.fvarAnnotations e, p t = true := by
  intro e
  induction e <;> simp_all [or_imp,
    Option.all_eq_true]

/-- If every user-provided annotation of an expression satisfies `p`, so does every operator
    annotation. -/
theorem allUserProvidedTypes_opAnnots {T : LExprParamsT} {p : T.TypeType → Bool} :
    ∀ (e : LExprId T), LExpr.allUserProvidedTypes e p = true →
      ∀ o t, (o, t) ∈ LExpr.opAnnots e → p t = true := by
  intro e
  induction e with
  | op _ _ ty => cases ty <;> simp_all
  | _ =>
    intro h o t ho
    simp_all <;> grind

/-- An identifier absent from an expression's free-variable names is fresh for
    the expression at any annotation. -/
public theorem fresh_of_notMem_getVars {T : LExprParams} {x : T.Identifier}
    {t : Option LMonoTy} {e : LExprM T} (h : x ∉ LExpr.LExpr.getVars e) :
    LExpr.fresh ((x, t) : IdentT LMonoTy T.IDMeta) e := by
  intro hmem
  rw [getVars_eq_freeVars_idents] at h
  exact h (List.mem_map.mpr ⟨(x, t), hmem, rfl⟩)

/-- Some identifier does not occur free in a given expression. Identifiers carry
    a string name, and only finitely many names occur. -/
public theorem exists_notMem_getVars {T : LExprParams} [Inhabited T.IDMeta]
    (e : LExprM T) :
    ∃ x : T.Identifier, x ∉ LExpr.LExpr.getVars e := by
  obtain ⟨sname, hsname⟩ :=
    String.exists_notMem_strings ((LExpr.LExpr.getVars e).map (fun y => y.name))
  refine ⟨⟨sname, default⟩, fun hmem => hsname ?_⟩
  exact List.mem_map.mpr ⟨⟨sname, default⟩, hmem, rfl⟩

/-! ### Opening a binder: operators, constants, annotations and free variables

Replacing a de Bruijn variable by a free variable rewrites only variable
occurrences. -/

/-- Opening a binder leaves the operators of an expression unchanged. -/
public theorem getOps_varOpen {T : LExprParams} (x : IdentT LMonoTy T.IDMeta) :
    ∀ (k : Nat) (e : LExprM T),
      LExpr.getOps (LExpr.varOpen k x e) = LExpr.getOps e := by
  intro k e
  unfold LExpr.varOpen
  induction e generalizing k with
  | bvar m i => simp only [LExpr.substK]; split <;> simp
  | read m y ty => simp
  | _ => simp only [LExpr.substK, LExpr.getOps, *]

/-- Opening a binder leaves the constants of an expression unchanged. -/
public theorem getConsts_varOpen {T : LExprParams}
    (x : IdentT LMonoTy T.IDMeta) :
    ∀ (k : Nat) (e : LExprM T),
      LExpr.getConsts (LExpr.varOpen k x e) = LExpr.getConsts e := by
  intro k e
  unfold LExpr.varOpen
  induction e generalizing k with
  | bvar m i => simp only [LExpr.substK]; split <;> simp
  | read m y ty => simp
  | _ => simp only [LExpr.substK, LExpr.getConsts, *]

/-- Opening a binder leaves an expression's binder annotations unchanged. -/
public theorem binderAnnotations_varOpen {T : LExprParams}
    (x : IdentT LMonoTy T.IDMeta) :
    ∀ (k : Nat) (e : LExprM T),
      LExpr.binderAnnotations (LExpr.varOpen k x e) =
        LExpr.binderAnnotations e := by
  intro k e
  unfold LExpr.varOpen
  induction e generalizing k with
  | bvar m i => simp only [LExpr.substK]; split <;> simp
  | read m y ty => simp
  | _ => simp only [LExpr.substK, LExpr.binderAnnotations, *]

/-- Every free variable of `substK k s e` is a free variable of `e` or of some
    substituted term `s m`. -/
public theorem freeVars_substK_mem {T : LExprParams} (k : Nat)
    (s : T.mono.base.Metadata → LExprM T) (e : LExprM T)
    (y : T.Identifier × Option LMonoTy)
    (hy : y ∈ LExpr.freeVars (LExpr.substK k s e)) :
    y ∈ LExpr.freeVars e ∨ ∃ m, y ∈ LExpr.freeVars (s m) := by
  induction e generalizing k with
  | const | op =>
    simp only [LExpr.substK, LExpr.freeVars, List.not_mem_nil] at hy
  | bvar m i =>
    simp only [LExpr.substK] at hy
    split at hy
    · exact Or.inr ⟨m, hy⟩
    · simp only [LExpr.freeVars, List.not_mem_nil] at hy
  | read m z zty => exact Or.inl (by simpa [LExpr.substK] using hy)
  | abs _ _ _ _ ih =>
    simp only [LExpr.substK, LExpr.freeVars] at hy ⊢
    exact ih (k + 1) hy
  | quant _ _ _ _ _ _ iht ihb =>
    simp only [LExpr.substK, LExpr.freeVars, List.mem_append] at hy ⊢
    rcases hy with h | h
    · exact (iht (k + 1) h).imp_left Or.inl
    · exact (ihb (k + 1) h).imp_left Or.inr
  | app _ _ _ ih1 ih2 | eq _ _ _ ih1 ih2 =>
    simp only [LExpr.substK, LExpr.freeVars, List.mem_append] at hy ⊢
    rcases hy with h | h
    · exact (ih1 k h).imp_left Or.inl
    · exact (ih2 k h).imp_left Or.inr
  | ite _ _ _ _ ih1 ih2 ih3 =>
    simp only [LExpr.substK, LExpr.freeVars, List.mem_append] at hy ⊢
    rcases hy with (h | h) | h
    · exact (ih1 k h).imp_left (fun hm => Or.inl (Or.inl hm))
    · exact (ih2 k h).imp_left (fun hm => Or.inl (Or.inr hm))
    · exact (ih3 k h).imp_left Or.inr

/-- Free variables introduced by `substK` come from the base expression or the
    substituted term. -/
public theorem getVars_substK_mem {T : LExprParams} (k : Nat)
    (s : T.mono.base.Metadata → LExprM T) (e : LExprM T)
    (y : T.Identifier) (hy : y ∈ LExpr.LExpr.getVars (LExpr.substK k s e)) :
    y ∈ LExpr.LExpr.getVars e ∨ ∃ m, y ∈ LExpr.LExpr.getVars (s m) := by
  rw [getVars_eq_freeVars_idents] at hy
  obtain ⟨p, hp, hpy⟩ := List.mem_map.mp hy
  subst hpy
  rcases freeVars_substK_mem k s e p hp with h | ⟨m, hm⟩
  · rw [getVars_eq_freeVars_idents]
    exact Or.inl (List.mem_map.mpr ⟨p, h, rfl⟩)
  · refine Or.inr ⟨m, ?_⟩
    rw [getVars_eq_freeVars_idents]
    exact List.mem_map.mpr ⟨p, hm, rfl⟩

/-- `varOpen k x e` only adds `x` to the free variables: every fvar of the
    opened expression is either an original fvar of `e` or the new `x`. -/
public theorem varOpen_freeVars_subset {T : LExprParams}
    (k : Nat) (x : T.mono.base.Identifier × Option LMonoTy) (e : LExprM T) :
    ∀ y, y ∈ LExpr.freeVars (LExpr.varOpen k x e) →
      y = x ∨ y ∈ LExpr.freeVars e := by
  intro y hy
  rcases freeVars_substK_mem k (fun m => .read m x.fst x.snd) e y hy with
    h | ⟨m, hm⟩
  · exact Or.inr h
  · exact Or.inl (by simpa [LExpr.freeVars] using hm)

/-! ### Fully annotated expressions -/

/-- Every free variable of a fully annotated expression carries an
    annotation. -/
public theorem freeVars_isSome_of_fullyAnnotated {T : LExprParams}
    {GenericTy : Type} {e : LExprG T GenericTy}
    (h : LExpr.fullyAnnotated e = true) :
    ∀ y t, (y, t) ∈ LExpr.freeVars e → t.isSome := by
  induction e with
  | const | op | bvar =>
    intro y t hmem
    simp only [LExpr.freeVars, List.not_mem_nil] at hmem
  | read m x ty =>
    intro y t hmem
    simp only [LExpr.freeVars, LocShape.toVar?_identifier, Option.toList_some, List.map_cons,
      List.map_nil, LocShape.children_identifier, List.attach_nil, List.flatMap_nil,
      List.append_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    simp only [LExpr.fullyAnnotated, LocShape.children_identifier, List.attach_nil, List.all_nil,
      Bool.and_true] at h
    rw [hmem.2]
    exact h
  | abs m name ty body ih =>
    simp only [LExpr.fullyAnnotated] at h
    intro y t hmem
    exact ih h y t (by simpa [LExpr.freeVars] using hmem)
  | quant m k name ty tr body ihtr ihbody =>
    simp only [LExpr.fullyAnnotated, Bool.and_eq_true] at h
    intro y t hmem
    simp only [LExpr.freeVars, List.mem_append] at hmem
    exact hmem.elim (ihtr h.1.2 y t) (ihbody h.2 y t)
  | app m fn arg ihfn iharg =>
    simp only [LExpr.fullyAnnotated, Bool.and_eq_true] at h
    intro y t hmem
    simp only [LExpr.freeVars, List.mem_append] at hmem
    exact hmem.elim (ihfn h.1 y t) (iharg h.2 y t)
  | ite m c th el ihc iht ihe =>
    simp only [LExpr.fullyAnnotated, Bool.and_eq_true] at h
    intro y t hmem
    simp only [LExpr.freeVars, List.mem_append] at hmem
    rcases hmem with (hmem | hmem) | hmem
    · exact ihc h.1.1 y t hmem
    · exact iht h.1.2 y t hmem
    · exact ihe h.2 y t hmem
  | eq m e1 e2 ih1 ih2 =>
    simp only [LExpr.fullyAnnotated, Bool.and_eq_true] at h
    intro y t hmem
    simp only [LExpr.freeVars, List.mem_append] at hmem
    exact hmem.elim (ih1 h.1 y t) (ih2 h.2 y t)

/-- Every operator of a fully annotated expression carries an annotation, so it
    appears among the expression's annotated operators. -/
public theorem exists_opAnnots_of_fullyAnnotated {T : LExprParamsT}
    {e : LExprId T} (h : LExpr.fullyAnnotated e = true) :
    ∀ o ∈ LExpr.getOps e, ∃ ty, (o, ty) ∈ LExpr.opAnnots e := by
  induction e with
  | const | bvar | read =>
    intro o ho
    simp at ho
  | op m name ty =>
    intro o ho
    simp only [LExpr.getOps, List.mem_singleton] at ho
    subst ho
    cases ty with
    | none =>
      simp only [LExpr.fullyAnnotated, Option.isSome_none,
        Bool.false_eq_true] at h
    | some t =>
      refine ⟨t, ?_⟩
      simp only [LExpr.opAnnots, Option.toList_some, List.map_cons,
        List.map_nil, List.mem_singleton]
  | abs m name ty body ih =>
    simp only [LExpr.fullyAnnotated] at h
    intro o ho
    simp only [LExpr.getOps] at ho
    obtain ⟨t, ht⟩ := ih h o ho
    exact ⟨t, by simpa [LExpr.opAnnots] using ht⟩
  | quant m k name ty tr body ihtr ihbody =>
    simp only [LExpr.fullyAnnotated, Bool.and_eq_true] at h
    intro o ho
    simp only [LExpr.getOps, List.mem_append] at ho
    simp only [LExpr.opAnnots, List.mem_append]
    rcases ho with ho | ho
    · obtain ⟨t, ht⟩ := ihtr h.1.2 o ho
      exact ⟨t, Or.inl ht⟩
    · obtain ⟨t, ht⟩ := ihbody h.2 o ho
      exact ⟨t, Or.inr ht⟩
  | app m fn arg ihfn iharg =>
    simp only [LExpr.fullyAnnotated, Bool.and_eq_true] at h
    intro o ho
    simp only [LExpr.getOps, List.mem_append] at ho
    simp only [LExpr.opAnnots, List.mem_append]
    rcases ho with ho | ho
    · obtain ⟨t, ht⟩ := ihfn h.1 o ho
      exact ⟨t, Or.inl ht⟩
    · obtain ⟨t, ht⟩ := iharg h.2 o ho
      exact ⟨t, Or.inr ht⟩
  | ite m c th el ihc iht ihe =>
    simp only [LExpr.fullyAnnotated, Bool.and_eq_true] at h
    intro o ho
    simp only [LExpr.getOps, List.mem_append] at ho
    simp only [LExpr.opAnnots, List.mem_append]
    rcases ho with (ho | ho) | ho
    · obtain ⟨t, ht⟩ := ihc h.1.1 o ho
      exact ⟨t, Or.inl (Or.inl ht)⟩
    · obtain ⟨t, ht⟩ := iht h.1.2 o ho
      exact ⟨t, Or.inl (Or.inr ht)⟩
    · obtain ⟨t, ht⟩ := ihe h.2 o ho
      exact ⟨t, Or.inr ht⟩
  | eq m e1 e2 ih1 ih2 =>
    simp only [LExpr.fullyAnnotated, Bool.and_eq_true] at h
    intro o ho
    simp only [LExpr.getOps, List.mem_append] at ho
    simp only [LExpr.opAnnots, List.mem_append]
    rcases ho with ho | ho
    · obtain ⟨t, ht⟩ := ih1 h.1 o ho
      exact ⟨t, Or.inl ht⟩
    · obtain ⟨t, ht⟩ := ih2 h.2 o ho
      exact ⟨t, Or.inr ht⟩

/-! ## Properties of beta reduction

Properties of the beta-reduction definitions in `Strata.DL.Lambda.LExprWF`
(`betaReduce`, `betaReduceK`, `betaReduceRedexesFuel`, and the
`betaReduceRedexes` / `betaReduceRedexesPreservingArgs` wrappers).

Key results:

- `betaReduceWith_eq_subst_of_lc` (via `betaReduceK_eq_substK_of_lc`) and its
  single-argument corollary `betaReduce_eq_subst_of_lc`: on a locally-closed
  redex, the lifting/decrementing reduction coincides with the plain
  locally-nameless `subst`, so consumers of locally-closed terms can reuse the
  existing `subst` lemmas.
- `getOps_subset_betaReduceRedexesPreservingArgs`: the top-level
  call-preservation statement — the non-erasing reducer never drops an operator
  occurrence (call head), at *every* fuel budget. Syntactic analyses that must
  see every call (e.g. recursive-call extraction) rely on this.
- `getOps_betaReduce_of_not_bvarUsed`: the counterpoint — a constant-lambda
  redex erases its argument's operator occurrences, which is why the analogous
  preservation statement for the *erasing* reducer is provably false.
- `binderAnnotations_betaReduceRedexesWith_subset`, `opAnnots_betaReduceRedexesWith_subset`,
  `getConsts_betaReduceRedexesWith_subset` and `exprAnnotTys_betaReduceRedexesWith_subset`:
  under any metadata combinator, beta reduction introduces no binder annotation, operator
  annotation, constant or annotation type.
- Supporting per-step lemmas: `getOps_body_subset_betaReduce`,
  `getOps_arg_subset_betaReduce`, and the fuel-induction workhorse
  `getOps_subset_betaReduceRedexesFuel`. (The K-level helpers
  `getOps_liftBVars`, `getOps_subset_betaReduceK`,
  `getOps_arg_subset_betaReduceK`, and `getOps_betaReduceK_of_not_bvarUsed`
  are `private` — file-internal stepping stones only.)
-/

public section

namespace LExpr

variable {T : LExprParams} [DecidableEq T.IDMeta]

omit [DecidableEq T.IDMeta] in
/-- On a locally-closed redex body (`lcAt (k+1)`) with closed replacements
    (`lcAt 0`), `betaReduceK` coincides with `substK`: there are no enclosing-binder
    indices to decrement and the replacement needs no lift. -/
private theorem betaReduceK_eq_substK_of_lc
    {s : T.mono.base.Metadata → LExprM T} (hs : ∀ m, lcAt 0 (s m) = true) :
    ∀ (body : LExprM T) (k : Nat), lcAt (k + 1) body = true →
      betaReduceK k s body = substK k s body := by
  intro body
  induction body with
  | const | op | read => intro k _; simp
  | bvar m i =>
    intro k hbody
    simp only [lcAt, decide_eq_true_eq] at hbody
    by_cases hik : i = k
    · subst hik; simp [liftBVars_eq_of_lcAt (hs m)]
    · have hni : ¬ i > k := by omega
      have hbeq : ¬ (i == k) = true := by simp [hik]
      simp [hbeq, hni]
  | abs _ _ _ b ih =>
    intro k hbody
    simp only [lcAt] at hbody
    simp only [betaReduceK, substK]
    exact congrArg _ (ih (k + 1) hbody)
  | quant _ _ _ _ tr b ihtr ihb =>
    intro k hbody
    simp only [lcAt, Bool.and_eq_true] at hbody
    simp only [betaReduceK, substK]
    rw [ihtr (k + 1) hbody.1, ihb (k + 1) hbody.2]
  | app _ fn a ihf iha =>
    intro k hbody
    simp only [lcAt, Bool.and_eq_true] at hbody
    simp only [betaReduceK, substK]
    rw [ihf k hbody.1, iha k hbody.2]
  | ite _ c t e ihc iht ihe =>
    intro k hbody
    simp only [lcAt, Bool.and_eq_true] at hbody
    simp only [betaReduceK, substK]
    rw [ihc k hbody.1.1, iht k hbody.1.2, ihe k hbody.2]
  | eq _ l r ihl ihr =>
    intro k hbody
    simp only [lcAt, Bool.and_eq_true] at hbody
    simp only [betaReduceK, substK]
    rw [ihl k hbody.1, ihr k hbody.2]

omit [DecidableEq T.IDMeta] in
/-- Bridge, metadata-aware form: on a locally-closed redex body with locally-closed
    replacements, the lifting/decrementing `betaReduceWith` equals the plain
    `subst`. Lets soundness proofs stated for locally-closed, empty-context terms
    reuse the existing `subst` lemmas. -/
theorem betaReduceWith_eq_subst_of_lc
    {s : T.mono.base.Metadata → LExprM T} (hs : ∀ m, lcAt 0 (s m) = true)
    {body : LExprM T} (hbody : lcAt 1 body = true)
    : betaReduceWith s body = subst s body :=
  betaReduceK_eq_substK_of_lc hs body 0 hbody

omit [DecidableEq T.IDMeta] in
/-- Bridge, single-argument corollary: on a locally-closed redex, the
    lifting/decrementing `betaReduce` equals the plain `subst`. -/
theorem betaReduce_eq_subst_of_lc
    {arg body : LExprM T}
    (hbody : lcAt 1 body = true) (harg : lcAt 0 arg = true)
    : betaReduce arg body = subst (fun _ => arg) body :=
  betaReduceWith_eq_subst_of_lc (fun _ => harg) hbody

/-- `liftBVars` only shifts de Bruijn indices, so operator occurrences are
unchanged. -/
private theorem getOps_liftBVars {T} {GenericTy} (d : Nat) :
    ∀ (e : LExprG T GenericTy) (c : Nat), getOps (liftBVars d e c) = getOps e := by
  intro e
  induction e with
  | const | op | read => intro c; simp [liftBVars]
  | bvar m i => intro c; simp only [liftBVars]; split <;> simp
  | abs _ _ _ b ih => intro c; simp only [liftBVars, getOps]; rw [ih (c + 1)]
  | quant _ _ _ _ tr b ihtr ihb => intro c; simp only [liftBVars, getOps]; rw [ihtr (c + 1), ihb (c + 1)]
  | app _ a b iha ihb => intro c; simp only [liftBVars, getOps]; rw [iha c, ihb c]
  | ite _ p t f ihp iht ihf => intro c; simp only [liftBVars, getOps]; rw [ihp c, iht c, ihf c]
  | eq _ a b iha ihb => intro c; simp only [liftBVars, getOps]; rw [iha c, ihb c]

/-- `betaReduceK` never drops an operator occurrence of the body: bound-variable
leaves carry no operators, and every other node is preserved structurally. -/
private theorem getOps_subset_betaReduceK {T : LExprParamsT} (s : T.base.Metadata → LExprId T) :
    ∀ (e : LExprId T) (k : Nat), getOps e ⊆ getOps (betaReduceK k s e) := by
  intro e
  induction e with
  | const | bvar | read => intro k; simp only [getOps]; exact List.nil_subset _
  | op => intro k; simp only [getOps, betaReduceK]; exact List.Subset.refl _
  | abs _ _ _ b ih => intro k; simp only [getOps, betaReduceK]; exact ih (k + 1)
  | quant _ _ _ _ tr b ihtr ihb => intro k; simp only [getOps, betaReduceK]; exact List.append_subset_append (ihtr (k + 1)) (ihb (k + 1))
  | app _ a b iha ihb => intro k; simp only [getOps, betaReduceK]; exact List.append_subset_append (iha k) (ihb k)
  | ite _ p t f ihp iht ihf => intro k; simp only [getOps, betaReduceK]; exact List.append_subset_append (List.append_subset_append (ihp k) (iht k)) (ihf k)
  | eq _ a b iha ihb => intro k; simp only [getOps, betaReduceK]; exact List.append_subset_append (iha k) (ihb k)

/-- If the redex body uses its bound variable (an *alias* redex), `betaReduceK`
places the argument at that occurrence, so the argument's operator
occurrences — including any recursive call — survive. -/
private theorem getOps_arg_subset_betaReduceK {T : LExprParamsT} (arg : LExprId T)
    (s : T.base.Metadata → LExprId T) (hs : ∀ m, getOps (s m) = getOps arg) :
    ∀ (e : LExprId T) (k : Nat), bvarUsed k e = true →
      getOps arg ⊆ getOps (betaReduceK k s e) := by
  intro e
  induction e with
  | const | op | read => intro k h; simp [bvarUsed] at h
  | bvar m i =>
    intro k h
    simp only [bvarUsed, beq_iff_eq] at h
    subst h
    simp only [betaReduceK, beq_self_eq_true, ite_true]
    rw [getOps_liftBVars, hs m]
    exact List.Subset.refl _
  | abs _ _ _ b ih =>
    intro k h
    simp only [bvarUsed] at h
    simp only [betaReduceK, getOps]
    exact ih (k + 1) h
  | quant _ _ _ _ tr b ihtr ihb =>
    intro k h
    simp only [bvarUsed, Bool.or_eq_true] at h
    simp only [betaReduceK, getOps]
    rcases h with h | h
    · exact List.Subset.trans (ihtr (k + 1) h) (List.subset_append_left _ _)
    · exact List.Subset.trans (ihb (k + 1) h) (List.subset_append_right _ _)
  | app _ a b iha ihb =>
    intro k h
    simp only [bvarUsed, Bool.or_eq_true] at h
    simp only [betaReduceK, getOps]
    rcases h with h | h
    · exact List.Subset.trans (iha k h) (List.subset_append_left _ _)
    · exact List.Subset.trans (ihb k h) (List.subset_append_right _ _)
  | ite _ p t f ihp iht ihf =>
    intro k h
    simp only [bvarUsed, Bool.or_eq_true] at h
    simp only [betaReduceK, getOps]
    rcases h with (h | h) | h
    · exact List.Subset.trans (List.Subset.trans (ihp k h) (List.subset_append_left _ _)) (List.subset_append_left _ _)
    · exact List.Subset.trans (List.Subset.trans (iht k h) (List.subset_append_right _ _)) (List.subset_append_left _ _)
    · exact List.Subset.trans (ihf k h) (List.subset_append_right _ _)
  | eq _ a b iha ihb =>
    intro k h
    simp only [bvarUsed, Bool.or_eq_true] at h
    simp only [betaReduceK, getOps]
    rcases h with h | h
    · exact List.Subset.trans (iha k h) (List.subset_append_left _ _)
    · exact List.Subset.trans (ihb k h) (List.subset_append_right _ _)

/-- Conversely, if the redex body does NOT use its bound variable (a *constant*
lambda), `betaReduceK` erases the argument entirely: the result has exactly the
body's operator occurrences and none of the argument's. -/
private theorem getOps_betaReduceK_of_not_bvarUsed {T : LExprParamsT}
    (s : T.base.Metadata → LExprId T) :
    ∀ (e : LExprId T) (k : Nat), bvarUsed k e = false →
      getOps (betaReduceK k s e) = getOps e := by
  intro e
  induction e with
  | const | op | read => intro k _; simp
  | bvar m i =>
    intro k h
    simp only [bvarUsed] at h
    simp [h]
    split <;> simp
  | abs _ _ _ b ih =>
    intro k h
    simp only [bvarUsed] at h
    simp only [betaReduceK, getOps]
    exact ih (k + 1) h
  | quant _ _ _ _ tr b ihtr ihb =>
    intro k h
    simp only [bvarUsed, Bool.or_eq_false_iff] at h
    simp only [betaReduceK, getOps]
    rw [ihtr (k + 1) h.1, ihb (k + 1) h.2]
  | app _ a b iha ihb =>
    intro k h
    simp only [bvarUsed, Bool.or_eq_false_iff] at h
    simp only [betaReduceK, getOps]
    rw [iha k h.1, ihb k h.2]
  | ite _ p t f ihp iht ihf =>
    intro k h
    simp only [bvarUsed, Bool.or_eq_false_iff] at h
    simp only [betaReduceK, getOps]
    rw [ihp k h.1.1, iht k h.1.2, ihf k h.2]
  | eq _ a b iha ihb =>
    intro k h
    simp only [bvarUsed, Bool.or_eq_false_iff] at h
    simp only [betaReduceK, getOps]
    rw [iha k h.1, ihb k h.2]

/-- `betaReduce` never drops the redex body's operator occurrences. -/
theorem getOps_body_subset_betaReduce {T : LExprParamsT} (arg body : LExprId T) :
    getOps body ⊆ getOps (betaReduce arg body) := by
  unfold betaReduce betaReduceWith
  exact getOps_subset_betaReduceK (fun _ => arg) body 0

/-- If the redex uses its bound variable (an *alias* redex, not a constant
lambda), `betaReduce` preserves the argument's operator occurrences — so a
recursive call inside `arg` survives the reduction. -/
theorem getOps_arg_subset_betaReduce {T : LExprParamsT} (arg body : LExprId T)
    (h : bvarUsed 0 body = true) :
    getOps arg ⊆ getOps (betaReduce arg body) := by
  unfold betaReduce betaReduceWith
  exact getOps_arg_subset_betaReduceK arg (fun _ => arg) (fun _ => rfl) body 0 h

/-- A CONSTANT-lambda redex erases its argument: `betaReduce` drops every operator
occurrence of `arg`. This is why the erasing `betaReduceRedexes` is unsound for
call-extraction purposes (a call hidden in `arg` disappears) and why
call-preserving consumers use `betaReduceRedexesPreservingArgs`. -/
theorem getOps_betaReduce_of_not_bvarUsed {T : LExprParamsT} (arg body : LExprId T)
    (h : bvarUsed 0 body = false) :
    getOps (betaReduce arg body) = getOps body := by
  unfold betaReduce betaReduceWith
  exact getOps_betaReduceK_of_not_bvarUsed (fun _ => arg) body 0 h

/-- `betaReduceWith` never drops the body's operator occurrences. -/
private theorem getOps_body_subset_betaReduceWith {T : LExprParamsT}
    (s : T.base.Metadata → LExprId T) (body : LExprId T) :
    getOps body ⊆ getOps (betaReduceWith s body) :=
  getOps_subset_betaReduceK s body 0

/-- If the body uses its bound variable, `betaReduceWith` keeps the operator
occurrences of an argument whose copies only differ from it in their root
metadata. -/
private theorem getOps_arg_subset_betaReduceWith_replaceMetadata1 {T : LExprParamsT}
    (f : T.base.Metadata → T.base.Metadata) (arg body : LExprId T)
    (h : bvarUsed 0 body = true) :
    getOps arg ⊆ getOps (betaReduceWith (fun m => replaceMetadata1 (f m) arg) body) :=
  getOps_arg_subset_betaReduceK arg _ (fun m => getOps_replaceMetadata1 (f m) arg) body 0 h

/-- Whole-function call-preservation for the *non-erasing* reducer: every
operator occurrence (call head, `.op`) of `e` survives `betaReduceRedexesFuel
true`. It holds at *every* fuel (even `0`), so consumers do not depend on the
reducer reaching a normal form. The `app`/reduce case reduces exactly the
`bvarUsed 0 body = true` (alias) redexes, so `getOps_arg_subset_betaReduce`
applies and the argument's calls survive. The analogous statement for the
*erasing* reducer (`betaReduceRedexesFuel false`) is provably FALSE: a
constant-lambda redex erases its argument's calls
(`getOps_betaReduce_of_not_bvarUsed`). -/
theorem getOps_subset_betaReduceRedexesFuel {T : LExprParamsT}
    (merge : T.base.Metadata → T.base.Metadata → T.base.Metadata → T.base.Metadata)
    (fuel : Nat) :
    ∀ e : LExprId T, getOps e ⊆ getOps (betaReduceRedexesFuel merge true fuel e) := by
  induction fuel with
  | zero =>
    intro e
    simp only [betaReduceRedexesFuel, betaReduceRedexesFuel?, Option.getD_none]
    exact List.Subset.refl _
  | succ fuel ih =>
    simp only [betaReduceRedexesFuel] at ih
    intro e
    cases e with
    | const m c
    | op m o ty
    | bvar m i
    | read m x ty =>
      simp only [betaReduceRedexesFuel, betaReduceRedexesFuel?, Option.getD_none]
      exact List.Subset.refl _
    | abs m n t body =>
      simp only [betaReduceRedexesFuel, betaReduceRedexesFuel?]
      cases hbv : betaReduceRedexesFuel? merge true fuel body
      · simp only [Option.map_none, Option.getD_none]
        exact List.Subset.refl _
      · have hb := ih body
        rw [hbv] at hb
        simpa only [Option.map_some, Option.getD_some, getOps] using hb
    | quant m qk n t tr body =>
      simp only [betaReduceRedexesFuel, betaReduceRedexesFuel?]
      split
      · exact List.Subset.refl _
      · simp only [Option.getD_some, getOps]
        exact List.append_subset_append (ih tr) (ih body)
    | ite m c t f =>
      simp only [betaReduceRedexesFuel, betaReduceRedexesFuel?]
      split
      · exact List.Subset.refl _
      · simp only [Option.getD_some, getOps]
        exact List.append_subset_append
          (List.append_subset_append (ih c) (ih t)) (ih f)
    | eq m a b =>
      simp only [betaReduceRedexesFuel, betaReduceRedexesFuel?]
      split
      · exact List.Subset.refl _
      · simp only [Option.getD_some, getOps]
        exact List.append_subset_append (ih a) (ih b)
    | app m fn arg =>
      simp only [betaReduceRedexesFuel, betaReduceRedexesFuel?]
      split
      · rename_i mAbs n t body hfn
        have hfnbody : getOps fn ⊆ getOps body := by
          have hf := ih fn; rw [hfn] at hf; simpa only [getOps] using hf
        split
        · split
          · exact List.Subset.refl _
          · simp only [Option.getD_some, hfn, getOps]
            exact List.append_subset_append hfnbody (ih arg)
        · rename_i hcond
          have hbv : bvarUsed 0 body = true := by
            cases hb : bvarUsed 0 body with
            | true => rfl
            | false => rw [hb] at hcond; simp at hcond
          simp only [Option.getD_some, getOps]
          refine List.Subset.trans ?_ (ih _)
          intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact List.Subset.trans hfnbody (getOps_body_subset_betaReduceWith _ body) h
          · exact List.Subset.trans (ih arg)
              (getOps_arg_subset_betaReduceWith_replaceMetadata1 _ _ body hbv) h
      · split
        · exact List.Subset.refl _
        · simp only [Option.getD_some, getOps]
          exact List.append_subset_append (ih fn) (ih arg)

/-- Whole-function call-preservation for `betaReduceRedexesPreservingArgs`: it
never drops an operator occurrence (call head) of its input, so every call in
the original term is still present in the reduced term. -/
theorem getOps_subset_betaReduceRedexesPreservingArgs {T : LExprParamsT}
    (e : LExprId T) :
    getOps e ⊆ getOps (betaReduceRedexesPreservingArgs e) := by
  unfold betaReduceRedexesPreservingArgs
  exact getOps_subset_betaReduceRedexesFuel keepArgMetadata (sizeOf e * (maxBvarMultiplicity e + 1)) e

omit [DecidableEq T.IDMeta] in
/-- An annotation map commutes with opening a bound variable, when also applied to the opened
    variable's annotation. -/
theorem replaceUserProvidedType_varOpen (f : LMonoTy → LMonoTy) (k : Nat)
    (x : IdentT LMonoTy T.IDMeta) (e : LExprM T) :
    LExpr.replaceUserProvidedType (LExpr.varOpen k x e) f
      = LExpr.varOpen k (x.1, x.2.map f) (LExpr.replaceUserProvidedType e f) := by
  induction e generalizing k with
  | const m c => simp [LExpr.varOpen]
  | op m o uty => simp [LExpr.varOpen]
  | bvar m i =>
    by_cases hik : (i == k) = true
    · simp [LExpr.varOpen, hik]
    · simp [LExpr.varOpen, hik]
  | read m y uty => simp [LExpr.varOpen]
  | abs m name uty e' ih =>
    simp only [LExpr.varOpen, LExpr.substK, LExpr.replaceUserProvidedType] at ih ⊢
    rw [ih (k + 1)]
  | quant m qk name uty tr e' ihtr ih =>
    simp only [LExpr.varOpen, LExpr.substK, LExpr.replaceUserProvidedType] at ihtr ih ⊢
    rw [ihtr (k + 1), ih (k + 1)]
  | app m e1 e2 ih1 ih2 =>
    simp only [LExpr.varOpen, LExpr.substK, LExpr.replaceUserProvidedType] at ih1 ih2 ⊢
    rw [ih1 k, ih2 k]
  | ite m c t e' ihc iht ih =>
    simp only [LExpr.varOpen, LExpr.substK, LExpr.replaceUserProvidedType] at ihc iht ih ⊢
    rw [ihc k, iht k, ih k]
  | eq m e1 e2 ih1 ih2 =>
    simp only [LExpr.varOpen, LExpr.substK, LExpr.replaceUserProvidedType] at ih1 ih2 ⊢
    rw [ih1 k, ih2 k]

/-! ### Substitution by a lookup function -/

/-- Substitution of a map is the substitution by its lookup. -/
theorem substFvars_eq_substFvarsBy (e : LExprM T) (sm : Map T.Identifier (LExprM T)) :
    LExpr.substFvars e sm = LExpr.substFvarsBy e (Map.find? sm) := by
  induction e with
  | read m x ty =>
    rw [substFvars_unfold]
    simp only [substFvarsBy, LocShape.toVar?_identifier]
    cases hf : sm.find? x <;> simp
  | _ => rw [substFvars_unfold]; simp_all

omit [DecidableEq T.IDMeta] in
/-- Substitutions by lookup functions that agree on the free variables are equal. -/
theorem substFvarsBy_congr (e : LExprM T) (f g : T.Identifier → Option (LExprM T))
    (h : ∀ x ∈ (LExpr.freeVars e).map (·.1), f x = g x) :
    LExpr.substFvarsBy e f = LExpr.substFvarsBy e g := by
  induction e <;> simp_all [List.map_append]

omit [DecidableEq T.IDMeta] in
/-- Replacing the root metadata twice equals a single replacement by the outer
metadata: the inner `replaceMetadata1` only touches the root, which the outer
one overwrites. -/
private theorem replaceMetadata1_replaceMetadata1 (m m' : T.mono.base.Metadata) (e : LExprM T) :
    replaceMetadata1 m (replaceMetadata1 m' e) = replaceMetadata1 m e := by
  cases e <;> rfl

omit [DecidableEq T.IDMeta] in
/-- Replacing the root metadata does not change the free variables. -/
theorem freeVars_replaceMetadata1 (m : T.mono.base.Metadata) (e : LExprM T) :
    freeVars (replaceMetadata1 m e) = freeVars e := by
  cases e <;> simp [replaceMetadata1]

omit [DecidableEq T.IDMeta] in
/-- Substitution by a lookup commutes with a root-metadata replacement. -/
private theorem substFvarsBy_replaceMetadata1 (m : T.mono.base.Metadata) (e : LExprM T)
    (look : T.Identifier → Option (LExprM T)) :
    substFvarsBy (replaceMetadata1 m e) look = replaceMetadata1 m (substFvarsBy e look) := by
  cases e with
  | read m' name ty =>
    cases h : look name with
    | none => simp [replaceMetadata1, h]
    | some to => cases to <;> simp [replaceMetadata1, h]
  | _ => simp [replaceMetadata1]

omit [DecidableEq T.IDMeta] in
/-- Substituting by `f` then by `g` is substituting by their composition. -/
theorem substFvarsBy_comp (e : LExprM T) (f g : T.Identifier → Option (LExprM T)) :
    LExpr.substFvarsBy (LExpr.substFvarsBy e f) g =
      LExpr.substFvarsBy e fun x => match f x with
        | some v => some (LExpr.substFvarsBy v g) | none => g x := by
  induction e with
  | read m x ty =>
    cases hf : f x with
    | none => simp [hf]
    | some v => simp [hf, substFvarsBy_replaceMetadata1]
  | _ => simp_all

/-- A free variable of `e` with the map `sm` substituted is either a free variable of `e`
    that `sm` does not map, or a free variable of the image under `sm` of a free variable
    of `e`. -/
theorem freeVars_substFvars (sm : Map T.Identifier (LExprM T)) :
    ∀ (e : LExprM T) (y : T.Identifier),
      y ∈ (LExpr.freeVars (LExpr.substFvars e sm)).map (·.1) →
      (y ∈ (LExpr.freeVars e).map (·.1) ∧ Map.find? sm y = none) ∨
      ∃ x v, x ∈ (LExpr.freeVars e).map (·.1) ∧ Map.find? sm x = some v ∧
        y ∈ (LExpr.freeVars v).map (·.1) := fun e y => by
  induction e with
  | read m x ty =>
    rw [substFvars_unfold]
    cases hf : Map.find? sm x with
    | none =>
      simp only [hf]
      intro h
      left
      have hy : y = x := by simpa [LExpr.freeVars] using h
      subst hy
      exact ⟨h, hf⟩
    | some v =>
      simp only [hf]
      intro h
      right
      refine ⟨x, v, by simp, hf, ?_⟩
      simpa [freeVars_replaceMetadata1] using h
  | _ => rw [substFvars_unfold]; grind [LExpr.freeVars, freeVars_replaceMetadata1]

omit [DecidableEq T.IDMeta] in
/-- Substituting expressions without operators for free variables adds no operator. -/
theorem getOps_substFvarsBy {look : T.Identifier → Option (LExprM T)}
    (hl : ∀ x v, look x = some v → LExpr.getOps v = []) (e : LExprM T) :
    ∀ o ∈ LExpr.getOps (LExpr.substFvarsBy e look), o ∈ LExpr.getOps e := by
  induction e <;> intro o ho
  case read m x ty =>
    simp only [substFvarsBy, LocShape.toVar?_identifier] at ho
    split at ho
    · rename_i v hv
      rw [getOps_replaceMetadata1] at ho
      exact absurd ho (by rw [show LExpr.getOps v = [] from hl _ _ hv]; simp)
    · exact ho
  case const | bvar => simp at ho
  case op => simpa [substFvarsBy] using ho
  all_goals simp only [substFvarsBy, LExpr.getOps, List.mem_append] at ho ⊢
  all_goals grind

omit [DecidableEq T.IDMeta] in
/-- Every operator of `substFvarsBy e look` is an operator of `e` or of a substituted value. -/
theorem getOps_substFvarsBy_mem (e : LExprM T) (look : T.Identifier → Option (LExprM T))
    (o : T.Identifier) (h : o ∈ LExpr.getOps (LExpr.substFvarsBy e look)) :
    o ∈ LExpr.getOps e ∨ ∃ y v, look y = some v ∧ o ∈ LExpr.getOps v := by
  induction e with
  | read _ name _ =>
    simp only [substFvarsBy, LocShape.toVar?_identifier] at h
    split at h
    · rw [getOps_replaceMetadata1] at h
      exact .inr ⟨name, _, ‹_›, h⟩
    · exact .inl h
  | _ => simp only [substFvarsBy, LExpr.getOps, List.mem_append] at h ⊢ <;> grind

omit [DecidableEq T.IDMeta] in
/-- Rewriting annotations by `φ` keeps the operators. -/
theorem getOps_replaceUserProvidedType (e : LExprM T)
    (φ : LMonoTy → LMonoTy) :
    LExpr.getOps (LExpr.replaceUserProvidedType e φ) = LExpr.getOps e := by
  induction e <;> simp_all

/-- The operator of an annotated operator node of an expression is among its operators. -/
theorem mem_getOps_of_opAnnots {T : LExprParamsT} :
    ∀ {e : LExprId T} {p}, p ∈ e.opAnnots → p.1 ∈ e.getOps := by
  intro e
  induction e with
  | op m o ty =>
    intro p hp
    cases ty <;> simp_all
  | const | bvar | read => intro p hp; simp at hp
  | _ => intro p hp; simp_all <;> grind

/-- An expression with no bound variable has no loose one at any depth. -/
theorem lcAt_of_hasBVar {T : LExprParamsT} {e : LExprId T} (h : e.hasBVar = false) :
    ∀ k, e.lcAt k = true := by
  induction e <;> intro k <;> simp_all [LExpr.lcAt]

/-- Erasing the type ascriptions of `e` adds no free variable, operator annotation, operator,
    binder annotation or annotation type variable: each of these lists of the erased expression
    is among that of `e`. -/
theorem eraseAscriptions_subset {T : LExprParams} (e : LExprM T) :
    e.eraseAscriptions.freeVars ⊆ e.freeVars ∧ e.eraseAscriptions.opAnnots ⊆ e.opAnnots ∧
      e.eraseAscriptions.getOps ⊆ e.getOps ∧
      e.eraseAscriptions.binderAnnotations ⊆ e.binderAnnotations ∧
      annotTyVars e.eraseAscriptions ⊆ annotTyVars e := by
  induction e with
  | app m f a ihf iha =>
    simp only [LExpr.eraseAscriptions]
    split <;> simp only [LExpr.freeVars, LExpr.opAnnots, LExpr.getOps,
      LExpr.binderAnnotations, annotTyVars, exprAnnotTys, List.flatMap_append] at * <;>
      grind [List.Subset]
  | _ => simp_all [LExpr.eraseAscriptions,
      annotTyVars] <;> grind [List.Subset]

omit [DecidableEq T.IDMeta] in
/-- Rewriting annotations by `φ` rewrites the annotation of each free-variable occurrence by
    `φ`. -/
theorem freeVars_replaceUserProvidedType (e : LExprM T)
    (φ : LMonoTy → LMonoTy) :
    LExpr.freeVars (LExpr.replaceUserProvidedType e φ) =
      (LExpr.freeVars e).map (fun p => (p.1, p.2.map φ)) := by
  induction e <;> simp_all

omit [DecidableEq T.IDMeta] in
/-- Rewriting annotations by `φ` rewrites the annotation of each annotated operator by `φ`. -/
theorem opAnnots_replaceUserProvidedType (e : LExprM T)
    (φ : LMonoTy → LMonoTy) :
    LExpr.opAnnots (LExpr.replaceUserProvidedType e φ) =
      (LExpr.opAnnots e).map (fun p => (p.1, φ p.2)) := by
  induction e with
  | op m o ty => cases ty <;> simp
  | _ => simp_all

omit [DecidableEq T.IDMeta] in
/-- Annotating free variables with types a map `f` fixes commutes with applying `f` to the
    annotations. -/
theorem annotateFvars_replaceUserProvidedType (ann : Identifier T.IDMeta → Option LMonoTy)
    (f : LMonoTy → LMonoTy) (hf : ∀ x t, ann x = some t → f t = t) (e : LExprM T) :
    (LExpr.replaceUserProvidedType e f).annotateFvars ann =
      LExpr.replaceUserProvidedType (e.annotateFvars ann) f := by
  induction e with
  | read m x uty =>
    cases hx : ann x with
    | none => simp [LExpr.replaceUserProvidedType_read, LocShape.mapChildren_identifier, hx]
    | some t => simp [LExpr.replaceUserProvidedType_read, LocShape.mapChildren_identifier, hx, hf x t hx]
  | _ => simp_all

omit [DecidableEq T.IDMeta] in
/-- Annotating the free variables of `replaceUserProvidedType e f` with the annotations `ann`
    mapped through `f` equals applying `f` after annotating `e` with `ann`. -/
theorem annotateFvars_map_replaceUserProvidedType (ann : Identifier T.IDMeta → Option LMonoTy)
    (f : LMonoTy → LMonoTy) (e : LExprM T) :
    (LExpr.replaceUserProvidedType e f).annotateFvars (fun x => (ann x).map f) =
      LExpr.replaceUserProvidedType (e.annotateFvars ann) f := by
  induction e with
  | read m x uty =>
    cases hx : ann x <;> simp [LExpr.replaceUserProvidedType_read, LocShape.mapChildren_identifier, hx]
  | _ => simp_all

omit [DecidableEq T.IDMeta] in
/-- Rewriting annotations by the identity leaves an expression unchanged. -/
@[simp] theorem replaceUserProvidedType_id (e : LExprM T) :
    LExpr.replaceUserProvidedType e id = e := by
  induction e <;> simp_all

/-- Substituting for operators expressions with no free variables keeps the free variables. -/
theorem freeVars_substOps [Hashable T.IDMeta]
    (sm : Strata.Util.HMap T.Identifier (Option LMonoTy → LExprM T))
    (h : ∀ n mk, sm.find? n = some mk → ∀ ty, (mk ty).freeVars = []) (e : LExprM T) :
    (e.substOps sm).freeVars = e.freeVars := by
  unfold substOps
  split
  · rfl
  induction e with
  | op m o ty =>
    simp only [substOps.substOpsAux]
    cases hf : sm.find? o with
    | none => rfl
    | some mk => simp [h o mk hf ty]
  | _ => simp_all [substOps.substOpsAux]

end LExpr

/-- Mapping the type annotations of an expression by the identity leaves it unchanged. -/
@[simp] theorem mapExprTys_id {T : LExprParams} : mapExprTys (T := T) id = id :=
  funext LExpr.replaceUserProvidedType_id

/-- Mapping type annotations leaves a free variable without an annotation unchanged. -/
theorem mapExprTys_fvar_none {T : LExprParams} (f : LMonoTy → LMonoTy) (m : T.Metadata)
    (x : T.Identifier) :
    mapExprTys f (LExpr.read m x none : LExprM T) = LExpr.read m x none := by
  simp only [mapExprTys, LExpr.replaceUserProvidedType, Option.map_none,
    LocShape.mapChildren_identifier]

/-- Mapping type annotations applies the map to the annotation of an annotated free variable. -/
theorem mapExprTys_fvar_some {T : LExprParams} (f : LMonoTy → LMonoTy) (m : T.Metadata)
    (x : T.Identifier) (ann : LMonoTy) :
    mapExprTys f (LExpr.read m x (some ann) : LExprM T) = LExpr.read m x (some (f ann)) := by
  simp only [mapExprTys, LExpr.replaceUserProvidedType, Option.map_some,
    LocShape.mapChildren_identifier]

/-- Mapping type annotations leaves an operator without an annotation unchanged. -/
theorem mapExprTys_op_none {T : LExprParams} (f : LMonoTy → LMonoTy) (m : T.Metadata)
    (o : T.Identifier) :
    mapExprTys f (LExpr.op m o none : LExprM T) = LExpr.op m o none := by
  simp only [mapExprTys, LExpr.replaceUserProvidedType, Option.map_none]

/-- Mapping type annotations applies the map to the annotation of an annotated operator. -/
theorem mapExprTys_op_some {T : LExprParams} (f : LMonoTy → LMonoTy) (m : T.Metadata)
    (o : T.Identifier) (ann : LMonoTy) :
    mapExprTys f (LExpr.op m o (some ann) : LExprM T) = LExpr.op m o (some (f ann)) := by
  simp only [mapExprTys, LExpr.replaceUserProvidedType, Option.map_some]

namespace LExpr

/-- A function `f` collecting the leaves of an expression: bound variables contribute nothing,
    and every inner node contributes the leaves of its children, in order. -/
structure CollectsLeaves {T : LExprParamsT} {α : Type} (f : LExprId T → List α) : Prop where
  bvar : ∀ m i, f (.bvar m i) = []
  abs : ∀ m n t b, f (.abs m n t b) = f b
  quant : ∀ m qk n t tr b, f (.quant m qk n t tr b) = f tr ++ f b
  app : ∀ m a b, f (.app m a b) = f a ++ f b
  ite : ∀ m c t e, f (.ite m c t e) = f c ++ f t ++ f e
  eq : ∀ m a b, f (.eq m a b) = f a ++ f b
  replaceMetadata1 : ∀ r e, f (LExpr.replaceMetadata1 r e) = f e

/-- Lifting bound variables keeps the collected leaves. -/
private theorem CollectsLeaves.liftBVars {T : LExprParamsT} {α : Type} {f : LExprId T → List α}
    (hf : CollectsLeaves f) (d : Nat) : ∀ (e : LExprId T) (c : Nat), f (liftBVars d e c) = f e := by
  intro e
  induction e <;> intro c <;>
    simp [LExpr.liftBVars, hf.abs, hf.quant, hf.app, hf.ite, hf.eq, *]
  split <;> simp only [hf.bvar]

/-- Lists among `a ++ c` and `b ++ c` are, appended, among `a ++ b ++ c`. -/
private theorem append_subset_of {α : Type} {l₁ l₂ a b c : List α} (h₁ : l₁ ⊆ a ++ c)
    (h₂ : l₂ ⊆ b ++ c) : l₁ ++ l₂ ⊆ a ++ b ++ c :=
  List.append_subset.2
    ⟨h₁.trans (List.append_subset_append (List.subset_append_left _ _) (List.Subset.refl _)),
      h₂.trans (List.append_subset_append (List.subset_append_right _ _) (List.Subset.refl _))⟩

/-- A function `f` collecting the leaves of an expression and, through `g`, the annotation of
    each binder: bound variables contribute nothing, a binder contributes `g` of its annotation
    and then what its children contribute, and every other inner node what its children
    contribute, in order. -/
private structure CollectsAnnots {T : LExprParamsT} {α : Type} (g : Option T.TypeType → List α)
    (f : LExprId T → List α) : Prop where
  bvar : ∀ m i, f (.bvar m i) = []
  abs : ∀ m n t b, f (.abs m n t b) = g t ++ f b
  quant : ∀ m qk n t tr b, f (.quant m qk n t tr b) = g t ++ f tr ++ f b
  app : ∀ m a b, f (.app m a b) = f a ++ f b
  ite : ∀ m c t e, f (.ite m c t e) = f c ++ f t ++ f e
  eq : ∀ m a b, f (.eq m a b) = f a ++ f b
  replaceMetadata1 : ∀ r e, f (LExpr.replaceMetadata1 r e) = f e

/-- A function collecting leaves collects the leaves and no binder annotation. -/
private theorem CollectsLeaves.toAnnots {T : LExprParamsT} {α : Type} {f : LExprId T → List α}
    (hf : CollectsLeaves f) : CollectsAnnots (fun _ => []) f :=
  ⟨hf.bvar, hf.abs, hf.quant, hf.app, hf.ite, hf.eq, hf.replaceMetadata1⟩

/-- Lifting bound variables keeps what a collector of leaves and binder annotations
    collects. -/
private theorem CollectsAnnots.liftBVars {T : LExprParamsT} {α : Type}
    {g : Option T.TypeType → List α} {f : LExprId T → List α} (hf : CollectsAnnots g f) (d : Nat) :
    ∀ (e : LExprId T) (c : Nat), f (liftBVars d e c) = f e := by
  intro e
  induction e <;> intro c <;>
    simp [LExpr.liftBVars, hf.abs, hf.quant, hf.app, hf.ite, hf.eq, *]
  split <;> simp only [hf.bvar]

/-- Substituting `a` for a bound variable collects only what the body and `a` give. -/
private theorem CollectsAnnots.betaReduceK {T : LExprParamsT} {α : Type}
    {g : Option T.TypeType → List α} {f : LExprId T → List α} (hf : CollectsAnnots g f)
    (a : LExprId T) {s : T.base.Metadata → LExprId T} (hs : ∀ m, f (s m) ⊆ f a) :
    ∀ (e : LExprId T) (k : Nat), f (betaReduceK k s e) ⊆ f e ++ f a := by
  intro e k
  induction e generalizing k with
  | bvar m i =>
    simp only [LExpr.betaReduceK]
    split
    · rw [hf.liftBVars]
      exact (hs _).trans (List.subset_append_right _ _)
    · split <;> simp [hf.bvar]
  | const | op => simp only [LExpr.betaReduceK]; exact List.subset_append_left _ _
  | read => simp only [LExpr.betaReduceK, LocShape.mapChildren_identifier]; exact List.subset_append_left _ _
  | abs _ _ _ b ih =>
    simp only [LExpr.betaReduceK, hf.abs, List.append_assoc]
    exact List.append_subset_append (List.Subset.refl _) (ih _)
  | quant _ _ _ _ p q ihp ihq =>
    simp only [LExpr.betaReduceK, hf.quant, List.append_assoc]
    exact List.append_subset_append (List.Subset.refl _)
      (List.append_assoc _ _ _ ▸ append_subset_of (ihp _) (ihq _))
  | app _ p q ihp ihq | eq _ p q ihp ihq =>
    simp only [LExpr.betaReduceK, hf.app, hf.eq]
    exact append_subset_of (ihp _) (ihq _)
  | ite _ p q r ihp ihq ihr =>
    simp only [LExpr.betaReduceK, hf.ite]
    exact append_subset_of (append_subset_of (ihp k) (ihq k)) (ihr k)

/-- Reduction at any fuel collects only what its input gives. -/
private theorem CollectsAnnots.betaReduceRedexesFuel {T : LExprParamsT} {α : Type}
    {g : Option T.TypeType → List α} {f : LExprId T → List α} (hf : CollectsAnnots g f)
    (merge : T.base.Metadata → T.base.Metadata → T.base.Metadata → T.base.Metadata)
    (keep : Bool) (fuel : Nat) :
    ∀ e : LExprId T, f (betaReduceRedexesFuel merge keep fuel e) ⊆ f e := by
  induction fuel with
  | zero => intro e; simp [LExpr.betaReduceRedexesFuel, LExpr.betaReduceRedexesFuel?]
  | succ fuel ih =>
    simp only [LExpr.betaReduceRedexesFuel] at ih
    intro e
    cases e with
    | const | op | bvar | read => simp [LExpr.betaReduceRedexesFuel, LExpr.betaReduceRedexesFuel?]
    | abs m n t body =>
      simp only [LExpr.betaReduceRedexesFuel, LExpr.betaReduceRedexesFuel?]
      have hb := ih body
      cases hbv : betaReduceRedexesFuel? merge keep fuel body <;> simp_all [hf.abs]
    | quant _ _ _ _ a b =>
      simp only [LExpr.betaReduceRedexesFuel, LExpr.betaReduceRedexesFuel?]
      split
      · exact List.Subset.refl _
      · simp only [Option.getD_some, hf.quant, List.append_assoc]
        exact List.append_subset_append (List.Subset.refl _)
          (List.append_subset_append (ih a) (ih b))
    | eq _ a b =>
      simp only [LExpr.betaReduceRedexesFuel, LExpr.betaReduceRedexesFuel?]
      split
      · exact List.Subset.refl _
      · simp only [Option.getD_some, hf.eq]
        exact List.append_subset_append (ih a) (ih b)
    | ite m c t e =>
      simp only [LExpr.betaReduceRedexesFuel, LExpr.betaReduceRedexesFuel?]
      split
      · exact List.Subset.refl _
      · simp only [Option.getD_some, hf.ite]
        exact List.append_subset_append (List.append_subset_append (ih c) (ih t)) (ih e)
    | app m fn arg =>
      simp only [LExpr.betaReduceRedexesFuel, LExpr.betaReduceRedexesFuel?]
      split
      · rename_i mAbs n t body hfn
        have hfnabs : g t ++ f body ⊆ f fn := by
          have h := ih fn
          rwa [hfn, hf.abs] at h
        split
        · split
          · exact List.Subset.refl _
          · simp only [Option.getD_some, hfn, hf.app, hf.abs]
            exact List.append_subset_append hfnabs (ih arg)
        · simp only [Option.getD_some, hf.app]
          exact (ih _).trans
            ((hf.betaReduceK _ (fun _ => by simp [hf.replaceMetadata1]) body 0).trans
              (List.append_subset_append ((List.subset_append_right _ _).trans hfnabs) (ih arg)))
      · split
        · exact List.Subset.refl _
        · simp only [Option.getD_some, hf.app]
          exact List.append_subset_append (ih fn) (ih arg)

/-- Substituting `a` for a bound variable collects only leaves of the body and of `a`. -/
theorem CollectsLeaves.betaReduceK {T : LExprParamsT} {α : Type} {f : LExprId T → List α}
    (hf : CollectsLeaves f) (a : LExprId T) {s : T.base.Metadata → LExprId T}
    (hs : ∀ m, f (s m) ⊆ f a) :
    ∀ (e : LExprId T) (k : Nat), f (betaReduceK k s e) ⊆ f e ++ f a :=
  hf.toAnnots.betaReduceK a hs

/-- Substituting for a bound variable keeps a property of every collected leaf: if every leaf of
    the body and of every substituted expression satisfies `p`, so does every leaf of the
    result. -/
theorem CollectsLeaves.betaReduceK_forall {T : LExprParamsT} {α : Type} {f : LExprId T → List α}
    (hf : CollectsLeaves f) {p : α → Prop} {s : T.base.Metadata → LExprId T}
    (hs : ∀ m, ∀ x ∈ f (s m), p x) {e : LExprId T} (he : ∀ x ∈ f e, p x) (k : Nat) :
    ∀ x ∈ f (LExpr.betaReduceK k s e), p x := by
  classical
  have hg : CollectsLeaves fun e => (f e).filter fun x => ¬ p x := by
    constructor <;> intros <;>
      simp only [hf.bvar, hf.abs, hf.quant, hf.app, hf.ite, hf.eq, hf.replaceMetadata1,
        List.filter_append, List.filter_nil]
  have hn : ∀ e', (∀ x ∈ f e', p x) → (f e').filter (fun x => ¬ p x) = [] := fun e' h =>
    List.filter_eq_nil_iff.2 fun x hx => by simpa using h x hx
  intro x hx
  refine Classical.byContradiction fun hp => ?_
  have h := hg.betaReduceK e (fun m => by rw [hn _ (hs m)]; exact List.nil_subset _) e k
    (List.mem_filter.2 ⟨hx, decide_eq_true hp⟩)
  rw [hn _ he] at h
  cases h

/-- Reduction at any fuel collects only leaves of its input. -/
private theorem CollectsLeaves.betaReduceRedexesFuel {T : LExprParamsT} {α : Type}
    {f : LExprId T → List α} (hf : CollectsLeaves f)
    (merge : T.base.Metadata → T.base.Metadata → T.base.Metadata → T.base.Metadata)
    (keep : Bool) (fuel : Nat) :
    ∀ e : LExprId T, f (betaReduceRedexesFuel merge keep fuel e) ⊆ f e :=
  hf.toAnnots.betaReduceRedexesFuel merge keep fuel

/-- `getVars` collects leaves. -/
theorem collectsLeaves_getVars {T : LExprParamsT} :
    CollectsLeaves (LExpr.getVars (T := T)) :=
  ⟨fun _ _ => by simp, fun _ _ _ _ => by simp,
    fun _ _ _ _ _ _ => by simp, fun _ _ _ => by simp,
    fun _ _ _ _ => by simp, fun _ _ _ => by simp,
    fun _ e => by
      cases e <;> simp [replaceMetadata1, LocShape.vars]⟩

/-- A free variable of `betaReduceK k s e` is one of `e` or of `a`, when every replacement's
    free variables are among `a`'s. -/
theorem getVars_betaReduceK_subset {T : LExprParamsT} (a : LExprId T)
    {s : T.base.Metadata → LExprId T} (hs : ∀ m, LExpr.getVars (s m) ⊆ LExpr.getVars a)
    (e : LExprId T) (k : Nat) :
    LExpr.getVars (betaReduceK k s e) ⊆ LExpr.getVars e ++ LExpr.getVars a :=
  collectsLeaves_getVars.betaReduceK a hs e k

/-- `getOps` collects leaves. -/
theorem collectsLeaves_getOps {T : LExprParamsT} : CollectsLeaves (getOps (T := T)) :=
  ⟨fun _ _ => by simp, fun _ _ _ _ => by simp,
    fun _ _ _ _ _ _ => by simp, fun _ _ _ => by simp,
    fun _ _ _ _ => by simp, fun _ _ _ => by simp,
    fun _ e => by cases e <;> simp [replaceMetadata1]⟩

/-- `freeVars` collects leaves. -/
theorem collectsLeaves_freeVars {T : LExprParams} {G : Type} :
    CollectsLeaves (T := ⟨T, G⟩) LExpr.freeVars :=
  ⟨fun _ _ => by simp, fun _ _ _ _ => by simp, fun _ _ _ _ _ _ => by simp, fun _ _ _ => by simp,
    fun _ _ _ _ => by simp, fun _ _ _ => by simp, fun _ e => by cases e <;> simp [replaceMetadata1]⟩

/-- **Beta reduction introduces no free variable.** Every free variable of
    `betaReduceRedexes e` is one of `e`. -/
theorem getVars_betaReduceRedexes_subset {T : LExprParamsT} (e : LExprId T) :
    LExpr.getVars (betaReduceRedexes e) ⊆ LExpr.getVars e :=
  collectsLeaves_getVars.betaReduceRedexesFuel _ _ _ e

/-- **Beta reduction introduces no operator.** Every operator of `betaReduceRedexes e` is one
    of `e`. -/
theorem getOps_betaReduceRedexes_subset {T : LExprParamsT} (e : LExprId T) :
    getOps (betaReduceRedexes e) ⊆ getOps e :=
  collectsLeaves_getOps.betaReduceRedexesFuel _ _ _ e

/-- **Beta reduction under a metadata combinator introduces no free variable.** The metadata
    each substituted copy carries does not affect which free variables the result has. -/
theorem getVars_betaReduceRedexesWith_subset {T : LExprParamsT}
    (merge : T.base.Metadata → T.base.Metadata → T.base.Metadata → T.base.Metadata)
    (e : LExprId T) :
    LExpr.getVars (betaReduceRedexesWith merge e) ⊆ LExpr.getVars e :=
  collectsLeaves_getVars.betaReduceRedexesFuel _ _ _ e

/-- **Beta reduction under a metadata combinator introduces no operator.** The metadata each
    substituted copy carries does not affect which operators the result has. -/
theorem getOps_betaReduceRedexesWith_subset {T : LExprParamsT}
    (merge : T.base.Metadata → T.base.Metadata → T.base.Metadata → T.base.Metadata)
    (e : LExprId T) :
    getOps (betaReduceRedexesWith merge e) ⊆ getOps e :=
  collectsLeaves_getOps.betaReduceRedexesFuel _ _ _ e

/-- **Beta reduction under a metadata combinator introduces no binder annotation.** Every binder
    annotation of `betaReduceRedexesWith merge e` is one of `e`. -/
theorem binderAnnotations_betaReduceRedexesWith_subset {T : LExprParamsT}
    (merge : T.base.Metadata → T.base.Metadata → T.base.Metadata → T.base.Metadata)
    (e : LExprId T) :
    binderAnnotations (betaReduceRedexesWith merge e) ⊆ binderAnnotations e :=
  CollectsAnnots.betaReduceRedexesFuel (g := Option.toList)
    ⟨fun _ _ => by simp, fun _ _ _ _ => by simp, fun _ _ _ _ _ _ => by simp, fun _ _ _ => by simp,
      fun _ _ _ _ => by simp, fun _ _ _ => by simp, fun _ e => by cases e <;> simp [LExpr.replaceMetadata1]⟩ _ _ _ e

/-- **Beta reduction under a metadata combinator introduces no operator annotation.** Every
    annotated operator occurrence of `betaReduceRedexesWith merge e` is one of `e`. -/
theorem opAnnots_betaReduceRedexesWith_subset {T : LExprParamsT}
    (merge : T.base.Metadata → T.base.Metadata → T.base.Metadata → T.base.Metadata)
    (e : LExprId T) :
    opAnnots (betaReduceRedexesWith merge e) ⊆ opAnnots e :=
  CollectsLeaves.betaReduceRedexesFuel
    ⟨fun _ _ => by simp, fun _ _ _ _ => by simp, fun _ _ _ _ _ _ => by simp, fun _ _ _ => by simp,
      fun _ _ _ _ => by simp, fun _ _ _ => by simp, fun _ e => by cases e <;> simp [LExpr.replaceMetadata1]⟩ _ _ _ e

/-- **Beta reduction under a metadata combinator introduces no constant.** Every constant of
    `betaReduceRedexesWith merge e` is one of `e`. -/
theorem getConsts_betaReduceRedexesWith_subset {T : LExprParamsT}
    (merge : T.base.Metadata → T.base.Metadata → T.base.Metadata → T.base.Metadata)
    (e : LExprId T) :
    getConsts (betaReduceRedexesWith merge e) ⊆ getConsts e :=
  CollectsLeaves.betaReduceRedexesFuel
    ⟨fun _ _ => by simp, fun _ _ _ _ => by simp, fun _ _ _ _ _ _ => by simp, fun _ _ _ => by simp,
      fun _ _ _ _ => by simp, fun _ _ _ => by simp, fun _ e => by cases e <;> simp [LExpr.replaceMetadata1]⟩ _ _ _ e

end LExpr

/-- **Beta reduction under a metadata combinator introduces no type annotation.** Every type
    `exprAnnotTys` lists for `betaReduceRedexesWith merge e` is one it lists for `e`. -/
theorem exprAnnotTys_betaReduceRedexesWith_subset {T : LExprParams}
    (merge : T.Metadata → T.Metadata → T.Metadata → T.Metadata) (e : LExprM T) :
    exprAnnotTys (LExpr.betaReduceRedexesWith merge e) ⊆ exprAnnotTys e :=
  LExpr.CollectsAnnots.betaReduceRedexesFuel (g := Option.toList)
    ⟨fun _ _ => by simp, fun _ _ _ _ => by simp, fun _ _ _ _ _ _ => by simp, fun _ _ _ => by simp,
      fun _ _ _ _ => by simp, fun _ _ _ => by simp, fun _ e => by cases e <;> simp [LExpr.replaceMetadata1]⟩ _ _ _ e

/-- Every user-provided annotation of `e` satisfies `p` exactly when every type
    `exprAnnotTys e` lists does: both visit the same operator, free-variable and
    binder annotations. -/
theorem allExprTys_eq_all_exprAnnotTys {T : LExprParams} (p : LMonoTy → Bool)
    (e : LExprM T) : allExprTys p e = (exprAnnotTys e).all p := by
  have hopt : ∀ o : Option LMonoTy, o.all p = o.toList.all p := by
    intro o
    cases o <;> simp only [Option.all_none, Option.all_some, Option.toList_none,
      Option.toList_some, List.all_nil, List.all_cons, Bool.and_true]
  simp only [allExprTys]
  induction e <;> simp_all [List.all_append, Bool.and_assoc]

/-- Applying `f` to every user-provided annotation of `e` applies it to every type
    `exprAnnotTys e` lists. -/
theorem exprAnnotTys_mapExprTys {T : LExprParams} (f : LMonoTy → LMonoTy)
    (e : LExprM T) : exprAnnotTys (mapExprTys f e) = (exprAnnotTys e).map f := by
  unfold mapExprTys
  induction e <;> simp_all [List.map_append,
    Option.toList_map]

/-- Applying `f` to the annotations of an expression keeps its literals. -/
theorem getConsts_mapExprTys {T : LExprParams} (f : LMonoTy → LMonoTy) (e : LExprM T) :
    LExpr.getConsts (mapExprTys f e) = LExpr.getConsts e := by
  induction e with
  | const m c => simp [mapExprTys]
  | op m o ty => simp [mapExprTys]
  | bvar m i => simp [mapExprTys]
  | read m x ty =>
    simp [mapExprTys]
  | abs m name ty body ih =>
    simp only [mapExprTys, LExpr.replaceUserProvidedType, LExpr.getConsts] at ih ⊢
    rw [ih]
  | quant m qk name ty tr body ihtr ihbody =>
    simp only [mapExprTys, LExpr.replaceUserProvidedType, LExpr.getConsts] at ihtr ihbody ⊢
    rw [ihtr, ihbody]
  | app m e1 e2 ih1 ih2 =>
    simp only [mapExprTys, LExpr.replaceUserProvidedType, LExpr.getConsts] at ih1 ih2 ⊢
    rw [ih1, ih2]
  | ite m c t e ihc iht ihe =>
    simp only [mapExprTys, LExpr.replaceUserProvidedType, LExpr.getConsts] at ihc iht ihe ⊢
    rw [ihc, iht, ihe]
  | eq m e1 e2 ih1 ih2 =>
    simp only [mapExprTys, LExpr.replaceUserProvidedType, LExpr.getConsts] at ih1 ih2 ⊢
    rw [ih1, ih2]

/-- Renaming free variables by `g` (`LExpr.mapFvarNames`) is relabeling them by `g`, ignoring
    their annotations (`LExpr.relabelFvars`). -/
theorem LExpr.mapFvarNames_eq_relabelFvars {T : LExprParams}
    (g : Identifier T.IDMeta → Identifier T.IDMeta) (e : LExprM T) :
    LExpr.mapFvarNames g e = e.relabelFvars (fun x _ => g x) := by
  induction e <;> simp_all [LExpr.relabelFvars]

end

end Lambda
