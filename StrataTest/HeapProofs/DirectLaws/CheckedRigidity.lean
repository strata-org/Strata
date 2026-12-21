/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.Denote.LExprAnnotated
import Strata.Languages.Core.Typing.Spec.TypeSpecShared
import all Strata.Languages.Core.Typing.Soundness.FunctionAnnotRel
import all Strata.Languages.Core.Function
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.LExprType
import all Strata.DL.Lambda.LExprTypeEnv
import all Strata.DL.Lambda.LExprAliasFree
import Strata.DL.Lambda.LTyUnifyProps
import Strata.Util.ListMapProps
import all StrataTest.HeapProofs.DirectLaws.Pins

/-! # Direct heap laws: annotation rigidity of the checked bodies

The shipped prelude literals are unannotated; the pipeline's type check annotates
them, and the layer-1 facts pin the annotated forms. This module closes that gap
per body: each lemma shows that ANY expression with the written body's erasure
that the typing relation of the checked program accepts — `HasTypeA` at the
declared output type in the empty bound-variable context, with annotated free
variables declared at the formals' types (`ScopesAnnotAgree.fvarsDeclared`) — IS
the pinned annotated literal. The checker's output satisfies the hypotheses by
the repo's soundness inventory (`typeCheck_annotRel` supplies the erasure
equation, `typeCheck_sound_output`'s `FuncWellTyped` the typing and scope
agreement), so these lemmas turn "the checker accepted the written literal" into
"the factory entry is the pin", with no reasoning about the checker's algorithm.

Forcing is purely structural here: the application spine propagates the formals'
types (fvar annotations are forced by `HasTypeA.fvar` + `fvarsDeclared`) into the
operator annotation (`HasTypeA.op` makes the annotation the type the spine
demands). Bodies whose operator annotations are not fully determined by the spine
additionally use `ScopesAnnotAgree.opsInstantiate` at the generated entries'
monomorphic schemes; none of that is needed for `Locs.mem`. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda Core Core.TypeSpec
/-! ## Erasure equations

One equation per constructor for `eraseTypes` at Core expressions, unfolded
through the well-founded fixpoint. -/

section ErasureEqns
variable {T : LExprParams} {m : T.mono.base.Metadata}

private theorem er_const {c} :
    (LExpr.const m c : LExprM T).eraseTypes = .const m c := by
  rw [LExpr.eraseTypes.eq_1]
private theorem er_op {o} {ty} :
    (LExpr.op m o ty : LExprM T).eraseTypes = .op m o none := by
  rw [LExpr.eraseTypes.eq_2]
private theorem er_read {x : T.Identifier} {ty} :
    (LExpr.read m x ty : LExprM T).eraseTypes = .read m x none := by
  rw [LExpr.eraseTypes.eq_3]; rfl
private theorem er_bvar {i} :
    (LExpr.bvar m i : LExprM T).eraseTypes = .bvar m i := by
  rw [LExpr.eraseTypes.eq_4]
private theorem er_abs {n} {ty} {e : LExprM T} :
    (LExpr.abs m n ty e).eraseTypes = .abs m n none e.eraseTypes := by
  rw [LExpr.eraseTypes.eq_5]
private theorem er_quant {k n} {ty} {tr e : LExprM T} :
    (LExpr.quant m k n ty tr e).eraseTypes = .quant m k n none tr.eraseTypes e.eraseTypes := by
  rw [LExpr.eraseTypes.eq_6]
private theorem er_app {f a : LExprM T} :
    (LExpr.app m f a).eraseTypes = .app m f.eraseTypes a.eraseTypes := by
  rw [LExpr.eraseTypes.eq_7]
private theorem er_ite {c t f : LExprM T} :
    (LExpr.ite m c t f).eraseTypes = .ite m c.eraseTypes t.eraseTypes f.eraseTypes := by
  rw [LExpr.eraseTypes.eq_8]
private theorem er_eq {e1 e2 : LExprM T} :
    (LExpr.eq m e1 e2).eraseTypes = .eq m e1.eraseTypes e2.eraseTypes := by
  rw [LExpr.eraseTypes.eq_9]

end ErasureEqns

section ErasureSimp
variable {T : LExprParamsT} {I : Type}

/-! Generic per-constructor `eraseTypes` equations at identifier locations, in the
form `simp` can use. -/

@[simp] theorem erg_const (m : T.base.Metadata) (c : LConst) :
    LExpr.eraseTypes (I := I) (.const m c : LExpr T (Identifier I)) = .const m c := by
  rw [LExpr.eraseTypes.eq_1]
@[simp] theorem erg_op (m : T.base.Metadata) (o : Identifier T.base.IDMeta)
    (ty : Option T.TypeType) :
    LExpr.eraseTypes (I := I) (.op m o ty : LExpr T (Identifier I)) = .op m o none := by
  rw [LExpr.eraseTypes.eq_2]
@[simp] theorem erg_read (m : T.base.Metadata) (x : Identifier I) (ty : Option T.TypeType) :
    LExpr.eraseTypes (I := I) (.read m x ty : LExpr T (Identifier I)) = .read m x none := by
  rw [LExpr.eraseTypes.eq_3]; rfl
@[simp] theorem erg_bvar (m : T.base.Metadata) (i : Nat) :
    LExpr.eraseTypes (I := I) (.bvar m i : LExpr T (Identifier I)) = .bvar m i := by
  rw [LExpr.eraseTypes.eq_4]
@[simp] theorem erg_abs (m : T.base.Metadata) (n : String) (ty : Option T.TypeType)
    (e : LExpr T (Identifier I)) :
    LExpr.eraseTypes (I := I) (.abs m n ty e) = .abs m n none (LExpr.eraseTypes (I := I) e) := by
  rw [LExpr.eraseTypes.eq_5]
@[simp] theorem erg_quant (m : T.base.Metadata) (k : QuantifierKind) (n : String)
    (ty : Option T.TypeType) (tr e : LExpr T (Identifier I)) :
    LExpr.eraseTypes (I := I) (.quant m k n ty tr e)
      = .quant m k n none (LExpr.eraseTypes (I := I) tr) (LExpr.eraseTypes (I := I) e) := by
  rw [LExpr.eraseTypes.eq_6]
@[simp] theorem erg_app (m : T.base.Metadata) (f a : LExpr T (Identifier I)) :
    LExpr.eraseTypes (I := I) (.app m f a)
      = .app m (LExpr.eraseTypes (I := I) f) (LExpr.eraseTypes (I := I) a) := by
  rw [LExpr.eraseTypes.eq_7]
@[simp] theorem erg_ite (m : T.base.Metadata) (c t e : LExpr T (Identifier I)) :
    LExpr.eraseTypes (I := I) (.ite m c t e) = .ite m (LExpr.eraseTypes (I := I) c)
      (LExpr.eraseTypes (I := I) t) (LExpr.eraseTypes (I := I) e) := by
  rw [LExpr.eraseTypes.eq_8]
@[simp] theorem erg_eq (m : T.base.Metadata) (e1 e2 : LExpr T (Identifier I)) :
    LExpr.eraseTypes (I := I) (.eq m e1 e2)
      = .eq m (LExpr.eraseTypes (I := I) e1) (LExpr.eraseTypes (I := I) e2) := by
  rw [LExpr.eraseTypes.eq_9]

end ErasureSimp

/-- Rewrite one `eraseTypes` constructor equation in a hypothesis. -/
local macro "er_rw " h:ident : tactic =>
  `(tactic| first
    | rw [er_const] at $h:ident | rw [er_op] at $h:ident | rw [er_read] at $h:ident
    | rw [er_bvar] at $h:ident | rw [er_abs] at $h:ident | rw [er_quant] at $h:ident
    | rw [er_app] at $h:ident | rw [er_ite] at $h:ident | rw [er_eq] at $h:ident)


/-! ## Erasure inversion

One step each: an expression whose erasure is a given node is that node with free
annotation slots and erased children. These keep the per-body proofs linear
`obtain` chains instead of nested case pyramids. -/

/-- Erasure inversion at an application node. -/
private theorem eraseTypes_eq_app {b : LExprM CoreLParams} {m} {f a : LExprM CoreLParams}
    (h : b.eraseTypes = .app m f a) :
    ∃ f' a', b = .app m f' a' ∧ f'.eraseTypes = f ∧ a'.eraseTypes = a := by
  cases b <;> er_rw h <;> simp only [LExpr.app.injEq, reduceCtorEq] at h
  next f' a' => obtain ⟨rfl, hf, ha⟩ := h; exact ⟨f', a', rfl, hf, ha⟩

/-- Erasure inversion at an operator node (the annotation slot stays free). -/
private theorem eraseTypes_eq_op {b : LExprM CoreLParams} {m} {o} {a0}
    (h : b.eraseTypes = .op m o a0) : ∃ ty', b = .op m o ty' := by
  cases b <;> er_rw h <;> simp only [LExpr.op.injEq, reduceCtorEq] at h
  next ty' => exact ⟨ty', by rw [h.1, h.2.1]⟩

/-- Erasure inversion at a free variable (the annotation slot stays free). -/
private theorem eraseTypes_eq_fvar {b : LExprM CoreLParams} {m} {x} {a0}
    (h : b.eraseTypes = .read m x a0) : ∃ ty', b = .read m x ty' := by
  cases b <;> er_rw h <;> simp only [LExpr.read.injEq, reduceCtorEq] at h
  next ty' => exact ⟨ty', by rw [h.1, h.2.1]⟩

/-- Erasure inversion at a lambda (binder annotation free, body erased). -/
private theorem eraseTypes_eq_abs {b : LExprM CoreLParams} {m} {n} {a0} {body : LExprM CoreLParams}
    (h : b.eraseTypes = .abs m n a0 body) :
    ∃ oty body', b = .abs m n oty body' ∧ body'.eraseTypes = body := by
  cases b <;> er_rw h <;> simp only [LExpr.abs.injEq, reduceCtorEq] at h
  next oty body' => exact ⟨oty, body', by rw [h.1, h.2.1], h.2.2.2⟩

/-- Erasure inversion at a bound variable (no annotation slot: forced). -/
private theorem eraseTypes_eq_bvar {b : LExprM CoreLParams} {m} {i}
    (h : b.eraseTypes = .bvar m i) : b = .bvar m i := by
  cases b <;> er_rw h <;> simp only [LExpr.bvar.injEq, reduceCtorEq] at h
  next => rw [h.1, h.2]

/-- Erasure inversion at a constant (no annotation slot: forced). -/
private theorem eraseTypes_eq_const {b : LExprM CoreLParams} {m} {c}
    (h : b.eraseTypes = .const m c) : b = .const m c := by
  cases b <;> er_rw h <;> simp only [LExpr.const.injEq, reduceCtorEq] at h
  next => rw [h.1, h.2]

/-- Erasure inversion at an equality node (both sides erased). -/
private theorem eraseTypes_eq_eq {b : LExprM CoreLParams} {m} {e1 e2 : LExprM CoreLParams}
    (h : b.eraseTypes = .eq m e1 e2) :
    ∃ e1' e2', b = .eq m e1' e2' ∧ e1'.eraseTypes = e1 ∧ e2'.eraseTypes = e2 := by
  cases b <;> er_rw h <;> simp only [LExpr.eq.injEq, reduceCtorEq] at h
  next e1' e2' => obtain ⟨rfl, h1, h2⟩ := h; exact ⟨e1', e2', rfl, h1, h2⟩

/-- Annotation forcing for the `Locs.mem` body `Locs..bits!(L)(o)(k)`. -/
theorem memBody_annots_forced {ts : TypeScopes}
    (hL : ts.find? ⟨"L", ()⟩ = some (.forAll [] locsTy))
    (ho : ts.find? ⟨"o", ()⟩ = some (.forAll [] refTy))
    (hk : ts.find? ⟨"k", ()⟩ = some (.forAll [] fieldIdTy))
    {b : LExprM CoreLParams} {m₁ m₂ m₃ m₄ m₅ m₆ m₇ : CoreExprMetadata}
    (herase : b.eraseTypes = (memBody m₁ m₂ m₃ m₄ m₅ m₆ m₇).eraseTypes)
    (hty : LExpr.HasTypeA (T := CoreLParams) [] b .bool)
    (hfv : ∀ x ann, (x, some ann) ∈ LExpr.freeVars b → ts.find? x = some (.forAll [] ann)) :
    b = memBody m₁ m₂ m₃ m₄ m₅ m₆ m₇ := by
  -- Erasure inversion: expose the application spine, the operator, the free
  -- variables and the metadata; only the annotation slots stay free.
  rw [memBody, er_app (T := CoreLParams) (m := m₁), er_app (T := CoreLParams) (m := m₂), er_app
      (T := CoreLParams) (m := m₃), er_op (T := CoreLParams) (m := m₄),
    er_read (T := CoreLParams) (m := m₅), er_read (T := CoreLParams) (m := m₆), er_read
        (T := CoreLParams) (m := m₇)] at herase
  obtain ⟨bf₁, ba₁, rfl, hbf₁, hba₁⟩ := eraseTypes_eq_app herase
  obtain ⟨bf₂, ba₂, rfl, hbf₂, hba₂⟩ := eraseTypes_eq_app hbf₁
  obtain ⟨bf₃, ba₃, rfl, hbf₃, hba₃⟩ := eraseTypes_eq_app hbf₂
  obtain ⟨a₄, rfl⟩ := eraseTypes_eq_op hbf₃
  obtain ⟨a₅, rfl⟩ := eraseTypes_eq_fvar hba₃
  obtain ⟨a₆, rfl⟩ := eraseTypes_eq_fvar hba₂
  obtain ⟨a₇, rfl⟩ := eraseTypes_eq_fvar hba₁
  -- Typing inversion along the spine.
  obtain ⟨aty₁, hfn₁, harg₁⟩ := HasTypeA.app_inv hty
  obtain ⟨aty₂, hfn₂, harg₂⟩ := HasTypeA.app_inv hfn₁
  obtain ⟨aty₃, hop, harg₃⟩ := HasTypeA.app_inv hfn₂
  obtain rfl := HasTypeA.op_inv_opt hop
  obtain rfl := HasTypeA.fvar_inv_opt harg₃
  obtain rfl := HasTypeA.fvar_inv_opt harg₂
  obtain rfl := HasTypeA.fvar_inv_opt harg₁
  -- The formals' types force the spine types.
  have h₅ := hfv ⟨"L", ()⟩ aty₃ (by simp [LExpr.freeVars])
  have h₆ := hfv ⟨"o", ()⟩ aty₂ (by simp [LExpr.freeVars])
  have h₇ := hfv ⟨"k", ()⟩ aty₁ (by simp [LExpr.freeVars])
  rw [hL] at h₅; rw [ho] at h₆; rw [hk] at h₇
  obtain rfl : aty₃ = locsTy := by simpa using h₅.symm
  obtain rfl : aty₂ = refTy := by simpa using h₆.symm
  obtain rfl : aty₁ = fieldIdTy := by simpa using h₇.symm
  rfl

/-- Annotation forcing for the `Locs.none` body `$__heap.mkFootprint(λ o. λ k. false)`.
    The lambda binders are not reachable from any formal, so the constructor's
    scheme instance (`ScopesAnnotAgree.opsInstantiate`, collapsed at the
    monomorphic scheme) forces them through the application. -/
theorem noneBody_annots_forced
    {b : LExprM CoreLParams} {n₁ n₂ n₃ n₄ n₅ : CoreExprMetadata}
    (herase : b.eraseTypes = (noneBody n₁ n₂ n₃ n₄ n₅).eraseTypes)
    (hty : LExpr.HasTypeA (T := CoreLParams) [] b locsTy)
    (hfp : ∀ ty, (⟨"$__heap.mkFootprint", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow bitsTy locsTy) :
    b = noneBody n₁ n₂ n₃ n₄ n₅ := by
  rw [noneBody, er_app (T := CoreLParams) (m := n₁), er_op (T := CoreLParams) (m := n₂), er_abs
      (T := CoreLParams) (m := n₃), er_abs (T := CoreLParams) (m := n₄),
    er_const (T := CoreLParams) (m := n₅)] at herase
  obtain ⟨bf, ba, rfl, hbf, hba⟩ := eraseTypes_eq_app herase
  obtain ⟨a₂, rfl⟩ := eraseTypes_eq_op hbf
  obtain ⟨a₃, b₃, rfl, hb₃⟩ := eraseTypes_eq_abs hba
  obtain ⟨a₄, b₄, rfl, hb₄⟩ := eraseTypes_eq_abs hb₃
  obtain rfl := eraseTypes_eq_const hb₄
  obtain ⟨aty₁, hop, harg⟩ := HasTypeA.app_inv hty
  obtain rfl := HasTypeA.op_inv_opt hop
  have hfp' := hfp (.arrow aty₁ locsTy) (by simp)
  obtain rfl : aty₁ = bitsTy := by
    have h := hfp'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨aty₃, rty₃, rfl, hty₃, hb₃ty⟩ := HasTypeA.abs_inv_opt harg
  obtain ⟨rfl, rfl⟩ : refTy = aty₃ ∧ (LMonoTy.arrow fieldIdTy .bool) = rty₃ := by
    have h := hty₃
    simp only [bitsTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true,
      true_and] at h
    exact h
  obtain ⟨aty₄, rty₄, rfl, hty₄, hb₄ty⟩ := HasTypeA.abs_inv_opt hb₃ty
  obtain ⟨rfl, rfl⟩ : fieldIdTy = aty₄ ∧ (LMonoTy.bool) = rty₄ := by
    have h := hty₄
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  rfl

/-- Annotation forcing for a generated 1-ary wrapper body `g(s(x))` (the `wrapFn1`
    shape): the collapsed scheme instance of the inner selector forces the joint
    type, and the spine forces everything else. No scope lookup is needed. -/
theorem wrapBody1_annots_forced {gname sname : String} {xname : CoreIdent}
    {xty σ τ : LMonoTy} {b : LExprM CoreLParams} {u₁ u₂ u₃ u₄ u₅ : CoreExprMetadata}
    (herase : b.eraseTypes = .app u₁ (.op u₂ ⟨gname, ()⟩ none)
      (.app u₃ (.op u₄ ⟨sname, ()⟩ none) (.read u₅ xname none)))
    (hty : LExpr.HasTypeA (T := CoreLParams) [] b τ)
    (hs : ∀ ty, (⟨sname, ()⟩, ty) ∈ LExpr.opAnnots b → ty = .arrow xty σ) :
    b = .app u₁ (.op u₂ ⟨gname, ()⟩ (some (.arrow σ τ)))
      (.app u₃ (.op u₄ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₅ xname (some xty))) := by
  obtain ⟨bf, ba, rfl, hbf, hba⟩ := eraseTypes_eq_app herase
  obtain ⟨ag, rfl⟩ := eraseTypes_eq_op hbf
  obtain ⟨bsf, bx, rfl, hbsf, hbx⟩ := eraseTypes_eq_app hba
  obtain ⟨as, rfl⟩ := eraseTypes_eq_op hbsf
  obtain ⟨ax, rfl⟩ := eraseTypes_eq_fvar hbx
  obtain ⟨aty₁, hgop, harg⟩ := HasTypeA.app_inv hty
  obtain rfl := HasTypeA.op_inv_opt hgop
  obtain ⟨aty₂, hsop, hxv⟩ := HasTypeA.app_inv harg
  obtain rfl := HasTypeA.op_inv_opt hsop
  obtain rfl := HasTypeA.fvar_inv_opt hxv
  have hs' := hs (.arrow aty₂ aty₁) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl⟩ : aty₂ = xty ∧ aty₁ = σ := by
    have h := hs'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  rfl

/-- Annotation forcing for a generated 2-ary wrapper body `g(s(x), y)` (the
    `wrapFn2` shape): the collapsed selector scheme forces the joint, the spine
    the rest, and the second formal's scope entry its own annotation. -/
theorem wrapBody2_annots_forced {ts : TypeScopes} {gname sname : String}
    {xname yname : CoreIdent} {xty yty σ τ : LMonoTy}
    (hy : ts.find? yname = some (.forAll [] yty))
    {b : LExprM CoreLParams} {u₁ u₂ u₃ u₄ u₅ u₆ u₇ : CoreExprMetadata}
    (herase : b.eraseTypes = .app u₁
      (.app u₂ (.op u₃ ⟨gname, ()⟩ none)
        (.app u₄ (.op u₅ ⟨sname, ()⟩ none) (.read u₆ xname none)))
      (.read u₇ yname none))
    (hty : LExpr.HasTypeA (T := CoreLParams) [] b τ)
    (hs : ∀ ty, (⟨sname, ()⟩, ty) ∈ LExpr.opAnnots b → ty = .arrow xty σ)
    (hfv : ∀ x ann, (x, some ann) ∈ LExpr.freeVars b → ts.find? x = some (.forAll [] ann)) :
    b = .app u₁
      (.app u₂ (.op u₃ ⟨gname, ()⟩ (some (.arrow σ (.arrow yty τ))))
        (.app u₄ (.op u₅ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₆ xname (some xty))))
      (.read u₇ yname (some yty)) := by
  obtain ⟨bf, ba, rfl, hbf, hba⟩ := eraseTypes_eq_app herase
  obtain ⟨bgf, bi, rfl, hbgf, hbi⟩ := eraseTypes_eq_app hbf
  obtain ⟨ag, rfl⟩ := eraseTypes_eq_op hbgf
  obtain ⟨bsf, bx, rfl, hbsf, hbx⟩ := eraseTypes_eq_app hbi
  obtain ⟨as, rfl⟩ := eraseTypes_eq_op hbsf
  obtain ⟨ax, rfl⟩ := eraseTypes_eq_fvar hbx
  obtain ⟨ay, rfl⟩ := eraseTypes_eq_fvar hba
  obtain ⟨aty_y, hfn, hyv⟩ := HasTypeA.app_inv hty
  obtain ⟨aty_i, hgop, hinner⟩ := HasTypeA.app_inv hfn
  obtain rfl := HasTypeA.op_inv_opt hgop
  obtain ⟨aty_x, hsop, hxv⟩ := HasTypeA.app_inv hinner
  obtain rfl := HasTypeA.op_inv_opt hsop
  obtain rfl := HasTypeA.fvar_inv_opt hxv
  obtain rfl := HasTypeA.fvar_inv_opt hyv
  have hs' := hs (.arrow aty_x aty_i) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl⟩ : aty_x = xty ∧ aty_i = σ := by
    have h := hs'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  have hyl := hfv yname aty_y (by simp [LExpr.freeVars])
  rw [hy] at hyl
  obtain rfl : aty_y = yty := by simpa using hyl.symm
  rfl

/-- Annotation forcing for the `$__heap.Alloc.unallocated` body
    `$__heap.mkFootprint(λ o. λ k. !allocated(a, o))` (the `allocUnallocBody` pin,
    stated against its erasure instead of naming the law module's definition). The
    constructor and `Bool.Not` joints come from their collapsed scheme instances;
    the bound variable's type comes from the forced binders. -/
theorem unallocBody_annots_forced {ts : TypeScopes}
    (ha : ts.find? ⟨"a", ()⟩ = some (.forAll [] allocTy))
    {b : LExprM CoreLParams}
    {w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ : CoreExprMetadata}
    (herase : b.eraseTypes = .app w₁ (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ none)
      (.abs w₃ "o" none (.abs w₄ "k" none
        (.app w₅ (.op w₆ ⟨"Bool.Not", ()⟩ none)
          (.app w₇ (.app w₈ (.op w₉ ⟨"$__heap.Alloc.allocated", ()⟩ none)
            (.read w₁₀ ⟨"a", ()⟩ none)) (.bvar w₁₁ 1))))))
    (hty : LExpr.HasTypeA (T := CoreLParams) [] b locsTy)
    (hfp : ∀ ty, (⟨"$__heap.mkFootprint", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow bitsTy locsTy)
    (hnot : ∀ ty, (⟨"Bool.Not", ()⟩, ty) ∈ LExpr.opAnnots b → ty = .arrow .bool .bool)
    (hfv : ∀ x ann, (x, some ann) ∈ LExpr.freeVars b → ts.find? x = some (.forAll [] ann)) :
    b = .app w₁ (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
      (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
        (.app w₅ (.op w₆ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
          (.app w₇ (.app w₈ (.op w₉ ⟨"$__heap.Alloc.allocated", ()⟩
              (some (.arrow allocTy (.arrow refTy .bool))))
            (.read w₁₀ ⟨"a", ()⟩ (some allocTy))) (.bvar w₁₁ 1))))) := by
  obtain ⟨bf, ba, rfl, hbf, hba⟩ := eraseTypes_eq_app herase
  obtain ⟨a₂, rfl⟩ := eraseTypes_eq_op hbf
  obtain ⟨a₃, b₃, rfl, hb₃⟩ := eraseTypes_eq_abs hba
  obtain ⟨a₄, b₄, rfl, hb₄⟩ := eraseTypes_eq_abs hb₃
  obtain ⟨bn, bna, rfl, hbn, hbna⟩ := eraseTypes_eq_app hb₄
  obtain ⟨a₆, rfl⟩ := eraseTypes_eq_op hbn
  obtain ⟨bal, bbv, rfl, hbal, hbbv⟩ := eraseTypes_eq_app hbna
  obtain ⟨balf, bfa, rfl, hbalf, hbfa⟩ := eraseTypes_eq_app hbal
  obtain ⟨a₉, rfl⟩ := eraseTypes_eq_op hbalf
  obtain ⟨a₁₀, rfl⟩ := eraseTypes_eq_fvar hbfa
  obtain rfl := eraseTypes_eq_bvar hbbv
  obtain ⟨aty₁, hopfp, hargabs⟩ := HasTypeA.app_inv hty
  obtain rfl := HasTypeA.op_inv_opt hopfp
  have hfp' := hfp (.arrow aty₁ locsTy) (by simp [LExpr.opAnnots])
  obtain rfl : aty₁ = bitsTy := by
    have h := hfp'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨aty₃, rty₃, rfl, hty₃, hb₃ty⟩ := HasTypeA.abs_inv_opt hargabs
  obtain ⟨rfl, rfl⟩ : refTy = aty₃ ∧ (LMonoTy.arrow fieldIdTy .bool) = rty₃ := by
    have h := hty₃
    simp only [bitsTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true,
      true_and] at h
    exact h
  obtain ⟨aty₄, rty₄, rfl, hty₄, hb₄ty⟩ := HasTypeA.abs_inv_opt hb₃ty
  obtain ⟨rfl, rfl⟩ : fieldIdTy = aty₄ ∧ (LMonoTy.bool) = rty₄ := by
    have h := hty₄
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨aty₅, hopnot, hargin⟩ := HasTypeA.app_inv hb₄ty
  obtain rfl := HasTypeA.op_inv_opt hopnot
  have hnot' := hnot (.arrow aty₅ .bool) (by simp [LExpr.opAnnots])
  obtain rfl : aty₅ = LMonoTy.bool := by
    have h := hnot'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨aty₆, hfnal, hbv⟩ := HasTypeA.app_inv hargin
  have hbv' := HasTypeA.bvar_inv hbv
  obtain rfl : aty₆ = refTy := by
    have h := hbv'
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    exact h.symm
  obtain ⟨aty₇, hopal, hfva⟩ := HasTypeA.app_inv hfnal
  obtain rfl := HasTypeA.op_inv_opt hopal
  obtain rfl := HasTypeA.fvar_inv_opt hfva
  have hal := hfv ⟨"a", ()⟩ aty₇ (by simp [LExpr.freeVars])
  rw [ha] at hal
  obtain rfl : aty₇ = allocTy := by simpa using hal.symm
  rfl

/-- Annotation forcing for the `$__heap.Alloc.unallocatedAt` body
    `$__heap.mkFootprint(λ o. λ k. !allocated(a, o) && k == j)` (the
    `allocUnallocAtBody` pin). The second formal's annotation is forced by the
    equation with the bound variable, so no scope lookup is needed for `j`. -/
theorem unallocAtBody_annots_forced {ts : TypeScopes}
    (ha : ts.find? ⟨"a", ()⟩ = some (.forAll [] allocTy))
    {b : LExprM CoreLParams}
    {w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ : CoreExprMetadata}
    (herase : b.eraseTypes = .app w₁ (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ none)
      (.abs w₃ "o" none (.abs w₄ "k" none
        (.app w₅
          (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩ none)
            (.app w₈ (.op w₉ ⟨"Bool.Not", ()⟩ none)
              (.app w₁₀ (.app w₁₁ (.op w₁₂ ⟨"$__heap.Alloc.allocated", ()⟩ none)
                (.read w₁₃ ⟨"a", ()⟩ none)) (.bvar w₁₄ 1))))
          (.eq w₁₅ (.bvar w₁₆ 0) (.read w₁₇ ⟨"j", ()⟩ none))))))
    (hty : LExpr.HasTypeA (T := CoreLParams) [] b locsTy)
    (hfp : ∀ ty, (⟨"$__heap.mkFootprint", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow bitsTy locsTy)
    (hnot : ∀ ty, (⟨"Bool.Not", ()⟩, ty) ∈ LExpr.opAnnots b → ty = .arrow .bool .bool)
    (hand : ∀ ty, (⟨"Bool.And", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow .bool (.arrow .bool .bool))
    (hfv : ∀ x ann, (x, some ann) ∈ LExpr.freeVars b → ts.find? x = some (.forAll [] ann)) :
    b = .app w₁ (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
      (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
        (.app w₅
          (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
            (.app w₈ (.op w₉ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
              (.app w₁₀ (.app w₁₁ (.op w₁₂ ⟨"$__heap.Alloc.allocated", ()⟩
                  (some (.arrow allocTy (.arrow refTy .bool))))
                (.read w₁₃ ⟨"a", ()⟩ (some allocTy))) (.bvar w₁₄ 1))))
          (.eq w₁₅ (.bvar w₁₆ 0) (.read w₁₇ ⟨"j", ()⟩ (some fieldIdTy)))))) := by
  obtain ⟨bf, ba, rfl, hbf, hba⟩ := eraseTypes_eq_app herase
  obtain ⟨a₂, rfl⟩ := eraseTypes_eq_op hbf
  obtain ⟨a₃, b₃, rfl, hb₃⟩ := eraseTypes_eq_abs hba
  obtain ⟨a₄, b₄, rfl, hb₄⟩ := eraseTypes_eq_abs hb₃
  obtain ⟨bAndApp, bEq, rfl, hAndApp, hEq⟩ := eraseTypes_eq_app hb₄
  obtain ⟨bAndOpApp, bNotPart, rfl, hAndOpApp, hNotPart⟩ := eraseTypes_eq_app hAndApp
  obtain ⟨a₇, rfl⟩ := eraseTypes_eq_op hAndOpApp
  obtain ⟨bNotOp, bAl, rfl, hNotOp, hAl⟩ := eraseTypes_eq_app hNotPart
  obtain ⟨a₉, rfl⟩ := eraseTypes_eq_op hNotOp
  obtain ⟨bAl1, bBv, rfl, hAl1, hBv⟩ := eraseTypes_eq_app hAl
  obtain ⟨bAlOp, bFa, rfl, hAlOp, hFa⟩ := eraseTypes_eq_app hAl1
  obtain ⟨a₁₂, rfl⟩ := eraseTypes_eq_op hAlOp
  obtain ⟨a₁₃, rfl⟩ := eraseTypes_eq_fvar hFa
  obtain rfl := eraseTypes_eq_bvar hBv
  obtain ⟨e₁, e₂, rfl, he₁, he₂⟩ := eraseTypes_eq_eq hEq
  obtain rfl := eraseTypes_eq_bvar he₁
  obtain ⟨a₁₇, rfl⟩ := eraseTypes_eq_fvar he₂
  obtain ⟨aty₁, hopfp, hargabs⟩ := HasTypeA.app_inv hty
  obtain rfl := HasTypeA.op_inv_opt hopfp
  have hfp' := hfp (.arrow aty₁ locsTy) (by simp [LExpr.opAnnots])
  obtain rfl : aty₁ = bitsTy := by
    have h := hfp'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨aty₃, rty₃, rfl, hty₃, hb₃ty⟩ := HasTypeA.abs_inv_opt hargabs
  obtain ⟨rfl, rfl⟩ : refTy = aty₃ ∧ (LMonoTy.arrow fieldIdTy .bool) = rty₃ := by
    have h := hty₃
    simp only [bitsTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true,
      true_and] at h
    exact h
  obtain ⟨aty₄, rty₄, rfl, hty₄, hb₄ty⟩ := HasTypeA.abs_inv_opt hb₃ty
  obtain ⟨rfl, rfl⟩ : fieldIdTy = aty₄ ∧ (LMonoTy.bool) = rty₄ := by
    have h := hty₄
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨atyEq, hfnAnd, heqv⟩ := HasTypeA.app_inv hb₄ty
  obtain ⟨atyNp, hopAnd, hnp⟩ := HasTypeA.app_inv hfnAnd
  obtain rfl := HasTypeA.op_inv_opt hopAnd
  have hand' := hand (.arrow atyNp (.arrow atyEq .bool)) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl⟩ : atyNp = LMonoTy.bool ∧ atyEq = LMonoTy.bool := by
    have h := hand'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨aty₅, hopnot, hargin⟩ := HasTypeA.app_inv hnp
  obtain rfl := HasTypeA.op_inv_opt hopnot
  have hnot' := hnot (.arrow aty₅ .bool) (by simp [LExpr.opAnnots])
  obtain rfl : aty₅ = LMonoTy.bool := by
    have h := hnot'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨aty₆, hfnal, hbv⟩ := HasTypeA.app_inv hargin
  have hbv' := HasTypeA.bvar_inv hbv
  obtain rfl : aty₆ = refTy := by
    have h := hbv'
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    exact h.symm
  obtain ⟨aty₇, hopal, hfva⟩ := HasTypeA.app_inv hfnal
  obtain rfl := HasTypeA.op_inv_opt hopal
  obtain rfl := HasTypeA.fvar_inv_opt hfva
  have hal := hfv ⟨"a", ()⟩ aty₇ (by simp [LExpr.freeVars])
  rw [ha] at hal
  obtain rfl : aty₇ = allocTy := by simpa using hal.symm
  obtain ⟨tyE, -, hbv0, hfvj⟩ := HasTypeA.eq_inv heqv
  have hbv0' := HasTypeA.bvar_inv hbv0
  obtain rfl : tyE = fieldIdTy := by
    have h := hbv0'
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact h.symm
  obtain rfl := HasTypeA.fvar_inv_opt hfvj
  rfl

/-- Annotation forcing for the `$__heap.Alloc.allocated` body
    `r != Ref.null && <table read>` (the `allocAllocatedBody` pin): the table read stays
    opaque — it is forced only to type `bool`, exactly what the layer-1 fact's
    existential carries, so this lemma is independent of the table layout. -/
theorem allocatedBody_annots_forced {ts : TypeScopes}
    (hr : ts.find? ⟨"r", ()⟩ = some (.forAll [] refTy))
    {b selErase : LExprM CoreLParams}
    {z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ : CoreExprMetadata}
    (herase : b.eraseTypes = .app z₁
      (.app z₂ (.op z₃ ⟨"Bool.And", ()⟩ none)
        (.app z₄ (.op z₅ ⟨"Bool.Not", ()⟩ none)
          (.eq z₆ (.read z₇ ⟨"r", ()⟩ none) (.op z₈ ⟨"Ref.null", ()⟩ none))))
      selErase)
    (hty : LExpr.HasTypeA (T := CoreLParams) [] b .bool)
    (hnot : ∀ ty, (⟨"Bool.Not", ()⟩, ty) ∈ LExpr.opAnnots b → ty = .arrow .bool .bool)
    (hand : ∀ ty, (⟨"Bool.And", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow .bool (.arrow .bool .bool))
    (hfv : ∀ x ann, (x, some ann) ∈ LExpr.freeVars b → ts.find? x = some (.forAll [] ann)) :
    ∃ sel : LExprM CoreLParams,
      b = .app z₁
        (.app z₂ (.op z₃ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.app z₄ (.op z₅ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
            (.eq z₆ (.read z₇ ⟨"r", ()⟩ (some refTy)) (.op z₈ ⟨"Ref.null", ()⟩ (some refTy)))))
        sel ∧
      LExpr.HasTypeA (T := CoreLParams) [] sel .bool ∧ sel.eraseTypes = selErase := by
  obtain ⟨bl, br, rfl, hbl, hbr⟩ := eraseTypes_eq_app herase
  obtain ⟨bAndOpApp, bNotPart, rfl, hAndOpApp, hNotPart⟩ := eraseTypes_eq_app hbl
  obtain ⟨a₃, rfl⟩ := eraseTypes_eq_op hAndOpApp
  obtain ⟨bNotOp, bEq, rfl, hNotOp, hEqE⟩ := eraseTypes_eq_app hNotPart
  obtain ⟨a₅, rfl⟩ := eraseTypes_eq_op hNotOp
  obtain ⟨e₁, e₂, rfl, he₁, he₂⟩ := eraseTypes_eq_eq hEqE
  obtain ⟨a₇, rfl⟩ := eraseTypes_eq_fvar he₁
  obtain ⟨a₈, rfl⟩ := eraseTypes_eq_op he₂
  obtain ⟨atySel, hfnAnd, hselv⟩ := HasTypeA.app_inv hty
  obtain ⟨atyNp, hopAnd, hnp⟩ := HasTypeA.app_inv hfnAnd
  obtain rfl := HasTypeA.op_inv_opt hopAnd
  have hand' := hand (.arrow atyNp (.arrow atySel .bool)) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl⟩ : atyNp = LMonoTy.bool ∧ atySel = LMonoTy.bool := by
    have h := hand'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨atyEq, hopnot, heqp⟩ := HasTypeA.app_inv hnp
  obtain rfl := HasTypeA.op_inv_opt hopnot
  have hnot' := hnot (.arrow atyEq .bool) (by simp [LExpr.opAnnots])
  obtain rfl : atyEq = LMonoTy.bool := by
    have h := hnot'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨tyE, -, hfvr, hopnull⟩ := HasTypeA.eq_inv heqp
  obtain rfl := HasTypeA.fvar_inv_opt hfvr
  have hrl := hfv ⟨"r", ()⟩ tyE (by simp [LExpr.freeVars])
  rw [hr] at hrl
  obtain rfl : tyE = refTy := by simpa using hrl.symm
  obtain rfl := HasTypeA.op_inv_opt hopnull
  exact ⟨br, rfl, hselv, hbr⟩

/-! ## Signature rigidity

`FuncAnnotRel` relates each checked signature type to the written one through a
reserved-type-parameter renaming and alias resolution. On the generated heap
declarations both are trivial: the signatures are ground (no type variables), so
any renaming substitution fixes them (`LMonoTy.subst_ground`), and their type
constructors are heap/builtin names no alias in scope may bear (hypothesis to be
discharged from the checked walk), so alias resolution fixes them too
(`resolveAliases_aliasFree`). The lemmas here force every non-expression
component of the checked function to be the written one, leaving only the body
annotation slots — which the body forcing lemmas above pin. -/

/-- Alias resolution fixes an alias-free type. -/
private theorem resolveTy_eq_self {aliases : List TypeAlias} {ty : LMonoTy}
    (h : LMonoTy.aliasFree aliases ty) : resolveTy aliases ty = ty := by
  unfold resolveTy TContext.resolveTy
  rw [Lambda.resolveAliases_aliasFree (T := CoreLParams) ty
    ({ genEnv := { context := { aliases := aliases }, genState := TState.init } } : TEnv Unit) h]

/-- A ground, alias-free written signature type forces the checked one. -/
private theorem SigTyRel_ground {aliases : List TypeAlias} {ren : List (String × String)}
    {ty ty' : LMonoTy} (hrel : SigTyRel aliases ren ty ty')
    (hg : LMonoTy.freeVars ty = []) (haf : LMonoTy.aliasFree aliases ty) :
    ty' = ty := by
  unfold SigTyRel at hrel
  rw [hrel]
  unfold renamedTy
  rw [LMonoTy.subst_ground _ _ hg]
  exact resolveTy_eq_self haf

/-- A ground scheme body is fixed by the per-call-site instantiation, so a collapsed
    `opsInstantiate` fact pins the call's annotation to the scheme body itself. -/
private theorem subst_ground_eq {ty body : LMonoTy} (hg : LMonoTy.freeVars body = [])
    {τ : Subst} (h : ty = LMonoTy.subst τ body) : ty = body := by
  rw [h, LMonoTy.subst_ground _ _ hg]

/-- A pointwise relation that forces equality forces list equality. -/
private theorem Rel₂_forces {α : Type} {R : α → α → Prop} {l l' : List α}
    (h : List.Rel₂ R l l') (hforce : ∀ x ∈ l, ∀ y, R x y → y = x) : l' = l := by
  induction h with
  | nil => rfl
  | @cons a b as bs hR hrest ih =>
    rw [hforce a (by simp) b hR,
        ih (fun x hx y hy => hforce x (by simp [hx]) y hy)]

/-- Erasing the value slots of a pair list keeps its key list. -/
private theorem map_fst_of_erased {α β : Type} {c : β} {l l' : List (α × β)}
    (h : l'.map (fun p => (p.1, c)) = l.map (fun p => (p.1, c))) :
    l'.map Prod.fst = l.map Prod.fst := by
  calc l'.map Prod.fst
      = (l'.map (fun p => (p.1, c))).map Prod.fst := by rw [List.map_map]; rfl
    _ = (l.map (fun p => (p.1, c))).map Prod.fst := by rw [h]
    _ = l.map Prod.fst := by rw [List.map_map]; rfl

/-- Two pair lists with the same keys and the same values are equal. -/
private theorem pairs_eq_of_fst_snd {α β : Type} {l l' : List (α × β)}
    (h1 : l'.map Prod.fst = l.map Prod.fst) (h2 : l'.map Prod.snd = l.map Prod.snd) :
    l' = l := by
  induction l' generalizing l with
  | nil =>
    cases l with
    | nil => rfl
    | cons b bs => simp at h1
  | cons a as ih =>
    cases l with
    | nil => simp at h1
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at h1 h2
      have e1 : a.1 = b.1 := h1.1
      have e2 : a.2 = b.2 := h2.1
      have : a = b := by
        obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
        simp only at e1 e2
        rw [e1, e2]
      rw [this, ih h1.2 h2.2]

/-- `FuncAnnotRel` pins every component of the checked function when the written
    one is monomorphic with ground, alias-free signature types: each
    non-expression component is the written value, and each expression slot
    erases to the written one. -/
private theorem funcAnnotRel_forced {aliases : List TypeAlias} {f f' : Function}
    (hrel : FuncAnnotRel aliases f f')
    (hta : f.typeArgs = [])
    (hsig : ∀ ty ∈ f.output :: f.inputs.values,
      LMonoTy.freeVars ty = [] ∧ LMonoTy.aliasFree aliases ty) :
    f'.name = f.name ∧ f'.typeArgs = [] ∧ f'.isConstr = f.isConstr ∧
    f'.isRecursive = f.isRecursive ∧ f'.inputs = f.inputs ∧ f'.output = f.output ∧
    f'.attr = f.attr ∧ f'.lemmas = f.lemmas ∧
    f'.body.map LExpr.eraseTypes = f.body.map LExpr.eraseTypes ∧
    f'.axioms.map LExpr.eraseTypes = f.axioms.map LExpr.eraseTypes ∧
    f'.preconditions.map (fun p => { p with expr := p.expr.eraseTypes })
      = f.preconditions.map (fun p => { p with expr := p.expr.eraseTypes }) ∧
    f'.measure.map LExpr.eraseTypes = f.measure.map LExpr.eraseTypes := by
  obtain ⟨herase, ren, -, htargs, hout, hins⟩ := hrel
  have hname : f'.name = f.name := by
    have h := congrArg (fun (g : Function) => g.name) herase
    exact h
  have hconstr : f'.isConstr = f.isConstr := by
    have h := congrArg (fun (g : Function) => g.isConstr) herase
    exact h
  have hrec : f'.isRecursive = f.isRecursive := by
    have h := congrArg (fun (g : Function) => g.isRecursive) herase
    exact h
  have hattr : f'.attr = f.attr := by
    have h := congrArg (fun (g : Function) => g.attr) herase
    exact h
  have hlem : f'.lemmas = f.lemmas := by
    have h := congrArg (fun (g : Function) => g.lemmas) herase
    exact h
  have hbody : f'.body.map LExpr.eraseTypes = f.body.map LExpr.eraseTypes :=
    congrArg (fun (g : Function) => g.body) herase
  have hax : f'.axioms.map LExpr.eraseTypes = f.axioms.map LExpr.eraseTypes :=
    congrArg (fun (g : Function) => g.axioms) herase
  have hpre : f'.preconditions.map (fun p => { p with expr := p.expr.eraseTypes })
      = f.preconditions.map (fun p => { p with expr := p.expr.eraseTypes }) :=
    congrArg (fun (g : Function) => g.preconditions) herase
  have hmeas : f'.measure.map LExpr.eraseTypes = f.measure.map LExpr.eraseTypes :=
    congrArg (fun (g : Function) => g.measure) herase
  have hinKeys : f'.inputs.map (fun p => (p.1, LMonoTy.erased))
      = f.inputs.map (fun p => (p.1, LMonoTy.erased)) :=
    congrArg (fun (g : Function) => g.inputs) herase
  have hta0 : renameTyArgList ren [] = [] := rfl
  have hta' : f'.typeArgs = [] := by rw [htargs, hta, hta0]
  have houtg := hsig f.output (by simp)
  have hout' : f'.output = f.output := SigTyRel_ground hout houtg.1 houtg.2
  have hvals : f'.inputs.values = f.inputs.values := by
    refine Rel₂_forces hins ?_
    intro x hx y hy
    have hs := hsig x (by simp [hx])
    exact SigTyRel_ground hy hs.1 hs.2
  have hkeys : f'.inputs.map Prod.fst = f.inputs.map Prod.fst := map_fst_of_erased hinKeys
  have hvals' : f'.inputs.map Prod.snd = f.inputs.map Prod.snd := by
    rw [← ListMap.values_eq_map_snd, ← ListMap.values_eq_map_snd]
    exact hvals
  have hinputs : f'.inputs = f.inputs := pairs_eq_of_fst_snd hkeys hvals'
  exact ⟨hname, hta', hconstr, hrec, hinputs, hout', hattr, hlem, hbody, hax, hpre, hmeas⟩

/-- Extensionality for `Function`: componentwise equality. -/
theorem func_ext {f g : Function}
    (h1 : f.name = g.name) (h2 : f.typeArgs = g.typeArgs) (h3 : f.isConstr = g.isConstr)
    (h4 : f.isRecursive = g.isRecursive) (h5 : f.inputs = g.inputs) (h6 : f.output = g.output)
    (h7 : f.body = g.body) (h8 : f.attr = g.attr) (h9 : f.axioms = g.axioms)
    (h10 : f.preconditions = g.preconditions) (h11 : f.measure = g.measure)
    (h12 : f.lemmas = g.lemmas) : f = g := by
  cases f; cases g; simp_all

/-! ## Alias freshness for the generated heap signature types -/

/-- The type-constructor names the generated heap signatures mention. The
    rigidity instantiations assume no alias in scope bears one of these names;
    the checked-walk stage discharges that from the builtin known types and the
    elaborator's output-name-conflict check. -/
def heapSigTyconNames : List String :=
  ["Locs", "Ref", "FieldId", "Heap", "$__heapAlloc", "bool", "arrow"]

/-- No alias named off a list is found by a name-and-arity scan for a name on it. -/
private theorem alias_find?_none {aliases : List TypeAlias} {n : String} {k : Nat}
    (h : ∀ a ∈ aliases, a.name ≠ n) :
    aliases.find? (fun a => a.name == n && a.typeArgs.length == k) = none := by
  simp only [List.find?_eq_none, Bool.and_eq_true, beq_iff_eq, not_and]
  intro a ha hn
  exact absurd hn (h a ha)

/-- All heap signature types are alias-free when no alias bears a heap tycon name. -/
private theorem aliasFree_heapTycons {aliases : List TypeAlias}
    (h : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames) :
    LMonoTy.aliasFree aliases locsTy ∧ LMonoTy.aliasFree aliases refTy ∧
    LMonoTy.aliasFree aliases fieldIdTy ∧ LMonoTy.aliasFree aliases heapTy ∧
    LMonoTy.aliasFree aliases allocTy ∧ LMonoTy.aliasFree aliases .bool ∧
    LMonoTy.aliasFree aliases bitsTy := by
  have hne : ∀ n ∈ heapSigTyconNames, ∀ a ∈ aliases, a.name ≠ n :=
    fun n hn a ha he => (h a ha) (he ▸ hn)
  simp only [LMonoTy.arrow, LMonoTy.aliasFree, LMonoTys.aliasFree, and_true]
  repeat' apply And.intro
  all_goals exact alias_find?_none (hne _ (by simp [heapSigTyconNames]))

end Core.Heap.Proofs.DirectLaws
