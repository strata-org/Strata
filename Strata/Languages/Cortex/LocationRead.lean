/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Semantics
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprAnnotated

/-!
## The read of a field, under the generic semantics

Under the generic semantics of expressions that read locations, the read of the field `f` of the
object `r` denotes what the heap API's `Heap.read` of the heap, the object and the field constant
denotes: the lowering of a read of a field to the explicit heap, which `HeapExplicit` performs, keeps
the denotation of the expression.
-/

namespace Cortex

open Lambda

section

open Sem

/-- The read of the field `f` of an object `o` denotes the heap API's read of the heap at `o`, and so
does the term that applies `Heap.read` to the heap variable, the receiver and the field constant, when
the interpretation of the operators is the valuation's. -/
theorem denotes_field_read_readT {tc : TyConstrInterp} {op : OpInterp tc} (v : CortexVal tc)
    (hops : v.ops = op) {vt : TyVarVal} {Δ : List LMonoTy} (bv : BVarVal tc vt Δ)
    (m : Core.ExpressionMetadata) (r : LocExpr) (f : FieldRef) (t : LMonoTy)
    {hr : LExpr.HasTypeA Δ r Sem.compositeTy} {o : TyDenote tc vt Sem.compositeTy}
    (hD : Denotes tc op v vt bv r Sem.compositeTy hr o)
    {h₁ : LExpr.HasTypeA Δ (.read m (.field r f) (some t) : LocExpr) t}
    {h₂ : LExpr.HasTypeA Δ (Sem.readT (L := Location) t
      (.read m (.var heapIdent) (some Sem.heapTy)) r (Sem.fieldConst f t)) t} :
    Denotes tc op v vt bv (.read m (.field r f) (some t) : LocExpr) t h₁
        (v.readField o f (t.substTyVars vt)) ∧
      Denotes tc op v vt bv (Sem.readT (L := Location) t
        (.read m (.var heapIdent) (some Sem.heapTy)) r (Sem.fieldConst f t)) t h₂
        (v.readField o f (t.substTyVars vt)) := by
  have key : ∀ c, c ∈ LocShape.children (T := Core.CoreLParams.mono) (I := Unit)
      (Location.field r f) → c = r := by
    intro c hc; simpa [LocShape.children, Location.exprs] using hc
  refine ⟨?_, ?_⟩
  · exact @Denotes.read Core.CoreLParams Location Unit _ _ (CortexVal tc) tc op _ v vt Δ bv m
      (Location.field r f) t h₁ (fun _ _ => Sem.compositeTy)
      (fun c hc => by obtain rfl := key c hc; exact hr) (fun _ _ => o)
      (fun c hc => by obtain rfl := key c hc; exact hD)
  · subst hops
    have hnc : ∀ c, c ∈ LocShape.children (T := Core.CoreLParams.mono) (I := Unit)
        (Location.var heapIdent) → False := by
      intro c hc; simp [LocShape.children, Location.exprs] at hc
    have DH := @Denotes.read Core.CoreLParams Location Unit _ _ (CortexVal tc) tc v.ops _ v vt Δ bv
      m (Location.var heapIdent) Sem.heapTy
      (LExpr.HasTypeA.read (fun c hc => absurd hc (fun h => hnc c h)))
      (fun c hc => absurd hc (fun h => hnc c h)) (fun c hc => absurd hc (fun h => hnc c h))
      (fun c hc => absurd hc (fun h => hnc c h)) (fun c hc => absurd hc (fun h => hnc c h))
    have Dop := @Denotes.op Core.CoreLParams Location Unit _ _ (CortexVal tc) tc v.ops _ v vt Δ bv
      Core.coreLoc ⟨"Heap.read", ()⟩
      ([Sem.heapTy, Sem.compositeTy, Sem.fieldTy t].foldr LMonoTy.arrow t) LExpr.HasTypeA.op
    have DF := @Denotes.op Core.CoreLParams Location Unit _ _ (CortexVal tc) tc v.ops _ v vt Δ bv
      Core.coreLoc ⟨fieldConstName f, ()⟩ (Sem.fieldTy t) LExpr.HasTypeA.op
    have hH : LExpr.HasTypeA Δ (LExpr.read m (Location.var heapIdent) (some Sem.heapTy) : LocExpr)
        Sem.heapTy := LExpr.HasTypeA.read (fun c hc => absurd hc (fun h => hnc c h))
    have hop : LExpr.HasTypeA Δ (LExpr.op Core.coreLoc ⟨"Heap.read", ()⟩
        (some ([Sem.heapTy, Sem.compositeTy, Sem.fieldTy t].foldr LMonoTy.arrow t)) : LocExpr)
        ([Sem.heapTy, Sem.compositeTy, Sem.fieldTy t].foldr LMonoTy.arrow t) := LExpr.HasTypeA.op
    have hF : LExpr.HasTypeA Δ (LExpr.op Core.coreLoc ⟨fieldConstName f, ()⟩
        (some (Sem.fieldTy t)) : LocExpr) (Sem.fieldTy t) := LExpr.HasTypeA.op
    exact Denotes.app bv (h_fn := LExpr.HasTypeA.app (LExpr.HasTypeA.app hop hH) hr) (h_arg := hF)
      (Denotes.app bv (h_fn := LExpr.HasTypeA.app hop hH) (h_arg := hr)
        (Denotes.app bv (h_fn := hop) (h_arg := hH) Dop DH) hD) DF

/-- The read of the field `f` of the object `r` and the explicit heap term have the same
denotation. -/
theorem denote_field_read_readT {tc : TyConstrInterp} {op : OpInterp tc} (v : CortexVal tc)
    (hops : v.ops = op) {vt : TyVarVal} {Δ : List LMonoTy} (bv : BVarVal tc vt Δ)
    (m : Core.ExpressionMetadata) (r : LocExpr) (f : FieldRef) (t : LMonoTy)
    (hr : LExpr.HasTypeA Δ r Sem.compositeTy)
    (h₁ : LExpr.HasTypeA Δ (.read m (.field r f) (some t) : LocExpr) t)
    (h₂ : LExpr.HasTypeA Δ (Sem.readT (L := Location) t
      (.read m (.var heapIdent) (some Sem.heapTy)) r (Sem.fieldConst f t)) t) :
    LExpr.denote tc op v vt bv (Sem.readT (L := Location) t
        (.read m (.var heapIdent) (some Sem.heapTy)) r (Sem.fieldConst f t)) t h₂ =
      LExpr.denote tc op v vt bv (.read m (.field r f) (some t) : LocExpr) t h₁ := by
  have hD := denote_Denotes tc op v vt bv r Sem.compositeTy hr
  have H := denotes_field_read_readT v hops bv m r f t hD (h₁ := h₁) (h₂ := h₂)
  exact (Denotes_denote H.2).symm.trans (Denotes_denote H.1)

/-- The field read of the innermost bound variable, as under a quantifier over the references,
denotes the heap API's read at the value the binder ranges over. -/
theorem denotes_field_read_bvar {tc : TyConstrInterp} {op : OpInterp tc} (v : CortexVal tc)
    (hops : v.ops = op) {vt : TyVarVal} {Δ : List LMonoTy} (bv : BVarVal tc vt Δ)
    (o : TyDenote tc vt Sem.compositeTy) (m m' : Core.ExpressionMetadata) (f : FieldRef) (t : LMonoTy)
    {h : LExpr.HasTypeA (Sem.compositeTy :: Δ)
      (.read m (.field (.bvar m' 0) f) (some t) : LocExpr) t} :
    Denotes tc op v vt (.cons o bv)
      (.read m (.field (.bvar m' 0) f) (some t) : LocExpr) t h
      (v.readField o f (t.substTyVars vt)) :=
  (denotes_field_read_readT v hops (.cons o bv) m (.bvar m' 0) f t
    (hr := LExpr.HasTypeA.bvar rfl) (o := o) (Denotes.bvar (.cons o bv) (h_lookup := rfl)) (h₁ := h)
    (h₂ := LExpr.HasTypeA.app (LExpr.HasTypeA.app (LExpr.HasTypeA.app LExpr.HasTypeA.op
      (LExpr.HasTypeA.read (fun c hc => by simp [LocShape.children, Location.exprs] at hc)))
      (LExpr.HasTypeA.bvar rfl)) LExpr.HasTypeA.op)).1

end

end Cortex
