/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Location
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEval
public import Strata.DL.Lambda.LState
public import Strata.DL.Lambda.LExprLocEmbed

namespace Cortex

open Lambda

public section

/-- The sort of heaps of the heap API. -/
@[expose] def heapSort : LSort := .tcons "Heap" []

/-- The sort of objects of the heap API, `$Composite`. -/
@[expose] def refSort : LSort := .tcons "$Composite" []

/-- The sort of the fields of type `s` of the heap API. -/
@[expose] def fieldSort (s : LSort) : LSort := .tcons "Field" [s]

/-- The sort of functions from `a` to `b`. -/
@[expose] def arrowSort (a b : LSort) : LSort := .tcons "arrow" [a, b]

/-- A valuation of Cortex locations under a type-constructor interpretation: the value of each
variable, the interpretation of the heap API's operators, and a default value of every sort for the
locations that denote nothing. The heap is the value of the heap variable. -/
structure CortexVal (tc : TyConstrInterp) where
  vars : Identifier Unit → (s : LSort) → SortDenote tc s
  ops : OpInterp tc
  dflt : (s : LSort) → SortDenote tc s

/-- The heap of a valuation: the value of the heap variable. -/
@[expose] def CortexVal.heap {tc : TyConstrInterp} (v : CortexVal tc) : SortDenote tc heapSort :=
  v.vars heapIdent heapSort

/-- The value at sort `s` of the field `f` of the object `o`: the heap API's `Heap.read` of the heap
at `o` and the field constant. -/
@[expose] def CortexVal.readField {tc : TyConstrInterp} (v : CortexVal tc)
    (o : SortDenote tc refSort) (f : FieldRef) (s : LSort) : SortDenote tc s :=
  (v.ops "Heap.read" (arrowSort heapSort (arrowSort refSort (arrowSort (fieldSort s) s))))
    v.heap o (v.ops (Sem.fieldConstName f) (fieldSort s))

/-- A valuation gives a variable its value, a field the heap API's read at the value of its
receiver, and an element of an array no value, as the heap API has no arrays. -/
instance (tc : TyConstrInterp) : LocValuation tc Location (CortexVal tc) where
  val v l cs s :=
    match l with
    | .var x => v.vars x s
    | .field _ f =>
      match cs with
      | [⟨.tcons "$Composite" [], o⟩] => v.readField o f s
      | _ => v.dflt s
    | .elem .. => v.dflt s
    | .stateAt .. => v.dflt s

/-- The compiled stand-in for the state of Cortex expressions: the evaluator it serves never runs,
so the valuation never returns a value (`LocState.stuck`). -/
@[instance_reducible] def LocState.cortexCode :
    LocState Core.CoreLParams Location Unit (Identifier Unit → Option SemValue) where
  ann σ x := (σ x).map (·.sort.toMonoTy)
  defines σ tc e := ∀ x ∈ LocExpr.hfvs e, ∃ v, σ x = some v ∧ v.tc = tc
  Val := CortexVal
  valuation tc _ ops _ := ⟨fun _ s => LocState.stuck tc s, ops, fun s => LocState.stuck tc s⟩

/-- A store of values is a state for Cortex expressions: a variable has the sort of its value as
annotation, a location is defined when the store binds every variable the expression reads, and
the heap when it reads a field, and the valuation reads each variable and the heap from the store. -/
@[implemented_by LocState.cortexCode] noncomputable instance LocState.cortex :
    LocState Core.CoreLParams Location Unit (Identifier Unit → Option SemValue) where
  ann σ x := (σ x).map (·.sort.toMonoTy)
  defines σ tc e := ∀ x ∈ LocExpr.hfvs e, ∃ v, σ x = some v ∧ v.tc = tc
  Val := CortexVal
  valuation tc _ ops σ :=
    ⟨fun x s => ((σ x).bind (·.read tc s)).getD default, ops, fun _ => default⟩

/-- The state of the symbolic evaluator of Cortex expressions: each variable is mapped to an
expression, and the heap is the expression of the variable `$heap`. -/
abbrev CortexEnv := Core.CoreIdent → Option LocExpr

/-- The heap API's read of the field `f` of the object `o` in the heap `h`, as an expression. -/
@[expose] def LocExpr.heapRead (m : Core.ExpressionMetadata) (h o : LocExpr) (f : FieldRef) :
    LocExpr :=
  .app m (.app m (.app m (.op m ⟨"Heap.read", ()⟩ none) h) o)
    (.op m ⟨Sem.fieldConstName f, ()⟩ none)

/-- A variable location is read from the state, a field is the heap API's read of the field of
the object its receiver evaluated to, and an element has no value, as the heap API has no
arrays. -/
instance : LocEnv Core.CoreLParams Location CortexEnv where
  read σ l cs :=
    match l, cs with
    | .var x, _ => σ x
    | .field _ f, [o] => (σ heapIdent).map fun h => LocExpr.heapRead LocExpr.loc h o f
    | _, _ => none

/-- A variable location denotes the value the valuation gives the variable. -/
@[simp] theorem CortexVal.val_var {tc : TyConstrInterp} (v : CortexVal tc) (x : Identifier Unit)
    (cs : List (Σ s : LSort, SortDenote tc s)) (s : LSort) :
    LocValuation.val v (Location.var x) cs s = v.vars x s := rfl

/-- A field location denotes the heap API's read of the field of the object its receiver denotes. -/
theorem CortexVal.val_field {tc : TyConstrInterp} (v : CortexVal tc) (r : LocExpr) (f : FieldRef)
    (o : SortDenote tc refSort) (s : LSort) :
    LocValuation.val v (Location.field r f) [⟨refSort, o⟩] s = v.readField o f s := rfl


/-- Cortex's expression of a Core expression is the embedding of it. -/
theorem LocExpr.ofCore_eq_embedVars (c : Core.CoreExpr) :
    LocExpr.ofCore c = Lambda.LExpr.embedVars (L := Location) c := by
  induction c with
  | const => rfl
  | op => rfl
  | bvar => rfl
  | read => rfl
  | abs _ _ _ e ih => simp [LocExpr.ofCore, Lambda.LExpr.embedVars, ih]
  | quant _ _ _ _ tr e ihtr ihe => simp [LocExpr.ofCore, Lambda.LExpr.embedVars, ihtr, ihe]
  | app _ f e ihf ihe => simp [LocExpr.ofCore, Lambda.LExpr.embedVars, ihf, ihe]
  | ite _ c t e ihc iht ihe => simp [LocExpr.ofCore, Lambda.LExpr.embedVars, ihc, iht, ihe]
  | eq _ a b iha ihb => simp [LocExpr.ofCore, Lambda.LExpr.embedVars, iha, ihb]

/-- The Core expression of the Cortex expression of a Core expression is the expression. -/
theorem LocExpr.toCore?_ofCore (c : Core.CoreExpr) : LocExpr.toCore? (LocExpr.ofCore c) = some c := by
  induction c with
  | const => rfl
  | op => rfl
  | bvar => rfl
  | read => rfl
  | abs _ _ _ e ih => simp [LocExpr.ofCore, LocExpr.toCore?, ih]
  | quant _ _ _ _ tr e ihtr ihe => simp [LocExpr.ofCore, LocExpr.toCore?, ihtr, ihe]
  | app _ f e ihf ihe => simp [LocExpr.ofCore, LocExpr.toCore?, ihf, ihe]
  | ite _ c t e ihc iht ihe => simp [LocExpr.ofCore, LocExpr.toCore?, ihc, iht, ihe]
  | eq _ a b iha ihb => simp [LocExpr.ofCore, LocExpr.toCore?, iha, ihb]

/-- A Cortex expression that is the erasure to variables of a Core expression is the Cortex
expression of it. -/
theorem LocExpr.ofCore_of_toCore? : ∀ (e : LocExpr) (c : Core.CoreExpr),
    LocExpr.toCore? e = some c → LocExpr.ofCore c = e
  | .const _ _, c, h => by simp only [LocExpr.toCore?, Option.some.injEq] at h; subst h; rfl
  | .op _ _ _, c, h => by simp only [LocExpr.toCore?, Option.some.injEq] at h; subst h; rfl
  | .bvar _ _, c, h => by simp only [LocExpr.toCore?, Option.some.injEq] at h; subst h; rfl
  | .read _ (.var _) _, c, h => by simp only [LocExpr.toCore?, Option.some.injEq] at h; subst h; rfl
  | .read _ (.field _ _) _, c, h => by simp [LocExpr.toCore?] at h
  | .read _ (.elem _ _) _, c, h => by simp [LocExpr.toCore?] at h
  | .read _ (.stateAt _ _) _, c, h => by simp [LocExpr.toCore?] at h
  | .abs _ _ _ e, c, h => by
    simp only [LocExpr.toCore?, Option.map_eq_some_iff] at h
    obtain ⟨c', hc', rfl⟩ := h
    simp [LocExpr.ofCore, LocExpr.ofCore_of_toCore? e c' hc']
  | .quant _ _ _ _ tr e, c, h => by
    simp only [LocExpr.toCore?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨tr', htr, e', he, rfl⟩ := h
    simp [LocExpr.ofCore, LocExpr.ofCore_of_toCore? tr tr' htr, LocExpr.ofCore_of_toCore? e e' he]
  | .app _ f e, c, h => by
    simp only [LocExpr.toCore?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨f', hf, e', he, rfl⟩ := h
    simp [LocExpr.ofCore, LocExpr.ofCore_of_toCore? f f' hf, LocExpr.ofCore_of_toCore? e e' he]
  | .ite _ c t e, k, h => by
    simp only [LocExpr.toCore?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨c', hc, t', ht, e', he, rfl⟩ := h
    simp [LocExpr.ofCore, LocExpr.ofCore_of_toCore? c c' hc, LocExpr.ofCore_of_toCore? t t' ht,
      LocExpr.ofCore_of_toCore? e e' he]
  | .eq _ a b, c, h => by
    simp only [LocExpr.toCore?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp [LocExpr.ofCore, LocExpr.ofCore_of_toCore? a a' ha, LocExpr.ofCore_of_toCore? b b' hb]

/-- Rebuilding the location of a variable gives it back. -/
instance : Lambda.LExpr.EmbedsVars Core.CoreLParams.mono Location Unit where
  mapChildren_ofVar _ _ := rfl

/-- The embedding of a Core expression reads no location that is not a variable. -/
theorem LocExpr.hasRead_embedVars (c : Core.CoreExpr) :
    LocExpr.hasRead (Lambda.LExpr.embedVars (L := Location) c) = false := by
  induction c with
  | const => rfl
  | op => rfl
  | bvar => rfl
  | read => rfl
  | abs _ _ _ e ih => simpa [Lambda.LExpr.embedVars, LocExpr.hasRead] using ih
  | quant _ _ _ _ tr e ihtr ihe => simp [Lambda.LExpr.embedVars, LocExpr.hasRead, ihtr, ihe]
  | app _ f e ihf ihe => simp [Lambda.LExpr.embedVars, LocExpr.hasRead, ihf, ihe]
  | ite _ c t e ihc iht ihe => simp [Lambda.LExpr.embedVars, LocExpr.hasRead, ihc, iht, ihe]
  | eq _ a b iha ihb => simp [Lambda.LExpr.embedVars, LocExpr.hasRead, iha, ihb]

/-- The embedding of a Core expression reads the variables the expression reads. -/
theorem LocExpr.hfvs_embedVars (c : Core.CoreExpr) :
    LocExpr.hfvs (Lambda.LExpr.embedVars (L := Location) c) =
      Lambda.LExpr.LExpr.getVars (T := Core.CoreLParams.mono) (I := Unit) c :=
  (LocExpr.hfvs_eq_fvs_of_not_hasRead _ _ (LocExpr.hasRead_embedVars c)).trans
    (Lambda.LExpr.getVars_embedVars (T := Core.CoreLParams) c)

/-- **Cortex evaluates the expressions that read only variables as Core does.** -/
theorem LocExpr.denoteEval_ofCore (M : Lambda.ModeledFactory Core.CoreLParams)
    (σ : Identifier Unit → Option SemValue) (c : Core.CoreExpr) :
    Lambda.LExpr.denoteEval (L := Location) M σ (LocExpr.ofCore c) =
      Lambda.LExpr.denoteEval M σ c := by
  rw [LocExpr.ofCore_eq_embedVars]
  exact Lambda.LExpr.denoteEval_embedVars (T := Core.CoreLParams) (L := Location) (I := Unit)
    M σ σ rfl
    (fun e => by
      change (∀ x ∈ LocExpr.hfvs (Lambda.LExpr.embedVars (L := Location) e),
          ∃ v, σ x = some v ∧ v.tc = M.model.tcInterp) ↔
        ∀ x ∈ Lambda.LExpr.LExpr.getVars (T := Core.CoreLParams.mono) (I := Unit) e,
          ∃ v, σ x = some v ∧ v.tc = M.model.tcInterp
      rw [LocExpr.hfvs_embedVars])
    (fun x s => rfl) c

end

end Cortex
