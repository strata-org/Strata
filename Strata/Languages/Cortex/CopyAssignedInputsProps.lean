/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.CopyAssignedInputs
public import Strata.Languages.Cortex.TypedRunProps
public import Strata.Languages.Cortex.SemanticsProps
import all Strata.Languages.Cortex.CopyAssignedInputs
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Module
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import Strata.Languages.Cortex.OldLoc
import Strata.DL.Lambda.LExprWFProps
import Strata.Util.ExceptProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalSubst
import all Strata.DL.Lambda.LExprWF
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String

/-! # Properties of `CopyAssignedInputs`

Facts about the renaming of the pass and about the bodies it builds, used by the proof that it
over-approximates its input (`CopyAssignedInputsCorrect.lean`).

## Key theorems

- `eval_renameExpr`: a renamed expression has, in a store that holds the copies, the value of
  the original expression.
- `blockCmds_ordered`, `chk_renameCmd`: in a context without constrained types, a block runs its
  commands, a cast as an assignment, and the renaming commutes with that.
- `withCopies_lookup`, `withCopies_entryA`, `withCopies_entryB`: the blocks of a body with the
  copies.
- `run_ordered_rel₂`: the procedures of the output are the input's, each lowered.
-/

namespace Cortex.CopyAssignedInputs

open Imperative Lambda Cortex.Sem

public section

/-! ## Names -/

/-- The copy of a name has the prefix of the copies. -/
theorem copyName_isCopy (x : Core.Expression.Ident) : copyPrefix.isPrefixOf (copyName x).name := by
  unfold String.isPrefixOf
  rw [String.startsWith_string_iff]
  simp [copyName, String.toList_append]

/-- `copyName` is injective. -/
theorem copyName_inj {x y : Core.Expression.Ident} (h : copyName x = copyName y) : x = y := by
  cases x; cases y
  simp only [copyName, Identifier.mk.injEq, String.append_right_inj, and_true] at h
  simp [h]

/-- A name without the prefix of the copies is no copy. -/
theorem ne_copyName {x y : Core.Expression.Ident} (h : copyPrefix.isPrefixOf y.name = false) :
    y ≠ copyName x := fun he => by rw [he, copyName_isCopy] at h; cases h

/-! ## The renaming with no names -/

mutual
/-- Renaming no name leaves an expression at any stamp unchanged. -/
theorem renameExpr_nil : ∀ (e : Expr) (s : StateLabel := .current), renameExpr [] e s = e
  | .const _ _, _ | .op _ _ _, _ | .bvar _ _, _ => by simp [renameExpr]
  | .read m l ty, s => by simp only [renameExpr]; exact renameRead_nil m ty l s
  | .abs _ _ _ e, s => by simp [renameExpr, renameExpr_nil e s]
  | .quant _ _ _ _ tr e, s => by simp [renameExpr, renameExpr_nil tr s, renameExpr_nil e s]
  | .app _ f e, s => by simp [renameExpr, renameExpr_nil f s, renameExpr_nil e s]
  | .ite _ c t e, s => by
    simp [renameExpr, renameExpr_nil c s, renameExpr_nil t s, renameExpr_nil e s]
  | .eq _ a b, s => by simp [renameExpr, renameExpr_nil a s, renameExpr_nil b s]
/-- Renaming no name leaves a read at any stamp unchanged. -/
private theorem renameRead_nil (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ (l : Location) (s : StateLabel := .current), renameRead [] m ty l s = .read m l ty
  | .var _, s => by cases s <;> simp [renameRead]
  | .field r _, s => by simp [renameRead, renameExpr_nil r s]
  | .elem a i, s => by simp [renameRead, renameExpr_nil a s, renameExpr_nil i s]
  | .stateAt e t, _ => by simp [renameRead, renameExpr_nil e t]
end

theorem renameVar_nil (x : Core.Expression.Ident) : renameVar [] x = x := by
  simp [renameVar]

/-- Renaming no name leaves a command unchanged. -/
theorem renameCmd_nil (c : IRCmd) : renameCmd [] c = c := by
  have hm : ∀ e : ExprOrNondet CortexExpression, mapExprOrNondet (fun a => a) e = e := by
    intro e; cases e <;> simp [mapExprOrNondet]
  have hl : ∀ l : List Core.Expression.Ident, l.map (renameVar []) = l := by
    intro l; rw [show renameVar [] = id from funext renameVar_nil, List.map_id]
  cases c with
  | cmd c =>
    have hloc : ∀ l, renameLoc [] l = l := fun l => by
      cases l <;> simp [renameLoc, renameVar_nil, renameExpr_nil]
    cases c <;> simp [renameCmd, renameBaseCmd, renameVar_nil, renameExpr_nil, hm, hloc]
  | new x t is md => simp [renameCmd, renameVar_nil, renameExpr_nil]
  | _ => simp only [renameCmd, renameVar_nil, renameExpr_nil, hl, List.map_id']

/-- Renaming no name leaves a transfer unchanged. -/
theorem renameTransfer_nil (tr : TransferCmd Label CortexExpression) :
    renameTransfer [] tr = tr := by
  cases tr <;> simp [renameTransfer, renameExpr_nil]

/-! ## Evaluation of a renamed expression -/

/-- The name that the erasure of the renaming of `xs` reads where the erasure reads `x`, if the
renaming changes it: the copy of a name in `xs`, and, for the name at a snapshot label `l` of a
name `y` in `xs` (`labelOf?`), the name at `l` of the copy of `y`. -/
@[expose] def renamed? (xs : List String) (x : Core.Expression.Ident) :
    Option Core.Expression.Ident :=
  if xs.contains x.name then some (copyName x) else
    match labelOf? x with
    | some (l, y) => if xs.contains y.name then some (labelIdent l (copyName y)) else none
    | none => none

/-- The renaming of `xs` as a substitution of the erasure (`renamed?`). -/
@[expose] def renameLook (xs : List String) (x : Core.Expression.Ident) : Option CExpr :=
  (renamed? xs x).map fun y => .read Core.coreLoc y none

/-- The names `xs` contain neither the heap variable nor an `old` name (`oldIdent`): the names
that the erasure of a read of a field, an element or a time binder reads. -/
@[expose] def NamesKept (xs : List String) : Prop :=
  heapIdent.name ∉ xs ∧ ∀ y, (oldIdent y).name ∉ xs

/-- A name without the prefix `old ` is no `old` name. -/
theorem ne_oldIdent {s : String} (h : Core.CoreIdent.oldStr.isPrefixOf s = false)
    (y : Core.CoreIdent) : s ≠ (oldIdent y).name := by
  rintro rfl
  refine absurd ?_ (Bool.eq_false_iff.1 h)
  unfold String.isPrefixOf
  rw [String.startsWith_string_iff]
  exact ⟨y.name.toList, by simp [oldIdent, Core.CoreIdent.mkOld, String.toList_append]⟩

/-- An `old` name has no prefix of the copies. -/
theorem copyPrefix_oldIdent (y : Core.CoreIdent) :
    copyPrefix.isPrefixOf (oldIdent y).name = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  unfold String.isPrefixOf at h
  rw [String.startsWith_string_iff] at h
  simp [copyPrefix, oldIdent, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr,
    String.toList_append] at h

/-- The name `x` is one at which the store of an annotation (`Stamps.bind`) reads another state
than its renaming does: it has the prefix `@` of the names at a snapshot label (`labelIdent`), or
it is the `old` name of a name with the prefix `@` or of a copy. -/
@[expose] def IsStampName (x : Core.Expression.Ident) : Bool :=
  "@".isPrefixOf x.name || "old @".isPrefixOf x.name || "old $copy$".isPrefixOf x.name

/-- A string has the prefix `p` exactly when its characters start with those of `p`. -/
theorem isPrefixOf_iff {p s : String} : p.isPrefixOf s = true ↔ p.toList <+: s.toList := by
  unfold String.isPrefixOf
  rw [String.startsWith_string_iff]

/-- A name that is no `IsStampName` is no name at a snapshot label. -/
theorem not_labelIdent {x : Core.Expression.Ident} (h : IsStampName x = false) :
    ¬ ∃ l w, x = labelIdent l w := by
  rintro ⟨l, w, rfl⟩
  simp only [IsStampName, Bool.or_eq_false_iff] at h
  refine absurd (isPrefixOf_iff.2 ?_) (Bool.eq_false_iff.1 h.1.2)
  simp [labelIdent, oldIdent, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr, String.toList_append]

/-- A name that is no `IsStampName` is the `old` name only of a name without the prefix of the
copies. -/
theorem copyPrefix_of_oldIdent {x z : Core.Expression.Ident} (h : IsStampName x = false)
    (hx : x = oldIdent z) : copyPrefix.isPrefixOf z.name = false := by
  subst hx
  simp only [IsStampName, Bool.or_eq_false_iff] at h
  refine Bool.eq_false_iff.2 fun hz => absurd (isPrefixOf_iff.2 ?_) (Bool.eq_false_iff.1 h.2)
  obtain ⟨t, ht⟩ := isPrefixOf_iff.1 hz
  simp only [oldIdent, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr, String.toList_append, ← ht]
  simp [copyPrefix]

/-- The `old` name of a name that is no `IsStampName` is no name at a snapshot label. -/
theorem oldIdent_ne_labelIdent {y : Core.Expression.Ident} (h : IsStampName y = false)
    (l : String) (w : Core.Expression.Ident) : oldIdent y ≠ labelIdent l w := by
  intro he
  simp only [IsStampName, Bool.or_eq_false_iff] at h
  refine absurd (isPrefixOf_iff.2 ?_) (Bool.eq_false_iff.1 h.1.1)
  simp only [labelIdent, oldIdent, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr] at he
  have hn := congrArg (fun i : Core.Expression.Ident => i.name.toList) he
  simp [String.toList_append] at hn
  simp [hn]

/-- The heap variable is no `IsStampName`. -/
theorem isStampName_heap : IsStampName heapIdent = false := by
  simp only [IsStampName, Bool.or_eq_false_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> refine Bool.eq_false_iff.2 fun h => ?_ <;>
    simpa [heapIdent] using isPrefixOf_iff.1 h

/-- A copy is no `old` name. -/
theorem copyName_ne_oldIdent (x z : Core.Expression.Ident) : copyName x ≠ oldIdent z :=
  ne_oldIdent (Bool.eq_false_iff.2 fun h => by
    have hp := isPrefixOf_iff.1 h
    simp [copyName, copyPrefix, Core.CoreIdent.oldStr, String.toList_append] at hp) z |>
    fun hn he => hn (congrArg (·.name) he)

/-- The heap variable is no `old` name. -/
theorem heapIdent_ne_oldIdent (z : Core.Expression.Ident) : heapIdent ≠ oldIdent z :=
  fun he => ne_oldIdent (s := heapIdent.name) (Bool.eq_false_iff.2 fun h => by
    have hp := isPrefixOf_iff.1 h
    simp [heapIdent, Core.CoreIdent.oldStr] at hp) z (congrArg (·.name) he)

/-- The renaming of a name that is no name at a snapshot label: its copy for a name in `xs`, and
none otherwise. -/
theorem renamed?_of_not_label {xs : List String} {x : Core.Expression.Ident}
    (h : ¬ ∃ l w, x = labelIdent l w) :
    renamed? xs x = if x.name ∈ xs then some (copyName x) else none := by
  have hl : labelOf? x = none :=
    Option.eq_none_iff_forall_ne_some.2 fun ⟨l, w⟩ he => h ⟨l, w, labelOf?_sound he⟩
  by_cases hx : x.name ∈ xs <;> simp [renamed?, hl, hx]

/-- The renaming of the name at a snapshot label `l` without `$` of `y`, for names `xs` without
the `old` names: the name at `l` of the copy of `y` for a `y` in `xs`, and none otherwise. -/
theorem renamed?_labelIdent {xs : List String} (hh : NamesKept xs) {l : String}
    (hl : '$' ∉ l.toList) (y : Core.Expression.Ident) :
    renamed? xs (labelIdent l y) =
      if y.name ∈ xs then some (labelIdent l (copyName y)) else none := by
  have hn : (labelIdent l y).name ∉ xs := hh.2 _
  by_cases hy : y.name ∈ xs <;> simp [renamed?, hn, labelOf?_labelIdent hl, hy]

/-- The `old` name of a name that is no `IsStampName` is not renamed, for names `xs` without the
`old` names. -/
theorem renamed?_oldIdent {xs : List String} (hh : NamesKept xs) {y : Core.Expression.Ident}
    (hy : IsStampName y = false) : renamed? xs (oldIdent y) = none := by
  rw [renamed?_of_not_label fun ⟨l, w, he⟩ => oldIdent_ne_labelIdent hy l w he]
  simp [hh.2 y]

/-- The variable a read at a stamp names, renamed, is the variable at the stamp of the renamed
variable, for a variable `y` that is no `IsStampName` at a stamp whose snapshot label has no `$`,
for names `xs` without the heap variable and the `old` names; the variable at `entry` is kept. -/
theorem renamed?_stamp {xs : List String} (hh : NamesKept xs) {t : StateLabel}
    (ht : ∀ l, t = .custom l → '$' ∉ l.toList) {y : Core.Expression.Ident}
    (hy : IsStampName y = false) :
    (renamed? xs (t.ident y)).getD (t.ident y) =
      if t = .entry then t.ident y else t.ident (renameVar xs y) := by
  cases t with
  | entry => simp [StateLabel.ident, renamed?_oldIdent hh hy]
  | current =>
    rw [StateLabel.ident_current, renamed?_of_not_label (not_labelIdent hy)]
    by_cases hx : y.name ∈ xs <;> simp [renameVar, hx]
  | custom l =>
    rw [StateLabel.ident, renamed?_labelIdent hh (ht l rfl)]
    by_cases hx : y.name ∈ xs <;> simp [renameVar, hx, StateLabel.ident]

/-- The heap at a stamp whose snapshot label has no `$` is not renamed, by names without the heap
variable and the `old` names (`NamesKept`). -/
private theorem renameLook_heap {xs : List String} (hh : NamesKept xs) {s : StateLabel}
    (hs : ∀ l, s = .custom l → '$' ∉ l.toList) : renameLook xs (s.ident heapIdent) = none := by
  have hr : renamed? xs (s.ident heapIdent) = none := by
    cases s with
    | entry => exact renamed?_oldIdent hh isStampName_heap
    | current => simp [renamed?_of_not_label (not_labelIdent isStampName_heap), hh.1]
    | custom l => simp [StateLabel.ident, renamed?_labelIdent hh (hs l rfl), hh.1]
  simp [renameLook, hr]

/-- A substitution of free variables maps the guard of a quantifier body through its parts. -/
private theorem substFvarsBy_guardObj (Γ : UnorderedProgram) (ty : Option LMonoTy)
    (k : QuantifierKind) (look : Core.Expression.Ident → Option CExpr) (h o b : CExpr) :
    (guardObj Γ ty k h o b).substFvarsBy look =
      guardObj Γ ty k (h.substFvarsBy look) (o.substFvarsBy look) (b.substFvarsBy look) :=
  guardObj_map (·.substFvarsBy look) (by simp)
    (by simp) (by simp) (by simp)
    (by simp) Γ ty k h o b

mutual
/-- The erasure at a stamp of an expression renamed at that stamp is the renamed erasure, for
names `xs` without the heap variable and the `old` names (`NamesKept`), the names that the
erasure of a read of a field, an element or a variable at a stamp other than `current` reads, and
an expression whose snapshot labels have no `$` (`labelsClean`), at a stamp whose label has no
`$`, and whose variables are no `IsStampName`. The program has no state-reading function. -/
theorem lower_renameExpr (Γ : UnorderedProgram)
    (hS : Γ.stateFunctions = []) {xs : List String}
    (hh : NamesKept xs) : ∀ (e : Expr) (s : StateLabel), labelsClean e = true →
    (∀ l, s = .custom l → '$' ∉ l.toList) → (∀ y ∈ LocExpr.fvs e, IsStampName y = false) →
    LocExpr.lower Γ (renameExpr xs e s) s = (LocExpr.lower Γ e s).substFvarsBy (renameLook xs)
  | .const _ _, _, _, _, _ | .op _ _ _, _, _, _, _ | .bvar _ _, _, _, _, _ => by
    simp [UnorderedProgram.findStateFunc?_eq_none hS, renameExpr, LocExpr.lower]
  | .read m l ty, s, hl, hs, hn => lower_renameRead Γ hS hh m ty l s hl hs hn
  | .abs _ _ _ e, s, hl, hs, hn => by
    simp [renameExpr, LocExpr.lower, lower_renameExpr Γ hS hh e s hl hs fun y hy => hn y (by
      simpa using hy)]
  | .quant _ k _ ty a b, s, hl, hs, hn => by
    simp only [labelsClean, Bool.and_eq_true] at hl
    have hr : (LExpr.read Core.coreLoc (s.ident heapIdent) none : CExpr).substFvarsBy
        (renameLook xs) = .read Core.coreLoc (s.ident heapIdent) none := by
      simp [renameLook_heap hh hs]
    cases hq : quantRange Γ ty s with
    | none =>
      simp [renameExpr, LocExpr.lower, substFvarsBy_guardObj, hr, guardRange, hq,
        lower_renameExpr Γ hS hh a s hl.1 hs fun y hy => hn y (by simp [hy]),
        lower_renameExpr Γ hS hh b s hl.2 hs fun y hy => hn y (by simp [hy])]
    | some g =>
      have hg : g.substFvarsBy (renameLook xs) = g := substFvarsBy_of_none _ g fun x xty hx => by
        rw [quantRange_freeVars hq hx]; exact renameLook_heap hh hs
      cases k <;>
      simp [renameExpr, LocExpr.lower, substFvarsBy_guardObj, hr, guardRange, hq, hg, guardQ,
        boolOpT, lower_renameExpr Γ hS hh a s hl.1 hs fun y hy => hn y (by simp [hy]),
        lower_renameExpr Γ hS hh b s hl.2 hs fun y hy => hn y (by simp [hy])]
  | .app _ a b, s, hl, hs, hn | .eq _ a b, s, hl, hs, hn => by
    simp only [labelsClean, Bool.and_eq_true] at hl
    simp [renameExpr, LocExpr.lower,
      lower_renameExpr Γ hS hh a s hl.1 hs fun y hy => hn y (by simp [hy]),
      lower_renameExpr Γ hS hh b s hl.2 hs fun y hy => hn y (by simp [hy])]
  | .ite _ c a b, s, hl, hs, hn => by
    simp only [labelsClean, Bool.and_eq_true] at hl
    simp [renameExpr, LocExpr.lower,
      lower_renameExpr Γ hS hh c s hl.1.1 hs fun y hy => hn y (by simp [hy]),
      lower_renameExpr Γ hS hh a s hl.1.2 hs fun y hy => hn y (by simp [hy]),
      lower_renameExpr Γ hS hh b s hl.2 hs fun y hy => hn y (by simp [hy])]
/-- The erasure at a stamp of a read renamed at that stamp is the renamed erasure. The program has
no state-reading function. -/
theorem lower_renameRead (Γ : UnorderedProgram)
    (hS : Γ.stateFunctions = []) {xs : List String}
    (hh : NamesKept xs) (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ (l : Location) (s : StateLabel), labelsCleanLoc l = true →
      (∀ l, s = .custom l → '$' ∉ l.toList) →
      (∀ y ∈ LocExpr.fvs (.read m l ty), IsStampName y = false) →
      LocExpr.lower Γ (renameRead xs m ty l s) s =
        (LocExpr.lower Γ (.read m l ty) s).substFvarsBy (renameLook xs)
  | .var x, .current, _, _, hn => by
    have hx := renamed?_of_not_label (xs := xs)
      (not_labelIdent (hn x (by simp [LocShape.vars, Location.selfVars])))
    by_cases hc : x.name ∈ xs <;>
      simp [renameRead, renameLook, hx, hc, LocExpr.lower, Location.lower, LExpr.replaceMetadata1]
  | .var x, .entry, _, _, hn => by
    simp [renameRead, renameLook, renamed?_oldIdent hh (hn x (by simp [LocShape.vars,
      Location.selfVars])), LocExpr.lower, Location.lower, StateLabel.ident]
  | .var x, .custom l, _, hs, _ => by
    by_cases hc : x.name ∈ xs <;>
      simp [renameRead, renameLook, renamed?_labelIdent hh (hs l rfl), hc, LocExpr.lower,
        Location.lower, StateLabel.ident, LExpr.replaceMetadata1]
  | .field r f, s, hl, hs, hn => by
    have ih := lower_renameExpr Γ hS hh r s hl hs fun y hy =>
      hn y ((LocExpr.fvs_read_field m r f ty).symm ▸ hy)
    have hl := renameLook_heap hh hs
    simp only [renameRead, LocExpr.lower]
    cases hf : Γ.findField? f
    · simp [Location.lower, hf, ih, unsupportedRead, unsupportedTerm, hl]
    · simp only [Location.lower, hf, readT, apiCall, LExpr.mkApp, List.foldr_cons,
        List.foldr_nil, ih, fieldConst, LExpr.substFvarsBy_app, LExpr.substFvarsBy_op,
        LExpr.substFvarsBy_read, LocShape.toVar?, hl]
  | .elem a i, s, hl, hs, hn => by
    simp only [labelsCleanLoc, Bool.and_eq_true] at hl
    have iha := lower_renameExpr Γ hS hh a s hl.1 hs fun y hy => hn y (by simp [hy])
    have ihi := lower_renameExpr Γ hS hh i s hl.2 hs fun y hy => hn y (by simp [hy])
    have hl := renameLook_heap hh hs
    simp only [renameRead, LocExpr.lower]
    cases ty <;> simp [Location.lower, iha, ihi, unsupportedRead, unsupportedTerm, elemAtT,
      selectT, readT, apiCall, LExpr.mkApp, LocShape.toVar?, elemsField, hl]
  | .stateAt e t, _, hl, _, hn => by
    have ht : labelsClean e = true ∧ ∀ l, t = .custom l → '$' ∉ l.toList := by
      cases t <;> simp_all [labelsCleanLoc]
    simpa [renameRead, LocExpr.lower, Location.lower] using
      lower_renameExpr Γ hS hh e t ht.1 ht.2 fun y hy =>
        hn y ((LocExpr.fvs_read_stateAt m e t ty).symm ▸ hy)
end

/-- The erasure of a renamed expression is the renamed erasure, for names `xs` without the heap
variable and the `old` names (`NamesKept`), and an expression whose snapshot labels have no `$`
(`labelsClean`) and whose variables are no `IsStampName`. The program has no state-reading
function. -/
theorem eraseExpr_renameExpr (Γ : UnorderedProgram)
    (hS : Γ.stateFunctions = []) {xs : List String}
    (hh : NamesKept xs) {e : Expr} (hl : labelsClean e = true)
    (hn : ∀ y ∈ LocExpr.fvs e, IsStampName y = false) :
    eraseExpr Γ (renameExpr xs e) = (eraseExpr Γ e).substFvarsBy (renameLook xs) :=
  lower_renameExpr Γ hS hh e .current hl nofun hn

/-- The free variables of an erased expression are those its erasure reads (`LocExpr.hfvs`):
those of the expression, the heap variable for a read of a field or an element, and the variables
a call of a state-reading function reads (`UnorderedProgram.sfReads`). -/
theorem getFvars_eraseExpr (Γ : UnorderedProgram) (e : Expr) (x : Core.Expression.Ident) :
    x ∈ HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ e) ↔
      x ∈ LocExpr.hfvs e .current Γ.sfReads := by
  simp only [HasFvars.getFvars]
  rw [getVars_eq_freeVars_idents]
  constructor
  · intro hx
    obtain ⟨⟨y, t⟩, hy, rfl⟩ := List.mem_map.1 hx
    exact HeapExplicit.LocExpr.freeVars_lower Γ e y t hy
  · intro hx
    obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ e x hx
    exact List.mem_map.2 ⟨_, ht, rfl⟩

/-- A name the calls of operators and the binders of a program without state-reading functions
read is the heap variable. -/
theorem mem_sfReads_nil {Γ : UnorderedProgram} (hS : Γ.stateFunctions = []) {n : ReadKey}
    {x : Core.CoreIdent} (h : x ∈ Γ.sfReads n) : x = heapIdent := by
  cases n with
  | op n => simp [UnorderedProgram.sfReads_op_eq_nil hS] at h
  | binder ty => exact UnorderedProgram.sfReads_binder_mem h

/-- What the erasure of an expression reads in a program without state-reading functions is what
it reads without the program's read sets, or the heap variable at a stamp, which the guards of
quantifiers over objects read. -/
theorem hfvs_sfReads_nil {Γ : UnorderedProgram} (hS : Γ.stateFunctions = []) {e : Expr}
    {s : StateLabel} {x : Core.CoreIdent} (h : x ∈ LocExpr.hfvs e s Γ.sfReads) :
    x ∈ LocExpr.hfvs e s ∨ ∃ t : StateLabel, x = t.ident heapIdent := by
  rcases LocExpr.hfvs_rd_sub _ e s x h with h | ⟨n, t, y, hy, rfl⟩
  · exact .inl h
  · exact .inr ⟨t, by rw [mem_sfReads_nil hS hy]⟩

/-- `LocExpr.hfvs_sub_or_old` with the read sets of a program without state-reading functions. -/
theorem hfvs_sfReads_sub_or_old {Γ : UnorderedProgram} (hS : Γ.stateFunctions = []) {e : Expr}
    {s : StateLabel} {x : Core.CoreIdent} (h : x ∈ LocExpr.hfvs e s Γ.sfReads) :
    x ∈ LocExpr.fvs e ∨ StateName x :=
  (hfvs_sfReads_nil hS h).elim (LocExpr.hfvs_sub_or_old e s x) fun ⟨t, he⟩ =>
    .inr (he ▸ StateName.heap t)

/-- `LocExpr.hfvs_sub` with the read sets of a program without state-reading functions. -/
theorem hfvs_sfReads_sub {Γ : UnorderedProgram} (hS : Γ.stateFunctions = []) {e : Expr}
    {x : Core.CoreIdent} (hp : e.timePure = true) (h : x ∈ LocExpr.hfvs e .current Γ.sfReads) :
    x ∈ LocExpr.fvs e ∨ x = heapIdent := by
  rcases LocExpr.hfvs_rd_sub_pure _ e x hp h with h | ⟨n, hy⟩
  · exact LocExpr.hfvs_sub e x hp h
  · exact .inr (mem_sfReads_nil hS hy)

/-- A store `σ'` holds the copies of the names `xs` of the store `σ`: every name without the
prefix of the copies that is not in `xs` has its value in `σ`, and the copy of a name in `xs`
has that name's value in `σ`. -/
@[expose] def Holds (xs : List String) (σ σ' : Store) : Prop :=
  (∀ y, copyPrefix.isPrefixOf y.name = false → y.name ∉ xs → σ' y = σ y) ∧
    ∀ x : Core.Expression.Ident, x.name ∈ xs → σ' (copyName x) = σ x

/-- **A renamed expression evaluates as the original**, in stores where the renaming of each name
the erasure reads (`LocExpr.hfvs`, `renamed?`) has the name's value, for names `xs` without the
heap variable and the `old` names, and an expression whose snapshot labels have no `$`
(`labelsClean`) and whose variables are no `IsStampName`. The program has no state-reading
function. -/
theorem eval_renameExpr_on {Γ : UnorderedProgram} (hS : Γ.stateFunctions = []) {f : Fac}
    {xs : List String} {σ σ' : Store}
    (hh : NamesKept xs) {e : Expr} (hl : labelsClean e = true)
    (hn : ∀ y ∈ LocExpr.fvs e, IsStampName y = false)
    (hσ : ∀ x ∈ LocExpr.hfvs e .current Γ.sfReads, σ' ((renamed? xs x).getD x) = σ x) :
    Core.Expression.eval f σ' (eraseExpr Γ (renameExpr xs e)) =
      Core.Expression.eval f σ (eraseExpr Γ e) := by
  rw [eraseExpr_renameExpr Γ hS hh hl hn]
  have hs : ∀ x ty, (x, ty) ∈ (eraseExpr Γ e).freeVars → _ := fun x ty hx =>
    hσ x (HeapExplicit.LocExpr.freeVars_lower Γ e x ty hx)
  by_cases hd : ∀ x ty y, (x, ty) ∈ (eraseExpr Γ e).freeVars → renamed? xs x = some y →
      ∃ v, σ x = some v ∧ v.tc = f.model.tcInterp
  · refine LExpr.denoteEval_substFvarsBy_of_denoteEval _ _ (fun x ty r hx hl => ?_)
      (fun x ty hx hl => ?_)
    · simp only [renameLook, Option.map_eq_some_iff] at hl
      obtain ⟨y, hy, rfl⟩ := hl
      obtain ⟨v, hv, htc⟩ := hd x ty y hx hy
      refine ⟨by simp [hv], ?_⟩
      have h := hs x ty hx
      rw [hy, Option.getD_some] at h
      rw [hv]
      exact LExpr.denoteEval_fvar (h.trans hv) htc
    · simp only [renameLook, Option.map_eq_none_iff] at hl
      have h := hs x ty hx
      rwa [hl, Option.getD_none] at h
  · simp only [Classical.not_forall, not_exists, not_and] at hd
    obtain ⟨x, ty, y, hx, hy, hn⟩ := hd
    have hxy := hs x ty hx
    rw [hy, Option.getD_some] at hxy
    have hnone : ∀ (σ₁ : Store) (z : Core.Expression.Ident) (e₁ : CExpr), σ₁ z = σ x →
        z ∈ LExpr.LExpr.getVars e₁ → Core.Expression.eval f σ₁ e₁ = none := by
      intro σ₁ z e₁ hx₁ hm
      refine Option.eq_none_iff_forall_ne_some.2 fun w hw => ?_
      obtain ⟨u, hu, htc⟩ := LExpr.denoteEval_defines hw z hm
      exact hn u (hx₁ ▸ hu) htc
    rw [hnone σ x _ rfl (by rw [getVars_eq_freeVars_idents]; exact List.mem_map.2 ⟨_, hx, rfl⟩)]
    refine hnone σ' y _ hxy ?_
    rw [getVars_eq_freeVars_idents]
    refine List.mem_map.2 ⟨(y, none), ?_, rfl⟩
    refine (LExpr.mem_freeVars_substFvarsBy_of hx).2 (.read Core.coreLoc y none) ?_ _ ?_
    · simp [renameLook, hy]
    · simp

/-- **A renamed expression evaluates as the original.** In a store that holds the copies of the
names `xs` (`Holds`), without the heap variable, an expression whose free variables have no prefix
of the copies and are no `IsStampName`, whose snapshot labels have no `$` (`labelsClean`) and whose
erasure reads no name at a snapshot label, renamed, has the value the original has. The program
has no state-reading function. -/
theorem eval_renameExpr {Γ : UnorderedProgram}
    (hS : Γ.stateFunctions = []) {f : Fac} {xs : List String} {σ σ' : Store}
    (hσ : Holds xs σ σ') (hh : NamesKept xs) {e : Expr}
    (he : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e,
      copyPrefix.isPrefixOf x.name = false)
    (hsn : labelsClean e = true ∧
      ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, IsStampName x = false)
    (hno : ∀ x ∈ LocExpr.hfvs e .current Γ.sfReads, ¬ ∃ l w, x = labelIdent l w) :
    Core.Expression.eval f σ' (eraseExpr Γ (renameExpr xs e)) =
      Core.Expression.eval f σ (eraseExpr Γ e) := by
  refine eval_renameExpr_on hS hh hsn.1 hsn.2 fun x hx => ?_
  have hc : copyPrefix.isPrefixOf x.name = false := by
    rcases hfvs_sfReads_sub_or_old hS hx with h | rfl | ⟨t, y, ht, rfl⟩
    · exact he x h
    · exact Bool.eq_false_iff.2 fun h => by simpa [copyPrefix, heapIdent] using isPrefixOf_iff.1 h
    · exact (StateLabel.ident_eq_oldIdent ht y).elim fun z hz => hz ▸ copyPrefix_oldIdent z
  rw [renamed?_of_not_label (hno x hx)]
  by_cases hx' : x.name ∈ xs
  · simpa [hx'] using hσ.2 x hx'
  · simpa [hx'] using hσ.1 x hc hx'

/-- A name the erasure of an expression without a time binder reads is no name at a snapshot
label, for an expression whose variables are no `IsStampName`. -/
theorem hfvs_not_label_of_timePure {Γ : UnorderedProgram} (hS : Γ.stateFunctions = [])
    {e : Expr} (hp : e.timePure = true)
    (hsn : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, IsStampName x = false) :
    ∀ x ∈ LocExpr.hfvs e .current Γ.sfReads, ¬ ∃ l w, x = labelIdent l w := fun x hx => by
  rcases hfvs_sfReads_sub hS hp hx with h | rfl
  · exact not_labelIdent (hsn x h)
  · exact not_labelIdent isStampName_heap

mutual
/-- An expression without a time binder has no snapshot label with `$` (`labelsClean`). -/
theorem labelsClean_of_timePure : ∀ e : Expr, e.timePure = true → labelsClean e = true
  | .const _ _, _ | .op _ _ _, _ | .bvar _ _, _ => rfl
  | .read _ l _, h => labelsCleanLoc_of_timePure l h
  | .abs _ _ _ e, h => labelsClean_of_timePure e h
  | .quant _ _ _ _ a b, h | .app _ a b, h | .eq _ a b, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    simp only [labelsClean, labelsClean_of_timePure a h.1, labelsClean_of_timePure b h.2,
      Bool.and_self]
  | .ite _ c a b, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    simp only [labelsClean, labelsClean_of_timePure c h.1.1, labelsClean_of_timePure a h.1.2,
      labelsClean_of_timePure b h.2, Bool.and_self]
/-- A location without a time binder has no snapshot label with `$` (`labelsCleanLoc`). -/
theorem labelsCleanLoc_of_timePure : ∀ l : Location, l.timePure = true → labelsCleanLoc l = true
  | .var _, _ => rfl
  | .field r _, h => labelsClean_of_timePure r h
  | .elem a i, h => by
    simp only [Location.timePure, Bool.and_eq_true] at h
    simp only [labelsCleanLoc, labelsClean_of_timePure a h.1, labelsClean_of_timePure i h.2,
      Bool.and_self]
  | .stateAt _ _, h => by simp [Location.timePure] at h
end

/-- **A renamed expression without a time binder evaluates as the original.** In a store that
holds the copies of the names `xs` (`Holds`), without the heap variable and the `old` names, an
expression without a time binder whose free variables have no prefix of the copies and are no
`IsStampName`, renamed, has the value the original has. The program has no state-reading
function. -/
theorem eval_renameExpr_pure {Γ : UnorderedProgram}
    (hS : Γ.stateFunctions = []) {f : Fac} {xs : List String} {σ σ' : Store}
    (hσ : Holds xs σ σ') (hh : NamesKept xs) {e : Expr}
    (he : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e,
      copyPrefix.isPrefixOf x.name = false) (hp : e.timePure = true)
    (hsn : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, IsStampName x = false) :
    Core.Expression.eval f σ' (eraseExpr Γ (renameExpr xs e)) =
      Core.Expression.eval f σ (eraseExpr Γ e) :=
  eval_renameExpr hS hσ hh he ⟨labelsClean_of_timePure e hp, hsn⟩
    (hfvs_not_label_of_timePure hS hp hsn)

mutual
/-- Renaming keeps an expression time-pure exactly when it is (`LocExpr.timePure`). -/
theorem timePure_renameExpr (xs : List String) : ∀ (e : Expr) (s : StateLabel := .current),
    (renameExpr xs e s).timePure = e.timePure
  | .const _ _, _ | .op _ _ _, _ | .bvar _ _, _ => rfl
  | .read m l ty, s => timePure_renameRead xs m ty l s
  | .abs _ _ _ e, s => by simp [renameExpr, LocExpr.timePure, timePure_renameExpr xs e s]
  | .quant _ _ _ _ tr e, s => by
    simp [renameExpr, LocExpr.timePure, timePure_renameExpr xs tr s, timePure_renameExpr xs e s]
  | .app _ f e, s => by
    simp [renameExpr, LocExpr.timePure, timePure_renameExpr xs f s, timePure_renameExpr xs e s]
  | .ite _ c t e, s => by
    simp [renameExpr, LocExpr.timePure, timePure_renameExpr xs c s, timePure_renameExpr xs t s,
      timePure_renameExpr xs e s]
  | .eq _ a b, s => by
    simp [renameExpr, LocExpr.timePure, timePure_renameExpr xs a s, timePure_renameExpr xs b s]
/-- Renaming keeps a read time-pure exactly when it is. -/
theorem timePure_renameRead (xs : List String) (m : Core.ExpressionMetadata)
    (ty : Option LMonoTy) : ∀ (l : Location) (s : StateLabel := .current),
    (renameRead xs m ty l s).timePure = LocExpr.timePure (.read m l ty)
  | .var x, .current | .var x, .custom _ => by
    by_cases hc : x.name ∈ xs <;> simp [renameRead, hc, LocExpr.timePure, Location.timePure]
  | .var _, .entry => rfl
  | .field r f, s => by
    simp [renameRead, LocExpr.timePure, Location.timePure, timePure_renameExpr xs r s]
  | .elem a i, s => by
    simp [renameRead, LocExpr.timePure, Location.timePure, timePure_renameExpr xs a s,
      timePure_renameExpr xs i s]
  | .stateAt _ _, _ => by simp [renameRead, LocExpr.timePure, Location.timePure]
end

/-- Renaming keeps a base command time-pure exactly when it is. -/
theorem cmd_timePure_rename (xs : List String) (c : Cmd CortexExpression) :
    (IRCmd.cmd (renameBaseCmd xs c)).exprs.all (·.timePure) =
      (IRCmd.cmd c).exprs.all (·.timePure) := by
  cases c with
  | init x ty e md => cases e <;> simp [renameBaseCmd, mapExprOrNondet, IRCmd.exprs,
      timePure_renameExpr]
  | set l e md =>
    cases l <;> cases e <;> simp [renameBaseCmd, renameLoc, mapExprOrNondet, IRCmd.exprs,
      Location.exprs, timePure_renameExpr]
  | assert _ e _ | check _ e _ | assume _ e _ | cover _ e _ =>
    simp [renameBaseCmd, IRCmd.exprs, timePure_renameExpr]

/-! ## Commands as a context without constrained types runs them -/

/-- A command as the relation runs it in a context without constrained types: a cast as the
assignment of its value, every other command as itself. -/
@[expose] def chk : IRCmd → IRCmd
  | .cast x _ e _ md => .cmd (.set (.var x) (.det e) md)
  | c => c

/-- No type of a context without constrained types is constrained. -/
theorem constrainedName?_nil {Γ : UnorderedProgram} (h : Γ.constrained = []) (t : LTy) :
    constrainedName? Γ t = none := by
  simp [constrainedName?, h]

/-- In a context without constrained types, a command checks nothing: it runs as `chk` makes
it. -/
theorem checkedCmd_nil {Γ : UnorderedProgram} (h : Γ.constrained = []) (c : IRCmd) :
    checkedCmd Γ [] c = [chk c] := by
  have hz : ∀ q, ∀ pr ∈ (procConstrained Γ q).2, pr = none := by
    intro q pr h1
    unfold procConstrained at h1
    split at h1
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h1
      exact constrainedName?_nil h _
    · cases h1
  have hpc : ∀ (lhs : List Core.Expression.Ident) q md, callPostChecks Γ [] lhs q md = [] := by
    intro lhs q md
    have key : ∀ (g : Option String × Core.Expression.Ident → List (Cmd CortexExpression)),
        (∀ x, g (none, x) = []) → ((procConstrained Γ q).2.zip lhs).flatMap g = [] :=
      fun g hg => List.flatMap_eq_nil_iff.2 fun ⟨t?, x⟩ hm =>
        (hz q t? (List.of_mem_zip hm).1) ▸ hg x
    unfold callPostChecks
    dsimp only
    rw [key _ fun x => by simp]
    split <;> rfl
  have hpre : ∀ q (args : List Expr) md, callPreChecks Γ q args md = [] := by
    intro q args md
    refine List.flatMap_eq_nil_iff.2 fun ⟨t?, a⟩ hm => ?_
    have ht : t? = none := by
      have h1 := (List.of_mem_zip hm).1
      unfold procConstrained at h1
      split at h1
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h1
        exact constrainedName?_nil h _
      · cases h1
    subst ht
    rfl
  have hpred : ∀ n (e : Expr) b, pred Γ.constrained n e b = none := by
    intro n e b
    simp [pred, h, atomsFuel, conjoin]
  have hsem : ∀ n (e : Expr) b, pred (semConstrained Γ) n e b = none := by
    intro n e b
    simp [pred, semConstrained, h, atomsFuel, conjoin]
  have hread : ∀ t (e : Expr) md, readCheckOf Γ t e md = [] := by
    intro t e md
    simp [readCheckOf, readTy, readTyOf, h, chainFuel, firstOkTy]
  have hcast : ∀ m t (e : Expr) md, castCheckOf Γ m t e md = [] := by
    intro m t e md
    cases m <;> simp [castCheckOf, checkOf, hsem, hread]
  cases c with
  | cmd c =>
    suffices ∀ cb, cb = IRCmd.cmd c → checkedCmd Γ [] cb = [chk cb] from this _ rfl
    intro cb hcb
    unfold checkedCmd
    split <;> (try (cases hcb; done))
    all_goals first
      | (split <;> simp [checkOf, checkVar, hsem, hread, chk]; done)
      | (unfold checkedBaseCmd; split <;> simp [checkVar, havocCheck, chk]; done)
      | (subst hcb; rfl)
  | instanceOf x o t md =>
    simp only [checkedCmd, chk]
    split
    · rename_i test ht
      cases hn : conTyName? t with
      | none => simp [hn] at ht
      | some n => simp [hn, hpred] at ht
    · rfl
  | call lhs q args md => simp [checkedCmd, chk, hpre, hpc]
  | virtualCall lhs o m args md => simp [checkedCmd, chk, hpc]
  | cast x t e m md => simp [checkedCmd, chk, hcast, checkVar]
  | readElem x a i ety md =>
    obtain ⟨vs, m⟩ := ety
    simp [checkedCmd, chk, hread, checkVar]
  | arrayLength | instanceOfComponent => simp [checkedCmd, chk, checkVar]
  | new x k inits md =>
    have hn : newChecks Γ k inits md = [] := List.flatMap_eq_nil_iff.2 fun ⟨r, _⟩ _ => by
      simp only [checkOf, hsem]; split <;> rfl
    simp [checkedCmd, chk, hn]
  | _ => rfl

/-- In a context without constrained types, the commands of a block of a frame with no
constrained variables and no checks of a normal return are its commands as `chk` makes them. -/
theorem blockCmds_nil {Γ : UnorderedProgram} (h : Γ.constrained = []) {fr : Fr} (hv : fr.vars = [])
    (he : fr.exits = []) (blk : LBlock) : fr.blockCmds Γ blk = blk.cmds.map chk := by
  have hf : blk.cmds.flatMap (checkedCmd Γ []) = blk.cmds.map chk := by
    have hl : ∀ l : List IRCmd, l.flatMap (checkedCmd Γ []) = l.map chk := by
      intro l
      induction l with
      | nil => rfl
      | cons c cs ih => rw [List.flatMap_cons, checkedCmd_nil h, ih]; rfl
    exact hl _
  unfold Fr.blockCmds
  rw [hv, he, hf]
  split <;> simp

/-- The renaming commutes with `chk`. -/
theorem chk_renameCmd (xs : List String) (c : IRCmd) :
    chk (renameCmd xs c) = renameCmd xs (chk c) := by
  cases c <;> rfl

/-- A fold whose step keeps the accumulator returns it. -/
private theorem foldl_id {α β : Type _} {g : β → α → β} (hg : ∀ b a, g b a = b) (l : List α)
    (b : β) : l.foldl g b = b := by
  induction l generalizing b with
  | nil => rfl
  | cons a _ ih => exact (ih _).trans (hg b a)

/-- In a context without constrained types, no variable has a constrained type. -/
theorem constrainedVars_nil {Γ : UnorderedProgram} (h : Γ.constrained = [])
    (ps : List (Core.Expression.Ident × LTy)) (b : Option Body) : constrainedVars Γ ps b = [] := by
  have ha : ∀ m x t, addConstrainedVar Γ m x t = m := by
    intro m x t; simp [addConstrainedVar, constrainedName?_nil h]
  unfold constrainedVars
  simp only [ha]
  rw [foldl_id (fun _ _ => rfl)]
  cases b with
  | none => rfl
  | some b => exact foldl_id (fun m lb => foldl_id (fun m c => by split <;> rfl) _ _) _ _

/-- In a context without constrained types, a procedure checks nothing at entry. -/
theorem entryChecks_nil {Γ : UnorderedProgram} (h : Γ.constrained = []) (p : Procedure) :
    entryChecks Γ p = [] := by
  simp [entryChecks, checkVar, constrainedVars_nil h]

/-- In a context without constrained types, a procedure checks nothing at a normal return. -/
theorem exitChecks_nil {Γ : UnorderedProgram} (h : Γ.constrained = []) (p : Procedure) :
    exitChecks Γ p = [] := by
  simp [exitChecks, checkVar, constrainedVars_nil h]

/-- In a context without constrained types, a procedure has no constrained variables. -/
theorem procVars_nil {Γ : UnorderedProgram} (h : Γ.constrained = []) (p : Procedure) :
    procVars Γ p = [] := by
  simp [procVars, constrainedVars_nil h]

/-! ## The blocks of a body with the copies -/

/-- A block with the variables named in `xs` renamed to their copies, as `renameBody` renames
the blocks of a body. -/
@[expose] def renameBlock (xs : List String) (blk : LBlock) : LBlock :=
  { blk with cmds := blk.cmds.map (renameCmd xs), transfer := renameTransfer xs blk.transfer }

/-- Renaming no name leaves a block unchanged. -/
theorem renameBlock_nil (blk : LBlock) : renameBlock [] blk = blk := by
  cases blk
  simp only [renameBlock, renameTransfer_nil, show renameCmd [] = id from funext renameCmd_nil,
    List.map_id]

/-- The renaming keeps the targets of a transfer. -/
theorem targets_renameTransfer (xs : List String) (tr : TransferCmd Label CortexExpression) :
    (renameTransfer xs tr).targets = tr.targets := by
  cases tr <;> rfl

/-- A lookup in a list mapped by a function that keeps the keys is the lookup with the value
mapped. -/
theorem lookup_map_kv {β γ : Type _} (l : List (Label × β)) (G : Label → β → γ)
    {g : Label × β → Label × γ} (hg : ∀ a b, g (a, b) = (a, G a b)) (t : Label) :
    (l.map g).lookup t = (l.lookup t).map (G t) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    rw [List.map_cons, hg, List.lookup_cons, List.lookup_cons]
    by_cases h : t = a
    · subst h; simp
    · have h' : (t == a) = false := by simpa using h
      simp only [h']
      exact ih

/-- The blocks of a renamed body are the renamed blocks. -/
theorem lookup_renameBody (xs : List String) (b : Body) (t : Label) :
    (renameBody xs b).cfg.blocks.lookup t = (b.cfg.blocks.lookup t).map (renameBlock xs) :=
  lookup_map_kv _ (fun _ => renameBlock xs) (fun _ _ => rfl) t

/-- A lookup of another key than the first one's. -/
theorem lookup_cons_ne {β : Type _} {k t : Label} {v : β} {l : List (Label × β)} (h : t ≠ k) :
    ((k, v) :: l).lookup t = l.lookup t := by
  have h' : (t == k) = false := by simpa using h
  simp [List.lookup_cons, h']

/-- A renamed body has the entry of the body. -/
theorem renameBody_entry (xs : List String) (b : Body) :
    (renameBody xs b).cfg.entry = b.cfg.entry :=
  (rfl)

/-- A label with a block is a label of the body. -/
theorem mem_labels_of_lookup {b : Body} {t : Label} {blk : LBlock}
    (h : b.cfg.blocks.lookup t = some blk) : t ∈ b.cfg.labels := by
  obtain ⟨l₁, l₂, he, -⟩ := List.lookup_eq_some_iff.1 h
  simp [CFG.labels, he]

/-- A block of a body is in its list of blocks. -/
theorem mem_of_lookup {b : Body} {t : Label} {blk : LBlock}
    (h : b.cfg.blocks.lookup t = some blk) : (t, blk) ∈ b.cfg.blocks := by
  obtain ⟨l₁, l₂, he, -⟩ := List.lookup_eq_some_iff.1 h
  simp [he]

/-- `fresh` returns a name that `used` does not contain. -/
private theorem fresh_not_mem (used : List String) (base : String) : fresh used base ∉ used := by
  have hle : ∀ (l : List String) (n : Nat), n ≤ l.foldl (fun n l => max n l.length) n ∧
      ∀ x ∈ l, x.length ≤ l.foldl (fun n l => max n l.length) n := by
    intro l
    induction l with
    | nil => exact fun n => ⟨Nat.le_refl n, nofun⟩
    | cons a l ih =>
      intro n
      obtain ⟨h1, h2⟩ := ih (max n a.length)
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Nat.le_trans (Nat.le_max_right _ _) h1
      · exact h2 x hx
  unfold fresh
  split
  · intro hm
    have h := (hle used 0).2 _ hm
    rw [String.length_pushn] at h
    omega
  · rename_i h
    simpa using h

/-- The renamed body with the copies has the renamed blocks at the targets of the body's
transfers. -/
theorem withCopies_lookup {xs : List String} {b : Body} {cs : List IRCmd} {t : Label}
    {blk : LBlock} (hT : ∃ lb ∈ b.cfg.blocks, t ∈ lb.2.transfer.targets)
    (hl : b.cfg.blocks.lookup t = some blk) :
    (withCopies (renameBody xs b) cs).cfg.blocks.lookup t = some (renameBlock xs blk) := by
  have hr := lookup_renameBody xs b t
  rw [hl, Option.map_some] at hr
  unfold withCopies
  dsimp only
  rw [renameBody_entry]
  split
  · have hne : t ≠ fresh (renameBody xs b).cfg.labels "$inputCopy" := fun he =>
      fresh_not_mem (renameBody xs b).cfg.labels "$inputCopy" (he ▸ by
        simpa [CFG.labels, renameBody, List.map_map] using mem_labels_of_lookup hl)
    exact (lookup_cons_ne hne).trans hr
  · rename_i hany
    have hte : t ≠ b.cfg.entry := by
      rintro rfl
      obtain ⟨⟨l, blk₀⟩, hlb, htg⟩ := hT
      refine hany (Bool.or_eq_true_iff.2 (.inl (List.any_eq_true.2
        ⟨(l, renameBlock xs blk₀), ?_, ?_⟩)))
      · exact List.mem_map.2 ⟨(l, blk₀), hlb, rfl⟩
      · simpa [renameBlock, targets_renameTransfer] using htg
    refine (lookup_map_kv _ (fun a blk => if a == b.cfg.entry then
      { blk with cmds := cs ++ blk.cmds } else blk)
      (fun a blk => by by_cases hc : (a == b.cfg.entry) = true <;> simp [hc])
      t).trans ?_
    have hte' : (t == b.cfg.entry) = false := by simpa using hte
    rw [hr]
    simp [hte']

/-- The entry of the renamed body with the copies, when no block transfers to the entry and no
loop invariant names it: the entry block with the copies in front of its renamed commands. -/
theorem withCopies_entryA {xs : List String} {b : Body} {cs : List IRCmd}
    (h : (((renameBody xs b).cfg.blocks.any fun (_, blk) => blk.transfer.targets.contains
      (renameBody xs b).cfg.entry) ||
      (renameBody xs b).invariants.any (·.header == (renameBody xs b).cfg.entry)) = false) :
    (withCopies (renameBody xs b) cs).cfg.entry = b.cfg.entry ∧
    ∀ blk, b.cfg.blocks.lookup b.cfg.entry = some blk →
      (withCopies (renameBody xs b) cs).cfg.blocks.lookup b.cfg.entry =
        some { renameBlock xs blk with cmds := cs ++ (renameBlock xs blk).cmds } := by
  rw [renameBody_entry] at h
  unfold withCopies
  dsimp only
  rw [renameBody_entry, ite_eq_right (h ▸ Bool.false_ne_true)]
  refine ⟨rfl, fun blk hl => ?_⟩
  have hr := lookup_renameBody xs b b.cfg.entry
  rw [hl, Option.map_some] at hr
  refine (lookup_map_kv _ (fun a blk => if a == b.cfg.entry then
    { blk with cmds := cs ++ blk.cmds } else blk)
      (fun a blk => by by_cases hc : (a == b.cfg.entry) = true <;> simp [hc])
    _).trans ?_
  rw [hr]
  simp only [beq_self_eq_true, ↓reduceIte]
  rfl

/-- The entry of the renamed body with the copies, when a block transfers to the entry or a loop
invariant names it: a new block with the copies that jumps to the old entry, whose block is the
renamed one. -/
theorem withCopies_entryB {xs : List String} {b : Body} {cs : List IRCmd}
    (h : (((renameBody xs b).cfg.blocks.any fun (_, blk) => blk.transfer.targets.contains
      (renameBody xs b).cfg.entry) ||
      (renameBody xs b).invariants.any (·.header == (renameBody xs b).cfg.entry)) = true) :
    (withCopies (renameBody xs b) cs).cfg.blocks.lookup
        (withCopies (renameBody xs b) cs).cfg.entry =
      some { cmds := cs, transfer := .jump b.cfg.entry } ∧
    ∀ blk, b.cfg.blocks.lookup b.cfg.entry = some blk →
      (withCopies (renameBody xs b) cs).cfg.blocks.lookup b.cfg.entry =
        some (renameBlock xs blk) := by
  rw [renameBody_entry] at h
  unfold withCopies
  dsimp only
  rw [renameBody_entry, ite_eq_left_of_eq_true _ _ (eq_true h)]
  refine ⟨List.lookup_cons_self, fun blk hl => ?_⟩
  have hr := lookup_renameBody xs b b.cfg.entry
  rw [hl, Option.map_some] at hr
  have hne : b.cfg.entry ≠ fresh (renameBody xs b).cfg.labels "$inputCopy" := fun he =>
    fresh_not_mem (renameBody xs b).cfg.labels "$inputCopy" (he ▸ by
      simpa [CFG.labels, renameBody, List.map_map] using mem_labels_of_lookup hl)
  exact (lookup_cons_ne hne).trans hr

/-! ## The procedures of the output -/

/-- A procedure the pass lowers: the same procedure without a body; or one with a body without
handlers, the same procedure when the body assigns no input that is not an output, and else the
procedure with the renamed body that runs the copies first. -/
theorem copyInputs_cases {p p' : Procedure} (h : copyInputs p = .ok p') :
    (p.body = none ∧ p' = p) ∨ ∃ b, p.body = some b ∧ b.handlers = [] ∧
      ((copiedInputs p b = [] ∧ p' = p) ∨
        (copiedInputs p b ≠ [] ∧ p' = { p with body := some (withCopies
          (renameBody ((copiedInputs p b).map (·.1.name)) b)
          (copyCmds (copiedInputs p b))) })) := by
  unfold copyInputs at h
  cases hb : p.body with
  | none =>
    simp only [hb, pure, Except.pure, Except.ok.injEq] at h
    exact .inl ⟨rfl, h.symm⟩
  | some b =>
    simp only [hb] at h
    refine .inr ⟨b, rfl, ?_⟩
    obtain ⟨u, hu, h⟩ := (Except.bind_is_ok _ _ _).mp h
    have hh : b.handlers = [] := by
      unfold Body.refuseHandlers at hu
      split at hu
      · rename_i he; simpa using he
      · cases hu
    refine ⟨hh, ?_⟩
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · rename_i he
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact .inl ⟨List.isEmpty_iff.1 he, h.symm⟩
    · rename_i he
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact .inr ⟨fun h0 => he (List.isEmpty_iff.2 h0), h.symm⟩

/-- The body of a procedure the pass lowers has no computation with a time binder
(`Body.computationsTimePure`). -/
theorem copyInputs_timePure {p p' : Procedure} (h : copyInputs p = .ok p') {b : Body}
    (hb : p.body = some b) : b.computationsTimePure = true := by
  cases hc : b.computationsTimePure
  · unfold copyInputs Body.refuseHandlers at h
    simp only [hb, hc] at h
    split at h <;> cases h
  · rfl

/-- The snapshot labels of the body of a procedure the pass lowers have no `$`
(`bodyLabelsClean`). -/
theorem copyInputs_labelsClean {p p' : Procedure} (h : copyInputs p = .ok p') {b : Body}
    (hb : p.body = some b) : bodyLabelsClean b = true := by
  cases hc : bodyLabelsClean b
  · unfold copyInputs Body.refuseHandlers at h
    simp only [hb, hc] at h
    split at h <;> (try split at h) <;> cases h
  · rfl

/-- The contract of a procedure the pass lowers reads no state at a snapshot label
(`contractsNoCustomStamp`). -/
theorem copyInputs_contracts {p p' : Procedure} (h : copyInputs p = .ok p') {b : Body}
    (hb : p.body = some b) : contractsNoCustomStamp p = true := by
  cases hc : contractsNoCustomStamp p
  · unfold copyInputs Body.refuseHandlers at h
    simp only [hb, hc] at h
    split at h <;> (try split at h) <;> (try split at h) <;> cases h
  · rfl

/-- A lowered procedure has the name, the parameters, the contract and the `throws` clause of the
procedure, a body exactly when it has one, and is abstract exactly when it is. -/
theorem copyInputs_same {p p' : Procedure} (h : copyInputs p = .ok p') :
    p'.name = p.name ∧ p'.inputs = p.inputs ∧ p'.outputs = p.outputs ∧ p'.requires = p.requires ∧
      p'.ensures = p.ensures ∧ p'.throws = p.throws ∧ p'.isAbstract = p.isAbstract ∧
      (p.body = none → p'.body = none) := by
  rcases copyInputs_cases h with ⟨hb, rfl⟩ | ⟨b, hb, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => hb⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h0 => by simp [hb] at h0⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun h0 => by simp [hb] at h0⟩
    simp only [Procedure.isAbstract, hb]
    unfold withCopies
    dsimp only
    split <;> rfl

/-- The procedures of the output of the pass on an ordered program are the input's, each
lowered by `copyInputs`. -/
theorem run_ordered_rel₂ {q q' : OrderedProgram} (h : run (.ordered q) = .ok (.ordered q')) :
    List.Rel₂ (fun p p' => copyInputs p = .ok p') q.procedures q'.procedures := by
  simp only [run] at h
  replace h := (Except.bind_is_ok _ _ _).mp h
  obtain ⟨ds, hds, h⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq, Program.ordered.injEq] at h
  subst h
  have hr := mapM_except_rel₂ _ _ _ hds
  clear hds
  unfold OrderedProgram.procedures
  dsimp only
  generalize q.decls = l at hr ⊢
  induction hr with
  | nil => exact .nil
  | @cons d d' _ _ hd _ ih =>
    cases d with
    | procedure p =>
      obtain ⟨p', hp', rfl⟩ : ∃ p', copyInputs p = .ok p' ∧ d' = .procedure p' := by
        cases hc : copyInputs p with
        | error e => simp [hc, Functor.map, Except.map] at hd
        | ok p' =>
          simp only [hc, Functor.map, Except.map, Except.ok.injEq] at hd
          exact ⟨p', rfl, hd.symm⟩
      exact .cons hp' ih
    | _ =>
      simp only [pure, Except.pure, Except.ok.injEq] at hd
      subst hd
      exact ih

/-- The procedures of an ordered program and of its output related element by element find
related procedures, or none in both. -/
theorem find_rel₂ {l l' : List Procedure} (hr : List.Rel₂ (fun p p' => copyInputs p = .ok p') l l')
    (n : ProcName) :
    (l.find? (·.name == n) = none ∧ l'.find? (·.name == n) = none) ∨
      ∃ p p', l.find? (·.name == n) = some p ∧ l'.find? (·.name == n) = some p' ∧
        copyInputs p = .ok p' := by
  induction hr with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons a a' _ _ ha _ ih =>
    rw [List.find?_cons, List.find?_cons, (copyInputs_same ha).1]
    split
    · exact .inr ⟨_, _, rfl, rfl, ha⟩
    · exact ih

/-! ## The variables of a lowered body -/

/-- The variables the condition of a transfer reads. -/
@[expose] def trVars : TransferCmd Label CortexExpression → List Core.Expression.Ident
  | .condGoto e _ _ _ => LocExpr.hfvs e
  | .finish _ | .nondetGoto .. => []

/-- The variables a body reads or updates are those of a command or a transfer of a block. -/
theorem mem_used {b : Body} {x : Core.Expression.Ident} :
    x ∈ b.used ↔ ∃ lb ∈ b.cfg.blocks, (∃ c ∈ lb.2.cmds,
      x ∈ c.usedVars ++ c.updated) ∨
      x ∈ trVars lb.2.transfer := by
  simp only [Body.used, List.mem_flatMap, List.mem_append]
  constructor
  · rintro ⟨⟨l, blk⟩, hm, h⟩
    refine ⟨⟨l, blk⟩, hm, ?_⟩
    cases ht : blk.transfer <;> simp_all [trVars]
  · rintro ⟨⟨l, blk⟩, hm, h⟩
    refine ⟨⟨l, blk⟩, hm, ?_⟩
    cases ht : blk.transfer <;> simp_all [trVars]

/-- The variables a body declares are those a command of a block declares. -/
theorem mem_declared {b : Body} {x : Core.Expression.Ident} :
    x ∈ b.declared ↔ ∃ lb ∈ b.cfg.blocks, ∃ c ∈ lb.2.cmds, x ∈ c.declared := by
  simp [Body.declared, List.mem_flatMap]

/-- The variable `t.ident y` of the erasure of a read at a stamp other than `current`, or of a
read of the heap at any stamp, renamed by names without the heap variable and the `old` names
(`NamesKept`), is itself. -/
private theorem renameVar_stateIdent {xs : List String} (hh : NamesKept xs) {t : StateLabel}
    {y : Core.Expression.Ident} (h : t ≠ .current ∨ y = heapIdent) :
    renameVar xs (t.ident y) = t.ident y := by
  by_cases ht : t = .current
  · subst ht
    rcases h with h | rfl
    · exact absurd rfl h
    · simp [renameVar, hh.1]
  · obtain ⟨z, hz⟩ := StateLabel.ident_eq_oldIdent ht y
    simp [renameVar, hz, hh.2 z]

mutual
/-- A variable of an expression renamed at a stamp is a renamed variable of the expression, or a
variable of it read at a stamp other than `current`, which the renaming keeps. -/
theorem fvs_renameExpr {xs : List String} {x : Core.Expression.Ident} : ∀ (e : Expr)
    {s : StateLabel}, x ∈ LocExpr.fvs (renameExpr xs e s) →
      ∃ y ∈ LocExpr.fvs e, x = renameVar xs y ∨ x = y
  | .const _ _, _, h | .op _ _ _, _, h | .bvar _ _, _, h => by simp [renameExpr] at h
  | .read m l ty, _, h => fvs_renameExpr_read m ty l h
  | .abs _ _ _ e, _, h => by
    obtain ⟨y, hy, hx⟩ := fvs_renameExpr e (by simpa [renameExpr] using h)
    exact ⟨y, by simpa using hy, hx⟩
  | .quant _ _ _ _ a b, _, h | .app _ a b, _, h | .eq _ a b, _, h => by
    simp only [renameExpr, LExpr.getVars_quant, LExpr.getVars_app, LExpr.getVars_eq,
      List.mem_append] at h
    rcases h with h | h
    · obtain ⟨y, hy, hx⟩ := fvs_renameExpr a h
      exact ⟨y, by simp [hy], hx⟩
    · obtain ⟨y, hy, hx⟩ := fvs_renameExpr b h
      exact ⟨y, by simp [hy], hx⟩
  | .ite _ c a b, _, h => by
    simp only [renameExpr, LExpr.getVars_ite, List.mem_append] at h
    rcases h with (h | h) | h
    · obtain ⟨y, hy, hx⟩ := fvs_renameExpr c h
      exact ⟨y, by simp [hy], hx⟩
    · obtain ⟨y, hy, hx⟩ := fvs_renameExpr a h
      exact ⟨y, by simp [hy], hx⟩
    · obtain ⟨y, hy, hx⟩ := fvs_renameExpr b h
      exact ⟨y, by simp [hy], hx⟩
/-- A variable of a read renamed at a stamp is a renamed variable of the read, or a variable of
the read at a stamp other than `current`. -/
theorem fvs_renameExpr_read {xs : List String} {x : Core.Expression.Ident}
    (m : Core.ExpressionMetadata) (ty : Option LMonoTy) : ∀ (l : Location) {s : StateLabel},
    x ∈ LocExpr.fvs (renameExpr xs (.read m l ty) s) →
      ∃ y ∈ LocExpr.fvs (.read m l ty), x = renameVar xs y ∨ x = y
  | .var z, s, h => by
    cases s <;> by_cases hc : z.name ∈ xs <;>
      simp_all [renameExpr, renameRead, renameVar, LocShape.vars, Location.selfVars]
  | .field r f, _, h => by
    obtain ⟨y, hy, hx⟩ := fvs_renameExpr r (by simpa [renameExpr, renameRead] using h)
    exact ⟨y, by simpa using hy, hx⟩
  | .elem a i, _, h => by
    simp only [renameExpr, renameRead, LocExpr.fvs_read_elem, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨y, hy, hx⟩ := fvs_renameExpr a h
      exact ⟨y, by simp [hy], hx⟩
    · obtain ⟨y, hy, hx⟩ := fvs_renameExpr i h
      exact ⟨y, by simp [hy], hx⟩
  | .stateAt e _, _, h => by
    obtain ⟨y, hy, hx⟩ := fvs_renameExpr e (by simpa [renameExpr, renameRead] using h)
    exact ⟨y, by simpa using hy, hx⟩
end

/-- A variable of a renamed expression, as `Cortex.HasFvars` collects them, is a renamed variable
of the expression, or a variable of the expression read at a stamp other than `current`. -/
theorem fvars_renameExpr {xs : List String} {e : Expr} {x : Core.Expression.Ident}
    (h : x ∈ HasFvars.getFvars (P := CortexExpression) (renameExpr xs e)) :
    ∃ y ∈ HasFvars.getFvars (P := CortexExpression) e, x = renameVar xs y ∨ x = y :=
  fvs_renameExpr e h

mutual
/-- A variable the erasure at a stamp other than a snapshot label of an expression without a time
binder renamed at that stamp reads is a renamed variable the erasure of the expression reads, for
names `xs` without the heap variable and the `old` names (`NamesKept`). -/
theorem hfvs_renameExpr {xs : List String} (hh : NamesKept xs)
    {x : Core.Expression.Ident} : ∀ (e : Expr) {s : StateLabel}, e.timePure = true →
    (∀ l, s ≠ .custom l) →
    x ∈ LocExpr.hfvs (renameExpr xs e s) s → ∃ y ∈ LocExpr.hfvs e s, x = renameVar xs y
  | .const _ _, _, _, _, h | .op _ _ _, _, _, _, h | .bvar _ _, _, _, _, h => by
    simp [renameExpr, LocExpr.hfvs] at h
  | .read m l ty, _, hp, hs, h => hfvs_renameExpr_read hh m ty l hp hs h
  | .abs _ _ _ e, _, hp, hs, h => by
    obtain ⟨y, hy, rfl⟩ := hfvs_renameExpr hh e hp hs
      (by simpa [renameExpr, LocExpr.hfvs] using h)
    exact ⟨y, by simpa [LocExpr.hfvs] using hy, rfl⟩
  | .quant _ _ _ _ a b, _, hp, hs, h | .app _ a b, _, hp, hs, h | .eq _ a b, _, hp, hs, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at hp
    simp only [renameExpr, LocExpr.hfvs, List.mem_append, Cortex.noReads_apply, List.map_nil,
        List.append_nil] at h
    rcases h with h | h
    · obtain ⟨y, hy, rfl⟩ := hfvs_renameExpr hh a hp.1 hs h
      exact ⟨y, by simp [LocExpr.hfvs, hy], rfl⟩
    · obtain ⟨y, hy, rfl⟩ := hfvs_renameExpr hh b hp.2 hs h
      exact ⟨y, by simp [LocExpr.hfvs, hy], rfl⟩
  | .ite _ c a b, _, hp, hs, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at hp
    simp only [renameExpr, LocExpr.hfvs, List.mem_append] at h
    rcases h with (h | h) | h
    · obtain ⟨y, hy, rfl⟩ := hfvs_renameExpr hh c hp.1.1 hs h
      exact ⟨y, by simp [LocExpr.hfvs, hy], rfl⟩
    · obtain ⟨y, hy, rfl⟩ := hfvs_renameExpr hh a hp.1.2 hs h
      exact ⟨y, by simp [LocExpr.hfvs, hy], rfl⟩
    · obtain ⟨y, hy, rfl⟩ := hfvs_renameExpr hh b hp.2 hs h
      exact ⟨y, by simp [LocExpr.hfvs, hy], rfl⟩
/-- A variable the erasure at a stamp other than a snapshot label of a read without a time binder
renamed at that stamp reads is a renamed variable the erasure of the read reads. -/
theorem hfvs_renameExpr_read {xs : List String} (hh : NamesKept xs)
    {x : Core.Expression.Ident} (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ (l : Location) {s : StateLabel}, LocExpr.timePure (.read m l ty) = true →
      (∀ l, s ≠ .custom l) → x ∈ LocExpr.hfvs (renameExpr xs (.read m l ty) s) s →
      ∃ y ∈ LocExpr.hfvs (.read m l ty) s, x = renameVar xs y
  | .var z, .current, _, _, h => by
    by_cases hc : z.name ∈ xs <;>
      simp_all [renameExpr, renameRead, renameVar, LocExpr.hfvs, Location.hfvs]
  | .var z, .entry, _, _, h => by
    simp only [renameExpr, renameRead, LocExpr.hfvs, Location.hfvs, List.mem_singleton] at h
    exact ⟨x, by simp [LocExpr.hfvs, Location.hfvs, h],
      by rw [h]; exact (renameVar_stateIdent hh (.inl (by simp))).symm⟩
  | .var _, .custom l, _, hs, _ => absurd rfl (hs l)
  | .field r f, s, hp, hs, h => by
    simp only [renameExpr, renameRead, LocExpr.hfvs, Location.hfvs, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, by simp [LocExpr.hfvs, Location.hfvs], (renameVar_stateIdent hh (.inr rfl)).symm⟩
    · obtain ⟨y, hy, rfl⟩ := hfvs_renameExpr hh r hp hs h
      exact ⟨y, by simp [LocExpr.hfvs, Location.hfvs, hy], rfl⟩
  | .elem a i, s, hp, hs, h => by
    simp only [LocExpr.timePure, Location.timePure, Bool.and_eq_true] at hp
    simp only [renameExpr, renameRead, LocExpr.hfvs, Location.hfvs, List.mem_cons,
      List.mem_append] at h
    rcases h with rfl | h | h
    · exact ⟨_, by simp [LocExpr.hfvs, Location.hfvs], (renameVar_stateIdent hh (.inr rfl)).symm⟩
    · obtain ⟨y, hy, rfl⟩ := hfvs_renameExpr hh a hp.1 hs h
      exact ⟨y, by simp [LocExpr.hfvs, Location.hfvs, hy], rfl⟩
    · obtain ⟨y, hy, rfl⟩ := hfvs_renameExpr hh i hp.2 hs h
      exact ⟨y, by simp [LocExpr.hfvs, Location.hfvs, hy], rfl⟩
  | .stateAt _ _, _, hp, _, _ => by simp [LocExpr.timePure, Location.timePure] at hp
end

/-- The expressions of a renamed command are the renamed expressions of the command, or, for the
time binder of a write, which the renaming keeps, the expression itself; its updated and
declared variables are the renamed ones. -/
theorem renameCmd_vars (xs : List String) (c : IRCmd) :
    (∀ e' ∈ (renameCmd xs c).exprs, ∃ e ∈ c.exprs, e' = renameExpr xs e ∨ e' = e) ∧
    (renameCmd xs c).updated = c.updated.map (renameVar xs) ∧
    (renameCmd xs c).declared = c.declared.map (renameVar xs) := by
  have hm : ∀ {l l' : List Expr}, l' = l.map (renameExpr xs) →
      ∀ e' ∈ l', ∃ e ∈ l, e' = renameExpr xs e ∨ e' = e := by
    rintro l _ rfl e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    exact ⟨e, he, .inl rfl⟩
  cases c with
  | cmd c =>
    cases c with
    | init x t e md => cases e <;> exact ⟨hm rfl, rfl, rfl⟩
    | set x e md =>
      cases x with
      | stateAt e₀ l =>
        refine ⟨fun e' he' => ?_, by cases e <;> rfl, by cases e <;> rfl⟩
        cases e <;>
          simp only [renameCmd, renameBaseCmd, renameLoc, mapExprOrNondet, IRCmd.exprs,
            Location.exprs, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at he' ⊢ <;>
          rcases he' with rfl | rfl <;> simp
      | _ => cases e <;> exact ⟨hm rfl, rfl, rfl⟩
    | _ => exact ⟨hm rfl, rfl, rfl⟩
  | new x t is md =>
    exact ⟨hm (by simp only [renameCmd, IRCmd.exprs, List.map_map, Function.comp_def]), rfl, rfl⟩
  | _ => exact ⟨hm rfl, rfl, rfl⟩

/-- A variable a renamed command of a body without a computation with a time binder
(`Body.computationsTimePure`) reads is a renamed variable the command reads, for names `xs`
without the heap variable and `old` names; a variable read under a time binder is kept. -/
theorem usedVars_renameCmd {xs : List String} (hh : NamesKept xs) {b : Body}
    (hp : b.computationsTimePure = true) {lb : Label × LBlock} (hlb : lb ∈ b.cfg.blocks)
    {c : IRCmd} (hc : c ∈ lb.2.cmds)
    {x : Core.Expression.Ident} (h : x ∈ (renameCmd xs c).usedVars) :
    ∃ y ∈ c.usedVars, x = renameVar xs y ∨ x = y := by
  have hcp := List.all_eq_true.1 (Bool.and_eq_true_iff.1 (List.all_eq_true.1 hp lb hlb)).1 c hc
  have key : (c.usedVars = c.exprs.flatMap LocExpr.fvs ∧
      (renameCmd xs c).usedVars = (renameCmd xs c).exprs.flatMap LocExpr.fvs) ∨
      (c.usedVars = c.exprs.flatMap LocExpr.hfvs ∧
        (renameCmd xs c).usedVars = (renameCmd xs c).exprs.flatMap LocExpr.hfvs ∧
        ∀ e ∈ c.exprs, e.timePure = true) := by
    cases c with
    | cmd b =>
      cases b with
      | set l e md =>
        cases l <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl, List.all_eq_true.1 hcp⟩
      | _ => exact .inl ⟨rfl, rfl⟩
    | _ => exact .inr ⟨rfl, rfl, List.all_eq_true.1 hcp⟩
  rcases key with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩ <;> rw [h₂] at h <;> rw [h₁] <;>
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 h <;>
    obtain ⟨e₀, he₀, rfl | rfl⟩ := (renameCmd_vars xs c).1 e he
  · obtain ⟨y, hy, hx⟩ := fvs_renameExpr e₀ hx
    exact ⟨y, List.mem_flatMap.2 ⟨e₀, he₀, hy⟩, hx⟩
  · exact ⟨x, List.mem_flatMap.2 ⟨_, he₀, hx⟩, .inr rfl⟩
  · obtain ⟨y, hy, rfl⟩ := hfvs_renameExpr hh e₀ (s := .current) (h₃ e₀ he₀) (fun _ => nofun) hx
    exact ⟨y, List.mem_flatMap.2 ⟨e₀, he₀, hy⟩, .inl rfl⟩
  · exact ⟨x, List.mem_flatMap.2 ⟨_, he₀, hx⟩, .inr rfl⟩

/-- A variable a renamed body without a computation with a time binder
(`Body.computationsTimePure`) reads or updates is a renamed variable the body reads or updates,
for names `xs` without the heap variable and `old` names; a variable read under a time binder is
kept. -/
theorem used_renameBody {xs : List String} (hh : NamesKept xs) {b : Body}
    (hp : b.computationsTimePure = true) {x : Core.Expression.Ident}
    (h : x ∈ (renameBody xs b).used) : ∃ y ∈ b.used, x = renameVar xs y ∨ x = y := by
  obtain ⟨lb, hlb, hx⟩ := mem_used.1 h
  obtain ⟨⟨l, blk⟩, hm, rfl⟩ := List.mem_map.1 hlb
  rcases hx with ⟨c, hc, hx⟩ | hx
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    rw [(renameCmd_vars xs c₀).2.1, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨y, hy, hx⟩ := usedVars_renameCmd hh hp hm hc₀ hx
      exact ⟨y, mem_used.2 ⟨_, hm, .inl ⟨c₀, hc₀, List.mem_append_left _ hy⟩⟩, hx⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ⟨y, mem_used.2 ⟨_, hm, .inl ⟨c₀, hc₀, List.mem_append_right _ hy⟩⟩, .inl rfl⟩
  · cases ht : blk.transfer with
    | condGoto e lt lf md =>
      simp only [ht, renameTransfer, TransferCmd.mapGuard_condGoto, trVars] at hx
      have hg := List.all_eq_true.1 (Bool.and_eq_true_iff.1 (List.all_eq_true.1 hp _ hm)).2 e
        (by simp [ht, TransferCmd.guards])
      obtain ⟨y, hy, rfl⟩ := hfvs_renameExpr hh e (s := .current) hg (fun _ => nofun) hx
      exact ⟨y, mem_used.2 ⟨_, hm, .inr (by simpa [ht, trVars] using hy)⟩, .inl rfl⟩
    | finish md => simp [ht, renameTransfer, trVars] at hx
    | nondetGoto lt lf md => simp [ht, renameTransfer, trVars] at hx

/-- A variable a renamed body declares is a renamed variable the body declares, and conversely. -/
theorem declared_renameBody {xs : List String} {b : Body} {x : Core.Expression.Ident} :
    x ∈ (renameBody xs b).declared ↔ ∃ y ∈ b.declared, x = renameVar xs y := by
  rw [mem_declared]
  constructor
  · rintro ⟨lb, hlb, c, hc, hx⟩
    obtain ⟨⟨l, blk⟩, hm, rfl⟩ := List.mem_map.1 hlb
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    rw [(renameCmd_vars xs c₀).2.2] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ⟨y, mem_declared.2 ⟨_, hm, c₀, hc₀, hy⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨⟨l, blk⟩, hm, c₀, hc₀, hy⟩ := mem_declared.1 hy
    refine ⟨_, List.mem_map.2 ⟨_, hm, rfl⟩, renameCmd xs c₀, List.mem_map.2 ⟨c₀, hc₀, rfl⟩, ?_⟩
    rw [(renameCmd_vars xs c₀).2.2]
    exact List.mem_map.2 ⟨y, hy, rfl⟩

/-- The blocks of a body with the copies: a block of the body, a block of the body with the copies
first, or the block of the copies; every block of the body has its commands in a block of the
result, and the copies are in a block of the result when the body has its entry block. -/
theorem withCopies_blocks (b : Body) (cs : List IRCmd) :
    (∀ lb ∈ (withCopies b cs).cfg.blocks, lb ∈ b.cfg.blocks ∨
      (∃ lb₀ ∈ b.cfg.blocks, lb.2.cmds = cs ++ lb₀.2.cmds ∧ lb.2.transfer = lb₀.2.transfer) ∨
      (lb.2.cmds = cs ∧ lb.2.transfer = .jump b.cfg.entry)) ∧
    (∀ lb₀ ∈ b.cfg.blocks, ∃ lb ∈ (withCopies b cs).cfg.blocks, ∀ c ∈ lb₀.2.cmds, c ∈ lb.2.cmds) ∧
    ((b.cfg.blocks.lookup b.cfg.entry).isSome →
      ∃ lb ∈ (withCopies b cs).cfg.blocks, ∀ c ∈ cs, c ∈ lb.2.cmds) := by
  unfold withCopies
  dsimp only
  split
  · refine ⟨fun lb hlb => ?_, fun lb₀ h => ⟨lb₀, .tail _ h, fun _ h => h⟩,
      fun _ => ⟨_, .head _, fun _ h => h⟩⟩
    rcases List.mem_cons.1 hlb with rfl | h
    · exact .inr (.inr ⟨rfl, rfl⟩)
    · exact .inl h
  · refine ⟨fun lb hlb => ?_, fun ⟨l, blk⟩ h => ?_, fun he => ?_⟩
    · obtain ⟨⟨l, blk⟩, hm, rfl⟩ := List.mem_map.1 hlb
      dsimp only
      split
      · exact .inr (.inl ⟨(l, blk), hm, rfl, rfl⟩)
      · exact .inl hm
    · refine ⟨_, List.mem_map.2 ⟨(l, blk), h, rfl⟩, fun c hc => ?_⟩
      dsimp only
      split
      · exact List.mem_append_right _ hc
      · exact hc
    · obtain ⟨blk, hl⟩ := Option.isSome_iff_exists.1 he
      refine ⟨_, List.mem_map.2 ⟨(b.cfg.entry, blk), mem_of_lookup hl, rfl⟩, fun c hc => ?_⟩
      simp only [beq_self_eq_true, ↓reduceIte]
      exact List.mem_append_left _ hc

/-- A variable the lowered body of a body without a computation with a time binder
(`Body.computationsTimePure`) reads or updates is a renamed variable of the body or a copied
input; a variable of the body read under a time binder is kept. -/
theorem used_lowered {xs : List String} (hh : NamesKept xs) {b : Body}
    (hp : b.computationsTimePure = true)
    {ins : List (Core.Expression.Ident × Core.Expression.Ty)} {x : Core.Expression.Ident}
    (h : x ∈ (withCopies (renameBody xs b) (copyCmds ins)).used) :
    (∃ y ∈ b.used, x = renameVar xs y ∨ x = y) ∨ ∃ xt ∈ ins, x = xt.1 := by
  obtain ⟨lb, hlb, hx⟩ := mem_used.1 h
  have hcopy : ∀ c ∈ copyCmds ins, x ∈ c.usedVars ++ c.updated → ∃ xt ∈ ins, x = xt.1 := by
    intro c hc hx
    obtain ⟨⟨y, t⟩, hy, rfl⟩ := List.mem_map.1 hc
    simp only [IRCmd.usedVars, IRCmd.exprs, List.flatMap_cons, LExpr.LExpr.getVars.eq_4, Location.vars_var,
      Location.children_var, List.attach_nil, List.flatMap_nil, List.append_nil, IRCmd.updated,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    exact ⟨_, hy, hx⟩
  rcases (withCopies_blocks _ _).1 lb hlb with h₁ | ⟨lb₀, hlb₀, hc, ht⟩ | ⟨hc, ht⟩
  · exact .inl (used_renameBody hh hp (mem_used.2 ⟨lb, h₁, hx⟩))
  · rcases hx with ⟨c, hcm, hx⟩ | hx
    · rw [hc] at hcm
      rcases List.mem_append.1 hcm with hcm | hcm
      · exact .inr (hcopy c hcm hx)
      · exact .inl (used_renameBody hh hp (mem_used.2 ⟨lb₀, hlb₀, .inl ⟨c, hcm, hx⟩⟩))
    · rw [ht] at hx
      exact .inl (used_renameBody hh hp (mem_used.2 ⟨lb₀, hlb₀, .inr hx⟩))
  · rcases hx with ⟨c, hcm, hx⟩ | hx
    · rw [hc] at hcm
      exact .inr (hcopy c hcm hx)
    · rw [ht] at hx
      cases hx

/-- A variable the lowered body declares is a renamed variable the body declares or a copy. -/
theorem declared_lowered {xs : List String} {b : Body}
    {ins : List (Core.Expression.Ident × Core.Expression.Ty)} {x : Core.Expression.Ident}
    (h : x ∈ (withCopies (renameBody xs b) (copyCmds ins)).declared) :
    (∃ y ∈ b.declared, x = renameVar xs y) ∨ ∃ xt ∈ ins, x = copyName xt.1 := by
  obtain ⟨lb, hlb, c, hc, hx⟩ := mem_declared.1 h
  have hcopy : c ∈ copyCmds ins → ∃ xt ∈ ins, x = copyName xt.1 := by
    intro hcm
    obtain ⟨⟨y, t⟩, hy, rfl⟩ := List.mem_map.1 hcm
    simp only [IRCmd.declared, List.mem_singleton] at hx
    exact ⟨_, hy, hx⟩
  rcases (withCopies_blocks _ _).1 lb hlb with h₁ | ⟨lb₀, hlb₀, hcs, -⟩ | ⟨hcs, -⟩
  · exact .inl (declared_renameBody.1 (mem_declared.2 ⟨lb, h₁, c, hc, hx⟩))
  · rw [hcs] at hc
    rcases List.mem_append.1 hc with hcm | hcm
    · exact .inr (hcopy hcm)
    · exact .inl (declared_renameBody.1 (mem_declared.2 ⟨lb₀, hlb₀, c, hcm, hx⟩))
  · rw [hcs] at hc
    exact .inr (hcopy hc)

/-- A renamed variable the body declares is declared by the lowered body. -/
theorem declared_lowered_of {xs : List String} {b : Body}
    {ins : List (Core.Expression.Ident × Core.Expression.Ty)} {y : Core.Expression.Ident}
    (h : y ∈ b.declared) :
    renameVar xs y ∈ (withCopies (renameBody xs b) (copyCmds ins)).declared := by
  obtain ⟨lb₀, hlb₀, c, hc, hx⟩ := mem_declared.1 (declared_renameBody.2 ⟨y, h, rfl⟩)
  obtain ⟨lb, hlb, hcs⟩ := (withCopies_blocks _ (copyCmds ins)).2.1 lb₀ hlb₀
  exact mem_declared.2 ⟨lb, hlb, c, hcs c hc, hx⟩

/-- The lowered body declares the copies when the body has its entry block. -/
theorem copies_declared {xs : List String} {b : Body}
    {ins : List (Core.Expression.Ident × Core.Expression.Ty)}
    (he : (b.cfg.blocks.lookup b.cfg.entry).isSome)
    {xt : Core.Expression.Ident × Core.Expression.Ty}
    (hxt : xt ∈ ins) : copyName xt.1 ∈ (withCopies (renameBody xs b) (copyCmds ins)).declared := by
  have he' : ((renameBody xs b).cfg.blocks.lookup (renameBody xs b).cfg.entry).isSome := by
    rw [renameBody_entry, lookup_renameBody]
    simpa using he
  obtain ⟨lb, hlb, hcs⟩ := (withCopies_blocks _ (copyCmds ins)).2.2 he'
  exact mem_declared.2 ⟨lb, hlb, _, hcs _ (List.mem_map.2 ⟨xt, hxt, rfl⟩), by simp [IRCmd.declared]⟩

/-- The lowered body has the handlers of the body. -/
theorem withCopies_handlers (xs : List String) (b : Body) (cs : List IRCmd) :
    (withCopies (renameBody xs b) cs).handlers = b.handlers := by
  unfold withCopies
  dsimp only
  split <;> rfl

/-- In a context without constrained types, a call checks none of its arguments. -/
theorem callPreChecks_nil {Γ : UnorderedProgram} (h : Γ.constrained = []) (q : ProcName)
    (args : List Expr) (md : MD) : callPreChecks Γ q args md = [] := by
  refine List.flatMap_eq_nil_iff.2 fun ⟨t?, a⟩ hm => ?_
  have ht : t? = none := by
    have h1 := (List.of_mem_zip hm).1
    unfold procConstrained at h1
    split at h1
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h1
      exact constrainedName?_nil h _
    · cases h1
  subst ht
  rfl

/-- The metadata of a renamed command is the command's. -/
theorem md_renameCmd (xs : List String) (c : IRCmd) :
    Cortex.Sem.IRCmd.md (renameCmd xs c) = Cortex.Sem.IRCmd.md c := by
  cases c with
  | cmd c => cases c <;> rfl
  | _ => rfl

/-- The output of the pass on an ordered program has the input's composites. -/
theorem run_ordered_composites {q q' : OrderedProgram} (h : run (.ordered q) = .ok (.ordered q')) :
    q'.composites = q.composites := by
  simp only [run] at h
  replace h := (Except.bind_is_ok _ _ _).mp h
  obtain ⟨ds, -, h⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq, Program.ordered.injEq] at h
  subst h
  rfl

end -- public section

end Cortex.CopyAssignedInputs
