/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.EntryReads
public import Strata.Languages.Cortex.TrivialPassesCorrect
public import Strata.Languages.Cortex.TypeCheckCorrect
public import Strata.Languages.Cortex.CopyAssignedInputsSim
import all Strata.Languages.Cortex.EntryReads
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.AST
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.Location
import all Strata.Languages.Cortex.Pipeline
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCall
import Strata.Languages.Cortex.CopyAssignedInputsProps
import Strata.Languages.Cortex.SemanticsProps
import Strata.Languages.Cortex.LangDefProps
import Strata.Languages.Core.ExpressionsProps
import Strata.Languages.Cortex.OldLoc
import all Strata.DL.Lambda.LExpr

/-! # Correctness of `EntryReads`

`EntryReads.pass` rewrites postconditions (`flatProc`) and loop invariants (`flatBody`), which a
run does not read. The erasure of a rewritten condition
is the erasure of the condition with the `old` names of the inputs of `pins` renamed to the inputs
(`LocExpr.flatAt_spec`), and it is read in the store without the names of the time stamps instead
of the one with them (`postEventsAt`). Read through that renaming, the two stores agree on every
name the erasure reads (`entryNamesOk`), when the entry store binds the inputs and the globals whose
`old` names it reads, and the stamps keep the entry store (`EntryBound`): a call binds every input
and every global it passes (`callFrame_inputs`, `callFrame_bound`), the store of an entry binds
every input (`inputsBound`) and here every global (`GlobalsRin`), and a run keeps the entry state
(`entry_run`). So the events of the postconditions are the input's up to the values of their
conditions (`SameCond`), and every other event is the input's: a run of the input is a run of the
output, by mutual induction over commands, calls and bodies (`runs_flat`).

## Key theorems

- `LocExpr.flatAt_spec`: the erasure of the rewrite is the renamed erasure.
- `eval_flatPost`: a rewritten postcondition has the value of the input's in its store.
- `entryReadsPass_overapproximates`: the pass trace-overapproximates its input, up to the values of
  the conditions of the events (`List.Rel₂ SameCond`) and equal environments that bind every
  global (`GlobalsRin`), from an entry whose frame runs the body of its procedure with its inputs
  and outputs and asserts its postconditions (`FramePre`).
-/

namespace Cortex.EntryReads

open Imperative Lambda Strata.Logic Imperative.Specification.Transform Cortex.Sem
open CopyAssignedInputs (SameCond EvRel)

public section

/-! ## The erasure -/

mutual
/-- **The rewrite of `e` at the stamp `t` has no time binder, and its erasure is the erasure of `e`
at `t` with its names renamed by `R`**, in a program without state-reading functions, for a
renaming `R` that keeps the heap variable. -/
theorem LocExpr.flatAt_spec (Γ : UnorderedProgram) (hS : Γ.stateFunctions = [])
    {R : Core.CoreIdent → Core.CoreIdent} (hR : R heapIdent = heapIdent) :
    ∀ (e : LocExpr) (t : StateLabel) (e' : LocExpr), LocExpr.flatAt R e t = some e' →
      e'.timePure = true ∧
        LocExpr.lower Γ e' = LExpr.mapFvarNames (T := Core.CoreLParams) R (LocExpr.lower Γ e t)
  | .const .., _, _, h | .bvar .., _, _, h => by
    obtain rfl := Option.some.inj h
    exact ⟨rfl, by simp only [LocExpr.lower, LExpr.mapFvarNames_const, LExpr.mapFvarNames_bvar]⟩
  | .op .., _, _, h => by
    obtain rfl := Option.some.inj h
    exact ⟨rfl, by simp only [LocExpr.lower, UnorderedProgram.findStateFunc?_eq_none hS,
      LExpr.mapFvarNames_op]⟩
  | .read m l ty, t, e', h => Location.flatAt_spec Γ hS hR m ty l t e' h
  | .abs m n ty e, t, e', h => by
    obtain ⟨e₁, h₁, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hp, hl⟩ := LocExpr.flatAt_spec Γ hS hR e t e₁ h₁
    exact ⟨hp, by simp only [LocExpr.lower, hl, LExpr.mapFvarNames_abs]⟩
  | .quant m k n ty tr e, t, e', h => by
    simp only [LocExpr.flatAt, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨hpa, hla⟩ := LocExpr.flatAt_spec Γ hS hR tr t a ha
    obtain ⟨hpb, hlb⟩ := LocExpr.flatAt_spec Γ hS hR e t b hb
    exact ⟨by simp only [LocExpr.timePure, hpa, hpb, Bool.and_self],
      by simp only [LocExpr.lower, hla, hlb, LExpr.mapFvarNames_quant]⟩
  | .app m f e, t, e', h => by
    simp only [LocExpr.flatAt, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨hpa, hla⟩ := LocExpr.flatAt_spec Γ hS hR f t a ha
    obtain ⟨hpb, hlb⟩ := LocExpr.flatAt_spec Γ hS hR e t b hb
    exact ⟨by simp only [LocExpr.timePure, hpa, hpb, Bool.and_self],
      by simp only [LocExpr.lower, hla, hlb, LExpr.mapFvarNames_app]⟩
  | .ite m c x y, t, e', h => by
    simp only [LocExpr.flatAt, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, d, hd, rfl⟩ := h
    obtain ⟨hpa, hla⟩ := LocExpr.flatAt_spec Γ hS hR c t a ha
    obtain ⟨hpb, hlb⟩ := LocExpr.flatAt_spec Γ hS hR x t b hb
    obtain ⟨hpd, hld⟩ := LocExpr.flatAt_spec Γ hS hR y t d hd
    exact ⟨by simp only [LocExpr.timePure, hpa, hpb, hpd, Bool.and_self],
      by simp only [LocExpr.lower, hla, hlb, hld, LExpr.mapFvarNames_ite]⟩
  | .eq m x y, t, e', h => by
    simp only [LocExpr.flatAt, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨hpa, hla⟩ := LocExpr.flatAt_spec Γ hS hR x t a ha
    obtain ⟨hpb, hlb⟩ := LocExpr.flatAt_spec Γ hS hR y t b hb
    exact ⟨by simp only [LocExpr.timePure, hpa, hpb, Bool.and_self],
      by simp only [LocExpr.lower, hla, hlb, LExpr.mapFvarNames_eq]⟩
/-- `LocExpr.flatAt_spec` for the read of a location. -/
theorem Location.flatAt_spec (Γ : UnorderedProgram) (hS : Γ.stateFunctions = [])
    {R : Core.CoreIdent → Core.CoreIdent} (hR : R heapIdent = heapIdent)
    (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ (l : Location) (t : StateLabel) (e' : LocExpr), Location.flatAt R m ty l t = some e' →
      e'.timePure = true ∧
        LocExpr.lower Γ e' =
          LExpr.mapFvarNames (T := Core.CoreLParams) R (Location.lower Γ m ty l t)
  | .var _, .entry, _, h | .var _, .current, _, h => by
    obtain rfl := Option.some.inj h
    exact ⟨rfl, by simp [LocExpr.lower, Location.lower, StateLabel.ident]⟩
  | .var _, .custom _, _, h => nomatch h
  | .field r f, .current, e', h => by
    obtain ⟨r', h₁, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hp, hl⟩ := LocExpr.flatAt_spec Γ hS hR r .current r' h₁
    refine ⟨hp, ?_⟩
    simp only [LocExpr.lower, Location.lower]
    split <;> simp [readT, apiCall, fieldConst, unsupportedRead, unsupportedTerm, LExpr.mkApp,
      StateLabel.ident, hR, hl]
  | .elem a i, .current, e', h => by
    simp only [Location.flatAt, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨a', ha, i', hi, rfl⟩ := h
    obtain ⟨hpa, hla⟩ := LocExpr.flatAt_spec Γ hS hR a .current a' ha
    obtain ⟨hpi, hli⟩ := LocExpr.flatAt_spec Γ hS hR i .current i' hi
    refine ⟨by simp only [LocExpr.timePure, Location.timePure, hpa, hpi, Bool.and_self], ?_⟩
    simp only [LocExpr.lower, Location.lower]
    split <;> simp [elemAtT, selectT, readT, apiCall, elemsField, unsupportedRead,
      unsupportedTerm, LExpr.mkApp, StateLabel.ident, hR, hla, hli]
  | .stateAt e t', _, e', h => by
    simpa only [Location.lower] using LocExpr.flatAt_spec Γ hS hR e t' e' h
  | .field .., .entry, _, h | .field .., .custom _, _, h | .elem .., .entry, _, h
  | .elem .., .custom _, _, h => nomatch h
end

/-! ## The value of a rewritten postcondition -/

/-- The entry store `σ₀` and the stamps `T` of a return of `p` whose postconditions are read with
the inputs `ins` and the outputs `outs`: those of `p`; the entry state of `T` has the store `σ₀`,
which binds every input and every global that a call of `p` passes (`callGlobals`) and the body of
`p`, if any, does not declare. -/
@[expose] def EntryBound (Γ : UnorderedProgram) (p : Procedure)
    (ins outs : List Core.Expression.Ident) (σ₀ : Store) (T : Stamps) : Prop :=
  ins = p.inputs.map Prod.fst ∧ outs = p.outputs.map Prod.fst ∧ T.entry.store = σ₀ ∧
    (∀ x ∈ ins, (σ₀ x).isSome) ∧
    ∀ a ∈ callGlobals Γ p, (∀ b, p.body = some b → a ∉ b.declared) → (σ₀ a).isSome

/-- The `old` names of two variables are equal only for equal variables. -/
private theorem oldIdent_inj {z w : Core.Expression.Ident} (h : oldIdent z = oldIdent w) : z = w :=
  Option.some.inj ((oldOf?_oldIdent z).symm.trans (h ▸ oldOf?_oldIdent w))

/-- The entry values of a postcondition bind the `old` name of a global or of an input that is
also an output, `x`, to the value of `x` in the entry store. -/
private theorem entryOld_old {Γ : UnorderedProgram} {ins outs : List Core.Expression.Ident}
    {σ₀ : Store} {x : Core.Expression.Ident}
    (hx : x ∈ Γ.globals.map Prod.fst ++ ins.filter (· ∈ outs)) :
    entryOld Γ ins outs σ₀ (oldIdent x) = σ₀ x := by
  unfold entryOld
  have hp : (fun g : Core.Expression.Ident => Core.CoreIdent.mkOld g.name == oldIdent x) =
      (· == x) := funext fun g => by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact ⟨oldIdent_inj, fun h => h ▸ rfl⟩
  rw [hp]
  have hs : ((Γ.globals.map Prod.fst ++ ins.filter (· ∈ outs)).find? (· == x)).isSome :=
    List.find?_isSome.2 ⟨x, hx, beq_self_eq_true x⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hs
  obtain rfl : z = x := by simpa using List.find?_some hz
  rw [hz]

/-- **The two stores of a postcondition agree on a name `entryNamesOk` admits**, read through
`pinR` in the store without the names of the time stamps. -/
private theorem postStore_pinR {Γ : UnorderedProgram} {p : Procedure} {σ₀ X : Store} {T : Stamps}
    {ins outs : List Core.Expression.Ident} (hb : EntryBound Γ p ins outs σ₀ T)
    {y : Core.Expression.Ident} (hy : (match oldOf? y with
      | none => true
      | some x => (pins Γ p).contains x ||
        (p.inputs.map Prod.fst).contains x && (p.outputs.map Prod.fst).contains x ||
        (callGlobals Γ p).contains x && p.body.all fun b => !b.declared.contains x) = true) :
    postStore (entryOld Γ ins outs σ₀) X (pinR (pins Γ p) y) =
      postStore (entryOld Γ ins outs σ₀) (T.bind X) y := by
  obtain ⟨rfl, rfl, hT, hin, hg⟩ := hb
  cases ho : oldOf? y with
  | none =>
    have hne : ∀ z, y ≠ oldIdent z := fun z h => by rw [h, oldOf?_oldIdent] at ho; cases ho
    simp only [pinR, ho, postStore, Stamps.bind_of_ne hne]
  | some x =>
    obtain rfl := oldOf?_sound ho
    simp only [ho, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hy
    by_cases hp : x ∈ pins Γ p
    · obtain ⟨hxi, hp'⟩ := List.mem_filter.1 hp
      simp only [Bool.and_eq_true] at hp'
      obtain ⟨⟨⟨⟨⟨hxo, hxg⟩, hxold⟩, hxh⟩, hoi⟩, hlab⟩ := hp'
      have hxo : x ∉ p.outputs.map Prod.fst := by simpa using hxo
      have hxg : x ∉ Γ.globals.map Prod.fst := by simpa using hxg
      have hoi : oldIdent x ∉ p.inputs.map Prod.fst := by simpa using hoi
      have hxh : x ≠ heapIdent := by simpa using hxh
      have hlab : labelOf? (oldIdent x) = none := by simpa using hlab
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hin x hxi)
      have hl : entryOld Γ (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀ x = some v := by
        have hf : (Γ.globals.map Prod.fst ++ (p.inputs.map Prod.fst).filter
            (· ∈ p.outputs.map Prod.fst)).find? (Core.CoreIdent.mkOld ·.name == x) = none :=
          List.find?_eq_none.2 fun g _ h => by
            have hx : oldOf? x = some g := by
              rw [← beq_iff_eq.1 h]; exact oldOf?_oldIdent g
            simp [hx] at hxold
        simp only [entryOld, hf, hxi, hxo, not_false_eq_true, and_self, ite_true, hv]
      have hr : entryOld Γ (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀ (oldIdent x) =
          none := by
        have hf : (Γ.globals.map Prod.fst ++ (p.inputs.map Prod.fst).filter
            (· ∈ p.outputs.map Prod.fst)).find? (Core.CoreIdent.mkOld ·.name == oldIdent x) =
            none :=
          List.find?_eq_none.2 fun g hg h => by
            obtain rfl := oldIdent_inj (beq_iff_eq.1 h)
            rcases List.mem_append.1 hg with hg | hg
            · exact hxg hg
            · exact hxo (by simpa using (List.mem_filter.1 hg).2)
        simp only [entryOld, hf, hoi, false_and, ite_false]
      simp only [pinR, oldOf?_oldIdent, List.contains_iff_mem.2 hp, ite_true, postStore, hl, hr,
        Option.some_or, Option.none_or, Stamps.bind, hlab, EntryVals.read, hxh, ite_false, hT, hv]
    · have hpin : pinR (pins Γ p) (oldIdent x) = oldIdent x := by
        simp only [pinR, oldOf?_oldIdent, List.contains_iff_mem, hp, ite_false]
      have hmem : x ∈ Γ.globals.map Prod.fst ++ (p.inputs.map Prod.fst).filter
          (· ∈ p.outputs.map Prod.fst) ∧ (σ₀ x).isSome := by
        rcases hy with (hy | ⟨hxi, hxo⟩) | ⟨hxg, hxd⟩
        · exact absurd hy hp
        · exact ⟨List.mem_append_right _ (List.mem_filter.2 ⟨hxi, decide_eq_true hxo⟩),
            hin x hxi⟩
        · refine ⟨List.mem_append_left _ ?_, hg x hxg fun b hb hd => ?_⟩
          · unfold callGlobals at hxg
            split at hxg <;> obtain ⟨g, hg', rfl⟩ := List.mem_map.1 hxg
            · exact List.mem_map_of_mem (List.mem_filter.1 hg').1
            · exact List.mem_map_of_mem hg'
          · simp [hb, hd] at hxd
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hmem.2
      simp only [hpin, postStore, entryOld_old hmem.1, hv, Option.some_or]

/-- **A rewritten postcondition has the value of the input's**, each in the store it is read in
(`postEventsAt`): without the names of the time stamps for one without a time binder, with them
otherwise, for an entry store and stamps of a return of `p` (`EntryBound`). -/
theorem eval_flatPost {Γ : UnorderedProgram} {p : Procedure} {σ₀ X : Store} {T : Stamps}
    {ins outs : List Core.Expression.Ident} (hb : EntryBound Γ p ins outs σ₀ T) (f : Fac)
    (post : Postcondition) :
    Core.Expression.eval f (if (flatPost Γ p post).cond.timePure then
        postStore (entryOld Γ ins outs σ₀) X else postStore (entryOld Γ ins outs σ₀) (T.bind X))
      (eraseExpr Γ (flatPost Γ p post).cond) =
    Core.Expression.eval f (if post.cond.timePure then
        postStore (entryOld Γ ins outs σ₀) X else postStore (entryOld Γ ins outs σ₀) (T.bind X))
      (eraseExpr Γ post.cond) := by
  unfold flatPost
  split
  · next hg =>
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_iff] at hg
    obtain ⟨⟨hS, hc⟩, hok⟩ := hg
    split
    · next e he =>
      have hR : pinR (pins Γ p) heapIdent = heapIdent := by
        simp only [pinR, show oldOf? heapIdent = none from rfl]
      obtain ⟨hp, hl⟩ := LocExpr.flatAt_spec Γ hS hR post.cond .current e he
      simp only [hp, hc, ite_true, Bool.false_eq_true, ite_false]
      rw [show eraseExpr Γ e = _ from hl]
      refine (ceval_rename f _ _ _).trans ?_
      exact Core.Expression.eval_congr _ fun y hy => postStore_pinR hb (List.all_eq_true.1 hok y hy)
    · rfl
  · rfl


/-- The label, the metadata and the mode of a postcondition are kept. -/
theorem flatPost_fields (Γ : UnorderedProgram) (p : Procedure) (post : Postcondition) :
    (flatPost Γ p post).label = post.label ∧ (flatPost Γ p post).md = post.md ∧
      (flatPost Γ p post).free = post.free := by
  unfold flatPost
  split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- The events `mk` of the rewritten postconditions are the input's up to the values of their
conditions, for an entry store and stamps of a return of `p` (`EntryBound`). -/
theorem evRel_postEventsAt {mk : EventArg Core.Expression → Event Core.Expression}
    (hmk : ∀ a b : EventArg Core.Expression, b.label = a.label → b.metadata = a.metadata →
      b.factory = a.factory → Core.Expression.eval b.factory b.store b.expr =
        Core.Expression.eval a.factory a.store a.expr → SameCond (mk a) (mk b))
    {Γ : UnorderedProgram} {p : Procedure} {σ₀ X : Store} {T : Stamps}
    {ins outs : List Core.Expression.Ident} (hb : EntryBound Γ p ins outs σ₀ T) (f : Fac) :
    ∀ L : List Postcondition,
    EvRel (postEventsAt mk Γ f (postStore (entryOld Γ ins outs σ₀) X)
        (postStore (entryOld Γ ins outs σ₀) (T.bind X)) L)
      (postEventsAt mk Γ f (postStore (entryOld Γ ins outs σ₀) X)
        (postStore (entryOld Γ ins outs σ₀) (T.bind X)) (L.map (flatPost Γ p)))
  | [] => List.Rel₂.nil
  | post :: L => by
    simp only [postEventsAt, List.map_cons] at *
    obtain ⟨hl, hm, -⟩ := flatPost_fields Γ p post
    refine .cons (hmk _ _ hl (by rw [hm]) rfl (eval_flatPost hb f post)) ?_
    exact evRel_postEventsAt hmk hb f L

/-- The postconditions of `flatProc Γ p` are those of `p`, rewritten or not. -/
theorem flatProc_cases (Γ : UnorderedProgram) (p : Procedure) :
    flatProc Γ p = { p with ensures := p.ensures.map (flatPost Γ p) } ∨ flatProc Γ p = p := by
  unfold flatProc; dsimp only; split
  · exact .inl rfl
  · exact .inr rfl

/-- `flatProc` changes nothing but the postconditions. -/
theorem flatProc_eq (Γ : UnorderedProgram) (p : Procedure) :
    flatProc Γ p = { p with ensures := (flatProc Γ p).ensures } := by
  rcases flatProc_cases Γ p with h | h <;> rw [h]

/-- `flatProc` keeps the globals a call passes. -/
theorem callGlobals_flatProc (Γ : UnorderedProgram) (p : Procedure) :
    callGlobals Γ (flatProc Γ p) = callGlobals Γ p := by
  unfold flatProc
  dsimp only
  split
  · next h =>
    simp only [callGlobals, contractGlobals, beq_iff_eq.1 h]; rfl
  · rfl

/-- The free postconditions stay free and the others stay checked. -/
theorem filter_map_flatPost (Γ : UnorderedProgram) (p : Procedure) (L : List Postcondition) :
    (L.map (flatPost Γ p)).filter (!·.free) = (L.filter (!·.free)).map (flatPost Γ p) := by
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun post _ => by simp only [Function.comp, (flatPost_fields Γ p post).2.2]

/-- The assertions of the rewritten postconditions at a normal return are the input's up to the
values of their conditions. -/
theorem evRel_ensuresEvents {Γ : UnorderedProgram} {p : Procedure} {σ₀ : Store}
    {ins outs : List Core.Expression.Ident} {s : CState} (hb : EntryBound Γ p ins outs σ₀ s.times) :
    EvRel (ensuresEvents Γ p.ensures ins outs σ₀ s)
      (ensuresEvents Γ (flatProc Γ p).ensures ins outs σ₀ s) := by
  rcases flatProc_cases Γ p with h | h <;> rw [h]
  · simp only [ensuresEvents, filter_map_flatPost]
    exact evRel_postEventsAt (mk := Event.assert) (fun _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩) hb _ _
  · exact CopyAssignedInputs.EvRel.refl _

/-- The assumptions of the rewritten postconditions at a call by the contract are the input's up
to the values of their conditions. -/
theorem evRel_assumeEnsuresEvents {Γ : UnorderedProgram} {p : Procedure} {σ₀ : Store}
    {h₀ : SemValue}
    (hb : EntryBound Γ p (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀ (Stamps.init σ₀ h₀))
    (f : Fac) (σ₁ : Store) :
    EvRel (assumeEnsuresEvents Γ p f σ₀ h₀ σ₁)
      (assumeEnsuresEvents Γ (flatProc Γ p) f σ₀ h₀ σ₁) := by
  rcases flatProc_cases Γ p with h | h <;> rw [h]
  · exact evRel_postEventsAt (mk := Event.assume) (fun _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩) hb _ _
  · exact CopyAssignedInputs.EvRel.refl _

/-- The callee's entry store of a call binds every global the call passes. -/
theorem callFrame_bound {Γ : UnorderedProgram} {f : Fac} {σ : Store} {p : Procedure}
    {args : List Expr} {lhs : List Core.Expression.Ident} {σ₀ : Store}
    (h : CallFrame Γ f σ p args lhs σ₀) : ∀ a ∈ callGlobals Γ p, (σ₀ a).isSome := by
  obtain ⟨_, _, _, σG, σI, -, hG, -, hI, -, h0⟩ := h
  intro a ha
  have h1 := (HeapExplicit.initStates_bound hG a ha).1
  have h2 : (σI a).isSome := by rw [HeapExplicit.initStates_keepBound hI h1]; exact h1
  rw [HeapExplicit.initStates_keepBound h0 h2]; exact h2

/-- The callee's entry store of a call binds every input of the callee. -/
theorem callFrame_inputs {Γ : UnorderedProgram} {f : Fac} {σ : Store} {p : Procedure}
    {args : List Expr} {lhs : List Core.Expression.Ident} {σ₀ : Store}
    (h : CallFrame Γ f σ p args lhs σ₀) : ∀ x ∈ p.inputs.map Prod.fst, (σ₀ x).isSome := by
  obtain ⟨_, _, _, σG, σI, -, -, -, hI, -, h0⟩ := h
  intro x hx
  have h1 := (HeapExplicit.initStates_bound hI x hx).1
  rw [HeapExplicit.initStates_keepBound h0 h1]; exact h1

/-! ## The entry state of a run -/

/-- The state of a configuration. -/
private def cfgSt : CConfig → CState
  | .atBlock _ _ s | .inBlock _ _ _ _ s | .returned s | .raised s _ => s

/-- The state of the result of a body. -/
private def resSt : RunResult → CState
  | .returned s | .raised s _ => s

/-- **A run keeps the entry state of the running procedure** (`CState.entry`): a command, a call,
a body and a run of a body end with the entry state they start with. -/
private theorem entry_run {Γ : UnorderedProgram} {c c' : CConfig} {evs : Trace Core.Expression}
    (h : ReflTransTrace (StepCortex Γ (EvalIRCmd Γ)) c evs c') :
    (cfgSt c').times.entry = (cfgSt c).times.entry := by
  refine (EvalIRCmd.rec_1
    (motive_1 := fun s _ s' _ _ => s'.times.entry = s.times.entry)
    (motive_2 := fun s _ _ _ _ s' _ _ => s'.times.entry = s.times.entry)
    (motive_3 := fun _ s₀ _ r _ => (resSt r).times.entry = s₀.times.entry)
    (motive_4 := fun c _ c' _ => (cfgSt c').times.entry = (cfgSt c).times.entry)
    (motive_5 := fun c _ c' _ => (cfgSt c').times.entry = (cfgSt c).times.entry)
    (motive_6 := fun c _ c' _ => (cfgSt c').times.entry = (cfgSt c).times.entry)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ h)
  all_goals intros
  all_goals first
    | rfl
    | (obtain ⟨_, _, rfl⟩ := evalCState_iff.1 ‹EvalCState _ _ _ _ _›; rfl)
    | (rcases EvalCLoc.state_eq ‹EvalCLoc _ _ _ _ _ _› with rfl | ⟨_, rfl⟩ <;> rfl)
    | (simp_all only [cfgSt, resSt]; done)

/-- A body run from the entry state of a callee with the store `σ₀` returns with the entry store
`σ₀`. -/
private theorem entry_runBody {Γ : UnorderedProgram} {p : Procedure} {σ₀ : Store} {f : Fac}
    {h₀ : SemValue} {evs : Trace Core.Expression} {sE : CState}
    (h : RunBody Γ p (.init ⟨σ₀, f⟩ h₀) evs (.returned sE)) : sE.times.entry.store = σ₀ := by
  cases h with
  | returned _ hr => exact congrArg EntryVals.store (entry_run hr)

/-! ## Runs of the rewritten program -/

section Sim

variable {Γ : UnorderedProgram} {F : Procedure → Procedure} {B : Procedure → Body → Body}

/-- `Γ` with the procedures `F p`. -/
private abbrev withF (Γ : UnorderedProgram) (F : Procedure → Procedure) : UnorderedProgram :=
  { Γ with procedures := Γ.procedures.map F }

/-- `B p` changes nothing of a body of `p` but its loop invariants. -/
private abbrev OnlyInvs (B : Procedure → Body → Body) : Prop :=
  ∀ p b, B p b = { b with invariants := (B p b).invariants }

/-- `F` changes nothing but the postconditions, and the body of `p` by `B p`. -/
private abbrev OnlyEnsures (B : Procedure → Body → Body) (F : Procedure → Procedure) : Prop :=
  ∀ p, F p = { p with ensures := (F p).ensures, body := p.body.map (B p) }

/-- A function of a procedure that reads neither its postconditions nor its body has the same
value on `F p` as on `p`. -/
private theorem F_field {α : Type} {G : Procedure → α}
    (hG : ∀ p e, G { p with ensures := e, body := p.body.map (B p) } = G p)
    (hF : OnlyEnsures B F) (p : Procedure) : G (F p) = G p := by
  rw [hF p]; exact hG p _

/-- The constrained variables of a body changed by `B` are those of the body. -/
private theorem constrainedVars_B (hB : OnlyInvs B) (Γ' : UnorderedProgram)
    (ps : List (Core.Expression.Ident × LTy)) (q : Procedure) (o : Option Body) :
    constrainedVars Γ' ps (o.map (B q)) = constrainedVars Γ' ps o := by
  cases o with
  | none => rfl
  | some b => exact (congrArg (f := fun b => constrainedVars Γ' ps (some b)) (hB q b) :)

/-- A procedure whose body `B` changes is abstract when the procedure is. -/
private theorem isAbstract_B (hB : OnlyInvs B) (p : Procedure) (e : List Postcondition) :
    Procedure.isAbstract { p with ensures := e, body := p.body.map (B p) } = p.isAbstract := by
  unfold Procedure.isAbstract
  cases p.body with
  | none => rfl
  | some b => exact (congrArg (f := Body.isOpaque) (hB p b) :)

/-- The assumptions of the constraints of the inputs of a procedure do not read its
postconditions, and read its body only through its constrained variables. -/
private theorem entryChecks_B (hB : OnlyInvs B) (Γ' : UnorderedProgram) (p : Procedure)
    (e : List Postcondition) :
    entryChecks Γ' { p with ensures := e, body := p.body.map (B p) } = entryChecks Γ' p := by
  simp only [entryChecks, constrainedVars_B hB]

/-- The CFG that runs the body `b` changed by `B` of a procedure is the one of `b`. -/
private theorem procFrame_B (hB : OnlyInvs B) (Γ' : UnorderedProgram) (p : Procedure)
    (e : List Postcondition) (b : Body) :
    (procFrame Γ' { p with ensures := e, body := p.body.map (B p) } (B p b)).cfg Γ' =
      (procFrame Γ' p b).cfg Γ' := by
  rw [hB p b]
  simp only [procFrame, procVars, exitChecks, constrainedVars_B hB, Fr.cfg, Fr.blockCmds]

private theorem findProcedure_F (hF : OnlyEnsures B F) (n : ProcName) :
    UnorderedProgram.findProcedure? { Γ with procedures := Γ.procedures.map F } n =
      (Γ.findProcedure? n).map F := by
  have hn : ((fun p => p.name == n) ∘ F) = fun p => p.name == n :=
    funext fun p => by simp only [Function.comp, F_field (G := Procedure.name) (fun _ _ => rfl) hF]
  simp only [UnorderedProgram.findProcedure?, List.find?_map, hn]

private theorem procConstrained_F (hF : OnlyEnsures B F) :
    procConstrained { Γ with procedures := Γ.procedures.map F } = procConstrained Γ := by
  funext q
  simp only [procConstrained, ← List.map_reverse, List.find?_map]
  have hn : ((fun p => p.name == q) ∘ F) = fun p => p.name == q :=
    funext fun p => by simp only [Function.comp, F_field (G := Procedure.name) (fun _ _ => rfl) hF]
  rw [hn]
  cases Γ.procedures.reverse.find? (·.name == q) with
  | none => rfl
  | some p =>
    simp only [Option.map_some, F_field (G := Procedure.inputs) (fun _ _ => rfl) hF,
      F_field (G := Procedure.outputs) (fun _ _ => rfl) hF]
    rfl

private theorem arrayTysKept_F (hB : OnlyInvs B) (hF : OnlyEnsures B F) :
    ArrayTysKept Γ (Γ.procedures.map F) := by
  intro t
  have hp : ∀ p e, procArrayTys { p with ensures := e, body := p.body.map (B p) } = procArrayTys p :=
    fun p _ => by
      unfold procArrayTys
      cases p.body with
      | none => rfl
      | some b => exact congrArg (fun b => _ ++ (some b).getD []) (congrArg bodyArrayTys (hB p b))
  have : arrayTys { Γ with procedures := Γ.procedures.map F } = arrayTys Γ := by
    simp only [arrayTys, List.flatMap_map, F_field (G := procArrayTys) hp hF]
  rw [this]

private theorem raiseSummary_F (hF : OnlyEnsures B F) (c : IRCmd) :
    raiseSummary { Γ with procedures := Γ.procedures.map F } c = raiseSummary Γ c := by
  have hs : ∀ q, raiseSummary.callSummary { Γ with procedures := Γ.procedures.map F } q =
      raiseSummary.callSummary Γ q := fun q => by
    simp only [raiseSummary.callSummary, findProcedure_F hF]
    cases Γ.findProcedure? q with
    | none => rfl
    | some p => simp only [Option.map_some, Option.bind_some,
        F_field (G := Procedure.throws) (fun _ _ => rfl) hF]
  cases c <;> simp only [raiseSummary, hs]

private theorem callFrame_F (hcg : ∀ p, callGlobals Γ (F p) = callGlobals Γ p)
    (hF : OnlyEnsures B F) (f : Fac) (σ : Store) (p : Procedure) :
    CallFrame Γ f σ (F p) = CallFrame Γ f σ p := by
  funext args lhs σ₀
  simp only [CallFrame, hcg, outOnlyLhs, chosenOutputs,
    F_field (G := Procedure.inputs) (fun _ _ => rfl) hF,
    F_field (G := Procedure.outputs) (fun _ _ => rfl) hF]

private theorem globalsBack_F (hcg : ∀ p, callGlobals Γ (F p) = callGlobals Γ p)
    (f : Fac) (p : Procedure) :
    GlobalsBack { Γ with procedures := Γ.procedures.map F } f (F p) = GlobalsBack Γ f p := by
  funext σ σE σ'
  simp only [GlobalsBack, show callGlobals { Γ with procedures := Γ.procedures.map F } (F p) =
    callGlobals Γ (F p) from rfl, hcg]

/-- **Runs of the program with the postconditions of each procedure rewritten by `F`.** A run of
`Γ` is a run of `Γ` with the procedures `F p`, which keep everything but the postconditions, the
loop invariants of their bodies (`B`) and the globals a call passes, with the events of the
postconditions related by `SameCond` when the entry store binds the globals the call passes, and
every other event the same. By mutual induction over commands, calls and bodies. -/
private theorem runs_flat (hB : OnlyInvs B) (hF : OnlyEnsures B F)
    (hcg : ∀ p, callGlobals Γ (F p) = callGlobals Γ p)
    (hens : ∀ p ins outs σ₀ s, EntryBound Γ p ins outs σ₀ s.times →
      EvRel (ensuresEvents Γ p.ensures ins outs σ₀ s) (ensuresEvents Γ (F p).ensures ins outs σ₀ s))
    (hass : ∀ p f σ₀ h₀ σ₁, EntryBound Γ p (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀
      (Stamps.init σ₀ h₀) →
        EvRel (assumeEnsuresEvents Γ p f σ₀ h₀ σ₁) (assumeEnsuresEvents Γ (F p) f σ₀ h₀ σ₁))
    {c c' : CConfig} {evs : Trace Core.Expression}
    (h : ReflTransTrace (StepCortex Γ (EvalIRCmd Γ)) c evs c') :
    ∃ evs', ReflTransTrace (StepCortex (withF Γ F)
      (EvalIRCmd (withF Γ F))) c evs' c' ∧ EvRel evs evs' := by
  have hiso : ∀ n, ((withF Γ F).findProcedure? n).isSome = (Γ.findProcedure? n).isSome :=
    fun n => by
    simp only [withF, findProcedure_F hF, Option.isSome_map]
  have hpc := procConstrained_F (Γ := Γ) hF
  have harr := arrayTysKept_F (Γ := Γ) hB hF
  have hfp : ∀ {n p}, Γ.findProcedure? n = some p → (withF Γ F).findProcedure? n = some (F p) :=
    fun h => by simp only [withF, findProcedure_F hF, h, Option.map_some]
  have hin := F_field (G := Procedure.inputs) (fun _ _ => rfl) hF
  have hout := F_field (G := Procedure.outputs) (fun _ _ => rfl) hF
  have hreq := F_field (G := Procedure.requires) (fun _ _ => rfl) hF
  have habs := F_field (G := Procedure.isAbstract) (isAbstract_B hB) hF
  have hreqE : ∀ p md f σ, requiresEvents (withF Γ F) (F p) md f σ = requiresEvents Γ p md f σ :=
    fun p md f σ => by rw [requiresEvents_procs, hF p]; rfl
  have hent : ∀ p, entryChecks (withF Γ F) (F p) = entryChecks Γ p := fun p => by
    rw [hF p, entryChecks_B hB]; rfl
  have hce := checkEvents_procs (Γ := Γ) (ps := Γ.procedures.map F)
  have hfr : ∀ p b, (procFrame (withF Γ F) (F p) (B p b)).cfg (withF Γ F) = (procFrame Γ p b).cfg Γ :=
    fun p b => by rw [hF p, procFrame_B hB, frCfg_procs hpc]; rfl
  have hbody : ∀ {p b}, p.body = some b → (F p).body = some (B p b) := fun {p _} hb => by
    rw [hF p, hb]; rfl
  refine (EvalIRCmd.rec_1
    (motive_1 := fun s c s' evs _ => ∃ evs', EvalIRCmd (withF Γ F) s c s' evs' ∧ EvRel evs evs')
    (motive_2 := fun s lhs n args md s' evs _ =>
      ∃ evs', CallProc (withF Γ F) s lhs n args md s' evs' ∧ EvRel evs evs')
    (motive_3 := fun p s₀ evs r _ => ∃ evs', RunBody (withF Γ F) (F p) s₀ evs' r ∧ EvRel evs evs')
    (motive_4 := fun c evs c' _ => ∃ evs',
      ReflTransTrace (StepCortex (withF Γ F) (EvalIRCmd (withF Γ F))) c evs' c' ∧ EvRel evs evs')
    (motive_5 := fun c evs c' _ => ∃ evs',
      StepCortex (withF Γ F) (EvalIRCmd (withF Γ F)) c evs' c' ∧ EvRel evs evs')
    (motive_6 := fun c evs c' _ => ∃ evs',
      StepCortex (withF Γ F) (EvalIRCmd (withF Γ F)) c evs' c' ∧ EvRel evs evs')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ h)
  · intro s c s' evs hev hw hr hn hh
    exact ⟨_, .baseState (Γ := (withF Γ F)) (by rw [eraseCmd_procs]; exact hev) hw
      (by rw [eraseCmd_procs]; exact hr) hn hh, CopyAssignedInputs.EvRel.refl _⟩
  · intro s c σ evs hr hev
    exact ⟨_, .check (Γ := (withF Γ F)) (by rw [eraseCmd_procs]; exact hr)
      (by rw [eraseCmd_procs]; exact hev), CopyAssignedInputs.EvRel.refl _⟩
  · intro s c σ' evs hc hn hev hw hl hr
    exact ⟨_, .baseHeap (Γ := (withF Γ F)) hc hn (by rw [eraseCmd_procs]; exact hev)
      hw hl (by rw [eraseCmd_procs]; exact hr), CopyAssignedInputs.EvRel.refl _⟩
  · intro s loc rhs md s' hn hl
    exact ⟨_, .setLoc hn (EvalCLoc.congr ceval_procs.symm rfl fieldMonoTy_procs.symm
      checkedConstraint_procs.symm hn hl), CopyAssignedInputs.EvRel.refl _⟩
  · intro s x ty inits md cd v h₁ h' σ' hc hn hw hv hu hov
    exact ⟨_, .new (Γ := (withF Γ F)) hc hn
      (by rw [newWrites_procs, listedFields_procs]; exact hw) hv hu
      (by rw [objConstrained_procs]; exact hov), CopyAssignedInputs.EvRel.refl _⟩
  · intro s x obj ty md v mty b σ' hm ho htt hv hu
    exact ⟨_, .instanceOf (Γ := (withF Γ F)) hm (by rw [ceval_procs]; exact ho)
      (by rw [typeTest_procs]; exact htt) hv hu, CopyAssignedInputs.EvRel.refl _⟩
  · intro s x ety len md t n v h' σ' hty hat hinh hl hint hnew hv hu
    rw [← negLenEvents_procs (Γ := Γ) (ps := Γ.procedures.map F)]
    exact ⟨_, .newArray (Γ := (withF Γ F)) hty ((harr _).2 hat)
      (by rw [elemInhabited_procs]; exact hinh) (by rw [ceval_procs]; exact hl) hint
      (by rw [newArr_procs harr]; exact hnew) hv hu, CopyAssignedInputs.EvRel.refl _⟩
  · intro s x arr idx ety md a i t w σ' ha hal hi hint hty hat hw hv hu
    rw [← boundsEvents_procs (Γ := Γ) (ps := Γ.procedures.map F)]
    exact ⟨_, .readElem (Γ := (withF Γ F)) (by rw [ceval_procs]; exact ha) hal
      (by rw [ceval_procs]; exact hi) hint hty ((harr _).2 hat) (by rw [eraseMono_procs]; exact hw)
      hv hu, CopyAssignedInputs.EvRel.refl _⟩
  · intro s arr idx rhs ety md a i w t h' ha hal hi hint hw hs hty hat hwt hwr
    rw [← boundsEvents_procs (Γ := Γ) (ps := Γ.procedures.map F),
      ← hce, ← checkOf_procs (Γ := Γ) (ps := Γ.procedures.map F)]
    exact ⟨_, .writeElem (Γ := (withF Γ F)) (by rw [ceval_procs]; exact ha) hal
      (by rw [ceval_procs]; exact hi) hint (by rw [ceval_procs]; exact hw) hs hty ((harr _).2 hat)
      (by rw [eraseMono_procs]; exact hwt) (by rw [eraseMono_procs]; exact hwr),
      CopyAssignedInputs.EvRel.refl _⟩
  · intro s x arr md a n σ' ha hal hn hv hu
    exact ⟨_, .arrayLength (Γ := (withF Γ F)) (by rw [ceval_procs]; exact ha) hal hn hv hu,
      CopyAssignedInputs.EvRel.refl _⟩
  · intro s x obj arr md v a b σ' ho ha hct hv hu
    exact ⟨_, .instanceOfComponent (Γ := (withF Γ F)) (by rw [ceval_procs]; exact ho)
      (by rw [ceval_procs]; exact ha) (by rw [componentTest_procs]; exact hct) hv hu,
      CopyAssignedInputs.EvRel.refl _⟩
  · intro s e md v ho hs
    exact ⟨_, .throw (Γ := (withF Γ F)) (by rw [ceval_procs]; exact ho) hs,
      CopyAssignedInputs.EvRel.refl _⟩
  · exact ⟨_, .snapshot, CopyAssignedInputs.EvRel.refl _⟩
  · intro s lhs n args md s' evs _ ih
    obtain ⟨evs', h', hr⟩ := ih
    exact ⟨evs', .call (Γ := (withF Γ F)) h', hr⟩
  · intro s lhs owner meth r rs md v t s' evs ho hd _ ih
    obtain ⟨evs', h', hr⟩ := ih
    have hpre : callPreChecks (withF Γ F) = callPreChecks Γ := by
      funext q args md; simp only [callPreChecks]; rw [hpc]; rfl
    refine ⟨_, .virtualCall (Γ := (withF Γ F)) (by rw [ceval_procs]; exact ho) hd
      (by rw [dispatch_procs hiso]; exact h'), ?_⟩
    rw [stateCheckEvents_procs (Γ := Γ) (ps := Γ.procedures.map F), hpre]
    exact (CopyAssignedInputs.EvRel.refl _).append hr
  · intro s lhs n args md p σ₀ evs sE outs σG σ' hfp' habs' hcf hs₀ hnu hrb hnd hrd hgb hrel hup
      ih
    obtain ⟨evs', h', hr⟩ := ih
    refine ⟨_, .normal (Γ := (withF Γ F)) (p := F p) (hfp hfp') (by rw [habs]; exact habs')
      (by rw [callFrame_procs, callFrame_F hcg hF]; exact hcf) hs₀
      (by rw [eraseExpr_procs, hreq]; exact hnu) h' hnd (by rw [hout]; exact hrd)
      (by rw [globalsBack_F hcg]; exact hgb) hrel hup, ?_⟩
    rw [hreqE, hce, hent, ensuresEvents_procs (Γ := Γ) (ps := Γ.procedures.map F), hin, hout]
    exact ((CopyAssignedInputs.EvRel.refl _).append hr).append
      (hens p _ _ σ₀ sE ⟨rfl, rfl, entry_runBody hrb, callFrame_inputs hcf,
        fun a ha _ => callFrame_bound hcf a ha⟩)
  · intro s lhs n args md p σ₀ evs sE v σG hfp' habs' hcf hs₀ hnu _ hnd hgb ih
    obtain ⟨evs', h', hr⟩ := ih
    refine ⟨_, .raised (Γ := (withF Γ F)) (p := F p) (hfp hfp') (by rw [habs]; exact habs')
      (by rw [callFrame_procs, callFrame_F hcg hF]; exact hcf) hs₀
      (by rw [eraseExpr_procs, hreq]; exact hnu) h' hnd (by rw [globalsBack_F hcg]; exact hgb), ?_⟩
    rw [hreqE, hce, hent]
    exact (CopyAssignedInputs.EvRel.refl _).append hr
  · intro s lhs n args md p σ₀ σ₁ outs σG σ' h' hfp' habs' hcf hs₀ hhav hh hgr hs₁ hnd hrd hgb hrel
      hup
    refine ⟨_, .abstract (Γ := (withF Γ F)) (p := F p) (hfp hfp') (by rw [habs]; exact habs')
      (by rw [callFrame_procs, callFrame_F hcg hF]; exact hcf) hs₀ (by rw [hF p]; exact hhav) hh
      (by rw [cortexGrows_procs harr]; exact hgr) hs₁ hnd (by rw [hout]; exact hrd)
      (by rw [globalsBack_F hcg]; exact hgb) hrel hup, ?_⟩
    rw [hreqE, hce, hent, assumeEnsuresEvents_procs (Γ := Γ) (ps := Γ.procedures.map F)]
    exact (CopyAssignedInputs.EvRel.refl _).append (hass p _ σ₀ _ _
      ⟨rfl, rfl, rfl, callFrame_inputs hcf, fun a ha _ => callFrame_bound hcf a ha⟩)
  · intro p b s₀ evs sE hb _ ih
    obtain ⟨evs', h', hr⟩ := ih
    refine ⟨evs', .returned (hbody hb) (by rw [hfr, hB p b]; exact h'), hr⟩
  · intro p b s₀ evs sE v hb _ ih
    obtain ⟨evs', h', hr⟩ := ih
    refine ⟨evs', .raised (hbody hb) (by rw [hfr, hB p b]; exact h'), hr⟩
  · exact fun c => ⟨[], .refl c, List.Rel₂.nil⟩
  · intro x e y r z _ _ ih ih'
    obtain ⟨e₁, h₁, r₁⟩ := ih
    obtain ⟨e₂, h₂, r₂⟩ := ih'
    exact ⟨_, .step _ _ _ _ _ h₁ h₂, r₁.append r₂⟩
  · exact fun _ ih => ih
  · intro cfg t c cs tr s s' v evs ty h blk _ hx hty hl hhf ih
    obtain ⟨evs', h', hr⟩ := ih
    exact ⟨evs', .cmd_caught h' hx hty hl (by rw [handlerFor_procs]; exact hhf), hr⟩
  · intro cfg t c cs tr s s' v evs ty th blk _ hx hty hl hhf hth ih
    obtain ⟨evs', h', hr⟩ := ih
    exact ⟨evs', .cmd_uncaught_throws h' hx hty hl (by rw [handlerFor_procs]; exact hhf) hth, hr⟩
  · intro cfg t c cs tr s s' v evs ty blk _ hx hty hl hhf hth ih
    obtain ⟨evs', h', hr⟩ := ih
    have hu : uncaughtEvents (withF Γ F) s'.env.factory s'.env.store c =
        uncaughtEvents Γ s'.env.factory s'.env.store c := by
      simp only [uncaughtEvents, raiseSummary_F hF]
    refine ⟨_, .cmd_uncaught_nothrows h' hx hty hl (by rw [handlerFor_procs]; exact hhf) hth, ?_⟩
    rw [hu]
    exact hr.append (CopyAssignedInputs.EvRel.refl _)
  · intro cfg t lhs args md cs tr s p a n x ty pre y w σ' hfp' hin' ha hn hpre hun hl hst hsafe hu
    rw [← unwrapEvent_procs (Γ := Γ) (ps := Γ.procedures.map F)]
    exact ⟨_, .unwrapNull (p := F p) (hfp hfp') (by rw [hin]; exact hin') ha
      (by rw [ceval_procs]; exact hn) (by rw [hreq]; exact hpre)
      (by rw [unwrapFails_procs]; exact hun) hl hst hsafe hu, CopyAssignedInputs.EvRel.refl _⟩
  · exact fun hl => ⟨_, .base (.fetch hl), CopyAssignedInputs.EvRel.refl _⟩
  · intro cfg t c cs tr f m m' evs _ ih
    obtain ⟨evs', h', hr⟩ := ih
    exact ⟨evs', .base (.step_cmd h'), hr⟩
  · intro cfg t c lt lf md f m hcond
    exact ⟨_, .base (.goto_true (by simp only [cortexGuard, ceval_procs]; exact hcond)),
      CopyAssignedInputs.EvRel.refl _⟩
  · intro cfg t c lt lf md f m hcond
    exact ⟨_, .base (.goto_false (by simp only [cortexGuard, ceval_procs]; exact hcond)),
      CopyAssignedInputs.EvRel.refl _⟩
  · exact ⟨_, .base .nondet_true, CopyAssignedInputs.EvRel.refl _⟩
  · exact ⟨_, .base .nondet_false, CopyAssignedInputs.EvRel.refl _⟩
  · exact ⟨_, .base .finish, CopyAssignedInputs.EvRel.refl _⟩

/-- The initial-environment well-formedness of a run carries over to a program with other
procedures that have the parameters of procedures of `Γ` and their bodies with the loop invariants
changed by `B`, the procedure of each name the one of `Γ` of that name. -/
private theorem initEnvWF_B {ps : List Procedure} (hB : OnlyInvs B) (harr : ArrayTysKept Γ ps)
    (hps : ∀ p ∈ ps, ∃ q ∈ Γ.procedures,
      p.inputs = q.inputs ∧ p.outputs = q.outputs ∧ p.body = q.body.map (B q))
    (hfind : ∀ n p, UnorderedProgram.findProcedure? { Γ with procedures := ps } n = some p →
      ∃ q, Γ.findProcedure? n = some q ∧ p.inputs = q.inputs ∧ p.outputs = q.outputs)
    {params : Core.Logic.InitEnvWFParams} {fr : Frame} {ρ : Imperative.Env Core.Expression}
    (h : CortexInitEnvWF Γ params fr ρ) :
    CortexInitEnvWF { Γ with procedures := ps } params fr ρ where
  toWellFormedSemanticEval := h.toWellFormedSemanticEval
  storeWellDefined := h.storeWellDefined
  refTag := refTag_procs harr h.refTag
  heapApi := heapApi_procs harr h.heapApi
  procsWF p hp b hb := by
    obtain ⟨q, hq, hi, ho, hbq⟩ := hps p hp
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 (hbq ▸ hb)
    rw [hi, ho, checkHandlers_procs, hB q b']
    exact h.procsWF q hq b' hb'
  entryHandlers := h.entryHandlers
  entryReadsDefined := h.entryReadsDefined
  entryDeclaredUndefined := h.entryDeclaredUndefined
  globalsTyped := by rw [eraseTy_procs]; exact h.globalsTyped
  paramsTyped p hp xt hx v hv := by
    obtain ⟨q, hq, hi, ho⟩ := hfind _ p hp
    rw [eraseTy_procs]
    exact h.paramsTyped q hq xt (hi ▸ ho ▸ hx) v hv
  inputsBound := Frame.inputsBound_of (st := fr) rfl (fun p hp => by
    obtain ⟨q, hq, hi, -⟩ := hfind _ p hp
    exact ⟨q, hq, by rw [hi]⟩) (fun _ h => h) h.inputsBound
  entryHeap := h.entryHeap
  entryRefsBound p hp hin x hx := by
    obtain ⟨q, hq, hi, -⟩ := hfind _ p hp
    have hr : refInputs { Γ with procedures := ps } p = refInputs Γ q := by
      simp only [refInputs, safeMono?, eraseTy_procs, hi]
    exact h.entryRefsBound q hq (hi ▸ hin) x (hr ▸ hx)
  reservedFresh := h.reservedFresh

end Sim

/-- `flatAll` keeps the globals a call passes. -/
theorem callGlobals_flatAll (Γ : UnorderedProgram) (p : Procedure) :
    callGlobals Γ (flatAll Γ p) = callGlobals Γ p := by
  rw [← callGlobals_flatProc Γ p]
  rcases flatProc_cases Γ p with h | h <;>
    simp only [flatAll, h, callGlobals, contractGlobals, Procedure.contractReads,
      Procedure.modifiesOf, Option.isNone_map]

/-! ## The pass -/

/-- The entry of the output of `EntryReads.pass` on `Γ` for the entry `st` of `Γ`: the frame of
`st`, and the rewritten postconditions of its procedure (`flatProc`). -/
@[expose] def entryFrame (Γ : UnorderedProgram) (st : Entry) : Option Entry :=
  some { st with ensures := match Γ.findProcedure? st.frame.proc with
    | some p => (flatProc Γ p).ensures
    | none => st.ensures }

/-- The erasure in the part of a program the relation reads is the program's. -/
theorem eraseExpr_ctx (Γ : UnorderedProgram) :
    eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ :=
  funext fun e => LocExpr.lower_congr (Γ := Γ) (Γ' := (Program.unordered Γ).ctx)
    (HeapExplicit.eraseMono_congr rfl rfl) (fun _ => rfl) rfl e

/-- `ensuresEvents` in the part of a program the relation reads is the program's. -/
theorem ensuresEvents_ctx (Γ : UnorderedProgram) :
    ensuresEvents (Program.unordered Γ).ctx = ensuresEvents Γ := by
  funext ens ins outs σ₀ s; simp only [ensuresEvents, postEventsAt, eraseExpr_ctx]; rfl

/-- `assumeEnsuresEvents` in the part of a program the relation reads is the program's. -/
theorem assumeEnsuresEvents_ctx (Γ : UnorderedProgram) :
    assumeEnsuresEvents (Program.unordered Γ).ctx = assumeEnsuresEvents Γ := by
  funext p f σ₀ h₀ σ₁; simp only [assumeEnsuresEvents, postEventsAt, eraseExpr_ctx]; rfl

/-- The entry `st` runs the body of its procedure and asserts its postconditions
(`TypeCheck.FramePre`), and its frame has the inputs and the outputs of its procedure. -/
@[expose] def FramePre (Γ : UnorderedProgram) (st : Entry) : Prop :=
  TypeCheck.FramePre Γ st ∧ ∀ p, Γ.findProcedure? st.frame.proc = some p →
    p.inputs.map Prod.fst = st.frame.inputs ∧ p.outputs.map Prod.fst = st.frame.outputs

/-- The initial environments are equal, and the store binds every global of `Γ`. -/
@[expose] def GlobalsRin (Γ : UnorderedProgram) (ρ ρ' : Imperative.Env Core.Expression) : Prop :=
  ρ = ρ' ∧ ∀ g ∈ Γ.globals, (ρ.store g.1).isSome

/-- **`EntryReads.pass` trace-overapproximates its input**, up to the values of the conditions of
the events (`SameCond`) and equal environments: from the same initial environment, which binds
every global (`GlobalsRin`), every run of `Γ` from an entry whose frame runs the body of its
procedure with its inputs and outputs and asserts its postconditions (`FramePre`) has a run of
the output from the entry with the rewritten postconditions (`entryFrame`), event by event with
conditions of the same values, and a run that ends has one that ends in the same environment; the
initial environment is well formed for the output. -/
theorem entryReadsPass_overapproximates {Γ : UnorderedProgram} {q : Program}
    (h : pass.run (.unordered Γ) = .ok q) (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTracesUptoWhen (List.Rel₂ SameCond) (GlobalsRin Γ) (· = ·)
      (EventLang.cortex (.unordered Γ)) (EventLang.cortex q) (entryFrame Γ)
      (FramePre Γ) params params := by
  simp only [pass, Pass.onUnordered, Except.map, Functor.map, Except.ok.injEq] at h
  subst h
  let Γc := (Program.unordered Γ).ctx
  have hB : OnlyInvs (flatBody Γ) := fun _ _ => rfl
  have hF : OnlyEnsures (flatBody Γ) (flatAll Γ) := fun p => by unfold flatAll; rw [flatProc_eq Γ p]
  have hq : (Program.unordered (run Γ)).ctx = withF Γc (flatAll Γ) := rfl
  have hcg : ∀ p, callGlobals Γc (flatAll Γ p) = callGlobals Γc p := callGlobals_flatAll Γ
  have hens : ∀ p ins outs σ₀ s, EntryBound Γc p ins outs σ₀ s.times →
      EvRel (ensuresEvents Γc p.ensures ins outs σ₀ s)
        (ensuresEvents Γc (flatAll Γ p).ensures ins outs σ₀ s) := fun p ins outs σ₀ s hb => by
    rw [ensuresEvents_ctx]; exact evRel_ensuresEvents (Γ := Γ) hb
  have hass : ∀ p f σ₀ h₀ σ₁, EntryBound Γc p (p.inputs.map Prod.fst) (p.outputs.map Prod.fst)
      σ₀ (Stamps.init σ₀ h₀) → EvRel (assumeEnsuresEvents Γc p f σ₀ h₀ σ₁)
        (assumeEnsuresEvents Γc (flatAll Γ p) f σ₀ h₀ σ₁) := fun p f σ₀ h₀ σ₁ hb => by
    rw [assumeEnsuresEvents_ctx]
    exact evRel_assumeEnsuresEvents (Γ := Γ) hb f σ₁
  intro st st' hT ⟨⟨p, hfp, hpb, hpe⟩, hio⟩ ρ₀ ρ₀' ⟨hρ, hgl⟩ hwf
  subst hρ
  obtain ⟨hins, houts⟩ := hio p hfp
  simp only [entryFrame, hfp] at hT
  obtain rfl := Option.some.inj hT
  have hfp' : Γc.findProcedure? st.frame.proc = some p := hfp
  have hcfg : st.frame.entryCfg (withF Γc (flatAll Γ)) ρ₀ = st.frame.entryCfg Γc ρ₀ := by
    simp only [Frame.entryCfg, Frame.toFr, Frame.procOf, findProcedure_F hF, hfp',
      Option.map_some]
    rw [hF p, frCfg_procs (Γ := Γc) (procConstrained_F hF)]; rfl
  have hinb : ∀ x ∈ st.frame.inputs, (ρ₀.store x).isSome := fun x hx => by
    rw [← hins] at hx
    obtain ⟨xt, hxt, rfl⟩ := List.mem_map.1 hx
    exact hwf.inputsBound xt (by unfold Frame.procOf; rw [hfp']; exact hxt)
  have hgb : ∀ a ∈ callGlobals Γ p, (ρ₀.store a).isSome := fun a ha => by
    unfold callGlobals at ha
    split at ha <;> obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha
    · exact hgl g (List.mem_filter.1 hg).1
    · exact hgl g hg
  have hrun : ∀ {τ d}, (EventLang.cortex (.unordered Γ)).traceStar
      ((EventLang.cortex (.unordered Γ)).stmtCfg st ρ₀) τ d →
      ∃ d' τ', (EventLang.cortex (.unordered (run Γ))).traceStar
        ((EventLang.cortex (.unordered (run Γ))).stmtCfg
          { st with ensures := (flatProc Γ p).ensures } ρ₀) τ' d' ∧
        List.Rel₂ SameCond τ τ' ∧ ∀ ρ, d = .done ρ → d' = .done ρ := by
    intro τ d htr
    have hlift : ∀ {c τ'}, ReflTransTrace (StepCortex (withF Γc (flatAll Γ))
        (EvalIRCmd (withF Γc (flatAll Γ)))) (st.frame.entryCfg Γc ρ₀) τ' c →
        ReflTransTrace (StepCortex (Program.unordered (run Γ)).ctx
          (EvalIRCmd (Program.unordered (run Γ)).ctx))
          (st.frame.entryCfg (Program.unordered (run Γ)).ctx ρ₀) τ' c := fun h => by
      rw [hq, hcfg]; exact h
    rcases StepProc.run_cases htr with ⟨c, rfl, h'⟩ | ⟨s, evs₁, rfl, h', rfl⟩
    · obtain ⟨τ', h'', hr⟩ := runs_flat hB hF hcg hens hass h'
      exact ⟨_, τ', StepProc.run_running (hlift h''), hr, fun _ h => nomatch h⟩
    · obtain ⟨τ', h'', hr⟩ := runs_flat hB hF hcg hens hass h'
      refine ⟨_, _, StepProc.run_done (hlift h''), hr.append ?_, fun _ h => h⟩
      rw [hq, ensuresEvents_procs (Γ := Γc) (ps := Γc.procedures.map (flatAll Γ)),
        ensuresEvents_ctx, ← hpe]
      exact evRel_ensuresEvents ⟨hins.symm, houts.symm,
        congrArg EntryVals.store (entry_run h'), hinb, fun a ha _ => hgb a ha⟩
  have hterm : ∀ ρ' τ, (EventLang.cortex (.unordered Γ)).traceStar
      ((EventLang.cortex (.unordered Γ)).stmtCfg st ρ₀) τ (.done ρ') →
      ∃ ρ'' τ', (EventLang.cortex (.unordered (run Γ))).traceStar
        ((EventLang.cortex (.unordered (run Γ))).stmtCfg
          { st with ensures := (flatProc Γ p).ensures } ρ₀) τ' (.done ρ'') ∧
        ρ' = ρ'' ∧ List.Rel₂ SameCond τ τ' := by
    intro ρ' τ htr
    obtain ⟨d', τ', htr', hrel, hd⟩ := hrun htr
    exact ⟨ρ', τ', hd ρ' rfl ▸ htr', rfl, hrel⟩
  refine ⟨fun cfg τ htr => (hrun htr).elim fun d' ⟨τ', h1, h2, _⟩ => ⟨d', τ', h1, h2⟩, hterm,
    fun _ ρ' τ htr => hterm ρ' τ htr, ?_⟩
  show CortexInitEnvWF (withF Γc (flatAll Γ)) params st.frame ρ₀
  refine initEnvWF_B hB (arrayTysKept_F hB hF) (fun p₂ hp₂ => ?_) (fun n p₂ hp₂ => ?_) hwf
  · obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.1 hp₂
    rw [hF q₂]; exact ⟨q₂, hq₂, rfl, rfl, rfl⟩
  · rw [findProcedure_F hF] at hp₂
    obtain ⟨q₂, hq₂, rfl⟩ := Option.map_eq_some_iff.1 hp₂
    rw [hF q₂]; exact ⟨q₂, hq₂, rfl, rfl⟩

end -- public section

end Cortex.EntryReads
