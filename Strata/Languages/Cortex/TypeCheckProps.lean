/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.TypeCheck
public import Strata.Languages.Cortex.Pipeline
import all Strata.Languages.Cortex.Pipeline
import all Strata.Languages.Cortex.TrivialPassesCorrect
import all Strata.Languages.Cortex.TypeCheck
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Module
import Strata.Languages.Cortex.LowerDynamicProps
import Strata.DL.Lambda.LExprTypeSpecProps
public import Strata.DL.Lambda.LExprTGroundProps
import all Strata.DL.Lambda.LExprTGroundProps
import Strata.Util.Tactics
import Strata.Util.ExceptProps
import all Strata.DL.Lambda.LExprT
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LExprTProps
import all Strata.DL.Lambda.LExprTypeSpec
import all Strata.DL.Lambda.LExprTypeSpecProps
import all Strata.DL.Lambda.LTyUnify
public import Strata.Transform.Specification
import all Strata.DL.Lambda.LExprTypeEnv
import Strata.DL.Lambda.LTyUnifyProps
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String

/-! # Properties of the Cortex type checker

The type checker writes the types of the annotations it infers in its own reading of types
(`TypeCheck.eraseMono`): the relation's reading (`Sem.eraseMono`), with the types the relation
reads as `$Composite` written `$AnyComposite`. The relation reads such an annotation again, so
the two readings agree when the relation's reading is idempotent and no constrained type is
named like a type the checker writes.

## Key theorems

- `eraseMono_source`: the relation reads a type the checker writes for `t` as it reads `t`.
- `constrainedOk_spec`: the check `constrainedOk` gives the premises of `eraseMono_source`.
- `eraseMono_source_of_ok`: `eraseMono_source` for a program the check accepts.
- `groundAnnotsPass_ok`, `groundAnnotsPass_overapproximates`: the same for `groundAnnotsPass`,
  whose check is `programAnnotsGround`.
- `constrainedTypesPass_ok`, `constrainedTypesPass_overapproximates`: a program the pass
  `constrainedTypesPass` accepts is its input, which the check accepts, and the pass
  trace-overapproximates its input.
- `quantRangesPass_ok`, `quantRangesPass_overapproximates`: a program the pass `quantRangesPass`
  accepts is its input, and the pass trace-overapproximates its input.
- `annotateIn_rel`: the checker's annotation of an expression is the expression up to the
  annotations of its free variables, as the relation reads both.
- `TimeFacts.meet_eq`: the time-bind check's meet, which tests membership by hash sets, is the
  meet by list membership.

## Key definitions

- `TypeCheck.SourceNamesFree`: no constrained type is named `$Composite`, `$AnyComposite` or like
  the constrained type of an array type.
-/

namespace Cortex.TypeCheck

open Lambda Cortex.Sem

public section

/-- No constrained type of `Γ` is named `$Composite`, `$AnyComposite`, or with the prefix
`Array$` of the constrained types of array types (`conTyName?`): the relation then reads each type
the checker writes for a reference as `$Composite`. -/
@[expose] def SourceNamesFree (Γ : UnorderedProgram) : Prop :=
  ∀ c ∈ Γ.constrained, c.name ≠ "$Composite" ∧ c.name ≠ "$AnyComposite" ∧
    ¬ "Array$".isPrefixOf c.name

/-- `refsToList` maps `refsTo`. -/
private theorem refsToList_eq (F : Form) (Γ : UnorderedProgram) (ts : List LMonoTy) :
    refsToList F Γ ts = ts.map (refsTo F Γ) := by
  induction ts <;> simp_all [refsToList]

variable {Γ : UnorderedProgram}

/-- The relation reads the nullary type `n` as itself when no constrained type is named `n`. -/
private theorem cvt_nullary (h : ∀ c ∈ Γ.constrained, c.name ≠ n) :
    constrainedValueTy Γ.constrained (.tcons n []) = .tcons n [] := by
  simp [constrainedValueTy, LowerDynamic.constrainedBase_none h]

/-- The name of the constrained type of an array type has the prefix `Array$`. -/
private theorem array_pfx (e : LMonoTy) : "Array$".isPrefixOf (mangledName (.tcons "Array" [e])) := by
  obtain ⟨r, h⟩ : ∃ r, mangledName (.tcons "Array" [e]) = "Array$" ++ r := by
    by_cases hc : codedArray "Array" [e]
    · exact ⟨"$" ++ String.ofList (tyCode (.tcons "Array" [e])),
        String.toList_inj.1 (by simp [mangledName, hc])⟩
    · exact ⟨mangledName e, by simp [mangledName, mangledNames, hc]⟩
  rw [h]
  unfold String.isPrefixOf
  rw [String.startsWith_string_iff]
  simp [String.toList_append]

/-- The relation reads an array type as `$Composite` when no constrained type is named like the
constrained type of an array type. -/
private theorem arrayValueTy_free (hΓ : SourceNamesFree Γ) (e : LMonoTy) :
    arrayValueTy Γ.constrained (.tcons "Array" [e]) = compositeTy := by
  rw [arrayValueTy, LowerDynamic.constrainedBase_none fun c hc he =>
    (hΓ c hc).2.2 (he ▸ array_pfx e)]
  rfl

/-- `eraseRefs` on a nullary type. -/
private theorem eraseRefs_nullary (n : String) :
    eraseRefs Γ (.tcons n []) = if isRefName Γ n then compositeTy else .tcons n [] := by
  simp [eraseRefs, eraseRefsList]

/-- `eraseRefs` on a type with arguments. -/
private theorem eraseRefs_cons (n : String) (x : LMonoTy) (xs : List LMonoTy) :
    eraseRefs Γ (.tcons n (x :: xs)) = .tcons n ((x :: xs).map (eraseRefs Γ)) := by
  simp [eraseRefs, LowerDynamic.eraseRefsList_eq]

/-- An array type has exactly one argument. -/
private theorem arrayElem_none {l : List LMonoTy} (h : ¬ (n = "Array" ∧ l.length = 1)) :
    arrayElem? (.tcons n l) = none := by
  unfold arrayElem?
  split <;> simp_all

/-- `constrainedValueTy` on a type with arguments. -/
private theorem cvt_args (cs : List ConstrainedDecl) (n : String) {l : List LMonoTy} (hl : l ≠ []) :
    constrainedValueTy cs (.tcons n l) =
      if (arrayElem? (.tcons n l)).isSome then arrayValueTy cs (.tcons n l)
      else .tcons n (l.map (constrainedValueTy cs)) := by
  cases l
  · contradiction
  · exact LowerDynamic.constrainedValueTy_cons ..

/-- The relation reads a type with the types it reads as `$Composite` written `$AnyComposite` as
it reads the type with those types written `$Composite`. -/
private theorem refsTo_read (hΓ : SourceNamesFree Γ) (u : LMonoTy) :
    eraseRefs Γ (constrainedValueTy Γ.constrained (refsTo .source Γ u)) =
      eraseRefs Γ (constrainedValueTy Γ.constrained (eraseRefs Γ u)) := by
  match u with
  | .ftvar _ | .bitvec _ => simp [refsTo, eraseRefs]
  | .tcons n [] =>
    have hc : ∀ m, m = "$Composite" ∨ m = "$AnyComposite" → ∀ c ∈ Γ.constrained, c.name ≠ m := by
      rintro m (rfl | rfl) c hc <;> simp [hΓ c hc]
    by_cases hr : (isRefName Γ n || n == "$Composite") = true
    · have hl : refsTo .source Γ (.tcons n []) = .tcons "$AnyComposite" [] := by
        simp [refsTo, hr, Form.source]
      have he : eraseRefs Γ (.tcons n []) = .tcons "$Composite" [] := by
        rw [eraseRefs_nullary]
        split
        · rfl
        · simp_all
      rw [hl, he, cvt_nullary (hc _ (.inr rfl)), cvt_nullary (hc _ (.inl rfl)), eraseRefs_nullary,
        eraseRefs_nullary]
      simp [isRefName, compositeTy]
    · simp only [Bool.not_eq_true] at hr
      have hl : refsTo .source Γ (.tcons n []) = .tcons n [] := by
        simp [refsTo, hr, refsToList]
      have hn : isRefName Γ n = false := by simpa using (Bool.or_eq_false_iff.1 hr).1
      rw [hl, eraseRefs_nullary n, hn]
      rfl
  | .tcons n (x :: xs) =>
    have hl : refsTo .source Γ (.tcons n (x :: xs)) = .tcons n ((x :: xs).map (refsTo .source Γ)) := by
      simp [refsTo, refsToList_eq]
    rw [hl, eraseRefs_cons, cvt_args _ _ (by simp), cvt_args _ _ (by simp)]
    by_cases ha : n = "Array" ∧ xs = []
    · obtain ⟨rfl, rfl⟩ := ha
      simp [arrayElem?, arrayValueTy_free hΓ]
    · have ha' : ¬ (n = "Array" ∧ (x :: xs).length = 1) := by simpa using ha
      rw [arrayElem_none (by simpa using ha'), arrayElem_none (by simpa using ha')]
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, List.map_cons, eraseRefs_cons,
        List.map_map]
      congr 2
      · exact refsTo_read hΓ x
      · exact List.map_congr_left fun y hy => refsTo_read hΓ y
termination_by u
decreasing_by
  all_goals simp_wf
  · omega
  · have := List.sizeOf_lt_of_mem hy
    omega

/-- **The relation reads a type the checker writes for `t` as it reads `t`**, for a program
whose constrained types are not named like the types the checker writes (`SourceNamesFree`) and
whose reading of types by the relation is idempotent. -/
theorem eraseMono_source (hΓ : SourceNamesFree Γ)
    (hidem : ∀ t, Sem.eraseMono Γ (Sem.eraseMono Γ t) = Sem.eraseMono Γ t) (t : LMonoTy) :
    Sem.eraseMono Γ (TypeCheck.eraseMono .source Γ t) = Sem.eraseMono Γ t := by
  rw [← hidem t]
  exact refsTo_read hΓ _

/-! ## The check of constrained types -/

/-- `plainTyList` checks each type of a list. -/
private theorem plainTyList_iff (cs : List ConstrainedDecl) (ts : List LMonoTy) :
    plainTyList cs ts = true ↔ ∀ t ∈ ts, plainTy cs t = true := by
  induction ts <;> simp_all [plainTyList]

/-- A nullary type is plain when no constrained type has its name. -/
private theorem plainTy_nullary {cs : List ConstrainedDecl} {n : String} :
    plainTy cs (.tcons n []) = true ↔ ∀ c ∈ cs, c.name ≠ n := by
  simp [plainTy]

/-- The relation reads a plain type as itself. -/
private theorem plain_cvt (t : LMonoTy) (h : plainTy Γ.constrained t = true) :
    constrainedValueTy Γ.constrained t = t := by
  match t with
  | .ftvar _ | .bitvec _ => rw [constrainedValueTy] <;> simp
  | .tcons n [] => exact cvt_nullary (plainTy_nullary.1 h)
  | .tcons n (x :: xs) =>
    simp only [plainTy, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    rw [cvt_args _ _ (List.cons_ne_nil x xs), h.1]
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, LMonoTy.tcons.injEq, true_and]
    refine (List.map_congr_left fun y hy => ?_).trans (List.map_id _)
    exact plain_cvt y ((plainTyList_iff _ _).1 h.2 y hy)
termination_by t
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem hy
  simp only [List.cons.sizeOf_spec] at *
  omega

/-- A type with arguments that is no array type stays so after a map of its arguments. -/
private theorem arrayElem_none_map {l : List LMonoTy} (h : arrayElem? (.tcons n l) = none)
    (f : LMonoTy → LMonoTy) : arrayElem? (.tcons n (l.map f)) = none :=
  arrayElem_none fun ⟨hn, hl⟩ => by
    rw [List.length_map] at hl
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
    subst hn
    cases h

/-- Reading references as `$Composite` keeps a type plain when no constrained type is named
`$Composite`. -/
private theorem plain_eraseRefs (hC : ∀ c ∈ Γ.constrained, c.name ≠ "$Composite") (t : LMonoTy)
    (h : plainTy Γ.constrained t = true) : plainTy Γ.constrained (eraseRefs Γ t) = true := by
  match t with
  | .ftvar _ | .bitvec _ => simpa [eraseRefs] using h
  | .tcons n [] =>
    rw [eraseRefs_nullary]
    split
    · exact plainTy_nullary.2 hC
    · exact h
  | .tcons n (x :: xs) =>
    simp only [plainTy, Bool.and_eq_true] at h
    rw [eraseRefs_cons]
    simp only [List.map_cons, plainTy, Bool.and_eq_true, Option.isNone_iff_eq_none] at h ⊢
    rw [← List.map_cons]
    refine ⟨arrayElem_none_map h.1 _, (plainTyList_iff _ _).2 fun y hy => ?_⟩
    rw [List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact plain_eraseRefs hC z ((plainTyList_iff _ _).1 h.2 z hz)
termination_by t
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem hz
  simp only [List.cons.sizeOf_spec] at *
  omega

/-- Reading references as `$Composite` is idempotent. -/
private theorem eraseRefs_idem (t : LMonoTy) : eraseRefs Γ (eraseRefs Γ t) = eraseRefs Γ t := by
  match t with
  | .ftvar _ | .bitvec _ => simp [eraseRefs]
  | .tcons n [] =>
    rw [eraseRefs_nullary n]
    split
    · rw [compositeTy, eraseRefs_nullary]
      split <;> rfl
    · rw [eraseRefs_nullary, ite_eq_right_iff.2 fun h => absurd h ‹_›]
  | .tcons n (x :: xs) =>
    rw [eraseRefs_cons, List.map_cons, eraseRefs_cons, ← List.map_cons, List.map_map]
    congr 1
    exact List.map_congr_left fun y hy => eraseRefs_idem y
termination_by t
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem hy
  simp only [List.cons.sizeOf_spec] at *
  omega

/-- The constrained base of a name is none, within some fuel, only when no constrained type has
that name. -/
private theorem constrainedBase_succ_none {cs : List ConstrainedDecl} {n : String} {f : Nat}
    (h : constrainedBase cs n (f + 1) = none) : ∀ c ∈ cs, c.name ≠ n := by
  intro c hc he
  simp only [constrainedBase] at h
  split at h
  · rename_i hf
    exact List.find?_eq_none.1 hf c hc (by simp [he])
  · split at h
    · rename_i b _
      cases hb : constrainedBase cs b f <;> simp [hb] at h
    · cases h

/-- The chain of bases that `chainOk` accepts ends at an array type or at a plain type. -/
private theorem chainOk_base {cs : List ConstrainedDecl} :
    ∀ (f : Nat) (n : String) (r : LMonoTy), chainOk cs n f = true →
      constrainedBase cs n f = some r → (arrayElem? r).isSome ∨ plainTy cs r = true
  | 0, _, _, _, h => by cases h
  | f + 1, n, r, hc, h => by
    simp only [constrainedBase, chainOk] at hc h
    split at h
    · cases h
    · rename_i c hfc
      simp only [hfc] at hc
      generalize c.base = B at h hc
      obtain ⟨vs, t⟩ := B
      match t with
      | .ftvar _ | .bitvec _ | .tcons _ (_ :: _) =>
        simp only [Option.some.injEq] at h hc
        subst h
        simpa [Bool.or_eq_true] using hc
      | .tcons b [] =>
        simp only at h hc
        cases hb : constrainedBase cs b f with
        | some r' =>
          simp only [hb, Option.orElse, Option.some.injEq] at h
          exact h ▸ chainOk_base f b r' hc hb
        | none =>
          simp only [hb, Option.orElse, Option.some.injEq] at h
          subst h
          right
          cases f with
          | zero => simpa [chainOk, plainTy] using hc
          | succ f => exact plainTy_nullary.2 (constrainedBase_succ_none hb)

/-- Under the check, the relation reads every type as a plain type. -/
private theorem plain_cvt_out (hΓ : SourceNamesFree Γ)
    (hch : ∀ c ∈ Γ.constrained, chainOk Γ.constrained c.name 32 = true) (t : LMonoTy) :
    plainTy Γ.constrained (constrainedValueTy Γ.constrained t) = true := by
  have hC : plainTy Γ.constrained compositeTy = true :=
    plainTy_nullary.2 fun c hc => (hΓ c hc).1
  have hA : ∀ b, (arrayElem? b).isSome → arrayValueTy Γ.constrained b = compositeTy := by
    intro b hb
    unfold arrayElem? at hb
    split at hb
    · exact arrayValueTy_free hΓ _
    · cases hb
  match t with
  | .ftvar _ | .bitvec _ => rw [constrainedValueTy] <;> simp [plainTy]
  | .tcons n [] =>
    rw [constrainedValueTy]
    cases hb : constrainedBase Γ.constrained n 32 with
    | none =>
      exact plainTy_nullary.2 (constrainedBase_succ_none hb)
    | some b =>
      have hn : ∃ c ∈ Γ.constrained, c.name = n := Classical.byContradiction fun hn => by
        rw [LowerDynamic.constrainedBase_none fun k hk he => hn ⟨k, hk, he⟩] at hb
        cases hb
      obtain ⟨c, hc, rfl⟩ := hn
      simp only [Option.map, Option.getD]
      split
      · rw [hA b ‹_›]; exact hC
      · exact (chainOk_base 32 _ b (hch c hc) hb).resolve_left ‹_›
  | .tcons n (x :: xs) =>
    rw [cvt_args _ _ (List.cons_ne_nil x xs)]
    split
    · rw [hA _ ‹_›]; exact hC
    · rename_i ha
      simp only [plainTy, List.map_cons, Bool.and_eq_true, Option.isNone_iff_eq_none]
      rw [← List.map_cons]
      refine ⟨arrayElem_none_map (by simpa using ha) _, (plainTyList_iff _ _).2 fun y hy => ?_⟩
      rw [List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact plain_cvt_out hΓ hch z
termination_by t
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem hz
  simp only [List.cons.sizeOf_spec] at *
  omega

/-- **A program whose constrained types pass the check** (`constrainedOk`) satisfies
`SourceNamesFree`, and the relation's reading of its types is idempotent: the premises of
`eraseMono_source`. -/
theorem constrainedOk_spec (h : constrainedOk Γ = true) :
    SourceNamesFree Γ ∧ ∀ t, Sem.eraseMono Γ (Sem.eraseMono Γ t) = Sem.eraseMono Γ t := by
  have hd := List.all_eq_true.1 h
  have hΓ : SourceNamesFree Γ := fun c hc => by
    have := hd c hc
    simp only [constrainedDeclOk, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at this
    exact ⟨this.1.1.1, this.1.1.2, by simp [this.1.2]⟩
  refine ⟨hΓ, fun t => ?_⟩
  have hch : ∀ c ∈ Γ.constrained, chainOk Γ.constrained c.name 32 = true := fun c hc => by
    have := hd c hc
    simp only [constrainedDeclOk, Bool.and_eq_true] at this
    exact this.2
  have hp := plain_eraseRefs (fun c hc => (hΓ c hc).1) _ (plain_cvt_out hΓ hch t)
  simp only [Sem.eraseMono]
  rw [plain_cvt _ hp, eraseRefs_idem]

/-- **The relation reads a type the checker writes for `t` as it reads `t`**, for a program whose
constrained types pass the check `constrainedOk`. -/
theorem eraseMono_source_of_ok (h : constrainedOk Γ = true) (t : LMonoTy) :
    Sem.eraseMono Γ (TypeCheck.eraseMono .source Γ t) = Sem.eraseMono Γ t :=
  eraseMono_source (constrainedOk_spec h).1 (constrainedOk_spec h).2 t

/-- A program that `constrainedTypesPass` accepts is its input, and the check `constrainedOk`
accepts it. -/
theorem constrainedTypesPass_ok {Γ : UnorderedProgram} {q : Program}
    (h : constrainedTypesPass.run (.unordered Γ) = .ok q) :
    q = .unordered Γ ∧ constrainedOk Γ = true := by
  simp only [constrainedTypesPass, Pass.onUnordered] at h
  split at h
  · cases h; exact ⟨rfl, ‹_›⟩
  · cases h

/-- `constrainedTypesPass` trace-overapproximates its input: the program it accepts is its input,
so every finite run, terminal run and exiting run of the input from an entry frame is a run of
the output from that frame, with the same trace and the same final environment, and the initial
environment is well formed for the output. -/
theorem constrainedTypesPass_overapproximates {Γ : UnorderedProgram} {q : Program}
    (h : constrainedTypesPass.run (.unordered Γ) = .ok q) (params : Core.Logic.InitEnvWFParams) :
    Imperative.Specification.Transform.OverapproximatesTracesUptoWhen (· = ·) (· = ·) (· = ·)
      (EventLang.cortex (.unordered Γ)) (EventLang.cortex q) some (fun _ => True)
      params params :=
  (constrainedTypesPass_ok h).1 ▸ cortex_overapproximates_self _ params

/-- A program that `quantRangesPass` accepts is its input. -/
theorem quantRangesPass_ok {Γ : UnorderedProgram} {q : Program}
    (h : quantRangesPass.run (.unordered Γ) = .ok q) : q = .unordered Γ := by
  simp only [quantRangesPass, Pass.onUnordered] at h
  split at h
  · cases h
  · cases h; rfl

/-- `quantRangesPass` trace-overapproximates its input: the program it accepts is its input,
so every finite run, terminal run and exiting run of the input from an entry frame is a run of
the output from that frame, with the same trace and the same final environment, and the initial
environment is well formed for the output. -/
theorem quantRangesPass_overapproximates {Γ : UnorderedProgram} {q : Program}
    (h : quantRangesPass.run (.unordered Γ) = .ok q) (params : Core.Logic.InitEnvWFParams) :
    Imperative.Specification.Transform.OverapproximatesTracesUptoWhen (· = ·) (· = ·) (· = ·)
      (EventLang.cortex (.unordered Γ)) (EventLang.cortex q) some (fun _ => True)
      params params :=
  (quantRangesPass_ok h) ▸ cortex_overapproximates_self _ params

/-- A program that `groundAnnotsPass` accepts is its input, and every expression the checker
annotates has operator and binder annotations without type variables once the checker reads
them (`programAnnotsGround`). -/
theorem groundAnnotsPass_ok {Γ : UnorderedProgram} {q : Program}
    (h : groundAnnotsPass.run (.unordered Γ) = .ok q) :
    q = .unordered Γ ∧ programAnnotsGround Γ = true := by
  simp only [groundAnnotsPass, Pass.onUnordered] at h
  split at h
  · cases h; exact ⟨rfl, ‹_›⟩
  · split at h <;> cases h

/-- `groundAnnotsPass` trace-overapproximates its input: the program it accepts is its input,
so every finite run, terminal run and exiting run of the input from an entry frame is a run of
the output from that frame, with the same trace and the same final environment, and the initial
environment is well formed for the output. -/
theorem groundAnnotsPass_overapproximates {Γ : UnorderedProgram} {q : Program}
    (h : groundAnnotsPass.run (.unordered Γ) = .ok q) (params : Core.Logic.InitEnvWFParams) :
    Imperative.Specification.Transform.OverapproximatesTracesUptoWhen (· = ·) (· = ·) (· = ·)
      (EventLang.cortex (.unordered Γ)) (EventLang.cortex q) some (fun _ => True)
      params params :=
  (groundAnnotsPass_ok h).1 ▸ cortex_overapproximates_self _ params

/-- A program that `checkerInputsPass` accepts is its input, and `inputsOk` accepts it. -/
theorem checkerInputsPass_ok {Γ : UnorderedProgram} {q : Program}
    (h : checkerInputsPass.run (.unordered Γ) = .ok q) :
    q = .unordered Γ ∧ inputsOk Γ = true := by
  simp only [checkerInputsPass, Pass.onUnordered] at h
  split at h
  · cases h; exact ⟨rfl, ‹_›⟩
  · split at h <;> (try split at h) <;> cases h

/-- `checkerInputsPass` trace-overapproximates its input: the program it accepts is its input,
so every finite run, terminal run and exiting run of the input from an entry frame is a run of
the output from that frame, with the same trace and the same final environment, and the initial
environment is well formed for the output. -/
theorem checkerInputsPass_overapproximates {Γ : UnorderedProgram} {q : Program}
    (h : checkerInputsPass.run (.unordered Γ) = .ok q) (params : Core.Logic.InitEnvWFParams) :
    Imperative.Specification.Transform.OverapproximatesTracesUptoWhen (· = ·) (· = ·) (· = ·)
      (EventLang.cortex (.unordered Γ)) (EventLang.cortex q) some (fun _ => True)
      params params :=
  (checkerInputsPass_ok h).1 ▸ cortex_overapproximates_self _ params

/-- **The functions of the checker's context have well-formed signatures** when `inputsOk`
accepts the program. -/
theorem context_sigWF {Γ : UnorderedProgram} {C : Ctx} (h : inputsOk Γ = true)
    (hC : context .source Γ = .ok C) : FactorySigWF C.functions := by
  simp only [inputsOk, hC, Bool.and_eq_true] at h
  exact FactoryG.sigWFb_sound h.2

/-- **The type environment of variables at closed types is well formed.** -/
theorem envOf_TEnvWF {G : Gamma} (h : ∀ p ∈ G, p.2.freeVars = []) :
    LExpr.TEnvWF (T := Core.CoreLParams) (envOf G) := by
  refine pushEmptyContext_addInNewestContext_preserves_TEnvWF _ _
    (LExpr.TEnvWF_default (T := Core.CoreLParams)) fun ty hty => ?_
  have hm := Strata.Util.HMap.mem_values_ofList _ _ hty
  simp only [List.map_map, List.mem_map, Function.comp_def] at hm
  obtain ⟨p, hp, rfl⟩ := hm
  exact ⟨by simp [LTy.freeVars, h p hp], rfl⟩


/-! ## Resolution of expressions with unannotated operators -/

section ReadOps

variable {T : LExprParams}

/-- `e` with the annotation of every operator whose name `N` accepts dropped. -/
private def dropOps (N : String → Bool) : LExprM T → LExprM T
  | .const m c => .const m c
  | .op m o ty => .op m o (if N o.name then none else ty)
  | .bvar m i => .bvar m i
  | .read m x ty => .read m x ty
  | .abs m n ty e => .abs m n ty (dropOps N e)
  | .quant m k n ty tr e => .quant m k n ty (dropOps N tr) (dropOps N e)
  | .app m f a => .app m (dropOps N f) (dropOps N a)
  | .ite m c t e => .ite m (dropOps N c) (dropOps N t) (dropOps N e)
  | .eq m a b => .eq m (dropOps N a) (dropOps N b)

/-- Every operator whose name `N` does not accept, and every binder, of `e` is annotated with a
type that has no type variable and no alias among `aliases` (`LExpr.GroundAnnot`). -/
private def AnnotsGroundBut (N : String → Bool) (aliases : List TypeAlias) :
    LExprM T → Prop
  | .const .. | .bvar .. | .read .. => True
  | .op _ o ty => N o.name = true ∨ LExpr.GroundAnnot aliases ty
  | .abs _ _ ty e => LExpr.GroundAnnot aliases ty ∧ AnnotsGroundBut N aliases e
  | .quant _ _ _ ty tr e => LExpr.GroundAnnot aliases ty ∧ AnnotsGroundBut N aliases tr ∧
      AnnotsGroundBut N aliases e
  | .app _ f a => AnnotsGroundBut N aliases f ∧ AnnotsGroundBut N aliases a
  | .ite _ c t e => AnnotsGroundBut N aliases c ∧ AnnotsGroundBut N aliases t ∧
      AnnotsGroundBut N aliases e
  | .eq _ a b => AnnotsGroundBut N aliases a ∧ AnnotsGroundBut N aliases b

/-- Opening a bound variable keeps `AnnotsGroundBut`. -/
private theorem annotsGroundBut_varOpen {N : String → Bool} {aliases : List TypeAlias} (k : Nat)
    (x : IdentT LMonoTy T.IDMeta) (e : LExprM T) (h : AnnotsGroundBut N aliases e) :
    AnnotsGroundBut N aliases (LExpr.varOpen k x e) := by
  induction e generalizing k with
  | bvar m i =>
    simp only [LExpr.varOpen, LExpr.substK]
    split <;> trivial
  | _ => simp_all [LExpr.varOpen, AnnotsGroundBut]

/-- Dropping operator annotations commutes with opening a bound variable. -/
private theorem dropOps_varOpen (N : String → Bool) (k : Nat) (x : IdentT LMonoTy T.IDMeta)
    (e : LExprM T) :
    dropOps N (LExpr.varOpen k x e) = LExpr.varOpen k x (dropOps N e) := by
  induction e generalizing k with
  | bvar m i =>
    simp only [LExpr.varOpen, LExpr.substK, dropOps]
    split <;> rfl
  | _ => simp_all [LExpr.varOpen, dropOps]

/-- Dropping operator annotations commutes with closing a variable. -/
private theorem dropOps_varClose [DecidableEq T.IDMeta] (N : String → Bool) (k : Nat)
    (x : IdentT LMonoTy T.IDMeta)
    (e : LExprM T) :
    dropOps N (LExpr.varClose k x e) = LExpr.varClose k x (dropOps N e) := by
  induction e generalizing k with
  | read m y ty =>
    show _ = LExpr.varClose k x (.read m y ty)
    unfold LExpr.varClose
    split <;> (try split) <;> rfl
  | _ => simp_all [LExpr.varClose, dropOps]

/-- Dropping operator annotations keeps the variables. -/
private theorem getVars_dropOps (N : String → Bool) (e : LExprM T) :
    LExpr.LExpr.getVars (dropOps N e) = LExpr.LExpr.getVars e := by
  induction e <;> simp only [dropOps, LExpr.LExpr.getVars, *]

variable [ToString T.IDMeta] [DecidableEq T.IDMeta] [Hashable T.IDMeta]
  [Std.ToFormat T.IDMeta] [HasGen T.IDMeta] [Std.ToFormat (LFunc T)]
  [Std.ToFormat T.Metadata]

omit [ToString T.IDMeta] [Std.ToFormat (LFunc T)] [Std.ToFormat T.Metadata] in
/-- `resolveAux` keeps the ground annotations of its input up to the annotations of the operators
whose name `N` accepts, under every substitution that absorbs its final one. -/
private theorem resolveAux_dropOps (N : String → Bool) (C : LContext T) (Env Env' : TEnv T.IDMeta)
    (e : LExprM T) (et : LExprT T.mono)
    (h_res : LExpr.resolveAux C Env e = .ok (et, Env')) (h_envwf : LExpr.TEnvWF Env)
    (h_ne : Env.context.types ≠ []) (h_fwf : FactorySigWF C.functions) :
    AnnotsGroundBut N Env.context.aliases e → ∀ S, Subst.absorbs S Env'.stateSubstInfo.subst →
      dropOps N (LExpr.unresolved (LExpr.applySubstT et S)).eraseFvarTys =
        dropOps N e.eraseFvarTys := by
  apply LExpr.resolveAux_ind
    (P := fun e et _ Env Env' => AnnotsGroundBut N Env.context.aliases e →
      ∀ S, Subst.absorbs S Env'.stateSubstInfo.subst →
        dropOps N (LExpr.unresolved (LExpr.applySubstT et S)).eraseFvarTys =
          dropOps N e.eraseFvarTys)
    (e := e) (et := et) (C := C) (Env := Env) (Env' := Env')
    (h_res := h_res) (h_envwf := h_envwf) (h_ne := h_ne) (h_fwf := h_fwf)
  case h_const =>
    intro m c et C Env Env' h_res _ _ _ _ S _
    obtain ⟨-, -, rfl, -⟩ := LExpr.resolveAux_const_shape C Env Env' m c et h_res
    rfl
  case h_op =>
    intro m o oty et C Env Env' h_res _ _ _ hg S hS
    rcases hg with hn | hg
    · obtain ⟨-, -, ty, -, -, -, -, rfl, -⟩ := LExpr.resolveAux_op_shape C Env Env' m o oty et h_res
      show dropOps N (.op m o (some (LMonoTy.subst S ty))) = _
      simp [dropOps, LExpr.eraseFvarTys, hn]
    obtain ⟨τ, rfl, hv, ha⟩ := hg
    simp only [LExpr.resolveAux, Bind.bind, Except.bind] at h_res
    elim_err h_res with func hfunc
    elim_err h_res with scheme htype
    elim_err h_res with pr hinst
    obtain ⟨ty, Env1⟩ := pr
    dsimp only at h_res
    elim_err h_res with v2 hinst2
    obtain ⟨ann', Env2⟩ := v2
    dsimp only at h_res
    elim_err h_res with S1 hmap
    simp only [Except.ok.injEq, Prod.mk.injEq] at h_res
    obtain ⟨rfl, rfl⟩ := h_res
    have hc := LExpr.LTy_instantiateWithCheck_context' _ _ _ _ _ hinst
    rw [LExpr.instantiateWithCheck_ground hv (hc ▸ ha) hinst2] at hmap
    have hu := Constraints.unify_sound _ _ _ (LExpr.unify_of_mapError hmap) _
      (List.mem_singleton_self _)
    rw [LExpr.unresolved_applySubstT_op, LExpr.subst_eq_of_unify hS hu hv]
  case h_fvar =>
    intro m x fty et C Env Env' h_res _ _ _ _ S _
    obtain ⟨ty, -, rfl⟩ := LExpr.resolveAux_fvar_shape C Env Env' m x fty et h_res
    rfl
  case h_app =>
    intro m e1 e2 et C Env Env' e1t Env1 e2t Env2 fresh EnvG substInfo
      _ _ _ _ _ hEt hEnv' hab1 hab2 _ _ _ _ _ _ _ h_ctx1 _ h_ctx2 ih1 ih2 hg S hS
    subst hEt
    rw [hEnv'] at hS
    simp only [AnnotsGroundBut] at hg
    have ih1 := ih1 hg.1 S (Subst.absorbs_trans _ _ _ hab1 hS)
    have ih2 := ih2 (h_ctx1.2 ▸ hg.2) S (Subst.absorbs_trans _ _ _ hab2 hS)
    simp only [LExpr.applySubstT, LExpr.replaceMetadata, LExpr.unresolved, LExpr.eraseFvarTys,
      dropOps] at ih1 ih2 ⊢
    rw [ih1, ih2]
  case h_abs =>
    intro m name bty body et C Env Env' xv xty Env1 et_body Env2
      _ hBound _ hEt hEnv' _ _ _ _ _ h_aliases ih hg S hS
    subst hEt hEnv'
    simp only [AnnotsGroundBut] at hg
    have hty := LExpr.typeBoundVar_ground hg.1 hBound
    have hxv := LExpr.typeBoundVar_xv_not_mem_avoid C Env bty xv xty Env1 hBound
    have ih := ih (h_aliases ▸ annotsGroundBut_varOpen 0 _ body hg.2) S hS
    obtain ⟨τ, hτ, hv, -⟩ := hg.1
    subst hty
    cases hτ
    have hS' : Subst.absorbs S Env2.stateSubstInfo.subst := hS
    rw [LExpr.unresolved_applySubstT_abs (a := xty)
      (r := LMonoTy.subst S (LExpr.toLMonoTy (LExpr.varCloseT 0 xv et_body))) (h := by
      simp only [LMonoTy.subst_tcons_pair, LMonoTy.subst_absorbs S _ _ hS',
        LMonoTy.subst_ground S _ hv])]
    simp only [LExpr.eraseFvarTys, dropOps]
    rw [LExpr.applySubstT_varCloseT_comm , LExpr.eraseFvarTys_unresolved_varCloseT,
      dropOps_varClose, ih, LExpr.eraseFvarTys_varOpen, dropOps_varOpen]
    refine congrArg (LExpr.abs m name (some xty)) (LExpr.varClose_of_varOpen fun hmem => hxv ?_)
    rw [← getVars_eq_freeVars_idents, ← LExpr.getVars_eraseFvarTys, ← getVars_dropOps N,
      getVars_eq_freeVars_idents]
    exact List.mem_map.mpr ⟨(xv, none), hmem, rfl⟩
  case h_quant =>
    intro m qk name bty triggers body et C Env Env' xv xty Env1 et_body Env2 et_tr Env3 substInfo
      _ hBound _ _ hUnify hEt hEnv' hab32 _ _ _ _ _ h_aliases _ h_ctx2 ihBody ihTr hg S hS
    subst hEt hEnv'
    have hS3 : Subst.absorbs S Env3.stateSubstInfo.subst :=
      Subst.absorbs_trans _ _ _ (Constraints.unify_absorbs _ _ _ hUnify) hS
    simp only [AnnotsGroundBut] at hg
    have hty := LExpr.typeBoundVar_ground hg.1 hBound
    have hxv := LExpr.typeBoundVar_xv_not_mem_avoid C Env bty xv xty Env1 hBound
    simp only [List.map_append, List.mem_append, not_or] at hxv
    have ihB := ihBody (h_aliases ▸ annotsGroundBut_varOpen 0 _ body hg.2.2) S
      (Subst.absorbs_trans _ _ _ hab32 hS3)
    have ihT := ihTr (h_ctx2.2 ▸ h_aliases ▸ annotsGroundBut_varOpen 0 _ triggers hg.2.1) S hS3
    obtain ⟨τ, hτ, hv, -⟩ := hg.1
    subst hty
    cases hτ
    have hS' : Subst.absorbs S substInfo.subst := hS
    have hcl : ∀ g : LExprM T, xv ∉ List.map (fun x => x.fst) g.freeVars →
        LExpr.varClose 0 (xv, none) (LExpr.varOpen 0 (xv, none) (dropOps N g.eraseFvarTys)) =
          dropOps N g.eraseFvarTys := fun g h =>
      LExpr.varClose_of_varOpen fun hmem => h (by
        rw [← getVars_eq_freeVars_idents, ← LExpr.getVars_eraseFvarTys, ← getVars_dropOps N,
          getVars_eq_freeVars_idents]
        exact List.mem_map.mpr ⟨(xv, none), hmem, rfl⟩)
    rw [LExpr.unresolved_applySubstT_quant, LMonoTy.subst_absorbs S _ _ hS',
      LMonoTy.subst_ground S _ hv]
    simp only [LExpr.eraseFvarTys, dropOps]
    rw [LExpr.applySubstT_varCloseT_comm , LExpr.eraseFvarTys_unresolved_varCloseT,
      dropOps_varClose, ihT, LExpr.eraseFvarTys_varOpen, dropOps_varOpen, hcl _ hxv.1,
      LExpr.applySubstT_varCloseT_comm , LExpr.eraseFvarTys_unresolved_varCloseT, dropOps_varClose,
      ihB, LExpr.eraseFvarTys_varOpen, dropOps_varOpen, hcl _ hxv.2]
  case h_eq =>
    intro m e1 e2 et C Env Env' e1t Env1 e2t Env2 substInfo
      _ _ _ hUnify hEt hEnv' _ hab21 _ _ _ _ h_ctx1 _ h_ctx2 ih1 ih2 hg S hS
    subst hEt
    rw [hEnv'] at hS
    have hS2 := Subst.absorbs_trans _ _ _ (Constraints.unify_absorbs _ _ _ hUnify) hS
    simp only [AnnotsGroundBut] at hg
    have ih1 := ih1 hg.1 S (Subst.absorbs_trans _ _ _ hab21 hS2)
    have ih2 := ih2 (h_ctx1.2 ▸ hg.2) S hS2
    simp only [LExpr.applySubstT, LExpr.replaceMetadata, LExpr.unresolved, LExpr.eraseFvarTys,
      dropOps] at ih1 ih2 ⊢
    rw [ih1, ih2]
  case h_ite =>
    intro m c th el et C Env Env' ct Env1 tht Env2 elt Env3 substInfo
      _ _ _ _ hUnify hEt hEnv' hab21 hab32 _ _ _ _ h_ctx1 _ h_ctx2 _ h_ctx3 ihc iht ihe hg S hS
    subst hEt
    rw [hEnv'] at hS
    have hS3 := Subst.absorbs_trans _ _ _ (Constraints.unify_absorbs _ _ _ hUnify) hS
    have hS2 := Subst.absorbs_trans _ _ _ hab32 hS3
    simp only [AnnotsGroundBut] at hg
    have ihc := ihc hg.1 S (Subst.absorbs_trans _ _ _ hab21 hS2)
    have iht := iht (h_ctx1.2 ▸ hg.2.1) S hS2
    have ihe := ihe (h_ctx2.2 ▸ hg.2.2) S hS3
    simp only [LExpr.applySubstT, LExpr.replaceMetadata, LExpr.unresolved, LExpr.eraseFvarTys,
      dropOps] at ihc iht ihe ⊢
    rw [ihc, iht, ihe]

omit [ToString T.IDMeta] [Std.ToFormat (LFunc T)] [Std.ToFormat T.Metadata] in
/-- **Resolution keeps ground annotations up to the operators `N` accepts**: when every operator
whose name `N` does not accept, and every binder, of `e` is annotated with a type that has no
type variable and no alias of the context (`AnnotsGroundBut`), the output of `LExpr.resolve`,
under every substitution that absorbs the resolver's final one, is `e` up to the annotations of
its free variables and of the operators `N` accepts. -/
private theorem resolve_dropOps (N : String → Bool) {C : LContext T} {Env Env' : TEnv T.IDMeta}
    {e : LExprM T} {et : LExprT T.mono}
    (h : LExpr.resolve C Env e = .ok (et, Env')) (h_envwf : LExpr.TEnvWF Env)
    (h_fwf : FactorySigWF C.functions) (hg : AnnotsGroundBut N Env.context.aliases e) (S : Subst)
    (hS : Subst.absorbs S Env'.stateSubstInfo.subst) :
    dropOps N (LExpr.unresolved (LExpr.applySubstT et S)).eraseFvarTys =
      dropOps N e.eraseFvarTys := by
  obtain ⟨Env0, etAux, haux, hsub, hwf, hne0, -, h0⟩ :=
    LExpr.resolve_resolveAux_init e et C Env Env' h
  have hal : Env0.context.aliases = Env.context.aliases := by
    subst h0
    split <;> rfl
  rw [← hsub, LExpr.applySubstT_absorbs S _ hS]
  exact resolveAux_dropOps N C Env0 Env' e etAux haux (hwf h_envwf) hne0 h_fwf (hal ▸ hg) S hS

end ReadOps

/-! ## The annotation of an expression -/

/-- Erasing the types of free variables maps the guard of a quantifier body (`guardObj`) through
its heap, its object and its body. -/
theorem eraseFvarTys_guardObj (Γ : UnorderedProgram) (ty : Option LMonoTy)
    (k : Lambda.QuantifierKind) (h o b : Core.CoreExpr) :
    (guardObj Γ ty k h o b).eraseFvarTys =
      guardObj Γ ty k h.eraseFvarTys o.eraseFvarTys b.eraseFvarTys :=
  guardObj_map LExpr.eraseFvarTys (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) Γ ty k h o b

/-- Bodies whose free variables erase alike are guarded by the range of a binder (`guardRange`)
into bodies whose free variables erase alike. -/
theorem eraseFvarTys_guardRange_congr {Γ : UnorderedProgram} {ty : Option LMonoTy}
    {k : Lambda.QuantifierKind} {s : StateLabel} {b b' : Core.CoreExpr}
    (h : b.eraseFvarTys = b'.eraseFvarTys) :
    (guardRange Γ ty k s b).eraseFvarTys = (guardRange Γ ty k s b').eraseFvarTys := by
  unfold guardRange
  cases quantRange Γ ty s with
  | none => exact h
  | some g => cases k <;> simp [Option.elim, guardQ, boolOpT, LExpr.eraseFvarTys, h]

mutual
/-- `sem_eraseExpr_source` by recursion on the expression. -/
private theorem lower_source {Γ : UnorderedProgram}
    (hf : Sem.eraseMono Γ ∘ eraseMono .source Γ = Sem.eraseMono Γ) :
    (e : Expr) → constSortsFixed Γ e = true → (s : StateLabel := .current) →
      LocExpr.lower Γ (restoreBinders e (mapExprMonoTys (eraseMono .source Γ) e)) s =
        LocExpr.lower Γ e s
  | .const m c, hk, _ => by simp_all [constSortsFixed, constsOf, mapExprMonoTys, restoreBinders]
  | .op m o ty, _, _ => by
    simp [mapExprMonoTys, restoreBinders, LocExpr.lower, Option.map_map, hf]
  | .bvar m i, _, _ => rfl
  | .read m l ty, hk, s => by
    simp only [mapExprMonoTys, restoreBinders, LocExpr.lower]
    exact lowerLoc_source hf m ty l hk s
  | .abs m n ty b, hk, s => by
    simp [mapExprMonoTys, restoreBinders, LocExpr.lower, Option.map_map, hf,
      lower_source hf b hk s]
  | .quant m k n ty tr b, hk, s => by
    simp only [constSortsFixed, constsOf, List.all_append, Bool.and_eq_true] at hk
    cases ty <;> simp [mapExprMonoTys, restoreBinders, LocExpr.lower, lower_source hf tr hk.1 s,
      lower_source hf b hk.2 s]
  | .app m a b, hk, s => by
    simp only [constSortsFixed, constsOf, List.all_append, Bool.and_eq_true] at hk
    simp [mapExprMonoTys, restoreBinders, LocExpr.lower, lower_source hf a hk.1 s,
      lower_source hf b hk.2 s]
  | .ite m c t e, hk, s => by
    simp only [constSortsFixed, constsOf, List.all_append, Bool.and_eq_true] at hk
    simp [mapExprMonoTys, restoreBinders, LocExpr.lower, lower_source hf c hk.1.1 s,
      lower_source hf t hk.1.2 s, lower_source hf e hk.2 s]
  | .eq m a b, hk, s => by
    simp only [constSortsFixed, constsOf, List.all_append, Bool.and_eq_true] at hk
    simp [mapExprMonoTys, restoreBinders, LocExpr.lower, lower_source hf a hk.1 s,
      lower_source hf b hk.2 s]
/-- `lower_source` on a read of a location. -/
private theorem lowerLoc_source {Γ : UnorderedProgram}
    (hf : Sem.eraseMono Γ ∘ eraseMono .source Γ = Sem.eraseMono Γ)
    (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    (l : Location) → constSortsFixed Γ (.read m l ty) = true → (s : StateLabel := .current) →
      Location.lower Γ m (ty.map (eraseMono .source Γ))
        (restoreBindersLoc l (mapLocExprMonoTys (eraseMono .source Γ) l)) s =
      Location.lower Γ m ty l s
  | .var x, _, _ => by
    simp [mapLocExprMonoTys, restoreBindersLoc, Location.lower, Option.map_map, hf]
  | .field r f, hk, s => by
    simp [mapLocExprMonoTys, restoreBindersLoc, Location.lower, lower_source hf r hk s]
  | .elem a i, hk, s => by
    simp only [constSortsFixed, constsOf, constsOfLoc, List.all_append, Bool.and_eq_true] at hk
    have hf' : ∀ t, Sem.eraseMono Γ (eraseMono .source Γ t) = Sem.eraseMono Γ t := congrFun hf
    cases ty <;> simp [mapLocExprMonoTys, restoreBindersLoc, Location.lower,
      lower_source hf a hk.1 s, lower_source hf i hk.2 s, hf']
  | .stateAt e l, hk, _ => by
    simp only [constSortsFixed, constsOf, constsOfLoc] at hk
    simp [mapLocExprMonoTys, restoreBindersLoc, Location.lower, lower_source hf e hk l]
end

/-- The relation reads an expression the checker reads as it reads the expression, when its
constants keep their sorts (`constSortsFixed`) and the check `constrainedOk` accepts the
program. -/
theorem sem_eraseExpr_source {Γ : UnorderedProgram} (hok : constrainedOk Γ = true) (e : Expr)
    (hk : constSortsFixed Γ e = true) :
    Sem.eraseExpr Γ (restoreBinders e (eraseExpr .source Γ e)) = Sem.eraseExpr Γ e :=
  lower_source (funext (eraseMono_source_of_ok hok)) e hk

mutual
/-- Every type is free of the aliases of an empty list. -/
private theorem aliasFree_nil : (t : LMonoTy) → LMonoTy.aliasFree [] t
  | .ftvar _ | .bitvec _ => trivial
  | .tcons _ args => ⟨rfl, aliasFrees_nil args⟩

/-- `aliasFree_nil` on a list of types. -/
private theorem aliasFrees_nil : (ts : List LMonoTy) → LMonoTys.aliasFree [] ts
  | [] => trivial
  | t :: ts => ⟨aliasFree_nil t, aliasFrees_nil ts⟩
end

/-- The operators that stand for field reads while an expression is typed have the prefix
`$read.`. -/
private theorem readOpName_pfx (r : FieldRef) : "$read.".isPrefixOf (readOpName r) = true := by
  unfold String.isPrefixOf
  rw [String.startsWith_string_iff]
  exact ⟨(r.owner ++ "." ++ r.field).toList, by simp [readOpName, toString, String.toList_append]⟩

/-- A name with the prefix `$read.` has it. -/
private theorem pfx_append (s : String) : "$read.".isPrefixOf ("$read." ++ s) = true := by
  unfold String.isPrefixOf
  rw [String.startsWith_string_iff]
  exact ⟨s.toList, by simp [String.toList_append]⟩

/-- The operators of the encoding of reads have the prefix `$read.`. -/
private theorem ReadOp.name_pfx : (o : ReadOp) → "$read.".isPrefixOf o.name = true
  | .field f _ => readOpName_pfx f
  | .elem _ => pfx_append _
  | .at _ => pfx_append _

/-- Decoding an application whose function is neither an operator that the table names nor the
application of an operator that the table names an element read. -/
private theorem decode_app {tbl : String → Option ReadOp} {m : Core.ExpressionMetadata}
    {F E : Expr} (h1 : ∀ m' o ty, F = .op m' o ty → tbl o.name = none)
    (h2 : ∀ m1 m' o ty X, F = .app m1 (.op m' o ty) X → ∀ t, tbl o.name ≠ some (.elem t)) :
    decodeLocs tbl (.app m F E) = .app m (decodeLocs tbl F) (decodeLocs tbl E) := by
  cases F with
  | op m' o ty => simp [decodeLocs, decodeUnary, h1 m' o ty rfl]
  | app m1 F1 X =>
    cases F1 with
    | op m' o ty =>
      have h := h2 m1 m' o ty X rfl
      simp only [decodeLocs]
    | _ => rfl
  | _ => rfl

/-- A read of a field lowers to the same term, up to the annotations of free variables, for
receivers that do, at every stamp. -/
private theorem lower_field_erase {Γ : UnorderedProgram} {m : Core.ExpressionMetadata}
    {ty ty' : Option LMonoTy} {f : FieldRef} {X Y : Expr} {s : StateLabel}
    (h : (LocExpr.lower Γ X s).eraseFvarTys = (LocExpr.lower Γ Y s).eraseFvarTys) :
    (Location.lower Γ m ty (.field X f) s).eraseFvarTys =
      (Location.lower Γ m ty' (.field Y f) s).eraseFvarTys := by
  simp only [Location.lower]
  split <;> simp [readT, apiCall, LExpr.mkApp, unsupportedRead, LExpr.eraseFvarTys, h]

/-- A read of an element at the type `t` lowers to the same term, up to the annotations of free
variables, for arrays and indices that do, at every stamp. -/
private theorem lower_elem_erase {Γ : UnorderedProgram} {m : Core.ExpressionMetadata}
    {t : LMonoTy} {A A' I I' : Expr} {s : StateLabel}
    (ha : (LocExpr.lower Γ A s).eraseFvarTys = (LocExpr.lower Γ A' s).eraseFvarTys)
    (hi : (LocExpr.lower Γ I s).eraseFvarTys = (LocExpr.lower Γ I' s).eraseFvarTys) :
    (Location.lower Γ m (some t) (.elem A I) s).eraseFvarTys =
      (Location.lower Γ m (some t) (.elem A' I') s).eraseFvarTys := by
  simp [Location.lower, elemAtT, selectT, readT, apiCall, LExpr.mkApp, LExpr.eraseFvarTys, ha, hi]

private abbrev isReadOp (n : String) : Bool := "$read.".isPrefixOf n

@[local simp] private theorem drop_const (tys : Tys) m c :
    dropPlaceholderVarTys tys (.const m c) = .const m c := rfl
@[local simp] private theorem drop_op (tys : Tys) m o ty :
    dropPlaceholderVarTys tys (.op m o ty) = .op m o ty := rfl
@[local simp] private theorem drop_bvar (tys : Tys) m i :
    dropPlaceholderVarTys tys (.bvar m i) = .bvar m i := rfl
@[local simp] private theorem drop_abs (tys : Tys) m n ty (b : Expr) :
    dropPlaceholderVarTys tys (.abs m n ty b) = .abs m n ty (dropPlaceholderVarTys tys b) := rfl
@[local simp] private theorem drop_quant (tys : Tys) m k n ty (tr b : Expr) :
    dropPlaceholderVarTys tys (.quant m k n ty tr b) =
      .quant m k n ty (dropPlaceholderVarTys tys tr) (dropPlaceholderVarTys tys b) := rfl
@[local simp] private theorem drop_app (tys : Tys) m (a b : Expr) :
    dropPlaceholderVarTys tys (.app m a b) =
      .app m (dropPlaceholderVarTys tys a) (dropPlaceholderVarTys tys b) := rfl
@[local simp] private theorem drop_ite (tys : Tys) m (c t e : Expr) :
    dropPlaceholderVarTys tys (.ite m c t e) = .ite m (dropPlaceholderVarTys tys c)
      (dropPlaceholderVarTys tys t) (dropPlaceholderVarTys tys e) := rfl
@[local simp] private theorem drop_eq (tys : Tys) m (a b : Expr) :
    dropPlaceholderVarTys tys (.eq m a b) =
      .eq m (dropPlaceholderVarTys tys a) (dropPlaceholderVarTys tys b) := rfl

/-- `dropPlaceholderVarTys` changes only the annotation of a read of a variable. -/
private theorem drop_var (tys : Tys) (m : Core.ExpressionMetadata) (x : Core.CoreIdent)
    (ty : Option LMonoTy) : ∃ ty', dropPlaceholderVarTys tys (.read m (.var x) ty) =
      .read m (.var x) ty' := by
  simp only [dropPlaceholderVarTys, mapExpr]
  split
  · rename_i e' hm
    split at hm <;> simp_all only [reduceCtorEq, LExpr.read.injEq, Location.var.injEq,
        Std.HashMap.contains_iff_mem,
                        Option.ite_none_right_eq_some, Option.some.injEq]
    exact ⟨_, hm.2.symm⟩
  · exact ⟨_, rfl⟩

/-- The premises of `enc_rel` on an expression: its operators and binders are annotated at types
the checker keeps, no operator is a read operator, and its constants keep their sorts. -/
private def EncOk (Γ : UnorderedProgram) (e : Expr) : Bool :=
  annotsPresent e &&
    e.opAnnots.all (fun (o, t) => !isReadOp o.name && (eraseMono .source Γ t).freeVars.isEmpty) &&
    e.binderAnnotations.all (fun t => (eraseMono .source Γ t).freeVars.isEmpty) &&
    (constsOf e).all (fun c => decide (mapConstSorts (mapSort (eraseMono .source Γ)) c = c))

/-- The table `tbl` decodes each read of a field, each read of an array element and each time
binder of `e` to it. -/
private def TblOk (tbl : String → Option ReadOp) (e : Expr) : Prop :=
  (∀ f ∈ e.fieldRefs, ∃ t, tbl (readOpName f) = some (.field f t)) ∧
    (∀ t ∈ elemAnnots e, tbl (elemOpName t) = some (.elem t)) ∧
    ∀ s ∈ stamps e, tbl (atOpName s) = some (.at s)

/-- `TblOk` of an expression whose reads are among those of one that has it. -/
private theorem TblOk.mono {tbl : String → Option ReadOp} {e e' : Expr} (h : TblOk tbl e)
    (hf : e'.fieldRefs ⊆ e.fieldRefs) (ht : elemAnnots e' ⊆ elemAnnots e)
    (hs : stamps e' ⊆ stamps e) : TblOk tbl e' :=
  ⟨fun f hm => h.1 f (hf hm), fun t hm => h.2.1 t (ht hm), fun s hm => h.2.2 s (hs hm)⟩

/-- The conclusion of `enc_rel`: the Core term `V` of the encoding of `e` has ground annotations
but at the read operators, is no read operator and no application of an element-read operator,
and every term equal to it up to the annotations of free variables and of read operators decodes
to an expression that the relation reads as `e` at every stamp, up to the annotations of free
variables. -/
private def EncRel (Γ : UnorderedProgram) (tbl : String → Option ReadOp) (e : Expr)
    (V : Core.CoreExpr) : Prop :=
  AnnotsGroundBut isReadOp [] V ∧ (∀ m o ty, V = .op m o ty → isReadOp o.name = false) ∧
    (∀ m m' o ty X, V = .app m (.op m' o ty) X → ∀ t, tbl o.name ≠ some (.elem t)) ∧
    ∀ U : Core.CoreExpr, dropOps isReadOp U.eraseFvarTys = dropOps isReadOp V.eraseFvarTys →
      ∀ s, (LocExpr.lower Γ (restoreBinders e (decodeLocs tbl (LocExpr.ofCore U))) s).eraseFvarTys =
        (LocExpr.lower Γ e s).eraseFvarTys

/-- The function of an application in a term equal to an encoding up to annotations is no
operator that the table names and no application of an element-read operator. -/
private theorem app_head {tbl : String → Option ReadOp} {Va Ua : Core.CoreExpr}
    (hN : ∀ n, isReadOp n = false → tbl n = none)
    (hoa : ∀ m o ty, Va = .op m o ty → isReadOp o.name = false)
    (hea : ∀ m m' o ty X, Va = .app m (.op m' o ty) X → ∀ t, tbl o.name ≠ some (.elem t))
    (hU : dropOps isReadOp Ua.eraseFvarTys = dropOps isReadOp Va.eraseFvarTys) :
    (∀ m' o ty, LocExpr.ofCore Ua = .op m' o ty → tbl o.name = none) ∧
    ∀ m1 m' o ty X, LocExpr.ofCore Ua = .app m1 (.op m' o ty) X →
      ∀ t, tbl o.name ≠ some (.elem t) := by
  constructor
  · intro m' o ty h
    cases Ua <;> simp only [reduceCtorEq, LocExpr.ofCore, LExpr.op.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    cases Va <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.op.injEq] at hU
    obtain ⟨-, rfl, -⟩ := hU
    exact hN _ (hoa _ _ _ rfl)
  · intro m1 m' o ty X h
    cases Ua <;> simp only [reduceCtorEq, LocExpr.ofCore, LExpr.app.injEq] at h
    rename_i Uf Ux
    obtain ⟨rfl, hf, -⟩ := h
    cases Uf <;> simp only [reduceCtorEq, LocExpr.ofCore, LExpr.op.injEq] at hf
    obtain ⟨rfl, rfl, rfl⟩ := hf
    cases Va <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.app.injEq] at hU
    rename_i Vf Vx
    obtain ⟨rfl, hf, -⟩ := hU
    cases Vf <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.op.injEq] at hf
    obtain ⟨rfl, rfl, -⟩ := hf
    exact hea _ _ _ _ _ rfl

/-- `TblOk` of a child of an expression, from that of the expression. -/
local macro "tbl_child" h:term : term =>
  `(TblOk.mono $h (fun _ hm => by simp [LocExpr.fieldRefs, Location.fieldRefs, hm])
    (fun _ hm => by simp [elemAnnots, elemAnnotsLoc, hm])
    (fun _ hm => by simp [stamps, stampsLoc, hm]))

mutual
/-- **The relation of an expression to the checker's annotation of its encoding**
(`EncRel`), for an expression that satisfies `EncOk` and whose reads `tbl` decodes. -/
private theorem enc_rel {Γ : UnorderedProgram} {tys : Tys} {tbl : String → Option ReadOp}
    (hf : Sem.eraseMono Γ ∘ eraseMono .source Γ = Sem.eraseMono Γ)
    (hN : ∀ n, isReadOp n = false → tbl n = none) :
    (e e1 : Expr) → (V : Core.CoreExpr) → EncOk Γ e = true → TblOk tbl e →
    encodeLocs e = .ok e1 →
    LocExpr.toCore? (dropPlaceholderVarTys tys (mapExprMonoTys (eraseMono .source Γ) e1)) =
      some V → EncRel Γ tbl e V
  | .const m c, e1, V, hok, _, he, hv => by
    simp [EncOk, constsOf] at hok
    simp only [encodeLocs, Except.ok.injEq] at he
    subst he
    simp only [mapExprMonoTys, hok, drop_const, LocExpr.toCore?, Option.some.injEq] at hv
    subst hv
    refine ⟨trivial, by simp, by simp, fun U hU => ?_⟩
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.const.injEq] at hU
    obtain ⟨rfl, rfl⟩ := hU
    exact fun _ => by simp [LocExpr.ofCore, decodeLocs, restoreBinders, LocExpr.lower]
  | .op m o ty, e1, V, hok, _, he, hv => by
    simp only [encodeLocs, Except.ok.injEq] at he
    subst he
    simp only [mapExprMonoTys, drop_op, LocExpr.toCore?, Option.some.injEq] at hv
    subst hv
    simp only [EncOk, annotsPresent, LExpr.opAnnots_op, List.all_map, LExpr.binderAnnotations_op,
        List.all_nil,
        Bool.and_true, Bool.and_eq_true, List.all_eq_true, Option.mem_toList, Function.comp_apply,
        Bool.not_eq_eq_eq_not,
        Bool.not_true, List.isEmpty_iff, decide_eq_true_eq] at hok
    obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.1 hok.1.1
    obtain ⟨hr, hg⟩ := hok.1.2 t rfl
    refine ⟨.inr ⟨_, rfl, hg, aliasFree_nil _⟩, fun _ _ _ h => by cases h; exact hr, by simp,
      fun U hU => ?_⟩
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, Option.map_some,
        LExpr.op.injEq] at hU
    obtain ⟨rfl, rfl, hU⟩ := hU
    simp only [hr] at hU
    subst hU
    have ht := congrFun hf t
    simp only [Function.comp_apply] at ht
    exact fun _ => by simp [LocExpr.ofCore, decodeLocs, restoreBinders, LocExpr.lower, ht]
  | .bvar m i, e1, V, hok, _, he, hv => by
    simp only [encodeLocs, Except.ok.injEq] at he
    subst he
    simp only [mapExprMonoTys, drop_bvar, LocExpr.toCore?, Option.some.injEq] at hv
    subst hv
    refine ⟨trivial, by simp, by simp, fun U hU => ?_⟩
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.bvar.injEq] at hU
    obtain ⟨rfl, rfl⟩ := hU
    exact fun _ => by simp [LocExpr.ofCore, decodeLocs, restoreBinders, LocExpr.lower]
  | .read m l ty, e1, V, hok, hT, he, hv => by
    simp only [encodeLocs] at he
    exact encLoc_rel hf hN m ty l e1 V hok hT he hv
  | .abs m n ty b, e1, V, hok, hT, he, hv => by
    simp only [encodeLocs, Except.bind_is_ok, Except.pure_is_ok] at he
    obtain ⟨b1, hb1, rfl⟩ := he
    simp only [mapExprMonoTys, drop_abs, LocExpr.toCore?, Option.map_eq_some_iff] at hv
    obtain ⟨Vb, hvb, rfl⟩ := hv
    have hb : EncOk Γ b = true := by
      simp [EncOk, annotsPresent, constsOf] at hok ⊢
      grind
    simp only [EncOk, annotsPresent, LExpr.opAnnots_abs, LExpr.binderAnnotations_abs,
        List.all_append,
        Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_iff,
        Prod.forall,
        Option.mem_toList, decide_eq_true_eq] at hok
    obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.1 hok.1.1.1.1
    have hg := hok.1.2.1 t rfl
    obtain ⟨ihg, -, -, ihU⟩ := enc_rel hf hN b b1 Vb hb (tbl_child hT) hb1 hvb
    refine ⟨⟨⟨_, rfl, hg, aliasFree_nil _⟩, ihg⟩, by simp, by simp, fun U hU => ?_⟩
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, Option.map_some,
        LExpr.abs.injEq] at hU
    obtain ⟨rfl, rfl, rfl, hU⟩ := hU
    have ht := congrFun hf t
    simp only [Function.comp_apply] at ht
    have lb := ihU _ hU
    exact fun s => by
      simp [LocExpr.ofCore, decodeLocs, restoreBinders, LocExpr.lower, LExpr.eraseFvarTys, ht, lb s]
  | .quant m k n ty tr b, e1, V, hok, hT, he, hv => by
    simp only [encodeLocs, Except.bind_is_ok, Except.pure_is_ok] at he
    obtain ⟨tr1, htr1, b1, hb1, rfl⟩ := he
    simp only [mapExprMonoTys, drop_quant, LocExpr.toCore?, Option.pure_def, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.some.injEq] at hv
    obtain ⟨Vt, hvt, Vb, hvb, rfl⟩ := hv
    have htr : EncOk Γ tr = true := by
      simp [EncOk, annotsPresent, constsOf] at hok ⊢
      grind
    have hb : EncOk Γ b = true := by
      simp [EncOk, annotsPresent, constsOf] at hok ⊢
      grind
    have hg : ∃ t, ty = some t ∧ (eraseMono .source Γ t).freeVars = [] := by
      simp only [EncOk, annotsPresent, LExpr.opAnnots_quant, List.all_append,
          LExpr.binderAnnotations_quant,
          List.append_assoc, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not,
          Bool.not_true, List.isEmpty_iff,
          Prod.forall, Option.mem_toList, decide_eq_true_eq] at hok
      obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.1 hok.1.1.1.1.1
      exact ⟨t, rfl, by simp_all⟩
    obtain ⟨t, rfl, hg⟩ := hg
    obtain ⟨igt, -, -, iut⟩ := enc_rel hf hN tr tr1 Vt htr (tbl_child hT) htr1 hvt
    obtain ⟨igb, -, -, iub⟩ := enc_rel hf hN b b1 Vb hb (tbl_child hT) hb1 hvb
    refine ⟨⟨⟨_, rfl, hg, aliasFree_nil _⟩, igt, igb⟩, by simp, by simp, fun U hU => ?_⟩
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, Option.map_some,
        LExpr.quant.injEq] at hU
    obtain ⟨rfl, rfl, rfl, rfl, hUt, hUb⟩ := hU
    have lt := iut _ hUt
    have lb := iub _ hUb
    exact fun s => by
      simp [LocExpr.ofCore, decodeLocs, restoreBinders, LocExpr.lower, LExpr.eraseFvarTys,
        eraseFvarTys_guardObj, lt s, eraseFvarTys_guardRange_congr (lb s)]
  | .app m a b, e1, V, hok, hT, he, hv => by
    simp only [encodeLocs, Except.bind_is_ok, Except.pure_is_ok] at he
    obtain ⟨a1, ha1, b1, hb1, rfl⟩ := he
    simp only [mapExprMonoTys, drop_app, LocExpr.toCore?, Option.pure_def, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.some.injEq] at hv
    obtain ⟨Va, hva, Vb, hvb, rfl⟩ := hv
    have ha : EncOk Γ a = true := by
      simp [EncOk, annotsPresent, constsOf] at hok ⊢
      grind
    have hb : EncOk Γ b = true := by
      simp [EncOk, annotsPresent, constsOf] at hok ⊢
      grind
    obtain ⟨iga, hoa, hea, iua⟩ := enc_rel hf hN a a1 Va ha (tbl_child hT) ha1 hva
    obtain ⟨igb, -, -, iub⟩ := enc_rel hf hN b b1 Vb hb (tbl_child hT) hb1 hvb
    refine ⟨⟨iga, igb⟩, by simp, fun _ _ _ _ _ h t => ?_, fun U hU => ?_⟩
    · simp only [LExpr.app.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      simp [hN _ (hoa _ _ _ rfl)]
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.app.injEq] at hU
    rename_i Ua Ub
    obtain ⟨rfl, hUa, hUb⟩ := hU
    obtain ⟨h1, h2⟩ := app_head hN hoa hea hUa
    have la := iua _ hUa
    have lb := iub _ hUb
    rw [LocExpr.ofCore, decode_app h1 h2]
    exact fun s => by simp [restoreBinders, LocExpr.lower, LExpr.eraseFvarTys, la s, lb s]
  | .ite m c t f, e1, V, hok, hT, he, hv => by
    simp only [encodeLocs, Except.bind_is_ok, Except.pure_is_ok] at he
    obtain ⟨c1, hc1, t1, ht1, f1, hf1, rfl⟩ := he
    simp only [mapExprMonoTys, drop_ite, LocExpr.toCore?, Option.pure_def, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.some.injEq] at hv
    obtain ⟨Vc, hvc, Vt, hvt, Vf, hvf, rfl⟩ := hv
    have hc : EncOk Γ c = true := by
      simp [EncOk, annotsPresent, constsOf] at hok ⊢
      grind
    have ht : EncOk Γ t = true := by
      simp [EncOk, annotsPresent, constsOf] at hok ⊢
      grind
    have hfe : EncOk Γ f = true := by
      simp [EncOk, annotsPresent, constsOf] at hok ⊢
      grind
    obtain ⟨igc, -, -, iuc⟩ := enc_rel hf hN c c1 Vc hc (tbl_child hT) hc1 hvc
    obtain ⟨igt, -, -, iut⟩ := enc_rel hf hN t t1 Vt ht (tbl_child hT) ht1 hvt
    obtain ⟨igf, -, -, iuf⟩ := enc_rel hf hN f f1 Vf hfe (tbl_child hT) hf1 hvf
    refine ⟨⟨igc, igt, igf⟩, by simp, by simp, fun U hU => ?_⟩
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.ite.injEq] at hU
    obtain ⟨rfl, hUc, hUt, hUf⟩ := hU
    have lc := iuc _ hUc
    have lt := iut _ hUt
    have lf := iuf _ hUf
    exact fun s => by
      simp [LocExpr.ofCore, decodeLocs, restoreBinders, LocExpr.lower, LExpr.eraseFvarTys, lc s,
          lt s, lf s]
  | .eq m a b, e1, V, hok, hT, he, hv => by
    simp only [encodeLocs, Except.bind_is_ok, Except.pure_is_ok] at he
    obtain ⟨a1, ha1, b1, hb1, rfl⟩ := he
    simp only [mapExprMonoTys, drop_eq, LocExpr.toCore?, Option.pure_def, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.some.injEq] at hv
    obtain ⟨Va, hva, Vb, hvb, rfl⟩ := hv
    have ha : EncOk Γ a = true := by
      simp [EncOk, annotsPresent, constsOf] at hok ⊢
      grind
    have hb : EncOk Γ b = true := by
      simp [EncOk, annotsPresent, constsOf] at hok ⊢
      grind
    obtain ⟨iga, -, -, iua⟩ := enc_rel hf hN a a1 Va ha (tbl_child hT) ha1 hva
    obtain ⟨igb, -, -, iub⟩ := enc_rel hf hN b b1 Vb hb (tbl_child hT) hb1 hvb
    refine ⟨⟨iga, igb⟩, by simp, by simp, fun U hU => ?_⟩
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.eq.injEq] at hU
    obtain ⟨rfl, hUa, hUb⟩ := hU
    have la := iua _ hUa
    have lb := iub _ hUb
    exact fun s => by
      simp [LocExpr.ofCore, decodeLocs, restoreBinders, LocExpr.lower, LExpr.eraseFvarTys, la s,
          lb s]
/-- `enc_rel` on a read of a location. -/
private theorem encLoc_rel {Γ : UnorderedProgram} {tys : Tys} {tbl : String → Option ReadOp}
    (hf : Sem.eraseMono Γ ∘ eraseMono .source Γ = Sem.eraseMono Γ)
    (hN : ∀ n, isReadOp n = false → tbl n = none) (m : Core.ExpressionMetadata)
    (ty : Option LMonoTy) :
    (l : Location) → (e1 : Expr) → (V : Core.CoreExpr) → EncOk Γ (.read m l ty) = true →
    TblOk tbl (.read m l ty) → encodeLoc m ty l = .ok e1 →
    LocExpr.toCore? (dropPlaceholderVarTys tys (mapExprMonoTys (eraseMono .source Γ) e1)) =
      some V → EncRel Γ tbl (.read m l ty) V
  | .var x, e1, V, hok, _, he, hv => by
    simp only [encodeLoc, Except.ok.injEq] at he
    subst he
    obtain ⟨ty', hd⟩ := drop_var tys m x (ty.map (eraseMono .source Γ))
    simp only [mapExprMonoTys, mapLocExprMonoTys, hd, LocExpr.toCore?, Option.some.injEq] at hv
    subst hv
    refine ⟨trivial, by simp, by simp, fun U hU => ?_⟩
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.read.injEq,
        and_true] at hU
    obtain ⟨rfl, rfl⟩ := hU
    exact fun _ => by
      simp [LocExpr.ofCore, decodeLocs, restoreBinders, restoreBindersLoc, LocExpr.lower,
          Location.lower, LExpr.eraseFvarTys]
  | .field r f, e1, V, hok, hT, he, hv => by
    simp only [encodeLoc, Except.bind_is_ok, Except.pure_is_ok] at he
    obtain ⟨r1, hr1, rfl⟩ := he
    simp only [mapExprMonoTys, Option.map_none, drop_app, drop_op, LocExpr.toCore?, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at hv
    obtain ⟨Vr, hvr, rfl⟩ := hv
    have hr : EncOk Γ r = true := by
      simp [EncOk, annotsPresent, annotsPresentLoc, constsOf, constsOfLoc] at hok ⊢
      grind
    obtain ⟨t, htf⟩ := hT.1 f (by simp [LocExpr.fieldRefs, Location.fieldRefs])
    obtain ⟨igr, -, -, iur⟩ := enc_rel hf hN r r1 Vr hr (tbl_child hT) hr1 hvr
    refine ⟨⟨.inl (readOpName_pfx f), igr⟩, by simp, fun _ _ _ _ _ h t' => ?_, fun U hU => ?_⟩
    · simp only [LExpr.app.injEq, LExpr.op.injEq] at h
      obtain ⟨-, ⟨-, rfl, -⟩, -⟩ := h
      simp [htf]
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, ite_self,
        LExpr.app.injEq] at hU
    rename_i Uf Ur
    obtain ⟨rfl, hUf, hUr⟩ := hU
    cases Uf <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.op.injEq,
        ite_eq_left_iff, Bool.not_eq_true] at hUf
    obtain ⟨rfl, rfl, -⟩ := hUf
    have lr := iur _ hUr
    simp only [LocExpr.ofCore, decodeLocs, decodeUnary, htf, restoreBinders, restoreBindersLoc]
    exact fun s => by
      simp only [LocExpr.lower]
      exact lower_field_erase (lr s)
  | .elem a i, e1, V, hok, hT, he, hv => by
    cases ty with
    | none => simp [encodeLoc] at he
    | some t =>
      simp only [encodeLoc, Except.bind_is_ok, Except.pure_is_ok] at he
      obtain ⟨a1, ha1, i1, hi1, rfl⟩ := he
      simp only [mapExprMonoTys, Option.map_none, drop_app, drop_op, LocExpr.toCore?,
          Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
          Option.some.injEq] at hv
      obtain ⟨_, ⟨Va, hva, rfl⟩, Vi, hvi, rfl⟩ := hv
      have ha : EncOk Γ a = true := by
        simp [EncOk, annotsPresent, annotsPresentLoc, constsOf, constsOfLoc] at hok ⊢
        grind
      have hi : EncOk Γ i = true := by
        simp [EncOk, annotsPresent, annotsPresentLoc, constsOf, constsOfLoc] at hok ⊢
        grind
      have htf := hT.2.1 t (by simp [elemAnnots, elemAnnotsLoc])
      obtain ⟨iga, -, -, iua⟩ := enc_rel hf hN a a1 Va ha (tbl_child hT) ha1 hva
      obtain ⟨igi, -, -, iui⟩ := enc_rel hf hN i i1 Vi hi (tbl_child hT) hi1 hvi
      refine ⟨⟨⟨.inl (pfx_append _), iga⟩, igi⟩, by simp, fun _ _ _ _ _ h => by simp at h,
        fun U hU => ?_⟩
      cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.app.injEq] at hU
      rename_i Uf Ui
      obtain ⟨rfl, hUf, hUi⟩ := hU
      cases Uf <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.app.injEq] at hUf
      rename_i Uo Ua
      obtain ⟨rfl, hUo, hUa⟩ := hUf
      cases Uo <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.op.injEq] at hUo
      obtain ⟨rfl, rfl, -⟩ := hUo
      have la := iua _ hUa
      have li := iui _ hUi
      simp only [LocExpr.ofCore, decodeLocs, htf, restoreBinders, restoreBindersLoc]
      exact fun s => by
        simp only [LocExpr.lower]
        exact lower_elem_erase (la s) (li s)
  | .stateAt e s0, e1, V, hok, hT, he, hv => by
    simp only [encodeLoc, Except.bind_is_ok, Except.pure_is_ok] at he
    obtain ⟨r1, hr1, rfl⟩ := he
    simp only [mapExprMonoTys, Option.map_none, drop_app, drop_op, LocExpr.toCore?, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at hv
    obtain ⟨Vr, hvr, rfl⟩ := hv
    have hr : EncOk Γ e = true := by
      simp [EncOk, annotsPresent, annotsPresentLoc, constsOf, constsOfLoc] at hok ⊢
      grind
    have htf := hT.2.2 s0 (by simp [stamps, stampsLoc])
    obtain ⟨igr, -, -, iur⟩ := enc_rel hf hN e r1 Vr hr (tbl_child hT) hr1 hvr
    refine ⟨⟨.inl (pfx_append _), igr⟩, by simp, fun _ _ _ _ _ h t' => ?_, fun U hU => ?_⟩
    · simp only [LExpr.app.injEq, LExpr.op.injEq] at h
      obtain ⟨-, ⟨-, rfl, -⟩, -⟩ := h
      simp [htf]
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, ite_self,
        LExpr.app.injEq] at hU
    rename_i Uf Ur
    obtain ⟨rfl, hUf, hUr⟩ := hU
    cases Uf <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.op.injEq,
        ite_eq_left_iff, Bool.not_eq_true] at hUf
    obtain ⟨rfl, rfl, -⟩ := hUf
    have lr := iur _ hUr
    simp only [LocExpr.ofCore, decodeLocs, decodeUnary, htf, restoreBinders, restoreBindersLoc]
    exact fun _ => by
      simp only [LocExpr.lower, Location.lower]
      exact lr s0
end


/-- A read operator has a well-formed signature when the field's type has no type variable. -/
private theorem readOpFunc_sigWF (r : FieldRef) {t : LMonoTy} (ht : t.freeVars = []) :
    LFuncSigWF (readOpFunc .source r t) :=
  ⟨List.nodup_nil, fun _ h => (nomatch h), by
    simp [readOpFunc, LFuncG.mk, Form.source, ListMap.values, LMonoTy.freeVars,
      LMonoTys.freeVars],
    by simp [readOpFunc, LFuncG.mk, ht]⟩

/-- The operator of a read has a well-formed signature when the type of a field or of an
element it reads has no type variable once the checker reads it. -/
private theorem ReadOp.func_sigWF {Γ : UnorderedProgram} :
    (o : ReadOp) → (∀ f t, o = .field f t → t.freeVars = []) →
    (∀ t, o = .elem t → (eraseMono .source Γ t).freeVars = []) →
    LFuncSigWF (o.func .source Γ)
  | .field f t, hf, _ => readOpFunc_sigWF f (hf f t rfl)
  | .elem t, _, he => ⟨List.nodup_nil, fun _ h => (nomatch h), by
      simp [ReadOp.func, LFuncG.mk, Form.source, ListMap.values, LMonoTy.freeVars,
        LMonoTys.freeVars],
      by simp [ReadOp.func, LFuncG.mk, he t rfl]⟩
  | .at _, _, _ => ⟨by simp [ReadOp.func, LFuncG.mk], by
      simp [ReadOp.func, LFuncG.mk, genTyPrefix], by
      simp [ReadOp.func, LFuncG.mk, ListMap.values, LMonoTy.freeVars],
      by simp [ReadOp.func, LFuncG.mk, LMonoTy.freeVars]⟩

/-- Declaring the operators of reads of fields and elements of types without type variables
keeps `FactorySigWF`. -/
private theorem sigWF_foldl {Γ : UnorderedProgram} : (tbl : List ReadOp) → (C : Ctx) →
    FactorySigWF C.functions → (∀ f t, ReadOp.field f t ∈ tbl → t.freeVars = []) →
    (∀ t, ReadOp.elem t ∈ tbl → (eraseMono .source Γ t).freeVars = []) →
    FactorySigWF (tbl.foldl (fun C o => C.addFactoryFunction (o.func .source Γ)) C).functions
  | [], _, h, _, _ => h
  | o :: tbl, C, h, hf, he => sigWF_foldl tbl _
    (factorySigWF_addFactoryFunction C _ h (ReadOp.func_sigWF o
      (fun f t ho => hf f t (ho ▸ .head _)) (fun t ho => he t (ho ▸ .head _))))
    (fun f t hm => hf f t (.tail _ hm)) (fun t hm => he t (.tail _ hm))

/-- A successful `mapError` is a success. -/
private theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {v : α}
    (h : x.mapError f = .ok v) : x = .ok v := by
  cases x <;> simp_all [Except.mapError]

/-- A successful annotation encodes the reads of fields and elements and the time binders of the
input as operators of a table (fields at their declared types, element types without type
variables, operators of distinct names), resolves the encoding read by the checker without the
placeholder annotations of its variables, and decodes the resolution, under a substitution that
absorbs the resolver's. -/
private theorem annotateIn_inv {Γ : UnorderedProgram} {C : Ctx} {tys : Tys} {e e' : Expr}
    {expected : Option LMonoTy} {ef : Bool}
    (h : annotateIn .source Γ C tys e expected ef = .ok e') :
    ∃ (tbl : List ReadOp) (e1 : Expr) (V : Core.CoreExpr)
      (et : LExprT Core.CoreLParams.mono) (env' : Env) (S : Subst),
      (∀ f t, ReadOp.field f t ∈ tbl → ∃ d, Γ.findField? f = some d ∧
        eraseTy .source Γ d.ty = .ok t ∧ f ∈ e.fieldRefs) ∧
      (∀ t, ReadOp.elem t ∈ tbl → (eraseMono .source Γ t).freeVars = []) ∧
      (∀ f ∈ e.fieldRefs, ∃ t, ReadOp.field f t ∈ tbl) ∧
      (∀ t ∈ elemAnnots e, ReadOp.elem t ∈ tbl) ∧ (∀ s ∈ stamps e, ReadOp.at s ∈ tbl) ∧
      (∀ p ∈ tbl, ∀ q ∈ tbl, p.name = q.name → p = q) ∧
      encodeLocs e = .ok e1 ∧
      LocExpr.toCore? (dropPlaceholderVarTys tys (mapExprMonoTys (eraseMono .source Γ) e1)) =
        some V ∧
      LExpr.resolve (tbl.foldl (fun C o => C.addFactoryFunction (o.func .source Γ)) C)
        (envOf ((Imperative.HasFvars.getFvars (P := Core.Expression) V).filterMap fun x =>
          (tys[x.name]?).map (x, ·))) V = .ok (et, env') ∧
      Subst.absorbs S env'.stateSubstInfo.subst ∧
      e' = restoreBinders e (decodeLocs (fun n => tbl.find? (·.name == n))
        (LocExpr.ofCore (LExpr.applySubstT et S).unresolved)) := by
  have hd : Form.source.dropPlaceholderVarTys = true := rfl
  simp only [annotateIn, hd, ↓reduceIte, Except.bind_is_ok] at h
  obtain ⟨fs, hfs, h⟩ := h
  split at h
  case isFalse => simp [throw, throwThe, MonadExceptOf.throw, Except.bind_is_ok] at h
  rename_i hdist
  split at h
  case isFalse => simp [throw, throwThe, MonadExceptOf.throw, Except.bind_is_ok] at h
  rename_i hel
  simp only [Except.bind_is_ok] at h
  obtain ⟨e1, he1, -, -, V, hV, ⟨et, env'⟩, hr, h⟩ := h
  have hV' : LocExpr.toCore? (dropPlaceholderVarTys tys (mapExprMonoTys (eraseMono .source Γ) e1)) =
      some V := by
    unfold LocExpr.toCore at hV
    split at hV
    · rename_i c hc
      cases hV
      exact hc
    · cases hV
  have hS : ∃ S : SubstInfo, Subst.absorbs S.subst env'.stateSubstInfo.subst ∧
      e' = restoreBinders e (decodeLocs (fun n => (fs ++ (elemAnnots e).eraseDups.map ReadOp.elem ++
        (stamps e).eraseDups.map ReadOp.at).find? (·.name == n))
        (LocExpr.ofCore (LExpr.applySubstT et S.subst).unresolved)) := by
    cases expected with
    | none =>
      simp only [Except.bind_is_ok, Except.pure_is_ok] at h
      obtain ⟨S, rfl, h⟩ := h
      exact ⟨_, Subst.absorbs_refl _ env'.stateSubstInfo.isWF, h.symm⟩
    | some t =>
      simp only at h
      cases hu : Constraints.unify
          [if ef = true then (t, LExpr.toLMonoTy et) else (LExpr.toLMonoTy et, t)]
          env'.stateSubstInfo with
      | error => simp [hu, Except.mapError, Functor.map, Except.map] at h
      | ok S =>
        simp [hu, Except.mapError, Functor.map, Except.map, -List.find?_append, -List.find?_map,
          -List.append_assoc] at h
        exact ⟨S, Constraints.unify_absorbs _ _ _ hu, h.symm⟩
  obtain ⟨S, hS, rfl⟩ := hS
  have hfs1 : ∀ o ∈ fs, ∃ f d t, o = .field f t ∧ Γ.findField? f = some d ∧
      eraseTy .source Γ d.ty = .ok t ∧ f ∈ e.fieldRefs := fun o ho => by
    obtain ⟨r, hr, hp⟩ := mapM_except_mem_right _ _ _ hfs o ho
    split at hp
    · rename_i d hd
      cases ht : eraseTy .source Γ d.ty with
      | error => simp [ht, Functor.map, Except.map] at hp
      | ok t =>
        simp only [ht, bind_pure_comp, Functor.map, Except.map, Except.ok.injEq] at hp
        exact ⟨r, d, t, hp.symm, hd, ht, List.mem_eraseDups.1 hr⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at hp
  refine ⟨_, e1, V, et, env', S.subst, fun f t hm => ?_, fun t hm => ?_, fun f hf => ?_,
    fun t ht => by simp [List.mem_eraseDups, ht], fun s hs => by simp [List.mem_eraseDups, hs],
    fun p hp q hq hpq => ?_, he1, hV', mapError_ok hr, hS, rfl⟩
  · simp only [List.mem_append, List.mem_map] at hm
    rcases hm with (hm | ⟨_, -, ⟨⟩⟩) | ⟨_, -, ⟨⟩⟩
    obtain ⟨f', d, t', h, hd, ht, hf⟩ := hfs1 _ hm
    cases h
    exact ⟨d, hd, ht, hf⟩
  · simp only [List.mem_append, List.mem_map] at hm
    rcases hm with (hm | ⟨t', ht', h⟩) | ⟨_, -, ⟨⟩⟩
    · obtain ⟨_, _, _, h, -⟩ := hfs1 _ hm
      cases h
    · rw [← ReadOp.elem.inj h]
      simpa using List.all_eq_true.1 hel t' (List.mem_eraseDups.1 ht')
  · obtain ⟨p, hp, hfp⟩ := mapM_except_mem_left _ _ _ hfs f (List.mem_eraseDups.2 hf)
    split at hfp
    · rename_i d hd
      cases ht : eraseTy .source Γ d.ty with
      | error => simp [ht, Functor.map, Except.map] at hfp
      | ok t =>
        simp only [ht, bind_pure_comp, Functor.map, Except.map, Except.ok.injEq] at hfp
        subst hfp
        exact ⟨t, List.mem_append_left _ (List.mem_append_left _ hp)⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at hfp
  · have hc := List.all_eq_true.1 (List.all_eq_true.1 hdist p hp) q hq
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
    exact hc.resolve_right (· hpq)

/-- Dropping the annotations of free variables commutes with a map of the annotations. -/
theorem eraseFvarTys_replace (f : LMonoTy → LMonoTy) (e : Core.Expression.Expr) :
    (e.replaceUserProvidedType f).eraseFvarTys = e.eraseFvarTys.replaceUserProvidedType f := by
  induction e <;> simp_all [LExpr.eraseFvarTys]

/-- A successful annotation of `e`, under the premises of `annotateIn_rel`, is the decoding, by a
table that names only read operators and decodes the reads of `e` (`TblOk`), of a term equal up
to the annotations of free variables and of read operators to the Core term `V` of the encoding
of `e`, which satisfies `EncOk`. -/
private theorem annotateIn_enc {Γ : UnorderedProgram} {C : Ctx} {tys : Tys} {e e' : Expr}
    {expected : Option LMonoTy} {ef : Bool}
    (hok : constrainedOk Γ = true) (hin : inputsOk Γ = true) (hC : context .source Γ = .ok C)
    (hg : annotsGround Γ e = true) (hk : constSortsFixed Γ e = true)
    (htys : ∀ (x : String) (t : LMonoTy), tys[x]? = some t → t.freeVars = [])
    (h : annotateIn .source Γ C tys e expected ef = .ok e') :
    ∃ (tbl : String → Option ReadOp) (e1 : Expr) (V U : Core.CoreExpr),
      (∀ n, isReadOp n = false → tbl n = none) ∧ EncOk Γ e = true ∧ TblOk tbl e ∧
      encodeLocs e = .ok e1 ∧
      LocExpr.toCore? (dropPlaceholderVarTys tys (mapExprMonoTys (eraseMono .source Γ) e1)) =
        some V ∧ AnnotsGroundBut isReadOp [] V ∧
      dropOps isReadOp U.eraseFvarTys = dropOps isReadOp V.eraseFvarTys ∧
      e' = restoreBinders e (decodeLocs tbl (LocExpr.ofCore U)) := by
  obtain ⟨tbl, e1, V, et, env', S, hF, hEl, hT2, hT3, hT4, hD, he1, hV, hr, hS, rfl⟩ :=
    annotateIn_inv h
  simp only [annotsGround, Bool.and_eq_true, List.all_eq_true] at hg
  obtain ⟨⟨⟨hp, ho⟩, hb⟩, hfld⟩ := hg
  have hfind : ∀ o ∈ tbl, tbl.find? (·.name == o.name) = some o := fun o hm => by
    obtain ⟨p, hq⟩ := Option.isSome_iff_exists.1
      (List.find?_isSome.2 ⟨o, hm, beq_self_eq_true _⟩ : (tbl.find? (·.name == o.name)).isSome)
    have hpe := List.find?_some hq
    simp only [beq_iff_eq] at hpe
    rw [hq, hD p (List.mem_of_find?_eq_some hq) o hm hpe]
  have hN : ∀ n, isReadOp n = false → tbl.find? (·.name == n) = none := fun n hn =>
    List.find?_eq_none.2 fun p _ hpn => by
      simp only [beq_iff_eq] at hpn
      simp [← hpn, ReadOp.name_pfx] at hn
  have hE : EncOk Γ e = true := by
    simp only [EncOk, Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨⟨hp, ho⟩, hb⟩, by simpa [constSortsFixed] using hk⟩
  have hTb : TblOk (fun n => tbl.find? (·.name == n)) e :=
    ⟨fun f hf => (hT2 f hf).imp fun t ht => hfind (.field f t) ht,
      fun t ht => hfind (.elem t) (hT3 t ht),
      fun s hs => hfind (.at s) (hT4 s hs)⟩
  have hf : Sem.eraseMono Γ ∘ eraseMono .source Γ = Sem.eraseMono Γ :=
    funext (eraseMono_source_of_ok hok)
  obtain ⟨hgV, -, -, -⟩ := enc_rel hf hN e e1 V hE hTb he1 hV
  have hsig := sigWF_foldl tbl C (context_sigWF hin hC) (fun f t hm => by
    obtain ⟨d, hd, ht, hpe⟩ := hF f t hm
    have hc := (hfld f hpe).1
    simp only [hd, Option.all_some, closedTy] at hc
    unfold eraseTy at ht
    split at ht <;> simp_all) hEl
  have hwf := envOf_TEnvWF (G := ((Imperative.HasFvars.getFvars (P := Core.Expression) V).filterMap
      fun x => (tys[x.name]?).map (x, ·))) fun p hp => by
    obtain ⟨x, -, hx⟩ := List.mem_filterMap.1 hp
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact htys _ _ ht
  exact ⟨_, e1, V, _, hN, hE, hTb, he1, hV, hgV,
    resolve_dropOps isReadOp hr hwf hsig hgV S hS, rfl⟩

/-- **The checker's annotation of an expression is the expression up to the annotations of its
free variables, as the relation reads both** (`Sem.eraseExpr`): for a program whose
constrained types the relation reads in one step (`constrainedOk`), whose checker inputs are
well formed (`inputsOk`), for an expression whose operators and binders are annotated with types
that have no type variable once the checker reads them (`annotsGround`) and whose constants keep
their sorts (`constSortsFixed`), in a frame of variables at types without type variables. -/
theorem annotateIn_rel {Γ : UnorderedProgram} {C : Ctx} {tys : Tys} {e e' : Expr}
    {expected : Option LMonoTy} {ef : Bool}
    (hok : constrainedOk Γ = true) (hin : inputsOk Γ = true) (hC : context .source Γ = .ok C)
    (hg : annotsGround Γ e = true) (hk : constSortsFixed Γ e = true)
    (htys : ∀ (x : String) (t : LMonoTy), tys[x]? = some t → t.freeVars = [])
    (h : annotateIn .source Γ C tys e expected ef = .ok e') :
    (Sem.eraseExpr Γ e').eraseFvarTys = (Sem.eraseExpr Γ e).eraseFvarTys := by
  obtain ⟨_, e1, V, U, hN, hE, hT, he1, hV, -, hU, rfl⟩ := annotateIn_enc hok hin hC hg hk htys h
  exact (enc_rel (funext (eraseMono_source_of_ok hok)) hN e e1 V hE hT he1 hV).2.2.2 U hU .current


/-! ## The names the binding check reads -/

mutual
/-- **The binding check reads the names of the erasure.** The names `t.ident x`
(`StateLabel.ident`) of the pairs of a stamp and a variable that `stampedReads` collects in `e` at
the ambient stamp `s` are the names its erasure reads (`LocExpr.hfvs`), with what the calls of
state-reading functions read (`UnorderedProgram.sfReads`). -/
theorem stampedReads_ident {prog : UnorderedProgram} :
    ∀ (e : Expr) (s : StateLabel),
      (stampedReads prog e s).map (fun p => p.1.ident p.2) = LocExpr.hfvs e s prog.sfReads
  | .const _ _, _ | .bvar _ _, _ => rfl
  | .op _ o _, _ => by
    cases h : prog.findStateFunc? o.name <;>
      simp [stampedReads, LocExpr.hfvs, UnorderedProgram.sfReads, h]
  | .read _ l _, s => stampedReadsLoc_ident l s
  | .abs _ _ _ e, s => stampedReads_ident e s
  | .quant _ _ _ _ a b, s => by
    simp only [stampedReads, LocExpr.hfvs, List.map_append, List.map_map, stampedReads_ident a s,
      stampedReads_ident b s]
    rfl
  | .app _ a b, s | .eq _ a b, s => by
    simp only [stampedReads, LocExpr.hfvs, List.map_append, stampedReads_ident a s,
      stampedReads_ident b s]
  | .ite _ c a b, s => by
    simp only [stampedReads, LocExpr.hfvs, List.map_append, stampedReads_ident c s,
      stampedReads_ident a s, stampedReads_ident b s]
/-- `stampedReads_ident` for the read of a location (`Location.hfvs`). -/
theorem stampedReadsLoc_ident {prog : UnorderedProgram} :
    ∀ (l : Location) (s : StateLabel),
      (stampedReadsLoc prog l s).map (fun p => p.1.ident p.2) = Location.hfvs l s prog.sfReads
  | .var _, _ => rfl
  | .field r _, s => by
    simp only [stampedReadsLoc, Location.hfvs, List.map_cons, stampedReads_ident r s]
  | .elem a i, s => by
    simp only [stampedReadsLoc, Location.hfvs, List.map_cons, List.map_append,
      stampedReads_ident a s, stampedReads_ident i s]
  | .stateAt e t, _ => stampedReads_ident e t
end

/-- The meet, stated by list membership: the hash sets change its cost, not its result. -/
theorem TimeFacts.meet_eq (a b : TimeFacts) : a.meet b =
    { decl := a.decl.filter (· ∈ b.decl),
      snaps := a.snaps.filterMap fun (l, vs) =>
        (b.snaps.lookup l).map fun ws => (l, vs.filter (· ∈ ws)) } := by
  have keep (vs ws : List String) : vs.filter (Std.HashSet.ofList ws).contains =
      vs.filter (· ∈ ws) :=
    List.filter_congr fun x _ => by simp [Std.HashSet.contains_ofList]
  simp [TimeFacts.meet, keep]

end

end Cortex.TypeCheck
