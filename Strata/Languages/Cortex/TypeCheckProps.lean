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
- `annotateIn_rel`: the checker's annotation of an expression is the expression up to the
  annotations of its free variables, as the relation reads both.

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
  have h : mangledName (.tcons "Array" [e]) = "Array$" ++ mangledName e := by
    simp [mangledName, mangledNames]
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
  exact Factory.sigWFb_sound h.2

/-- **The type environment of variables at closed types is well formed.** -/
theorem envOf_TEnvWF {G : Gamma} (h : ∀ p ∈ G, p.2.freeVars = []) :
    LExpr.TEnvWF (T := Core.CoreLParams) (envOf G) := by
  refine pushEmptyContext_addInNewestContext_preserves_TEnvWF _ _
    (LExpr.TEnvWF_default (T := Core.CoreLParams)) fun ty hty => ?_
  have hm := Strata.Util.HMap.mem_values_ofList _ _ hty
  simp only [List.map_map, List.mem_map, Function.comp_def] at hm
  obtain ⟨p, hp, rfl⟩ := hm
  exact ⟨by simp [LTy.freeVars, h p hp], rfl⟩


/-! ## The annotation of an expression -/

/-- The relation reads an expression the checker reads as it reads the expression, when its
constants keep their sorts (`constSortsFixed`) and the check `constrainedOk` accepts the
program. -/
theorem sem_eraseExpr_source {Γ : UnorderedProgram} (hok : constrainedOk Γ = true) (e : Expr)
    (hk : constSortsFixed Γ e = true) :
    Sem.eraseExpr Γ (eraseExpr .source Γ e) = Sem.eraseExpr Γ e := by
  have hf : Sem.eraseMono Γ ∘ eraseMono .source Γ = Sem.eraseMono Γ :=
    funext (eraseMono_source_of_ok hok)
  induction e <;>
    simp_all [constSortsFixed, constsOf, eraseExpr, mapExprMonoTys, Sem.eraseExpr,
      LExpr.replaceUserProvidedType]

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

/-- The checker's reading of an expression whose operators and binders are annotated, at types
without type variables once the checker reads them, has ground annotations. -/
private theorem annotsGround_source {Γ : UnorderedProgram} (e : Expr)
    (hp : annotsPresent e = true)
    (ho : ∀ p ∈ e.opAnnots, (eraseMono .source Γ p.2).freeVars = [])
    (hb : ∀ t ∈ e.binderAnnotations, (eraseMono .source Γ t).freeVars = []) :
    (eraseExpr .source Γ e).AnnotsGround [] := by
  have hg : ∀ ty : Option LMonoTy, ty.isSome = true →
      (∀ t, ty = some t → (eraseMono .source Γ t).freeVars = []) →
      LExpr.GroundAnnot [] (ty.map (eraseMono .source Γ)) := by
    rintro (_ | t) hs ht
    · cases hs
    · exact ⟨_, rfl, ht t rfl, aliasFree_nil _⟩
  induction e with
  | op m o ty =>
    exact hg ty hp fun t h => ho (o, t) (by simp [LExpr.opAnnots, h])
  | abs m n ty b ih =>
    simp only [annotsPresent, Bool.and_eq_true, LExpr.opAnnots, LExpr.binderAnnotations,
      List.mem_append] at hp ho hb
    exact ⟨hg ty hp.1 fun t h => hb t (.inl (by simp [h])), ih hp.2 ho fun t h => hb t (.inr h)⟩
  | quant m k n ty tr b iht ihb =>
    simp only [annotsPresent, Bool.and_eq_true, LExpr.opAnnots, LExpr.binderAnnotations,
      List.mem_append] at hp ho hb
    exact ⟨hg ty hp.1.1 fun t h => hb t (.inl (.inl (by simp [h]))),
      iht hp.1.2 (fun p h => ho p (.inl h)) fun t h => hb t (.inl (.inr h)),
      ihb hp.2 (fun p h => ho p (.inr h)) fun t h => hb t (.inr h)⟩
  | app m a b iha ihb | eq m a b iha ihb =>
    simp only [annotsPresent, Bool.and_eq_true, LExpr.opAnnots, LExpr.binderAnnotations,
      List.mem_append] at hp ho hb
    exact ⟨iha hp.1 (fun p h => ho p (.inl h)) fun t h => hb t (.inl h),
      ihb hp.2 (fun p h => ho p (.inr h)) fun t h => hb t (.inr h)⟩
  | ite m c t f ihc iht ihf =>
    simp only [annotsPresent, Bool.and_eq_true, LExpr.opAnnots, LExpr.binderAnnotations,
      List.mem_append] at hp ho hb
    exact ⟨ihc hp.1.1 (fun p h => ho p (.inl (.inl h))) fun t h => hb t (.inl (.inl h)),
      iht hp.1.2 (fun p h => ho p (.inl (.inr h))) fun t h => hb t (.inl (.inr h)),
      ihf hp.2 (fun p h => ho p (.inr h)) fun t h => hb t (.inr h)⟩
  | _ => trivial

/-- Dropping the placeholder annotations of variables keeps ground annotations. -/
private theorem annotsGround_drop (tys : Tys) {e : Expr} (h : e.AnnotsGround []) :
    (dropPlaceholderVarTys tys e).AnnotsGround [] := by
  induction e with
  | fvar m x ty =>
    simp only [dropPlaceholderVarTys, mapExpr]
    split
    · rename_i hm
      split at hm
      · rename_i heq
        cases heq
        split at hm <;> cases hm
        trivial
      · cases hm
    · trivial
  | _ => simp_all [dropPlaceholderVarTys, mapExpr, LExpr.AnnotsGround]

/-- A successful `mapError` is a success. -/
private theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {v : α}
    (h : x.mapError f = .ok v) : x = .ok v := by
  cases x <;> simp_all [Except.mapError]

/-- A successful annotation is the resolution of the input read by the checker, without the
placeholder annotations of its variables, under a substitution that absorbs the resolver's. -/
private theorem annotateIn_inv {Γ : UnorderedProgram} {C : Ctx} {tys : Tys} {e e' : Expr}
    {expected : Option LMonoTy} {ef : Bool}
    (h : annotateIn .source Γ C tys e expected ef = .ok e') :
    ∃ et env' S, LExpr.resolve C (envOf ((Imperative.HasFvars.getFvars (P := Core.Expression)
        (dropPlaceholderVarTys tys (eraseExpr .source Γ e))).filterMap fun x =>
          (tys[x.name]?).map (x, ·))) (dropPlaceholderVarTys tys (eraseExpr .source Γ e)) =
        .ok (et, env') ∧ Subst.absorbs S env'.stateSubstInfo.subst ∧
      e' = (LExpr.applySubstT et S).unresolved := by
  simp only [annotateIn, Form.source, ↓reduceIte, bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i v hr
  obtain ⟨et, env'⟩ := v
  have hr' := mapError_ok hr
  refine ⟨et, env', ?_⟩
  cases expected with
  | none =>
    cases h
    exact ⟨_, hr', Subst.absorbs_refl _ env'.stateSubstInfo.isWF, rfl⟩
  | some t =>
    simp only at h
    split at h
    · cases h
    rename_i S hu
    have hu' := mapError_ok hu
    cases h
    exact ⟨_, hr', Constraints.unify_absorbs _ _ _ hu', rfl⟩

/-- Dropping the annotations of free variables commutes with a map of the annotations. -/
theorem eraseFvarTys_replace (f : LMonoTy → LMonoTy) (e : Expr) :
    (e.replaceUserProvidedType f).eraseFvarTys = e.eraseFvarTys.replaceUserProvidedType f := by
  induction e <;> simp_all [LExpr.replaceUserProvidedType, LExpr.eraseFvarTys]

/-- Dropping the placeholder annotations of variables changes no annotation but those of free
variables. -/
private theorem eraseFvarTys_drop (tys : Tys) (e : Expr) :
    (dropPlaceholderVarTys tys e).eraseFvarTys = e.eraseFvarTys := by
  induction e with
  | fvar m x ty =>
    simp only [dropPlaceholderVarTys, mapExpr]
    split
    · rename_i hm
      split at hm
      · rename_i heq
        cases heq
        split at hm <;> cases hm
        rfl
      · cases hm
    · rfl
  | _ => simp_all [dropPlaceholderVarTys, mapExpr, LExpr.eraseFvarTys]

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
  obtain ⟨et, env', S, hr, hS, rfl⟩ := annotateIn_inv h
  simp only [annotsGround, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hg
  have hwf := envOf_TEnvWF (G := ((Imperative.HasFvars.getFvars (P := Core.Expression)
      (dropPlaceholderVarTys tys (eraseExpr .source Γ e))).filterMap fun x =>
        (tys[x.name]?).map (x, ·))) fun p hp => by
    obtain ⟨x, -, hx⟩ := List.mem_filterMap.1 hp
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact htys _ _ ht
  have hu := LExpr.resolve_unresolved_eraseFvarTys hr hwf (context_sigWF hin hC)
    (annotsGround_drop tys (annotsGround_source e hg.1.1 (fun p hp => hg.1.2 p hp) hg.2)) S hS
  change (LExpr.replaceUserProvidedType _ _).eraseFvarTys =
    (LExpr.replaceUserProvidedType _ _).eraseFvarTys
  rw [eraseFvarTys_replace, hu, eraseFvarTys_drop, ← eraseFvarTys_replace]
  exact congrArg LExpr.eraseFvarTys (sem_eraseExpr_source hok e hk)


end

end Cortex.TypeCheck
