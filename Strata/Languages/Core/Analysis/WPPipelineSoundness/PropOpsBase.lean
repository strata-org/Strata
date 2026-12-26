/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.FactoryTransport
import all Strata.Transform.MonomorphizeFunctionsProps
public import Strata.Languages.Core.ProgramProps
import all Strata.Languages.Core.Program

/-! # Rewrites that keep the operators of axioms, lemmas and `distinct` declarations declared

`PropOpsDeclared s p` states that every operator of every axiom, lemma and `distinct`
declaration of `p` is a function of the runtime factory over the state's factory of the
declarations before it. A rewrite keeps it when it maps every such declaration of its output to
one of its input with the same operator names and a runtime factory before it that finds no
fewer names (`PropOpsDeclared.of_index`). Two shapes of rewrite do: one that rewrites procedure
bodies only (`PropOpsDeclared.of_eraseBody`), and one that keeps the declarations other than
procedures, in order (`PropOpsDeclared.of_nonProcs`). In each the state's factory after it finds
every name the one before it does.

Key theorems: `runtimeFactoryOf_isSome`, `PropOpsDeclared.of_index`,
`PropOpsDeclared.of_eraseBody`, `PropOpsDeclared.of_nonProcs`, `filter_nonProc_of_bodyRel`. -/

namespace Core.Specification.Analysis.WPPipeline

open Core Imperative Lambda Core.MonomorphizeFunctions
open _root_.Core.Specification.Analysis.WPPipeline.LoopElim
  (eraseBody runtimeFactoryOf_map_eraseBody)

public section

/-- A runtime factory finds a name exactly when its base does or a declaration contributes a
    function of that name. -/
theorem runtimeFactoryOf_isSome {F : Lambda.Factory CoreLParams} {decls : List Decl}
    {n : String} :
    ((runtimeFactoryOf F decls)[n]?).isSome = Bool.true ↔
      (F[n]?).isSome = Bool.true ∨ ∃ d ∈ decls, ∃ f ∈ declFns d, f.name.name = n := by
  rw [runtimeFactoryOf_eq, Lambda.FactoryG.getElem?_foldl_pushIfNew]
  cases F[n]? <;> simp [List.find?_isSome]

/-- The `k`-th element of a filtered list sits at an index of the list before which the filter
    keeps exactly the first `k` elements it keeps. -/
private theorem getElem?_filter_prefix {α : Type _} {P : α → Bool} :
    ∀ (l : List α) (k : Nat) (a : α), (l.filter P)[k]? = some a →
      ∃ i, l[i]? = some a ∧ (l.take i).filter P = (l.filter P).take k
  | [], _, _, h => nomatch h
  | b :: l, k, a, h => by
    by_cases hb : P b = Bool.true
    · rw [List.filter_cons_of_pos hb] at h ⊢
      rcases k with _ | k
      · exact ⟨0, by simpa using h, by simp⟩
      obtain ⟨i, hi, ht⟩ := getElem?_filter_prefix l k a h
      exact ⟨i + 1, hi, by simp [List.filter_cons_of_pos hb, ht]⟩
    · rw [List.filter_cons_of_neg hb] at h ⊢
      obtain ⟨i, hi, ht⟩ := getElem?_filter_prefix l k a h
      exact ⟨i + 1, hi, by simp [List.filter_cons_of_neg hb, ht]⟩

/-- `d` is an axiom, a lemma or a `distinct` declaration. -/
abbrev IsPropDecl (d : Decl) : Prop := d.kind = .ax ∨ d.kind = .lemma ∨ d.kind = .distinct

/-- **`PropOpsDeclared` from an index map**: every axiom, lemma or `distinct` declaration of
    `p'` has its operators among those of one of `p`, whose runtime factory before it finds no
    name the one before the declaration of `p'` does not. -/
theorem PropOpsDeclared.of_index {s s' : Transform.CoreTransformState} {p p' : Program}
    (hidx : ∀ i' d', p'.decls[i']? = some d' → IsPropDecl d' → ∃ i d, p.decls[i]? = some d ∧
      IsPropDecl d ∧
      (∀ e' ∈ d'.ownExprs, ∀ o' ∈ Lambda.LExpr.getOps e', ∃ e ∈ d.ownExprs,
        ∃ o ∈ Lambda.LExpr.getOps e, o.name = o'.name) ∧
      ∀ n : String, ((runtimeFactoryOf s.factory (p.decls.take i))[n]?).isSome = Bool.true →
        ((runtimeFactoryOf s'.factory (p'.decls.take i'))[n]?).isSome = Bool.true)
    (h : PropOpsDeclared s p) : PropOpsDeclared s' p' := by
  intro i' d' hi' hk' e' he' o' ho'
  obtain ⟨i, d, hi, hk, hops, hrt⟩ := hidx i' d' hi' hk'
  obtain ⟨e, he, o, ho, hn⟩ := hops e' he' o' ho'
  exact hrt _ (hn ▸ h i d hi hk e he o ho)

/-- Forgetting procedure bodies keeps the operators of an axiom, lemma or `distinct` declaration. -/
private theorem eraseBody_prop {d : Decl} (hk : IsPropDecl (eraseBody d)) : eraseBody d = d := by
  cases d <;> first | rfl | (rcases hk with h | h | h <;> cases h)

/-- **A rewrite of procedure bodies keeps the operators of every axiom, lemma and `distinct`
    declaration declared before it** (`PropOpsDeclared`) when the state's factory after it
    finds every name the one before it does. -/
theorem PropOpsDeclared.of_eraseBody {s s' : Transform.CoreTransformState} {p p' : Program}
    (hd : p.decls.map eraseBody = p'.decls.map eraseBody)
    (hF : ∀ n : String, (s.factory[n]?).isSome = Bool.true → (s'.factory[n]?).isSome = Bool.true)
    (h : PropOpsDeclared s p) : PropOpsDeclared s' p' := by
  refine PropOpsDeclared.of_index (fun i d' hi hk => ⟨i, d', ?_, hk, fun e he o ho =>
    ⟨e, he, o, ho, rfl⟩, fun n hn => ?_⟩) h
  · have he : (p'.decls.map eraseBody)[i]? = some (eraseBody d') := by simp [hi]
    have hk' : IsPropDecl (eraseBody d') := by cases d' <;> exact hk
    rw [← hd, List.getElem?_map] at he
    obtain ⟨d, hd₀, hde⟩ := Option.map_eq_some_iff.1 he
    rw [hd₀, ← eraseBody_prop (hde ▸ hk' : IsPropDecl (eraseBody d)), hde, eraseBody_prop hk']
  · rw [← runtimeFactoryOf_map_eraseBody, List.map_take, hd, ← List.map_take,
      runtimeFactoryOf_map_eraseBody, runtimeFactoryOf_isSome] at hn
    exact runtimeFactoryOf_isSome.2 (hn.imp_left (hF n))

/-- The declarations other than procedures fix the runtime factory. -/
private theorem runtimeFactoryOf_filter_nonProc (base : Lambda.Factory CoreLParams)
    (ds : List Decl) :
    runtimeFactoryOf base (ds.filter fun d => !d.isProc) = runtimeFactoryOf base ds := by
  unfold runtimeFactoryOf
  induction ds generalizing base with
  | nil => rfl
  | cons d ds ih =>
    cases d <;> simp only [List.filter_cons, Decl.isProc, Decl.kind, List.foldl_cons] <;> exact ih _

/-- A non-procedure at `i'` of `ds'` sits at an `i` of `ds` with the same non-procedures before. -/
private theorem nonProc_index {ds ds' : List Decl}
    (hd : ds.filter (fun d => !d.isProc) = ds'.filter fun d => !d.isProc) {i' : Nat} {d' : Decl}
    (hi : ds'[i']? = some d') (hnp : (!d'.isProc) = Bool.true) :
    ∃ i, ds[i]? = some d' ∧
      (ds.take i).filter (fun d => !d.isProc) = (ds'.take i').filter fun d => !d.isProc := by
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 hi
  have hf := congrArg (List.filter fun d : Decl => !d.isProc) (List.take_append_drop i' ds')
  rw [List.drop_eq_getElem_cons hlt, heq, List.filter_append,
    List.filter_cons_of_pos (p := fun d : Decl => !d.isProc) hnp] at hf
  obtain ⟨i, hi₀, ht⟩ := getElem?_filter_prefix ds
    ((ds'.take i').filter fun d => !d.isProc).length d' (by rw [hd, ← hf]; simp)
  exact ⟨i, hi₀, ht.trans (by rw [hd, ← hf, List.take_left' rfl])⟩

/-- **A phase that keeps the declarations other than procedures, in order, keeps the operators of
    every axiom, lemma and `distinct` declaration declared before it** (`PropOpsDeclared`) when the
    state's factory after it finds every name the one before it does: procedures declare no
    function and are no axiom, lemma or `distinct` declaration. -/
theorem PropOpsDeclared.of_nonProcs {s s' : Transform.CoreTransformState} {p p' : Program}
    (hd : p.decls.filter (fun d => !d.isProc) = p'.decls.filter fun d => !d.isProc)
    (hF : ∀ n : String, (s.factory[n]?).isSome = Bool.true → (s'.factory[n]?).isSome = Bool.true)
    (h : PropOpsDeclared s p) : PropOpsDeclared s' p' := by
  refine PropOpsDeclared.of_index (fun i' d' hi hk => ?_) h
  have hnp : (!d'.isProc) = Bool.true := by rcases hk with h | h | h <;> simp [Decl.isProc, h]
  obtain ⟨i, hi₀, ht⟩ := nonProc_index hd hi hnp
  refine ⟨i, d', hi₀, hk, fun e he o ho => ⟨e, he, o, ho, rfl⟩, fun n hn => ?_⟩
  rw [← runtimeFactoryOf_filter_nonProc, ht, runtimeFactoryOf_filter_nonProc,
    runtimeFactoryOf_isSome] at hn
  exact runtimeFactoryOf_isSome.2 (hn.imp_left (hF n))

/-- Declarations related position by position, each kept or a procedure related to a procedure,
    have the same declarations other than procedures. -/
private theorem filter_nonProc_of_rel₂ {R : Decl → Decl → Prop}
    (hR : ∀ d d', R d d' → d' = d ∨ (d.isProc = Bool.true ∧ d'.isProc = Bool.true)) :
    ∀ {ds ds' : List Decl}, List.Rel₂ R ds ds' →
      ds.filter (fun d => !d.isProc) = ds'.filter fun d => !d.isProc
  | _, _, .nil => rfl
  | _, _, .cons (a := d) (b := d') hr h => by
    rcases hR d d' hr with rfl | ⟨h₁, h₂⟩
    · simp only [List.filter_cons, filter_nonProc_of_rel₂ hR h]
    · simp [h₁, h₂, filter_nonProc_of_rel₂ hR h]

/-- A body rewrite keeps the declarations other than procedures. -/
theorem filter_nonProc_of_bodyRel {R : Statements → Statements → Prop} {ds ds' : List Decl}
    (h : List.Rel₂ (Core.Decl.BodyRel R) ds ds') :
    ds.filter (fun d => !d.isProc) = ds'.filter fun d => !d.isProc :=
  filter_nonProc_of_rel₂ (fun _ _ hr =>
    hr.alike.imp id fun ⟨_, _, _, h₁, h₂, _⟩ => ⟨h₁ ▸ rfl, h₂ ▸ rfl⟩) h

end -- public section

end Core.Specification.Analysis.WPPipeline
