/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
public import Strata.Languages.SMT.Lean.Query
import all Strata.Languages.SMT.Lean.Query
import all Strata.Languages.SMT.DenoteTyped
import all Strata.Languages.SMT.DenoteTypedProps
import all Strata.Languages.SMT.DenoteTypedSMTQuery
import all Strata.Languages.SMT.Term
import Strata.Util.ListUtilsProps
import all Strata.Util.OrderedSet
import all Strata.Util.OrderedSetProps
import Strata.Util.StateMProps

/-!
# What the pruning of `prepareTerms` keeps

Facts about the functions with which `prepareTerms` (module `Strata.Languages.SMT.Lean.Query`)
prunes a query, for the proof of `prepareTerms_WF` in `Strata.Languages.SMT.Lean.QueryCorrect`:

- `mem_reachedSorts`: the declared sorts pruning keeps include every one a kept term uses;
  `reachedSorts_sub`: they are declared sorts of the context.
- `neededFunctions_closed`: the functions the search of `neededFunctions` finds include every one
  that a root, an axiom or the body of a found definition applies.

One fact is about the size bound (`withinPreparedNodes`) instead: `anySort_eq_collectSort`, the
check with which the bound looks into a sort for an array sort sees the sorts that `collectSort`
collects for it.

The typing lemmas they serve are in `Strata.Languages.SMT.DenoteTypedProps` (`typeCheck_restrict`: a
term keeps its typing against fewer functions and declared sorts when every function it applies and
every sort it uses is kept) and `Strata.Languages.SMT.DenoteTypedSMTQuery` (`IFsWF_filter`: a
`define-fun` preamble of which only some definitions are kept stays well formed).
-/

namespace Strata.SMT.LeanExport

open Strata.SMT.DenoteTyped
open Classical

/-! ### What the collecting folds collect -/

/-- `foldTerm` collecting into an accumulator with a membership `Mem`: when `visit` keeps what the
accumulator has and adds the elements `P` gives for the visited term, the result has what `acc`
has and every element `P` gives for a subterm (`SubTerm`). -/
private theorem foldTerm_collect {α β : Type} (visit : α → Term → α) (Mem : β → α → Prop)
    (P : Term → β → Prop)
    (hmono : ∀ a s x, Mem x a → Mem x (visit a s))
    (hadd : ∀ a s x, P s x → Mem x (visit a s)) (t : Term) (acc : α) :
    (∀ x, Mem x acc → Mem x (foldTerm visit acc t)) ∧
      ∀ s, SubTerm s t → ∀ x, P s x → Mem x (foldTerm visit acc t) := by
  match t with
  | .app op args ty =>
    rw [foldTerm.eq_def]
    have hl := List.foldl_grows Mem
      (fun (b : {x // x ∈ args}) y => ∀ s, SubTerm s b.1 → ∀ x, P s x → Mem x y)
      (fun _ _ _ hx hxy s hs x hp => hxy x (hx s hs x hp))
      (fun acc t => foldTerm visit acc t.1) args.attach
      (fun b _ a => foldTerm_collect visit Mem P hmono hadd b.1 a)
      (visit acc (.app op args ty))
    refine ⟨fun x hx => hl.1 x (hmono acc _ x hx), fun s hs x hp => ?_⟩
    cases hs with
    | refl => exact hl.1 x (hadd acc _ x hp)
    | app ha hsub => exact hl.2 ⟨_, ha⟩ (List.mem_attach _ _) s hsub x hp
  | .some a =>
    rw [foldTerm.eq_def]
    have ih := foldTerm_collect visit Mem P hmono hadd a (visit acc (.some a))
    refine ⟨fun x hx => ih.1 x (hmono acc _ x hx), fun s hs x hp => ?_⟩
    cases hs with
    | refl => exact ih.1 x (hadd acc _ x hp)
    | some hsub => exact ih.2 s hsub x hp
  | .quant q vs tr b =>
    rw [foldTerm.eq_def]
    have hb := foldTerm_collect visit Mem P hmono hadd b (visit acc (.quant q vs tr b))
    have hl := List.foldl_grows Mem
      (fun (g : {x // x ∈ tr}) y => ∀ a ∈ g.1, ∀ s, SubTerm s a → ∀ x, P s x → Mem x y)
      (fun _ _ _ hx hxy a ha s hs x hp => hxy x (hx a ha s hs x hp))
      (fun acc ts => ts.1.attach.foldl (fun acc t => foldTerm visit acc t.1) acc) tr.attach
      (fun g _ a => by
        have hi := List.foldl_grows Mem
          (fun (c : {x // x ∈ g.1}) y => ∀ s, SubTerm s c.1 → ∀ x, P s x → Mem x y)
          (fun _ _ _ hx hxy s hs x hp => hxy x (hx s hs x hp))
          (fun acc t => foldTerm visit acc t.1) g.1.attach
          (fun c _ a' => foldTerm_collect visit Mem P hmono hadd c.1 a') a
        exact ⟨hi.1, fun a' ha' s hs x hp => hi.2 ⟨a', ha'⟩ (List.mem_attach _ _) s hs x hp⟩)
      (foldTerm visit (visit acc (.quant q vs tr b)) b)
    refine ⟨fun x hx => hl.1 x (hb.1 x (hmono acc _ x hx)), fun s hs x hp => ?_⟩
    cases hs with
    | refl => exact hl.1 x (hb.1 x (hadd acc _ x hp))
    | body hsub => exact hl.1 x (hb.2 s hsub x hp)
    | trigger hg ha hsub => exact hl.2 ⟨_, hg⟩ (List.mem_attach _ _) _ ha s hsub x hp
  | .prim _ | .var _ | .none _ =>
    rw [foldTerm.eq_def]
    exact ⟨hmono acc _, fun s hs x hp => by cases hs; exact hadd acc _ x hp⟩
termination_by sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals grind [→ List.sizeOf_lt_of_mem]

/-- `collectFunctions acc t` has what `acc` has, and every function applied in `t`. -/
private theorem collectFunctions_spec (acc : Std.HashSet UF) (t : Term) :
    (∀ x, acc.contains x = true → (collectFunctions acc t).contains x = true) ∧
    ∀ s, SubTerm s t → ∀ uf, (∃ args rty, s = .app (.core (.uf uf)) args rty) →
      (collectFunctions acc t).contains uf = true := by
  rw [collectFunctions.eq_1]
  refine foldTerm_collect _ (fun (x : UF) (a : Std.HashSet UF) => a.contains x = true)
    (fun s uf => ∃ args rty, s = .app (.core (.uf uf)) args rty) ?_ ?_ t acc
  · intro a s x hx
    split
    · rw [Std.HashSet.contains_insert, hx, Bool.or_true]
    · exact hx
  · intro a s x ⟨args, rty, e⟩
    subst e
    simp only [Std.HashSet.contains_insert, BEq.rfl, Bool.true_or]

/-- `collectSort acc ty` has what `acc` has, and every sort `ty` is built from (`SortPart`). -/
private theorem collectSort_spec (acc : Array TermType) (ty : TermType) :
    (∀ x ∈ acc, x ∈ collectSort acc ty) ∧ ∀ c, SortPart c ty → c ∈ collectSort acc ty := by
  have hpush : (∀ x ∈ acc, x ∈ (if acc.contains ty = true then acc else acc.push ty)) ∧
      ty ∈ (if acc.contains ty = true then acc else acc.push ty) := by
    split
    · rename_i hc
      exact ⟨fun x hx => hx, Array.contains_iff_mem.mp hc⟩
    · exact ⟨fun x hx => Array.mem_push_of_mem _ hx, Array.mem_push_self⟩
  match ty with
  | .option ty' =>
    rw [collectSort.eq_def]
    have ih := collectSort_spec (if acc.contains (.option ty') = true then acc
      else acc.push (.option ty')) ty'
    refine ⟨fun x hx => ih.1 x (hpush.1 x hx), fun c hc => ?_⟩
    cases hc with
    | refl => exact ih.1 _ hpush.2
    | option hc => exact ih.2 c hc
  | .constr id args =>
    rw [collectSort.eq_def]
    have hl := List.foldl_grows (fun (x : TermType) (a : Array TermType) => x ∈ a)
      (fun (a : TermType) (x : Array TermType) => ∀ c, SortPart c a → c ∈ x)
      (fun b x y hx hxy c hc => hxy c (hx c hc)) collectSort args
      (fun a ha acc' => collectSort_spec acc' a)
      (if acc.contains (.constr id args) = true then acc else acc.push (.constr id args))
    refine ⟨fun x hx => hl.1 x (hpush.1 x hx), fun c hc => ?_⟩
    cases hc with
    | refl => exact hl.1 _ hpush.2
    | constr ha hc => exact hl.2 _ ha c hc
  | .prim p =>
    rw [collectSort.eq_def]
    refine ⟨hpush.1, fun c hc => ?_⟩
    cases hc
    exact hpush.2
termination_by sizeOf ty
decreasing_by
  all_goals simp_wf
  all_goals grind [→ List.sizeOf_lt_of_mem]

/-- A fold of `collectSort` over the sorts `f v` of a list keeps what the accumulator has and adds
every sort each `f v` is built from. -/
private theorem foldl_collectSort_spec {β : Type} (f : β → TermType) (l : List β)
    (a : Array TermType) :
    (∀ x ∈ a, x ∈ l.foldl (fun acc v => collectSort acc (f v)) a) ∧
    ∀ v ∈ l, ∀ c, SortPart c (f v) → c ∈ l.foldl (fun acc v => collectSort acc (f v)) a :=
  List.foldl_grows (fun (x : TermType) (a : Array TermType) => x ∈ a)
    (fun (v : β) (x : Array TermType) => ∀ c, SortPart c (f v) → c ∈ x)
    (fun _ _ _ hx hxy c hc => hxy c (hx c hc)) (fun acc v => collectSort acc (f v)) l
    (fun v _ acc' => collectSort_spec acc' (f v)) a

/-- Whether some sort of `acc`, with `ty` added unless `acc` has it, satisfies `p`: some sort of
`acc` does, or `ty` does. -/
private theorem any_pushNew (p : TermType → Bool) (acc : Array TermType) (ty : TermType) :
    (if acc.contains ty then acc else acc.push ty).any p = (acc.any p || p ty) := by
  split
  · rename_i hc
    have hm : ty ∈ acc := Array.contains_iff_mem.mp hc
    cases hp : p ty with
    | false => simp
    | true =>
      rw [Bool.or_true]
      exact Array.any_eq_true'.mpr ⟨ty, hm, hp⟩
  · simp

/-- Whether some sort of `collectSort acc ty` satisfies `p`: some sort of `acc` does, or
`anySort p ty` holds. -/
private theorem any_collectSort (p : TermType → Bool) (acc : Array TermType) (ty : TermType) :
    (collectSort acc ty).any p = (acc.any p || anySort p ty) := by
  match ty with
  | .prim pty =>
    rw [collectSort.eq_def, anySort.eq_def]
    simp only [any_pushNew, Bool.or_false]
  | .option t =>
    rw [collectSort.eq_def, anySort.eq_def]
    simp only []
    rw [any_collectSort p _ t, any_pushNew, Bool.or_assoc]
  | .constr id args =>
    rw [collectSort.eq_def, anySort.eq_def]
    simp only []
    have hl : ∀ (l : List TermType), (∀ a ∈ l, a ∈ args) → ∀ acc' : Array TermType,
        (l.foldl collectSort acc').any p = (acc'.any p || l.any (anySort p)) := by
      intro l
      induction l with
      | nil => intro _ acc'; simp
      | cons a l ih =>
        intro hsub acc'
        have ha : a ∈ args := hsub a List.mem_cons_self
        rw [List.foldl_cons, ih (fun b hb => hsub b (List.mem_cons_of_mem _ hb)),
          any_collectSort p acc' a]
        simp [Bool.or_assoc]
    rw [hl args (fun _ h => h), any_pushNew]
    simp only [Bool.or_assoc, List.any_subtype, List.unattach_attach]
termination_by sizeOf ty
decreasing_by
  all_goals simp_wf
  all_goals grind [→ List.sizeOf_lt_of_mem]

/-- **The early-exit check of a sort agrees with the collection.** `anySort p ty`, with which the
size bound looks into a sort for an array sort, is whether some sort that `collectSort` gives for
`ty` alone satisfies `p`: the two look at the same sorts, `ty` itself and those it is built from. -/
private theorem anySort_eq_collectSort (p : TermType → Bool) (ty : TermType) :
    anySort p ty = (collectSort #[] ty).any p := by
  rw [any_collectSort]
  simp

/-- A sort that type checking checks at the term `s` (`checkedSort`) is one `s` names
(`nodeSorts`). -/
private theorem mem_nodeSorts_of_checkedSort {s : Term} {ty : TermType} (h : checkedSort s ty) :
    ty ∈ nodeSorts s := by
  rcases h with rfl | ⟨uf, args, rty, rfl, hmem⟩ | ⟨q, vs, tr, b, rfl, v, hv, rfl⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ hmem
  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hv)

/-- `collectTermSorts acc t` has what `acc` has, and every sort that type checking checks in `t`
(`checkedSort` of a subterm), with the sorts it is built from. -/
private theorem collectTermSorts_spec (acc : Array TermType) (t : Term) :
    (∀ x, x ∈ acc → x ∈ collectTermSorts acc t) ∧
    ∀ s, SubTerm s t → ∀ c, (∃ ty, checkedSort s ty ∧ SortPart c ty) →
      c ∈ collectTermSorts acc t := by
  unfold collectTermSorts
  refine foldTerm_collect _ (fun (x : TermType) (a : Array TermType) => x ∈ a)
    (fun s c => ∃ ty, checkedSort s ty ∧ SortPart c ty) ?_ ?_ t acc
  · intro a s x hx
    exact (foldl_collectSort_spec id (nodeSorts s) a).1 x hx
  · intro a s c ⟨ty, hty, hc⟩
    exact (foldl_collectSort_spec id (nodeSorts s) a).2 ty (mem_nodeSorts_of_checkedSort hty) c hc

/-- `requiredSorts ctx roots` has every sort that type checking checks in a term of `roots`, with
the sorts it is built from. -/
private theorem requiredSorts_spec (ctx : Core.SMT.Context) (roots : List Term) :
    ∀ t ∈ roots, ∀ s, SubTerm s t → ∀ ty, checkedSort s ty → ∀ c, SortPart c ty →
      c ∈ requiredSorts ctx roots := by
  intro t ht s hs ty hty c hc
  unfold requiredSorts
  -- The fold over the signatures keeps what the fold over the roots collected.
  apply (foldl_collectSort_spec id (signatureSorts ctx) _).1
  have hroots := List.foldl_grows (fun (x : TermType) (a : Array TermType) => x ∈ a)
    (fun (t : Term) (x : Array TermType) => ∀ s, SubTerm s t → ∀ c,
      (∃ ty, checkedSort s ty ∧ SortPart c ty) → c ∈ x)
    (fun _ _ _ hx hxy s hs c hc => hxy c (hx s hs c hc)) collectTermSorts roots
    (fun t _ a => collectTermSorts_spec a t) #[]
  exact hroots.2 t ht s hs c ⟨ty, hty, hc⟩

/-- **The kept declared sorts cover the pruned query.** Every declared sort of `ctx` (by name and
number of arguments) that type checking checks in a term of `roots`, in a sort it checks or a sort
that one is built from, is among the declared sorts `reachedSorts` keeps from any sorts `required`
that have those of `requiredSorts`, whatever the sort aliases. -/
private theorem mem_reachedSorts (ctx : Core.SMT.Context) (roots : List Term)
    (required : Array TermType) (hrequired : ∀ x ∈ requiredSorts ctx roots, x ∈ required)
    (aliases : Map String TermType) :
    ∀ t ∈ roots, ∀ s, SubTerm s t → ∀ ty, checkedSort s ty → ∀ id args,
      SortPart (.constr id args) ty → ∀ srt ∈ ctx.sorts.toList, srt.name = id →
      srt.arity = args.length →
      srt ∈ (Util.OrderedSet.ofArrayUnchecked
        (reachedSorts ctx required aliases)).toList := by
  intro t ht s hs ty hty id args hpart srt hsrt hname harity
  have hreq := hrequired _ (requiredSorts_spec ctx roots t ht s hs ty hty _ hpart)
  rw [reachedSorts.eq_1]
  have hsize : (ctx.sorts.size == 0) = false := by
    have hpos : 0 < ctx.sorts.size := by
      have hlen : ctx.sorts.toList.length = ctx.sorts.size := Array.length_toList
      rw [← hlen]
      exact List.length_pos_of_mem hsrt
    simp only [beq_eq_false_iff_ne]
    omega
  rw [hsize]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- `named` holds the name and arity of every constructor sort it is built from.
  have hnamed := List.foldl_grows
    (fun (x : Strata.SMT.Sort) (a : Std.HashSet Strata.SMT.Sort) =>
      a.contains x = true)
    (fun (ty : TermType) (named : Std.HashSet Strata.SMT.Sort) => ∀ id args,
      ty = .constr id args → named.contains { name := id, arity := args.length } = true)
    (fun _ _ _ hx hxy id args e => hxy _ (hx id args e))
    (fun named ty => match ty with
      | TermType.constr name args => named.insert { name := name, arity := args.length }
      | _ => named)
    (required.toList ++
      (List.foldl collectSort #[] (List.map (fun x => x.snd) aliases)).toList)
    (fun ty _ a => by
      refine ⟨fun x hx => ?_, fun id args e => ?_⟩
      · split
        · rw [Std.HashSet.contains_insert, hx, Bool.or_true]
        · exact hx
      · subst e
        simp only [Std.HashSet.contains_insert, BEq.rfl, Bool.true_or])
    ∅
  have hcontains := hnamed.2 (.constr id args)
    (List.mem_append_left _ (Array.mem_toList_iff.mpr hreq)) id args rfl
  obtain ⟨sname, sarity⟩ := srt
  simp only at hname harity
  subst hname harity
  show _ ∈ (Array.filter _ ctx.sorts.toArray).toList
  rw [Array.toList_filter, List.mem_filter]
  exact ⟨hsrt, hcontains⟩

/-- The declared sorts `reachedSorts` keeps are declared sorts of the context. -/
private theorem reachedSorts_sub (ctx : Core.SMT.Context) (required : Array TermType)
    (aliases : Map String TermType) :
    ∀ srt ∈ (Util.OrderedSet.ofArrayUnchecked (reachedSorts ctx required aliases)).toList,
      srt ∈ ctx.sorts.toList := by
  intro srt hsrt
  rw [reachedSorts.eq_1] at hsrt
  split at hsrt
  · change srt ∈ (#[] : Array Strata.SMT.Sort).toList at hsrt
    simp at hsrt
  · change srt ∈ (Array.filter _ ctx.sorts.toArray).toList at hsrt
    rw [Array.toList_filter, List.mem_filter] at hsrt
    exact hsrt.1

/-! ### The functions pruning keeps are closed -/

/-- `N` is closed for the query `roots` in `ctx`: it has every function applied in a root or an
axiom, and every function applied in the body of a definition whose signature it has. -/
private def NeededClosed (ctx : Core.SMT.Context) (roots : List Term) (N : Std.HashSet UF) : Prop :=
  (∀ t ∈ roots ++ ctx.axms.toList, FunsIn N t) ∧
  (∀ f ∈ ctx.ifs.toList, N.contains f.toUF = true → FunsIn N f.body)

/-- `collectFunctions N t` has every function applied in `t`. -/
private theorem FunsIn_collectFunctions (N : Std.HashSet UF) (t : Term) :
    FunsIn (collectFunctions N t) t :=
  fun s hs uf args rty e => (collectFunctions_spec N t).2 s hs uf ⟨args, rty, e⟩

/-- The state of the search in `neededFunctions`: the functions found (`st.1`), and the
definitions whose bodies have been searched, by signature (`st.2`). -/
private abbrev NeededState := Std.HashSet UF × Std.HashSet UF

/-- The invariant of the search in `neededFunctions`: the functions found include those applied in
the roots and the axioms, and those applied in the body of every searched definition; and only
signatures of definitions are marked searched. -/
private def NeededInv (ctx : Core.SMT.Context) (roots : List Term) (st : NeededState) : Prop :=
  (∀ t ∈ roots ++ ctx.axms.toList, FunsIn st.1 t) ∧
  (∀ f ∈ ctx.ifs.toList, st.2.contains f.toUF = true → FunsIn st.1 f.body) ∧
  (∀ g, st.2.contains g = true → g ∈ ctx.ifs.toList.map IF.toUF)

/-- One step of the inner loop of `neededFunctions`, at the definition `f`. -/
private def neededStep (st : NeededState) (f : IF) : NeededState :=
  if (st.1.contains f.toUF && !st.2.contains f.toUF) = true then
    (collectFunctions st.1 f.body, st.2.insert f.toUF)
  else (st.1, st.2)

/-- The inner loop of `neededFunctions`, a pass over definitions of `ctx`, keeps the invariant and
never shrinks the searched set; when the searched set keeps its size, the pass changes nothing and
every definition of the pass whose signature is found is already searched. -/
private theorem neededStep_foldl (ctx : Core.SMT.Context) (roots : List Term)
    (hinj : ∀ f ∈ ctx.ifs.toList, ∀ f' ∈ ctx.ifs.toList, f.toUF = f'.toUF → f = f') :
    ∀ (l : List IF), (∀ f ∈ l, f ∈ ctx.ifs.toList) → ∀ st, NeededInv ctx roots st →
      NeededInv ctx roots (l.foldl neededStep st) ∧ st.2.size ≤ (l.foldl neededStep st).2.size ∧
      ((l.foldl neededStep st).2.size = st.2.size →
        l.foldl neededStep st = st ∧
        ∀ f ∈ l, st.1.contains f.toUF = true → st.2.contains f.toUF = true)
  | [], _, st, hinv => ⟨hinv, Nat.le_refl _, fun _ => ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩⟩
  | f :: rest, hl, st, hinv => by
    simp only [List.foldl_cons]
    have hf : f ∈ ctx.ifs.toList := hl f List.mem_cons_self
    have hrest : ∀ f ∈ rest, f ∈ ctx.ifs.toList := fun g hg => hl g (List.mem_cons_of_mem _ hg)
    by_cases hc : (st.1.contains f.toUF && !st.2.contains f.toUF) = true
    · -- The step searches `f`'s body and marks `f` searched.
      have hstep : neededStep st f = (collectFunctions st.1 f.body, st.2.insert f.toUF) := by
        simp only [neededStep, hc, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hgrow : ∀ x, st.1.contains x = true → (collectFunctions st.1 f.body).contains x = true :=
        (collectFunctions_spec st.1 f.body).1
      have hinv' : NeededInv ctx roots (neededStep st f) := by
        rw [hstep]
        refine ⟨fun t ht => (hinv.1 t ht).mono hgrow, fun g hg hcg => ?_, fun g hcg => ?_⟩
        · rw [Std.HashSet.contains_insert] at hcg
          rcases Bool.or_eq_true_iff.mp hcg with he | hcg
          · have he' : f.toUF = g.toUF := by simpa using he
            obtain rfl := hinj f hf g hg he'
            exact FunsIn_collectFunctions st.1 f.body
          · exact (hinv.2.1 g hg hcg).mono hgrow
        · rw [Std.HashSet.contains_insert] at hcg
          rcases Bool.or_eq_true_iff.mp hcg with he | hcg
          · have he' : f.toUF = g := by simpa using he
            rw [← he']
            exact List.mem_map_of_mem hf
          · exact hinv.2.2 g hcg
      have hsize : (neededStep st f).2.size = st.2.size + 1 := by
        rw [hstep]
        show (st.2.insert f.toUF).size = st.2.size + 1
        rw [Std.HashSet.size_insert]
        have hfresh : f.toUF ∉ st.2 := by
          rw [Std.HashSet.mem_iff_contains, hc.2]; exact Bool.false_ne_true
        simp only [hfresh, ↓reduceIte]
      obtain ⟨ih1, ih2, -⟩ := neededStep_foldl ctx roots hinj rest hrest (neededStep st f) hinv'
      refine ⟨ih1, by omega, fun he => absurd he (by omega)⟩
    · -- The step changes nothing.
      have hstep : neededStep st f = st := by
        simp only [neededStep, hc]
        rfl
      have hfix : st.1.contains f.toUF = true → st.2.contains f.toUF = true := by
        intro h1
        cases h2 : st.2.contains f.toUF
        · simp [h1, h2] at hc
        · rfl
      rw [hstep]
      obtain ⟨ih1, ih2, ih3⟩ := neededStep_foldl ctx roots hinj rest hrest st hinv
      refine ⟨ih1, ih2, fun he => ⟨(ih3 he).1, fun g hg => ?_⟩⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hfix
      · exact (ih3 he).2 g hg

/-- A pass of the inner loop of `neededFunctions`, as the loop elaborates, is a left fold of
`neededStep`. -/
private theorem neededPass_eq (init : NeededState) (defs : Array IF) :
    Array.foldl (fun b a =>
        if (b.fst.contains a.toUF && !b.snd.contains a.toUF) = true then
          (collectFunctions b.fst a.body, b.snd.insert a.toUF)
        else (b.fst, b.snd)) init defs = defs.toList.foldl neededStep init := by
  rw [Array.foldl_toList]
  rfl

/-- **The search of `neededFunctions` reaches its fixed point.** When the definitions of `ctx`
have distinct signatures, the set of functions it finds is closed (`NeededClosed`): it has every
function applied in a root, an axiom, or the body of a definition whose signature it has. The loop
gets there because each pass either marks one more definition searched or changes nothing, and it
runs one pass more than there are definitions, so a pass that changes nothing ends it. -/
private theorem neededFunctions_closed (ctx : Core.SMT.Context) (roots : List Term)
    (hinj : ∀ f ∈ ctx.ifs.toList, ∀ f' ∈ ctx.ifs.toList, f.toUF = f'.toUF → f = f') :
    NeededClosed ctx roots (neededFunctions ctx roots) := by
  have hdefs : ∀ f ∈ ctx.ifs.toArray.reverse.toList, f ∈ ctx.ifs.toList := by
    intro f hf
    rw [Array.toList_reverse, List.mem_reverse] at hf
    exact hf
  -- The searched set never has more elements than there are definitions.
  have hbound : ∀ st, NeededInv ctx roots st → st.2.size ≤ ctx.ifs.toList.length := by
    intro st hinv
    rw [← Std.HashSet.length_toList]
    have hnd : st.2.toList.Nodup :=
      (Std.HashSet.distinct_toList (m := st.2)).imp (fun h e => by simp [e] at h)
    have hsub : st.2.toList ⊆ ctx.ifs.toList.map IF.toUF := fun g hg =>
      hinv.2.2 g (Std.HashSet.mem_iff_contains.mp (Std.HashSet.mem_toList.mp hg))
    simpa using List.Nodup.length_le_of_subset hnd hsub
  -- The start of the search satisfies the invariant.
  have hinit : NeededInv ctx roots
      (List.foldl collectFunctions ∅ (roots ++ ctx.axms.toList), (∅ : Std.HashSet UF)) := by
    have hl := List.foldl_grows (fun (x : UF) (a : Std.HashSet UF) => a.contains x = true)
      (fun (t : Term) (N : Std.HashSet UF) => FunsIn N t)
      (fun _ _ _ hx hxy => hx.mono hxy) collectFunctions (roots ++ ctx.axms.toList)
      (fun t _ a => ⟨(collectFunctions_spec a t).1, FunsIn_collectFunctions a t⟩) ∅
    refine ⟨hl.2, fun f _ hc => ?_, fun g hc => ?_⟩
    · simp at hc
    · simp at hc
  unfold neededFunctions
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Id.run_bind,
    ← apply_ite (fun z => (pure (ForInStep.yield z) : Id (ForInStep _))),
    Array.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  suffices H : ∀ (l : List Nat) (body : Nat → NeededState → Id (ForInStep NeededState)),
      (∀ a st, NeededInv ctx roots st →
        (∃ st', body a st = pure (.done st') ∧ NeededInv ctx roots st' ∧
          ∀ f ∈ ctx.ifs.toList, st'.1.contains f.toUF = true → st'.2.contains f.toUF = true) ∨
        (∃ st', body a st = pure (.yield st') ∧ NeededInv ctx roots st' ∧
          st.2.size < st'.2.size)) →
      ctx.ifs.toList.length < l.length →
      NeededClosed ctx roots (forIn l
        (List.foldl collectFunctions ∅ (roots ++ ctx.axms.toList), (∅ : Std.HashSet UF))
        body).run.fst by
    refine H _ _ ?_ ?_
    · intro a st hinv
      rw [neededPass_eq]
      obtain ⟨h1, h2, h3⟩ := neededStep_foldl ctx roots hinj _ hdefs (st.1, st.2) hinv
      split
      · rename_i hsz
        obtain ⟨heq, hfix⟩ := h3 (beq_iff_eq.mp hsz)
        refine Or.inl ⟨_, rfl, h1, fun f hf hN => ?_⟩
        rw [heq] at hN ⊢
        exact hfix f (by rw [Array.toList_reverse, List.mem_reverse]; exact hf) hN
      · rename_i hsz
        refine Or.inr ⟨_, rfl, h1, ?_⟩
        have hne : (ctx.ifs.toArray.reverse.toList.foldl neededStep (st.1, st.2)).2.size ≠
            st.2.size := by simpa using hsz
        simp only at h2 ⊢
        omega
    · simp only [List.length_range', Std.Legacy.Range.size]
      have hlen : ctx.ifs.toList.length = ctx.ifs.size := Array.length_toList
      omega
  intro l body hstep hlen
  have hres := forIn_measure body (NeededInv ctx roots)
    (fun st => ∀ f ∈ ctx.ifs.toList, st.1.contains f.toUF = true → st.2.contains f.toUF = true)
    (fun st => st.2.size) ctx.ifs.toList.length hstep hbound l _ hinit
    (by simp only [Std.HashSet.size_empty]; omega)
  exact ⟨hres.1.1, fun f hf hN => hres.1.2.1 f hf (hres.2 f hf hN)⟩

end Strata.SMT.LeanExport
