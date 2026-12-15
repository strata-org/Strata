/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SimplifyTypingProgram
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizePolyReady
import Strata.Languages.Core.Analysis.WPPipelineSoundness.ObligationsTyped
import Strata.Languages.Core.ProgramProps
import Strata.DL.Lambda.TypeFactoryProps
import all Strata.DL.Lambda.FactoryProps
import Strata.Languages.Core.Typing.Props.ProgramTypeProps
import Strata.Languages.Core.Typing.Props.TypingSpecProps
import Strata.Util.ListUtilsProps

/-! # The functions of a typing context are those of Simplify's factory

A program well typed from a context whose functions are the state's factory types each
declaration in a context whose functions are the state's factory followed by the functions the
declarations before it contribute (`DeclsWellTyped.getElem?_functions`), all named apart
(`DeclsWellTyped.declFns_fresh`). Simplify's program factory holds the state's factory, the
functions generated for every datatype block and every declared function
(`foldlM_dtAdd_getElem?`, `pfFinal_getElem?`); with the names apart, it holds every function of
every such context under the same name (`programFactory_getElem?_of_functions`).

Key theorems: `DeclsWellTyped.getElem?_functions`, `DeclsWellTyped.declFns_fresh`,
`foldlM_dtAdd_getElem?`, `pfFinal_getElem?`, `programFactory_getElem?_of_functions`. -/

public section

namespace Core.TypeSpec

open Lambda Core.Specification.Analysis.WPPipeline

/-- **A typed declaration list finds a name in its start context, then at the first function its
    declarations contribute under that name.** -/
theorem DeclsWellTyped.getElem?_functions {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {ds : List Decl} (h : DeclsWellTyped P C ts ds C') (n : String) :
    C'.functions[n]? = (C.functions[n]?).or ((ds.flatMap declFns).find? (·.name.name == n)) := by
  induction h with
  | nil => simp
  | cons C C₁ C₂ ts d ds hd _ ih =>
    rw [ih, declWellTyped_getElem?_functions hd, Decl.addToRuntimeFactory_eq,
      Lambda.FactoryG.getElem?_foldl_pushIfNew, List.flatMap_cons, List.find?_append, Option.or_assoc]

/-- A typed declaration contributes functions named apart from each other and from the functions
    of its context, when the members of a recursive block are named apart. -/
private theorem DeclWellTyped.declFns_fresh {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {d : Decl} (h : DeclWellTyped P C ts d C')
    (hrec : ∀ fs md, d = .recFuncBlock fs md → (fs.map (·.name.name)).Nodup) :
    ((declFns d).map (·.name.name)).Nodup ∧ ∀ g ∈ declFns d, C.functions[g.name.name]? = none := by
  cases h with
  | func _ _ f md _ hn _ _ =>
    refine ⟨by simp [declFns], fun g hg => ?_⟩
    simp only [declFns, List.mem_singleton] at hg
    subst hg
    exact Option.not_isSome_iff_eq_none.1 fun hs => hn ((Lambda.FactoryG.mem_iff_getElem?_isSome _ _).2 hs)
  | recFuncBlock _ _ _ fs md _ _ _ hn _ _ _ _ _ _ _ =>
    refine ⟨by simp only [declFns, List.map_map]; exact hrec fs md rfl, fun g hg => ?_⟩
    simp only [declFns, List.mem_map] at hg
    obtain ⟨f, hf, rfl⟩ := hg
    exact Option.not_isSome_iff_eq_none.1 fun hs =>
      hn f hf ((Lambda.FactoryG.mem_iff_getElem?_isSome _ _).2 hs)
  | type_data _ _ block md hadd =>
    obtain ⟨fgen, hfgen, hl⟩ := LContext.addMutualBlock_functions_toList hadd
    have hnd := Lambda.FactoryG.name_nodup C'.functions
    rw [hl, List.map_append, List.nodup_append] at hnd
    simp only [declFns, hfgen]
    refine ⟨hnd.2.1, fun g hg => ?_⟩
    rw [Lambda.FactoryG.getElem?_eq_find?, List.find?_eq_none]
    intro x hx hxn
    exact hnd.2.2 _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hg) (by simpa using hxn)
  | _ => exact ⟨List.nodup_nil, fun _ h => nomatch h⟩

/-- **A typed declaration list contributes functions named apart from each other and from the
    functions of its start context**, when the members of each recursive block are named
    apart. -/
theorem DeclsWellTyped.declFns_fresh {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {ds : List Decl} (h : DeclsWellTyped P C ts ds C')
    (hrec : ∀ fs md, Decl.recFuncBlock fs md ∈ ds → (fs.map (·.name.name)).Nodup) :
    ((ds.flatMap declFns).map (·.name.name)).Nodup ∧
      ∀ g ∈ ds.flatMap declFns, C.functions[g.name.name]? = none := by
  induction h with
  | nil => exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | cons C C₁ C₂ ts d ds hd _ ih =>
    obtain ⟨hnd, hnone⟩ := hd.declFns_fresh fun fs md he =>
      hrec fs md (he ▸ List.mem_cons_self ..)
    obtain ⟨hnd', hnone'⟩ := ih fun fs md hm => hrec fs md (List.mem_cons_of_mem _ hm)
    have hsome : ∀ g ∈ declFns d, (C₁.functions[g.name.name]?).isSome := fun g hg => by
      rw [declWellTyped_getElem?_functions hd, Decl.addToRuntimeFactory_eq,
        Lambda.FactoryG.getElem?_foldl_pushIfNew]
      cases C.functions[g.name.name]? with
      | some _ => rfl
      | none => exact List.find?_isSome.2 ⟨g, hg, by simp⟩
    refine ⟨?_, fun g hg => ?_⟩
    · rw [List.flatMap_cons, List.map_append, List.nodup_append]
      refine ⟨hnd, hnd', fun a ha b hb hab => ?_⟩
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hb
      have h1 := hsome g hg
      rw [hab, hnone' g' hg'] at h1
      cases h1
    · rw [List.flatMap_cons] at hg
      rcases List.mem_append.1 hg with hg | hg
      · exact hnone g hg
      · cases hc : C.functions[g.name.name]? with
        | none => rfl
        | some f =>
          have h1 := hd.contextExtends.functions _ _ hc
          rw [hnone' g hg] at h1
          cases h1

end Core.TypeSpec

namespace Core.SimplifyTyping

open Lambda Imperative TypeSpec Simplify Core.SeqTotalize Core.Specification.Analysis.WPPipeline

/-- **The datatype loop of Simplify's program factory finds a name in its start factory, then at
    the first function generated for a datatype block under that name.** -/
theorem foldlM_dtAdd_getElem? (n : String) : ∀ (ds : List Decl) {F H : Lambda.Factory CoreLParams},
    ds.foldlM dtAdd F = .ok H →
      H[n]? = (F[n]?).or ((ds.flatMap dtFns).find? (·.name.name == n))
  | [], _, _, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp
  | d :: ds, F, H, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    rcases hd : dtAdd F d with _ | G
    · rw [hd] at h
      cases h
    rw [hd] at h
    rw [foldlM_dtAdd_getElem? n ds h, List.flatMap_cons, List.find?_append, ← Option.or_assoc]
    congr 1
    cases d
    case type ty md =>
      cases ty
      case data blk =>
        simp only [dtAdd] at hd
        rcases hb : genBlockFactory (T := CoreLParams) blk with _ | B
        · rw [hb] at hd
          cases hd
        rw [hb] at hd
        simp only [dtFns, hb]
        rw [Lambda.FactoryG.getElem?_addFactory hd, Lambda.FactoryG.getElem?_eq_find? B]
      all_goals (cases hd; simp [dtFns])
    all_goals (cases hd; simp [dtFns])

/-- **The end of Simplify's program factory finds a name where its input does, replaced by the
    declared function of its name, then at the first declared function of that name.** -/
theorem pfFinal_getElem? (ds : List Decl) (H : Lambda.Factory CoreLParams) (n : String) :
    (pfFinal ds H)[n]? = ((H[n]?).map (overrideBy (declaredOf ds))).or
      ((declaredOf ds).find? (·.name.name == n)) := by
  unfold pfFinal
  rw [Lambda.FactoryG.getElem?_foldl_pushIfNew, Lambda.FactoryG.getElem?_ofArray_map _ _ (overrideBy_name _)]

/-- A function a declaration contributes is generated for its datatype block or declared. -/
theorem mem_declFns_iff (d : Decl) (g : LFunc CoreLParams) :
    g ∈ declFns d ↔ g ∈ dtFns d ∨ g ∈ declaredOf [d] := by
  cases d with
  | type t md =>
    cases t with
    | data b =>
      simp only [declFns, dtFns]
      cases genBlockFactory (T := CoreLParams) b <;> simp [declaredOf]
    | _ => simp [declFns, dtFns, declaredOf]
  | _ => simp [declFns, dtFns, declaredOf]

/-- A list whose functions named `n` are all `f` finds nothing or `f` under `n`. -/
private theorem find?_of_unique {l : List (LFunc CoreLParams)} {f : LFunc CoreLParams} {n : String}
    (hu : ∀ g ∈ l, g.name.name = n → g = f) :
    l.find? (·.name.name == n) = none ∨ l.find? (·.name.name == n) = some f := by
  rcases h : l.find? (·.name.name == n) with _ | g
  · exact .inl h
  · exact .inr (h.trans (congrArg some
      (hu g (List.mem_of_find?_eq_some h) (by simpa using List.find?_some h))))

/-- **Simplify's program factory holds every function
 of every context a declaration of a
    well-typed program is typed in**, under the same name, for a program typed from a context
    whose functions are the state's factory. -/
theorem programFactory_getElem?_of_functions {C0 : LContext CoreLParams}
    {s t₁ : Transform.CoreTransformState} {p : Program} {F : Lambda.Factory CoreLParams}
    (hrun : (Core.Simplify.programFactory p).run s = (.ok F, t₁))
    (hW : ProgramWellTyped { C0 with functions := s.factory } [] p)
    {pre rest : List Decl} {C : LContext CoreLParams} (hsplit : pre ++ rest = p.decls)
    (hpre : DeclsWellTyped p { C0 with functions := s.factory } [] pre C) {n : String}
    {f : LFunc CoreLParams} (hf : C.functions[n]? = some f) : F[n]? = some f := by
  rw [programFactory_run] at hrun
  obtain ⟨H, hH, rfl⟩ : ∃ H, p.decls.foldlM dtAdd s.factory = .ok H ∧ pfFinal p.decls H = F := by
    rcases h : p.decls.foldlM dtAdd s.factory with _ | H <;> rw [h] at hrun
    · cases hrun
    · exact ⟨H, rfl, Except.ok.inj (congrArg Prod.fst hrun)⟩
  obtain ⟨hnd, C', hds⟩ := hW
  have hrec : ∀ fs md, Decl.recFuncBlock fs md ∈ p.decls → (fs.map (·.name.name)).Nodup :=
    fun fs md hm => by
      have h1 : (fs.map (·.name)).Sublist (programNamesOfKind p .func) := by
        unfold programNamesOfKind
        exact List.sublist_flatMap_of_mem Decl.names _ (.recFuncBlock fs md)
          (List.mem_filter.2 ⟨hm, rfl⟩)
      have h2 := (hnd .func).sublist h1
      have h3 := List.Pairwise.map (S := fun x y => x ≠ y) Lambda.Identifier.name
        (fun a b hab (h : a.name = b.name) => hab (by rw [coreIdent_eta a, coreIdent_eta b, h])) h2
      simp only [List.map_map, Function.comp_def] at h3
      exact h3
  obtain ⟨hnodup, hfresh⟩ := hds.declFns_fresh hrec
  have hsubD : ∀ g ∈ declaredOf p.decls, g ∈ p.decls.flatMap declFns := fun g hg => by
    obtain ⟨d, hd, hg⟩ := List.mem_flatMap.1 hg
    exact List.mem_flatMap.2
      ⟨d, hd, (mem_declFns_iff d g).2 (.inr (by simpa [declaredOf] using hg))⟩
  have hsubT : ∀ g ∈ p.decls.flatMap dtFns, g ∈ p.decls.flatMap declFns := fun g hg => by
    obtain ⟨d, hd, hg⟩ := List.mem_flatMap.1 hg
    exact List.mem_flatMap.2 ⟨d, hd, (mem_declFns_iff d g).2 (.inl hg)⟩
  rw [hpre.getElem?_functions] at hf
  rw [pfFinal_getElem?, foldlM_dtAdd_getElem? n _ hH]
  change (s.factory[n]?).or _ = _ at hf
  rcases hs : s.factory[n]? with _ | f'
  · rw [hs, Option.none_or] at hf
    have hfn : f.name.name = n := by simpa using List.find?_some hf
    have hfL : f ∈ p.decls.flatMap declFns := by
      obtain ⟨d, hd, hg⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some hf)
      exact List.mem_flatMap.2 ⟨d, hsplit ▸ List.mem_append_left _ hd, hg⟩
    have hu : ∀ g ∈ p.decls.flatMap declFns, g.name.name = n → g = f := fun g hg hgn =>
      List.nodup_map_injOn hnodup hg hfL (hgn.trans hfn.symm)
    have hovr : overrideBy (declaredOf p.decls) f = f := by
      unfold overrideBy
      rw [hfn]
      rcases find?_of_unique (fun g hg => hu g (hsubD g hg)) with h | h <;> rw [h] <;> rfl
    rw [Option.none_or]
    obtain ⟨d, hd, hg⟩ := List.mem_flatMap.1 hfL
    rcases (mem_declFns_iff d f).1 hg with hg | hg
    · have hT : (p.decls.flatMap dtFns).find? (·.name.name == n) = some f :=
        (find?_of_unique (fun g hg => hu g (hsubT g hg))).resolve_left fun h => by
          rw [List.find?_eq_none] at h
          exact h f (List.mem_flatMap.2 ⟨d, hd, hg⟩) (by simp [hfn])
      rw [hT, Option.map_some, hovr]
      rfl
    · have hD : (declaredOf p.decls).find? (·.name.name == n) = some f :=
        (find?_of_unique (fun g hg => hu g (hsubD g hg))).resolve_left fun h => by
          rw [List.find?_eq_none] at h
          exact h f (List.mem_flatMap.2 ⟨d, hd, by simpa [declaredOf] using hg⟩) (by simp [hfn])
      rcases find?_of_unique (fun g hg => hu g (hsubT g hg)) with h | h <;> rw [h]
      · exact hD
      · rw [Option.map_some, hovr]
        rfl
  · rw [hs, Option.some_or] at hf
    cases hf
    have hfn := Lambda.FactoryG.getElem?_name hs
    have hovr : overrideBy (declaredOf p.decls) f = f := by
      unfold overrideBy
      rw [List.find?_eq_none.2 fun g hg hgn => ?_]
      · rfl
      · have h1 := hfresh g (hsubD g hg)
        rw [show g.name.name = n by simpa [hfn] using hgn] at h1
        change s.factory[n]? = none at h1
        rw [hs] at h1
        cases h1
    rw [Option.some_or, Option.map_some, hovr, Option.some_or]

end Core.SimplifyTyping

end
