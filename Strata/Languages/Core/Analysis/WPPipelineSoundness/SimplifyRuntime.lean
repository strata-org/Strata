/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid

public import Strata.Transform.MonomorphizeFunctionsProps
import all Strata.Transform.Simplify
import all Strata.Transform.CoreTransform
import all Strata.Transform.MonomorphizeFunctionsProps
import Strata.DL.Lambda.FactoryProps

/-! # Simplify's factory

The factory `Simplify.programFactory` builds from a program finds a name among the program's
functions first, then in the state's factory, then among the functions generated for the
program's datatypes (`programFactory_getElem?`).

Key theorem: `programFactory_getElem?`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Lambda

/-- A datatype-function-adding loop finds a name in the start factory first, then the added ones. -/
private theorem forIn_getElem?
    {f : Decl → Lambda.Factory CoreLParams →
      Transform.CoreTransformM (ForInStep (Lambda.Factory CoreLParams))}
    (hf : ∀ d F₀ s r s₁, StateT.run (ExceptT.run (f d F₀)) s = (.ok r, s₁) → ∃ F', r = .yield F' ∧
      ∀ n, F'[n]? = (F₀[n]?).or ((dtFns d).find? (·.name.name == n))) :
    ∀ (ds : List Decl) (F₀ F₁ : Lambda.Factory CoreLParams) (s s₁ : Transform.CoreTransformState),
      StateT.run (ExceptT.run (forIn ds F₀ f)) s = (.ok F₁, s₁) →
      ∀ n, F₁[n]? = (F₀[n]?).or ((ds.flatMap dtFns).find? (·.name.name == n))
  | [], F₀, F₁, s, s₁, h, n => by cases h <;> simp
  | d :: ds, F₀, F₁, s, s₁, h, n => by
    simp only [List.forIn_cons, ExceptT.run_bind, StateT.run_bind] at h
    rcases hd : StateT.run (ExceptT.run (f d F₀)) s with ⟨_ | r, s₂⟩ <;> rw [hd] at h
    · cases h
    obtain ⟨F', rfl, hF'⟩ := hf d F₀ s _ s₂ hd
    rw [forIn_getElem? hf ds F' F₁ s₂ s₁ h n, hF', List.flatMap_cons, List.find?_append,
      Option.or_assoc]

/-- The first function of `L` named like `g`, or `g`, is named like `g`. -/
private theorem getD_find?_name (L : List (LFunc CoreLParams)) (g : LFunc CoreLParams) :
    ((L.find? fun x => x.name.name == g.name.name).getD g).name.name = g.name.name := by
  rcases h : L.find? fun x => x.name.name == g.name.name with _ | g' <;>
    simp only [h, Option.getD_none, Option.getD_some]
  simpa using List.find?_some h

/-- Overriding `n` by the first of `L` of its name, then pushing `L`, finds that one first. -/
private theorem override_or {n : String} (L : List (LFunc CoreLParams))
    (o : Option (LFunc CoreLParams)) (ho : ∀ g, o = some g → g.name.name = n) :
    (o.map fun fn => (L.find? fun x => x.name.name == fn.name.name).getD fn).or
        (L.find? fun x => x.name.name == n) = (L.find? fun x => x.name.name == n).or o := by
  rcases o with _ | g
  · simp
  · rw [← ho g rfl, Option.map_some]
    cases L.find? fun x => x.name.name == g.name.name <;> rfl

/-- **Simplify's factory finds a name** among the program's functions first, then in the state's
    factory, then among the functions generated for the program's datatypes. -/
theorem programFactory_getElem? {p : Program} {s s₁ : Transform.CoreTransformState}
    {F : Lambda.Factory CoreLParams} (h : (Simplify.programFactory p).run.run s = (.ok F, s₁))
    (n : String) :
    F[n]? = ((p.decls.flatMap fun d => d.funcs.map (·.toLFunc)).find? (·.name.name == n)).or
      ((s.factory[n]?).or ((p.decls.flatMap dtFns).find? (·.name.name == n))) := by
  simp only [Simplify.programFactory, ExceptT.run_bind, StateT.run_bind,
    show StateT.run (ExceptT.run Transform.getFactory) s = (.ok s.factory, s) from rfl] at h
  dsimp only [bind, Id.run, StateT.bind, StateT.run] at h
  split at h
  rename_i a s₂ hl
  rcases a with _ | F₁
  · cases h
  have hF₁ := forIn_getElem? (fun d F₀ s r s₁ hd => ?_) _ _ _ _ _ hl
  · cases h
    rw [FactoryG.getElem?_foldl_pushIfNew, FactoryG.getElem?_ofArray_map _ _ (fun g => ?_), hF₁]
    · have hname : ∀ g, (s.factory[n]?.or
          ((p.decls.flatMap dtFns).find? (·.name.name == n))) = some g → g.name.name = n := by
        intro g hg
        rcases hs : s.factory[n]? with _ | g' <;> rw [hs] at hg
        · simpa using List.find?_some hg
        · exact Option.some.inj hg ▸ FactoryG.getElem?_name hs
      rw [override_or _ _ hname]
      congr 3
      exact funext fun d => by rcases d with ⟨_ | _ | _⟩ | _ | _ | _ | _ | _ <;> rfl
    · exact getD_find?_name _ g
  · rcases d with ⟨_ | b | _⟩ | _ | _ | _ | _ | _
    all_goals try (cases hd; exact ⟨F₀, rfl, fun n => by simp [dtFns]⟩)
    rename_i md b
    simp only [dtFns]
    rcases hb : genBlockFactory (T := CoreLParams) b with e | fs <;>
      simp only [StateT.run, ExceptT.run, ExceptT.bind, ExceptT.mk, bind, StateT.bind,
        Transform.liftDiag, hb, pure, ExceptT.pure, StateT.pure, ExceptT.bindCont, throw, throwThe,
        MonadExceptOf.throw] at hd
    · exact nomatch hd
    rcases ha : F₀.addFactory fs with e | F' <;> simp only [ha] at hd
    · exact nomatch hd
    cases hd
    exact ⟨F', rfl, fun n => by rw [FactoryG.getElem?_addFactory ha, FactoryG.getElem?_eq_find? fs]⟩

end Core.Specification.Analysis.WPPipeline

end
