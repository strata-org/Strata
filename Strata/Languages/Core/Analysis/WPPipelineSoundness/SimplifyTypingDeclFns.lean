/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SimplifyTypingCtx
import all Strata.Languages.Core.Typing.Props.TypingSpecProps
import Strata.Languages.Core.Typing.Props.FactoryRegistrationProps
import Strata.DL.Lambda.LTyUnifyProps
import Strata.Util.HMapsProps

/-! # The functions a program declares keep reductions typed

A function typed by `FuncWellTyped` at no variable in scope, whose expressions have ground
annotations, is `FnOK` in the context it is typed in (`fnOK_of_funcWellTyped`): it has no
evaluator, and its body, ground, is left alone by every type substitution and has only items
`ItemOK` there or free variables among its formals. The members of a recursive block are typed
in the context holding their signatures only, which the context holding the members holds
(`ctxSub_recStubs`).

Key theorems: `fnOK_of_funcWellTyped`, `ctxSub_recStubs`. -/

public section

namespace Core.SimplifyTyping

open Lambda Imperative TypeSpec Simplify

/-- An item `ItemOK` over scopes, other than a free variable, is `ItemOK` over every scope. -/
private theorem itemOK_scopes {C : LContext CoreLParams} {ts : TypeScopes} {i : Item}
    (h : ItemOK C ts i) (hi : ∀ x ty, i ≠ .fvar x ty) (ts' : TypeScopes) : ItemOK C ts' i := by
  cases i with
  | fvar x ty => exact absurd rfl (hi x ty)
  | _ => exact h

/-- **A function typed at no variable in scope whose body has ground annotations is `FnOK` in
    the context it is typed in.** -/
theorem fnOK_of_funcWellTyped {C : LContext CoreLParams} {func : Function}
    (h : FuncWellTyped C [] func) (hg : ∀ b, func.body = some b → annotTyVars b = []) :
    FnOK C func.toLFunc := by
  refine ⟨fun C' hC b hb S _ _ i hi => ?_, fun _ _ ceval hce => nomatch hce⟩
  have hb' : func.body = some b := hb
  rw [items_applyTypeSubst] at hi
  obtain ⟨i, hi0, rfl⟩ := List.mem_map.1 hi
  have hbt := h.bodyTyped b hb'
  have hok := (itemsOK_iff C (funcScopes [] func) b).2 ⟨hbt.2.1, hbt.2.2, hg b hb'⟩ i hi0
  cases i with
  | binder t =>
    rw [show Item.substTy S (.binder t) = .binder t from
      congrArg Item.binder (LMonoTy.subst_ground S t hok.2)]
    exact .inr fun ts => (itemOK_scopes hok (fun _ _ h => nomatch h) ts).mono hC
  | opAnn o t =>
    rw [show Item.substTy S (.opAnn o t) = .opAnn o t from
      congrArg (Item.opAnn o) (LMonoTy.subst_ground S t hok.2.1)]
    exact .inr fun ts => (itemOK_scopes hok (fun _ _ h => nomatch h) ts).mono hC
  | fvar x ty =>
    cases ty with
    | none => exact .inr fun _ ann h => nomatch h
    | some ann =>
      obtain ⟨hf, hgr⟩ := hok ann rfl
      refine .inl ⟨x, some ann, congrArg (Item.fvar x) (congrArg some
        (LMonoTy.subst_ground S ann hgr)), Classical.byContradiction fun hx => ?_⟩
      have h0 := formalsScope_find?_of_not_mem func.inputs hx
      unfold funcScopes at hf
      rw [Strata.Util.HMaps.find?_push, h0, Option.none_or, Strata.Util.HMaps.find?_nil] at hf
      cases hf
  | opName o => exact .inr fun ts => (itemOK_scopes hok (fun _ _ h => nomatch h) ts).mono hC
  | const c => exact .inr fun ts => (itemOK_scopes hok (fun _ _ h => nomatch h) ts).mono hC

/-- **The context holding the members of a recursive block holds the context holding their
    signatures only**, for members that are no constructors. -/
theorem ctxSub_recStubs {C Cstub C' : LContext CoreLParams} {funcs : List Function}
    {stubs : List (LFunc CoreLParams)}
    (hstubs : stubs = funcs.map (fun f =>
      { name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output }))
    (hs : FactoryExtendedBy (fun f g => g = f) C Cstub stubs)
    (hf : FactoryExtendedBy (fun f g => g = f) C C' (funcs.map (·.toLFunc)))
    (hnc : ∀ f ∈ funcs, f.isConstr = false) : CtxSub Cstub C' := by
  refine ⟨by rw [hs.knownTypes_eq, hf.knownTypes_eq]; exact KnownTypesExtends.refl _,
    fun o g hg => ?_⟩
  rcases hC : C.functions[o]? with _ | g0
  · rcases hs.no_other o (Lambda.FactoryG.getElem?_some_implies_mem hg) with h1 | h1
    · exact absurd hC (Lambda.FactoryG.mem_iff_getElem?_ne_none.mp h1)
    · subst hstubs
      obtain ⟨st, hst, rfl⟩ := List.mem_map.1 h1
      obtain ⟨f, hfm, rfl⟩ := List.mem_map.1 hst
      obtain ⟨g', hg', rfl⟩ := hs.contains_new _ hst
      obtain rfl := Option.some.inj (hg.symm.trans hg')
      obtain ⟨h', hh', rfl⟩ := hf.contains_new f.toLFunc (List.mem_map_of_mem hfm)
      exact ⟨f.toLFunc, hh', rfl, hnc f hfm, rfl, rfl⟩
  · obtain rfl := Option.some.inj (hg.symm.trans (hs.preserves_old o g0 hC))
    exact ⟨g, hf.preserves_old o g hC, rfl, rfl, rfl, rfl⟩

end Core.SimplifyTyping

end
