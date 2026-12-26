/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SimplifyTypingProgram
import all Strata.Transform.Simplify.Expr
import all Strata.Util.ListMap
import Strata.Transform.Simplify.FoldFactory
import Strata.Transform.Simplify.EvalSoundFold
import all Strata.DL.Lambda.FactoryProps
import Strata.DL.Lambda.LExprCtorsInProps
import Strata.DL.Lambda.Denote.CallOfLFuncDenote
import all Strata.DL.Lambda.Denote.Assumptions
import Strata.Languages.Core.Typing.Props.TypingSpecProps

/-! # The contexts Simplify keeps expressions typed in

A context `C` a declaration is typed in is `CtxOK` for the context Simplify starts from when
Simplify's factory holds every function of `C` under its name and every function of `C` is
`FnOK` in `C` (`CtxOK.of_fns`). `FnOK C f` asks of `f` what typing over `C` needs of the
reductions at its calls: at every ground registered instance of its signature, its body brings
in only its parameters and items `ItemOK` over `C`, and its evaluator returns expressions whose
items are OK where its arguments' are. Both conditions hold in every context
that holds `C`'s registered types and, under each name, a function of the same type and
constructor signature (`CtxSub`), so they need proving only where a function is declared.

Key definitions: `CtxSub`, `FnOK`. Key theorems: `ItemOK.mono`, `CtxOK.of_fns`. -/

public section

namespace Core.SimplifyTyping

open Lambda Imperative TypeSpec Simplify Core.Specification.Analysis.WPPipeline

/-! ## Contexts holding a context's types and signatures -/

/-- **`C'` holds the registered types of `C` and, under each name of a function of `C`, a
    function with the same type scheme and constructor signature.** -/
structure CtxSub (C C' : LContext CoreLParams) : Prop where
  knownTypes : KnownTypesExtends C.knownTypes C'.knownTypes
  functions : ∀ (o : String) g, C.functions[o]? = some g → ∃ g', C'.functions[o]? = some g' ∧
    g'.type = g.type ∧ g'.isConstr = g.isConstr ∧ g'.output = g.output ∧
    g'.inputs.values = g.inputs.values

/-- A context holds itself. -/
theorem CtxSub.refl (C : LContext CoreLParams) : CtxSub C C :=
  ⟨KnownTypesExtends.refl _, fun _ g h => ⟨g, h, rfl, rfl, rfl, rfl⟩⟩

/-- Holding contexts compose. -/
theorem CtxSub.trans {C₁ C₂ C₃ : LContext CoreLParams} (h₁ : CtxSub C₁ C₂) (h₂ : CtxSub C₂ C₃) :
    CtxSub C₁ C₃ := by
  refine ⟨h₁.knownTypes.trans h₂.knownTypes, fun o g hg => ?_⟩
  obtain ⟨g₂, hg₂, e1, e2, e3, e4⟩ := h₁.functions o g hg
  obtain ⟨g₃, hg₃, f1, f2, f3, f4⟩ := h₂.functions o g₂ hg₂
  exact ⟨g₃, hg₃, f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4⟩

/-- An extending context holds the context it extends. -/
theorem CtxSub.of_contextExtends {C C' : LContext CoreLParams} (h : ContextExtends C C') :
    CtxSub C C' :=
  ⟨h.knownTypes, fun o g hg => ⟨g, h.functions o g hg, rfl, rfl, rfl, rfl⟩⟩

/-- A constructor of `C` at a ground signature is one of a context holding `C`. -/
private theorem CtxSub.isGroundConstr {C C' : LContext CoreLParams} (h : CtxSub C C')
    (n : String) (as : List LSort) (s : LSort) :
    C.functions.isGroundConstr n as s = true → C'.functions.isGroundConstr n as s = true := by
  unfold Lambda.FactoryG.isGroundConstr
  rcases hg : C.functions[n]? with _ | g
  · intro h; cases h
  · obtain ⟨g', hg', -, e2, e3, e4⟩ := h.functions n g hg
    rw [hg']
    simp only [e2, e3, e4]
    exact id

/-- **An item `ItemOK` over `C` is `ItemOK` over every context holding `C`.** -/
theorem ItemOK.mono {C C' : LContext CoreLParams} {ts : TypeScopes} {i : Item}
    (h : ItemOK C ts i) (hC : CtxSub C C') : ItemOK C' ts i := by
  cases i with
  | binder t => exact ⟨knownInstance_mono _ _ _ hC.knownTypes h.1, h.2⟩
  | opAnn o t =>
    obtain ⟨hk, hg, f, xs, body, hf, hty, hτ⟩ := h
    obtain ⟨g', hg', e1, -⟩ := hC.functions _ f hf
    exact ⟨knownInstance_mono _ _ _ hC.knownTypes hk, hg, g', xs, body, hg', e1.trans hty, hτ⟩
  | fvar => exact h
  | opName o =>
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨g', hg', -⟩ := hC.functions _ f hf
    exact Option.isSome_iff_exists.2 ⟨g', hg'⟩
  | const c => exact LConst.ctorsIn_mono (hC.isGroundConstr) c h

/-- `ItemsOK` over `C` carries to every context holding `C`. -/
theorem ItemsOK.mono {C C' : LContext CoreLParams} {ts : TypeScopes} {e : Expression.Expr}
    (h : ItemsOK C ts e) (hC : CtxSub C C') : ItemsOK C' ts e :=
  fun i hi => (h i hi).mono hC

/-! ## What a function asks to keep reductions typed -/

/-- The signature of `f`, the arrow from its inputs to its output, instantiated by `S`. -/
@[expose] def sigAt (f : LFunc CoreLParams) (S : Subst) : LMonoTy :=
  LMonoTy.subst S (LMonoTy.mkArrow' f.output (f.inputs.map Prod.snd))

/-- **What reducing a call of `f` asks of `f` to keep typing over `C`**: in every context `C'`
    holding `C`, at every ground instance of its signature registered in `C'`, its body
    instantiated brings in only its parameters and items `ItemOK` over `C'`, and its evaluator,
    on arguments whose items are OK over `C'`, returns an expression whose items are OK over
    `C'`. -/
structure FnOK (C : LContext CoreLParams) (f : LFunc CoreLParams) : Prop where
  body : ∀ C', CtxSub C C' → ∀ b, f.body = some b → ∀ S, (sigAt f S).freeVars = [] →
    (sigAt f S).knownInstance C'.knownTypes = true → ∀ i ∈ items (b.applyTypeSubst S),
      (∃ x ty, i = .fvar x ty ∧ x ∈ f.inputs.keys) ∨ ∀ ts, ItemOK C' ts i
  eval : ∀ C', CtxSub C C' → ∀ ceval, f.concreteEval = some ceval → ∀ S ts md args e',
    (sigAt f S).freeVars = [] → (sigAt f S).knownInstance C'.knownTypes = true →
    (∀ a ∈ args, ItemsOK C' ts a) → ceval md (some (sigAt f S)) args = some e' →
    ItemsOK C' ts e'

/-- **A function `FnOK` in `C` is `FnOK` in every context holding `C`.** -/
theorem FnOK.mono {C C' : LContext CoreLParams} {f : LFunc CoreLParams} (h : FnOK C f)
    (hC : CtxSub C C') : FnOK C' f :=
  ⟨fun C'' h' => h.body C'' (hC.trans h'), fun C'' h' => h.eval C'' (hC.trans h')⟩

/-! ## Calls -/

/-- The operator of a call in an operator-consistent expression is operator-consistent. -/
private theorem opsConsistent_callee {F : Lambda.Factory CoreLParams} {e callee : Expression.Expr}
    {args : List Expression.Expr} {fn : LFunc CoreLParams}
    (hcall : F.callOfLFunc e = some (callee, args, fn)) (h : OpsConsistent F e) :
    OpsConsistent F callee := by
  have hgo : ∀ (e : Expression.Expr) acc, OpsConsistent F e →
      OpsConsistent F (getLFuncCall.go e acc).1 := by
    intro e acc
    fun_induction getLFuncCall.go e acc with
    | case1 acc m m' e' arg1 arg2 ih =>
      exact fun h => ih (by simp only [OpsConsistent] at h; exact h.1.1)
    | case2 acc m m' fn fnty arg1 => exact fun h => by simp only [OpsConsistent] at h; exact h.1
    | case3 e acc => exact id
  have hh := hgo e [] h
  rwa [show getLFuncCall.go e [] = getLFuncCall e from rfl, callOfLFunc_getLFuncCall hcall] at hh

/-- A call of a function of `F` in an operator-consistent expression is annotated with the
    signature of the function at the type substitution the call computes, and computes it. -/
private theorem call_annot {F : Lambda.Factory CoreLParams} {e callee : Expression.Expr}
    {args : List Expression.Expr} {fn : LFunc CoreLParams}
    (hcall : F.callOfLFunc e = some (callee, args, fn)) (h : OpsConsistent F e) :
    ∃ m o S, callee = .op m o (some (sigAt fn S)) ∧ fn.opTypeSubst callee = some S := by
  obtain ⟨m, o, ty, rfl, hfo⟩ := Lambda.FactoryG.callOfLFunc_getElem? hcall
  have hc := opsConsistent_callee hcall h
  unfold OpsConsistent at hc
  rw [hfo] at hc
  simp only at hc
  split at hc
  · rename_i S hS
    split at hc
    · rename_i t
      exact ⟨m, o, S, by rw [hc]; rfl, hS⟩
    · exact hc.elim
  · exact hc.elim

/-! ## The factory of a `CtxOK` context -/

/-- The function of the fold factory under a name is that of the factory, with `inline`
    weakened. -/
private theorem withoutInline_getElem'_eq (c : List String) (F : Lambda.Factory CoreLParams)
    (f : String) (h : f ∈ withoutInline c F) :
    ∃ attr, (withoutInline c F)[f] =
      { F[f]'((withoutInline_mem c F f).1 h) with attr := attr } := by
  rw [withoutInline_getElem]
  exact stripInline_eq c _

/-- **The fold factory of a factory meeting `SimplifyEvalSoundWF` meets what `FoldOK` asks of
    the factory itself.** -/
private theorem fold_of_simplifyEvalSoundWF {c : List String} {F : Lambda.Factory CoreLParams}
    (h : SimplifyEvalSoundWF F) :
    Lambda.FactoryG.WellTyped (withoutInline c F) ∧ EvalWellTypedAtCalls (withoutInline c F) ∧
      (∀ (f : String), (hf : f ∈ withoutInline c F) → ∀ body callee args S,
        ((withoutInline c F)[f]).body = some body →
        ((withoutInline c F)[f]).computeTypeSubst callee args = some S →
        OpsConsistent (withoutInline c F) (body.applyTypeSubst S)) ∧
      EvalOpsConsistentAtCalls (withoutInline c F) := by
  have hm := fun f hf => (withoutInline_mem c F f).1 hf
  refine ⟨fun f hf body hb => ?_, fun f hf ceval hce md args r S hr hops hargs => ?_,
    fun f hf body callee args S hb hS => ?_,
    fun m o ty fn ceval md args r hfn hce hop hr hargs => ?_⟩
  · obtain ⟨a, ha⟩ := withoutInline_getElem'_eq c F f hf
    rw [ha] at hb ⊢
    exact h.wt f (hm f hf) body hb
  · obtain ⟨a, ha⟩ := withoutInline_getElem'_eq c F f hf
    rw [ha] at hce hr hargs ⊢
    exact h.evalWt f (hm f hf) ceval hce md args r S hr
      (fun x hx => (opsConsistent_withoutInline c F x).1 (hops x hx)) hargs
  · obtain ⟨a, ha⟩ := withoutInline_getElem'_eq c F f hf
    rw [ha] at hb hS
    exact (opsConsistent_withoutInline c F _).2 (h.bodyOps f (hm f hf) body callee args S hb hS)
  · rw [withoutInline_getElem?] at hfn
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hfn
    rw [stripInline_concreteEval] at hce
    refine (opsConsistent_withoutInline c F _).2 (h.evalOps m o ty g ceval md args r hg hce
      ((opsConsistent_withoutInline c F _).1 hop) hr
      (fun x hx => (opsConsistent_withoutInline c F x).1 (hargs x hx)))

/-- The type substitution a call computes is the same for a function with `inline` weakened. -/
private theorem stripInline_computeTypeSubst (c : List String) (fn : LFunc CoreLParams)
    (callee : Expression.Expr) (args : List Expression.Expr) :
    (stripInline c fn).computeTypeSubst callee args = fn.computeTypeSubst callee args := by
  obtain ⟨a, ha⟩ := stripInline_eq c fn
  rw [ha]
  rfl

/-- **Reductions at calls keep items OK over `C`** under the fold factory of a factory holding
    every function of `C`, each `FnOK` in `C`. -/
private theorem stepItemsOK_of_fns {C : LContext CoreLParams} {c : List String}
    {F : Lambda.Factory CoreLParams}
    (hsub : ∀ (n : String) f, C.functions[n]? = some f → F[n]? = some f)
    (hfn : ∀ (n : String) f, C.functions[n]? = some f → FnOK C f) (ts : TypeScopes) :
    StepItemsOK C ts (withoutInline c F) := by
  -- The function a call of the fold factory resolves to, its context facts and its annotation.
  have hcall : ∀ (e callee : Expression.Expr) args fn,
      (withoutInline c F).callOfLFunc e = some (callee, args, fn) →
      OpsConsistent (withoutInline c F) e → ItemsOK C ts e →
      ∃ g S, fn = stripInline c g ∧ FnOK C g ∧ F.callOfLFunc e = some (callee, args, g) ∧
        callee.opTy? = some (sigAt g S) ∧ g.opTypeSubst callee = some S ∧
        (sigAt g S).freeVars = [] ∧ (sigAt g S).knownInstance C.knownTypes = true ∧
        ∀ a ∈ args, ItemsOK C ts a := by
    intro e callee args fn h hops hit
    rw [withoutInline_callOfLFunc] at h
    obtain ⟨⟨callee', args', g⟩, hg, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hops' := (opsConsistent_withoutInline c F e).1 hops
    obtain ⟨m, o, S, rfl, hS⟩ := call_annot hg hops'
    obtain ⟨hic, hia⟩ := items_callOfLFunc hg
    obtain ⟨m', o', ty', ho, hgo⟩ := Lambda.FactoryG.callOfLFunc_getElem? hg
    injection ho with _ ho _
    subst ho
    have hon : ItemOK C ts (.opName o) := hit _ (hic _ (by simp [items]))
    obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 hon
    have hgg : g' = g := Option.some.inj ((hsub _ _ hg').symm.trans hgo)
    subst hgg
    have han : ItemOK C ts (.opAnn o (sigAt g' S)) := hit _ (hic _ (by simp [items]))
    exact ⟨g', S, rfl, hfn _ _ hg', hg, rfl, hS, han.2.1, han.1,
      fun a ha i hi => hit i (hia a ha i hi)⟩
  refine ⟨fun e callee b args fn S τ h hb hS _ hops hit => ?_,
    fun e callee e' args fn ceval md τ h hce hr _ hops hit => ?_⟩
  · obtain ⟨g, S', rfl, hg, -, -, hS', hgr, hkn, -⟩ := hcall e callee args fn h hops hit
    rw [stripInline_computeTypeSubst] at hS
    rw [stripInline_body] at hb
    obtain rfl := Option.some.inj (hS.symm.trans (LFuncG.computeTypeSubst_of_opTypeSubst hS'))
    intro i hi
    rcases hg.body C (.refl C) b hb S hgr hkn i hi with ⟨x, ty, hx, hxi⟩ | h'
    · exact .inl ⟨x, ty, hx, by rwa [stripInline_inputs]⟩
    · exact .inr (h' ts)
  · obtain ⟨g, S', rfl, hg, -, hty, -, hgr, hkn, hargs⟩ := hcall e callee args fn h hops hit
    rw [stripInline_concreteEval] at hce
    rw [hty] at hr
    exact hg.eval C (.refl C) ceval hce S' ts md args e' hgr hkn hargs hr.symm

/-- **A context is `CtxOK` for the context Simplify starts from with factory `F`** when `F`
    meets `SimplifyEvalSoundWF`, holds every function of the context under its name, and every
    function of the context is `FnOK` in it. -/
theorem CtxOK.of_fns {C : LContext CoreLParams} {F : Lambda.Factory CoreLParams}
    {c : List String} (hS : SimplifyEvalSoundWF F)
    (hsub : ∀ (n : String) f, C.functions[n]? = some f → F[n]? = some f)
    (hfn : ∀ (n : String) f, C.functions[n]? = some f → FnOK C f) :
    CtxOK C (Ctx.ofFactory F c) := by
  obtain ⟨tf, hwf⟩ := hS.wf
  obtain ⟨hwt, hewt, hbo, heo⟩ := fold_of_simplifyEvalSoundWF (c := c) hS
  exact ⟨⟨⟨rfl, factoryWF_withoutInline hwf.1⟩, ⟨hwt, hewt, hbo, heo,
    stepItemsOK_of_fns hsub hfn⟩⟩, rfl⟩

end Core.SimplifyTyping

end
