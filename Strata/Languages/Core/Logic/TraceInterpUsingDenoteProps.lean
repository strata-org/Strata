/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Logic.TraceInterpUsingDenote
public import Strata.DL.Imperative.BigStep.Sem
public import Strata.DL.Imperative.Logic.TraceRelations
import Strata.DL.Imperative.Logic.TraceRelationsProps
import Strata.DL.Imperative.Logic.TraceInterpProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps

/-! # Properties of the denotation-based condition interpretation

`DenoteBasedInterp F` reads a condition captured under a runtime factory over `F` by its
evaluation to `true`, so on such conditions it agrees with evaluation to `true`
(`evalInterp_holds_iff_denoteBasedInterp`).  A condition captured under another factory is read
by an arbitrary predicate of the world, so `DenoteBasedInterp F` is stable under an
event-argument relation only for conditions captured over `F`
(`denoteBasedInterp_stableUnder`), and a trace relation stated under evaluation to `true`
carries over to it only for traces whose events are captured over `F`
(`weakensAssumes_denoteBasedInterp`).  On a condition captured over `F` it holds exactly when the
condition evaluates to `true` (`denoteBasedInterp_holds_iff_of_factory`), so traces of events of
the same kind and value captured over `F` (`Event.SameEval`) are related by
`Trace.ImpliesReachabilityAndAssertValidityPerWorld`
(`impliesReachabilityAndAssertValidityPerWorld_of_sameEval`).

An interpretation that reads conditions captured over `F` as `DenoteBasedInterp F` does and
holds every other condition (`denoteOn F`) gives conditions with the same value the same truth
(`denoteOn_stableUnder`) and holds conditions that evaluate to `true`
(`denoteOn_trueStutterHolds`); on a trace whose conditions are captured over `F`, its assumptions
holding gives those of `DenoteBasedInterp F` (`assumptionsHold_of_denoteOn`).

Key theorems: `evalInterp_holds_iff_denoteBasedInterp`, `denoteBasedInterp_stableUnder`,
`weakensAssumes_denoteBasedInterp`, `denoteOn_stableUnder`, `assumptionsHold_of_denoteOn`,
`denoteBasedInterp_holds_iff_of_factory`,
`impliesReachabilityAndAssertValidityPerWorld_of_sameEval`; `rel₂_sameEval_assumes` relates
lists of assumptions of the same values by `Event.SameEval`;
`denoteBasedInterp_holds_restrictTo_iff` reads a condition over a factory extending `Fn` as its
restriction to `Fn`; `assertionsValid_denote_iff` and `reachable_denote_iff` read assertion
validity and reachability of a trace captured over `G` under `DenoteBasedInterp G` as validity
and reachability by evaluation. -/

public section

namespace Core.Logic

open Imperative

/-- For a condition captured under a runtime factory over `F`, reading it under its own
    runtime factory (`Imperative.BigStep.evalInterp`) agrees with `DenoteBasedInterp F` in
    every world. -/
theorem evalInterp_holds_iff_denoteBasedInterp {F : Lambda.Factory Core.CoreLParams}
    (w : (DenoteBasedInterp F).World) (c : Imperative.EventArg Expression)
    (hc : c.factory.factory = F) :
    (Imperative.BigStep.evalInterp : ConditionInterp Expression).holds () c ↔
      (DenoteBasedInterp F).holds w c := by
  simp [Imperative.BigStep.evalInterp, DenoteBasedInterp, hc]

/-- **`DenoteBasedInterp F` is stable on conditions captured over `F`.**  For an event-argument
    relation `R` keeping the factory, under which evaluation to `true` is stable: related
    conditions whose source is captured under a runtime factory over `F` hold alike under
    `DenoteBasedInterp F`. -/
theorem denoteBasedInterp_stableUnder {F : Lambda.Factory CoreLParams}
    {R : EventArg Expression → EventArg Expression → Prop}
    (hstable : (Imperative.BigStep.evalInterp : ConditionInterp Expression).StableUnder R)
    (hfac : ∀ {a b}, R a b → b.factory = a.factory) :
    (DenoteBasedInterp F).StableUnder (fun a b => R a b ∧ a.factory.factory = F) := by
  intro w a b ⟨h, ha⟩
  have hb : b.factory.factory = F := (hfac h) ▸ ha
  exact (evalInterp_holds_iff_denoteBasedInterp w a ha).symm.trans
    ((hstable () a b h).trans (evalInterp_holds_iff_denoteBasedInterp w b hb))

/-- **Weakened assumptions under evaluation are weakened assumptions under the denotation**, for
    traces whose events are all captured under runtime factories over `F`. -/
theorem weakensAssumes_denoteBasedInterp {F : Lambda.Factory CoreLParams}
    {s t : Trace Expression}
    (h : Trace.WeakensAssumes Imperative.BigStep.evalInterp s t)
    (hs : ∀ ev ∈ s, ev.condition.factory.factory = F)
    (ht : ∀ ev ∈ t, ev.condition.factory.factory = F) :
    Trace.WeakensAssumes (DenoteBasedInterp F) s t := by
  induction h with
  | nil => exact .nil
  | @cons e e' _ _ he _ ih =>
    have hfe := hs e List.mem_cons_self
    have hfe' := ht e' List.mem_cons_self
    refine .cons ?_ (ih (fun ev hev => hs ev (List.mem_cons_of_mem _ hev))
      (fun ev hev => ht ev (List.mem_cons_of_mem _ hev)))
    cases e <;> cases e' <;> simp only [Event.WeakensAssume, Event.condition] at he hfe hfe' ⊢
    · exact ⟨he.1, he.2.1, fun w => (evalInterp_holds_iff_denoteBasedInterp w _ hfe).symm.trans
        ((he.2.2 ()).trans (evalInterp_holds_iff_denoteBasedInterp w _ hfe'))⟩
    · exact ⟨he.1, he.2.1, fun w h => (evalInterp_holds_iff_denoteBasedInterp w _ hfe').1
        (he.2.2 () ((evalInterp_holds_iff_denoteBasedInterp w _ hfe).2 h))⟩
    · exact ⟨he.1, he.2.1, fun w => (evalInterp_holds_iff_denoteBasedInterp w _ hfe).symm.trans
        ((he.2.2 ()).trans (evalInterp_holds_iff_denoteBasedInterp w _ hfe'))⟩
  | dropAssume _ ih => exact .dropAssume (ih (fun ev hev => hs ev (List.mem_cons_of_mem _ hev)) ht)

/-- The reading of conditions by `DenoteBasedInterp F` on conditions captured under a factory
    over `F`, every other condition holding. -/
@[expose] def denoteOn (F : Lambda.Factory CoreLParams) : ConditionInterp Expression where
  World := DenoteValuation F
  holds w c := c.factory.factory = F → (DenoteBasedInterp F).holds w c

/-- `denoteOn F` gives conditions with the same value under factories satisfying
    `WellFormedSemanticEval` the same truth. -/
theorem denoteOn_stableUnder (F : Lambda.Factory CoreLParams) :
    (denoteOn F).StableUnder (EventArg.SameValue (WellFormedSemanticEval (P := Expression))) := by
  intro w a b ⟨_, hf, _, hv⟩
  show (a.factory.factory = F → (a.factory.factory = F ∧ Expression.eval a.factory a.store a.expr =
      some (HasBool.ttVal a.factory)) ∨ (a.factory.factory ≠ F ∧ w.offFactoryHolds a)) ↔
    (b.factory.factory = F → (b.factory.factory = F ∧ Expression.eval b.factory b.store b.expr =
      some (HasBool.ttVal b.factory)) ∨ (b.factory.factory ≠ F ∧ w.offFactoryHolds b))
  rw [hv, hf]
  exact ⟨fun h hF => .inl ⟨hF, (h hF).resolve_right (fun h' => h'.1 hF) |>.2⟩,
    fun h hF => .inl ⟨hF, (h hF).resolve_right (fun h' => h'.1 hF) |>.2⟩⟩

/-- Under `denoteOn F`, every condition that evaluates to `true` holds. -/
theorem denoteOn_trueStutterHolds (F : Lambda.Factory CoreLParams) :
    (denoteOn F).TrueStutterHolds (WellFormedSemanticEval (P := Expression)) :=
  fun _ _ he _ hF => .inl ⟨hF, he⟩

/-- On a trace whose conditions are captured under factories over `F`, the assumptions that
    hold under `denoteOn F` hold under `DenoteBasedInterp F`. -/
theorem assumptionsHold_of_denoteOn {F : Lambda.Factory CoreLParams} {w : DenoteValuation F}
    {t : Trace Expression} (hF : ∀ ev ∈ t, ev.condition.factory.factory = F)
    (h : Trace.AssumptionsHold Expression (denoteOn F) w t) :
    Trace.AssumptionsHold Expression (DenoteBasedInterp F) w t :=
  fun c hc => h c hc (hF _ hc)

/-- On a condition captured under a runtime factory over `F`, `DenoteBasedInterp F` holds in a
    world exactly when the condition evaluates to `true`. -/
theorem denoteBasedInterp_holds_iff_of_factory {F : Lambda.Factory CoreLParams}
    {c : EventArg Expression} (hc : c.factory.factory = F) (w : (DenoteBasedInterp F).World) :
    (DenoteBasedInterp F).holds w c ↔
      Expression.eval c.factory c.store c.expr = some (HasBool.ttVal c.factory) := by
  simp [DenoteBasedInterp, hc]

/-- Events of the same values are events of the same kind and value. -/
theorem Event.SameValue.sameEval {F : Lambda.Factory CoreLParams} {e e' : Event Expression}
    (h : Event.SameValue (P := Expression) (fun f => f.factory = F) e e') :
    Event.SameEval F e e' := by
  cases e <;> cases e' <;> simp only [Event.SameValue, Event.SameEval] at h ⊢
  all_goals first | exact h.elim | exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

/-- Traces of events of the same kind and value, captured under a runtime factory over `F`, are
    related by `Trace.ImpliesReachabilityAndAssertValidityPerWorld` under `DenoteBasedInterp F`. -/
theorem impliesReachabilityAndAssertValidityPerWorld_of_sameEval {F : Lambda.Factory CoreLParams} :
    ∀ {s t : Trace Expression}, List.Rel₂ (Event.SameEval F) s t →
      Trace.ImpliesReachabilityAndAssertValidityPerWorld (DenoteBasedInterp F) s t := by
  have hsame : ∀ {a b : EventArg Expression}, a.factory.factory = F → b.factory = a.factory →
      Expression.eval b.factory b.store b.expr = Expression.eval a.factory a.store a.expr →
      ∀ w, (DenoteBasedInterp F).holds w a ↔ (DenoteBasedInterp F).holds w b := by
    intro a b ha hf hv w
    rw [denoteBasedInterp_holds_iff_of_factory ha,
      denoteBasedInterp_holds_iff_of_factory (hf ▸ ha), hv, hf]
  intro s t h
  induction h with
  | nil => exact Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _
  | @cons e e' s t he _ ih =>
    have hcons : ∀ (l l' : Trace Expression), e :: l = [e] ++ l ∧ e' :: l' = [e'] ++ l' :=
      fun _ _ => ⟨rfl, rfl⟩
    rw [(hcons s t).1, (hcons s t).2]
    refine Trace.ImpliesReachabilityAndAssertValidityPerWorld.append (fun w => ?_) ih
    cases e <;> cases e' <;> simp only [Event.SameEval] at he
    all_goals
      first
      | (obtain ⟨ha, hf, hv⟩ := he
         have hsw := hsame ha hf hv w
         simp [Trace.AssertionsHoldIn, Trace.AssumptionsHold, hsw])
      | exact he.elim

/-! ### Restricting the runtime factory

A runtime factory over `F` restricts to one over a factory `Fn` that `F` extends
(`Lambda.ModeledFactory.restrictTo`), with the same evaluation. A condition captured under the
first holds under `DenoteBasedInterp F` exactly when the condition captured under the second
holds under `DenoteBasedInterp Fn`. -/

/-- Restricting runtime factories to `Fn` keeps what Core's semantics reads of them. -/
theorem factoryMapPreservesSemantics_restrictTo (Fn : Lambda.Factory CoreLParams) :
    FactoryMapPreservesSemantics (P := Expression) (Lambda.ModeledFactory.restrictTo Fn) where
  eval f := by
    funext σ e
    show Lambda.LExpr.denoteEval _ σ e = Lambda.LExpr.denoteEval f σ e
    rw [Lambda.LExpr.denoteEval_restrictTo Fn f]
  value f := by
    funext v
    show (v.tc = _) = (v.tc = _)
    rw [Lambda.ModeledFactory.restrictTo_tcInterp Fn f]
  valueOfTy f := by
    funext v ty
    show (v.tc = _ ∧ _) = (v.tc = _ ∧ _)
    rw [Lambda.ModeledFactory.restrictTo_tcInterp Fn f]
  ttVal f := by
    show Lambda.SemValue.ofBool _ _ = Lambda.SemValue.ofBool _ _
    rw [Lambda.ModeledFactory.restrictTo_tcInterp Fn f]
  ffVal f := by
    show Lambda.SemValue.ofBool _ _ = Lambda.SemValue.ofBool _ _
    rw [Lambda.ModeledFactory.restrictTo_tcInterp Fn f]

/-- **A condition over `F` holds as its restriction to `Fn` does.**  For a factory `F` extending
    `Fn`, a condition captured under a runtime factory over `F` holds under
    `DenoteBasedInterp F` in a world exactly when, captured under its restriction to `Fn`, it
    holds under `DenoteBasedInterp Fn` in any world. -/
theorem denoteBasedInterp_holds_restrictTo_iff {F Fn : Lambda.Factory CoreLParams}
    (h : Fn.Extends F) {c : EventArg Expression} (hc : c.factory.factory = F)
    (w : (DenoteBasedInterp F).World) (w' : (DenoteBasedInterp Fn).World) :
    (DenoteBasedInterp F).holds w c ↔
      (DenoteBasedInterp Fn).holds w' (c.mapFactory (Lambda.ModeledFactory.restrictTo Fn)) := by
  have hfac : (c.factory.restrictTo Fn).factory = Fn := by
    rw [Lambda.ModeledFactory.restrictTo_of_extends (M := c.factory) (hc ▸ h)]; rfl
  rw [denoteBasedInterp_holds_iff_of_factory hc,
    denoteBasedInterp_holds_iff_of_factory (c := c.mapFactory _) hfac]
  show _ ↔ Expression.eval (c.factory.restrictTo Fn) c.store c.expr =
    some (HasBool.ttVal (c.factory.restrictTo Fn))
  rw [(factoryMapPreservesSemantics_restrictTo Fn).eval,
    (factoryMapPreservesSemantics_restrictTo Fn).ttVal]

/-- A trace over `F` has valid assertions under `DenoteBasedInterp F` when, with its factories
    restricted to a factory `Fn` that `F` extends, it has valid assertions under
    `DenoteBasedInterp Fn`. -/
theorem assertionsValid_of_restrictTo {F Fn : Lambda.Factory CoreLParams} (h : Fn.Extends F)
    {evs : Trace Expression} (hevs : ∀ ev ∈ evs, ev.condition.factory.factory = F)
    (hv : Trace.AssertionsValid Expression (DenoteBasedInterp Fn)
      (evs.map (Event.mapFactory (Lambda.ModeledFactory.restrictTo Fn)))) :
    Trace.AssertionsValid Expression (DenoteBasedInterp F) evs := by
  rw [Trace.AssertionsValid_iff_assertionsHoldIn] at hv ⊢
  intro w
  let w' : (DenoteBasedInterp Fn).World := ⟨fun _ => True⟩
  exact (Trace.AssertionsHoldIn.mapFactory_iff (world' := w')
    fun e he => denoteBasedInterp_holds_restrictTo_iff h (hevs e he) w w').2 (hv w')

/-- A trace over `F` reachable under `DenoteBasedInterp F` is reachable under
    `DenoteBasedInterp Fn` with its factories restricted to a factory `Fn` that `F` extends. -/
theorem reachable_restrictTo {F Fn : Lambda.Factory CoreLParams} (h : Fn.Extends F)
    {evs : Trace Expression} (hevs : ∀ ev ∈ evs, ev.condition.factory.factory = F)
    (hr : Trace.Reachable Expression (DenoteBasedInterp F) evs) :
    Trace.Reachable Expression (DenoteBasedInterp Fn)
      (evs.map (Event.mapFactory (Lambda.ModeledFactory.restrictTo Fn))) := by
  obtain ⟨w, hw⟩ := hr
  let w' : (DenoteBasedInterp Fn).World := ⟨fun _ => True⟩
  exact ⟨w', (Trace.AssumptionsHold.mapFactory_iff
    fun e he => denoteBasedInterp_holds_restrictTo_iff h (hevs e he) w w').1 hw⟩

/-- Assumptions emitted at `τ` for the members of `L`, each of the value its counterpart has at
    `σ`, are of the same kind and value as their counterparts. -/
theorem rel₂_sameEval_assumes {F : Lambda.Factory CoreLParams} {fac : Expression.Factory}
    (hF : fac.factory = F) {τ σ : SemanticStore Expression} {α : Type _}
    {f f' : α → Expression.Expr} {g g' : α → Imperative.MetaData Expression} {l' : α → String} :
    ∀ {L : List α} {evs : Trace Expression},
      List.Rel₂ (fun a (ev : Event Expression) => ∃ l, ev = .assume ⟨fac, τ, l, f a, g a⟩) L evs →
      (∀ a ∈ L, Expression.eval fac τ (f a) = Expression.eval fac σ (f' a)) →
      List.Rel₂ (Event.SameEval F) (L.map fun a => .assume ⟨fac, σ, l' a, f' a, g' a⟩) evs := by
  intro L evs h heq
  induction h with
  | nil => exact .nil
  | cons he _ ih =>
    obtain ⟨l, rfl⟩ := he
    exact .cons ⟨hF, rfl, heq _ List.mem_cons_self⟩
      (ih fun b hb => heq b (List.mem_cons_of_mem _ hb))

/-- On a trace whose events are captured under runtime factories over `G`, assertion validity
    under `DenoteBasedInterp G` is assertion validity by evaluation. -/
theorem assertionsValid_denote_iff {G : Lambda.Factory CoreLParams}
    {evs : Trace Expression} (h : ∀ ev ∈ evs, ev.condition.factory.factory = G) :
    Trace.AssertionsValid Expression (Core.Logic.DenoteBasedInterp G) evs ↔
      Trace.AssertionsValid Expression BigStep.evalInterp evs := by
  have hid : evs.map (Event.mapFactory id) = evs := by
    conv => rhs; rw [← List.map_id evs]
    exact List.map_congr_left fun e _ => by cases e <;> rfl
  let w : (Core.Logic.DenoteBasedInterp G).World := ⟨fun _ => True⟩
  rw [Trace.AssertionsValid_iff_assertionsHoldIn, Trace.AssertionsValid_iff_assertionsHoldIn]
  have key : ∀ w' : (Core.Logic.DenoteBasedInterp G).World,
      Trace.AssertionsHoldIn Expression (Core.Logic.DenoteBasedInterp G) w' evs ↔
        Trace.AssertionsHoldIn Expression BigStep.evalInterp () evs := fun w' => by
    have := Trace.AssertionsHoldIn.mapFactory_iff (I := Core.Logic.DenoteBasedInterp G)
      (I' := BigStep.evalInterp) (world := w') (world' := ()) (φ := id) (trace := evs)
      fun e he => (Core.Logic.evalInterp_holds_iff_denoteBasedInterp w' _ (h e he)).symm
    rwa [hid] at this
  exact ⟨fun hv _ => (key w).1 (hv w), fun hv w' => (key w').2 (hv ())⟩

/-- On a trace whose events are captured under runtime factories over `G`, reachability under
    `DenoteBasedInterp G` is reachability by evaluation. -/
theorem reachable_denote_iff {G : Lambda.Factory CoreLParams} {evs : Trace Expression}
    (h : ∀ ev ∈ evs, ev.condition.factory.factory = G) :
    Trace.Reachable Expression (Core.Logic.DenoteBasedInterp G) evs ↔
      Trace.Reachable Expression BigStep.evalInterp evs := by
  have hid : evs.map (Event.mapFactory id) = evs := by
    conv => rhs; rw [← List.map_id evs]
    exact List.map_congr_left fun e _ => by cases e <;> rfl
  have key : ∀ w' : (Core.Logic.DenoteBasedInterp G).World,
      Trace.AssumptionsHold Expression (Core.Logic.DenoteBasedInterp G) w' evs ↔
        Trace.AssumptionsHold Expression BigStep.evalInterp () evs := fun w' => by
    have := Trace.AssumptionsHold.mapFactory_iff (I := Core.Logic.DenoteBasedInterp G)
      (I' := BigStep.evalInterp) (world := w') (world' := ()) (φ := id) (trace := evs)
      fun e he => (Core.Logic.evalInterp_holds_iff_denoteBasedInterp w' _ (h e he)).symm
    rwa [hid] at this
  exact ⟨fun ⟨w, hw⟩ => ⟨(), (key w).1 hw⟩, fun ⟨_, hw⟩ => ⟨⟨fun _ => True⟩, (key _).2 hw⟩⟩

end Core.Logic

end -- public section
