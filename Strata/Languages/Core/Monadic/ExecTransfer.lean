/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.ExecAgree
import all Strata.DL.Lambda.LTy
import all Strata.Util.ListMap
import all Strata.Languages.Core.Interpreter
import Strata.Languages.Core.InterpreterProps
import Strata.Languages.Core.InterpreterDomainProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.LExprEvalFuelProps

/-! # Transfer of executable runs to the reference runtime

On a factory `F` where Core's bounded evaluator is sound (`BoundedEvalSoundAt`), from an
environment whose store denotes the reference store, the reference machine reproduces, for an
oracle that it builds along the run, every executable run that returns (ends normally or with an
exit of a block label) with an agreeing outcome (`run_transfer`), and every executable run that
ends with a rejected assertion or assumption whose condition the executable evaluator reads as
`false` (`FalseReject`) with a rejection of the same kind at an event of the same kind and the
same assertion id (label and metadata), the last event of the reference trace
(`run_transfer_reject`). A rejection at an event whose condition has no executable Boolean
value, for example because the evaluator's fuel ran out, does not transfer: the reference
evaluator may read the condition as `true`. Runs that end with `stuck` or run out of fuel do not
transfer either.

Each machine computation is simulated (`Sim`): whenever the executable computation returns, the
reference computation can return an agreeing result from any state, and whenever the executable
computation ends with a `FalseReject` exit, the reference computation can end with an agreeing
exit (`RejectAgrees`) from any state, once its oracle is extended at the visits it makes
(`CanReach`). Simulations compose along binds because reference computations are local in their
oracle. Every executable store of the machine denotes the corresponding reference store
(`MachineAgrees`): a value the executable runtime accepts as a value of a type, or of the stored
type of a previous value, denotes a reference value of that type, by the soundness of Core's
executable type checks (`Core.replayValueOps_typedSound`).

A terminating body-mode executable run then gives a relational run (`run_relational`).

Key definitions: `FalseReject`, `RejectAgrees`, `Sim`, `MachineAgrees`. Key theorems:
`run_transfer`, `run_transfer_reject`, `run_relational`.
-/

namespace Core.Monadic.Exec

open Imperative hiding CallMode
open Imperative.Monadic Strata.Semantics.Monadic Lambda

public section

/-! ## Simulation of computations -/

section Sim

/-- An executable exit that simulations transfer: a rejected assertion (`failed`) or a rejected
    assumption (`blocked`) at an event whose condition the executable evaluator reads as
    `false`. -/
@[expose] def FalseReject : Exit PEmpty.{1} ExecEvent → Prop
  | .failed e | .blocked e => e.truth = some false
  | _ => False

/-- An executable exit agrees with a reference exit at the reference trace `tr`: both are
    `failed` or both are `blocked`, their events have the same kind and the same assertion id (the
    same label and the same metadata), and the reference event is the last event of `tr`. -/
@[expose] def RejectAgrees :
    Exit PEmpty.{1} ExecEvent → Exit PEmpty.{2} (Imperative.Event Expression) →
      Imperative.Trace Expression → Prop
  | .failed e, .failed e', tr | .blocked e, .blocked e', tr =>
    e.kind = Ref.kind e' ∧ e.label = e'.condition.label ∧ e.metadata = e'.condition.metadata ∧
      tr.getLast? = some e'
  | _, _, _ => False

/-- `ce` is simulated by `cr` with results related by `Q`: whenever `ce` returns, `cr` can
    return a related result from any state, and whenever `ce` ends with an exit of
    `FalseReject`, `cr` can end from any state with an agreeing exit (`RejectAgrees`). -/
@[expose] def Sim {α : Type} {β : Type 1} (ce : MachM ExecRuntime α) (cr : MachM Ref β)
    (Q : α → β → Prop) : Prop :=
  (∀ (se : MState Expression ExecRuntime) (a : α) (se' : MState Expression ExecRuntime),
    ce se = some (.ok a, se') →
    ∀ sr : MState Expression Ref, ∃ b sr', CanReach cr sr (.ok b) sr' ∧ Q a b) ∧
  (∀ (se : MState Expression ExecRuntime) x (se' : MState Expression ExecRuntime),
    ce se = some (.error x, se') → FalseReject x →
    ∀ sr : MState Expression Ref, ∃ x' sr', CanReach cr sr (.error x') sr' ∧
      RejectAgrees x x' sr'.trace)

variable {α α' : Type} {β β' : Type 1}

/-- A computation whose exits are all `stuck` is simulated by a computation that can return a
    related result whenever it returns. -/
private theorem Sim.of_stuck {ce : MachM ExecRuntime α} {cr : MachM Ref β} {Q : α → β → Prop}
    (h : ∀ se a se', ce se = some (.ok a, se') →
      ∀ sr : MState Expression Ref, ∃ b sr', CanReach cr sr (.ok b) sr' ∧ Q a b)
    (hx : ∀ se x se', ce se = some (.error x, se') → x = .stuck) : Sim ce cr Q :=
  ⟨h, fun se x se' he hr => by cases hx se x se' he; exact hr.elim⟩

/-- Returning related results is a simulation. -/
private theorem Sim.pure {a : α} {b : β} {Q : α → β → Prop} (h : Q a b) :
    Sim (Pure.pure a) (Pure.pure b) Q :=
  Sim.of_stuck (fun _ _ _ he sr => by cases he; exact ⟨b, sr, CanReach.of_eq rfl, h⟩)
    fun _ _ _ he => by cases he

/-- Simulations compose along binds of local reference computations. -/
private theorem Sim.bind {ce : MachM ExecRuntime α} {cr : MachM Ref β} {Q : α → β → Prop}
    {ke : α → MachM ExecRuntime α'} {kr : β → MachM Ref β'} {Q' : α' → β' → Prop}
    (h₁ : Sim ce cr Q) (hl : Local cr) (h₂ : ∀ a b, Q a b → Sim (ke a) (kr b) Q') :
    Sim (ce >>= ke) (cr >>= kr) Q' := by
  refine ⟨fun se a' se'' he sr => ?_, fun se x se'' he hx sr => ?_⟩ <;> rw [M.bind_apply] at he <;>
    rcases hce : ce se with _ | ⟨_ | a, se'⟩ <;> rw [hce] at he <;> try (cases he; done)
  · obtain ⟨b, sr₁, hr₁, hq⟩ := h₁.1 se a se' hce sr
    obtain ⟨b', sr₂, hr₂, hq'⟩ := (h₂ a b hq).1 se' a' se'' he sr₁
    exact ⟨b', sr₂, CanReach.bind hl hr₁ hr₂, hq'⟩
  · cases he
    obtain ⟨x', sr', hr, hxa⟩ := h₁.2 se _ _ hce hx sr
    exact ⟨x', sr', hr.bind_error, hxa⟩
  · obtain ⟨b, sr₁, hr₁, hq⟩ := h₁.1 se a se' hce sr
    obtain ⟨x', sr₂, hr₂, hxa⟩ := (h₂ a b hq).2 se' x se'' he hx sr₁
    exact ⟨x', sr₂, CanReach.bind hl hr₁ hr₂, hxa⟩

/-- Simulations map along related functions. -/
private theorem Sim.map {ce : MachM ExecRuntime α} {cr : MachM Ref β} {Q : α → β → Prop}
    {g : α → α'} {g' : β → β'} {Q' : α' → β' → Prop} (h : Sim ce cr Q)
    (hg : ∀ a b, Q a b → Q' (g a) (g' b)) : Sim (g <$> ce) (g' <$> cr) Q' := by
  refine ⟨fun se a' se' he sr => ?_, fun se x se' he hx sr => ?_⟩ <;> rw [M.map_apply] at he <;>
    rcases hce : ce se with _ | ⟨_ | a, se₁⟩ <;> rw [hce] at he <;> cases he
  · obtain ⟨b, sr₁, hr, hq⟩ := h.1 se a _ hce sr
    exact ⟨g' b, sr₁, CanReach.map g' hr, hg a b hq⟩
  · obtain ⟨x', sr', ⟨ω, hag, hc⟩, hxa⟩ := h.2 se x _ hce hx sr
    exact ⟨x', sr', ⟨ω, hag, by rw [M.map_apply, hc]⟩, hxa⟩

/-- A simulation with a weaker relation. -/
private theorem Sim.mono {ce : MachM ExecRuntime α} {cr : MachM Ref β} {Q Q' : α → β → Prop}
    (h : Sim ce cr Q) (hq : ∀ a b, Q a b → Q' a b) : Sim ce cr Q' :=
  ⟨fun se a se' he sr => by
    obtain ⟨b, sr', hr, hab⟩ := h.1 se a se' he sr
    exact ⟨b, sr', hr, hq a b hab⟩, h.2⟩

/-- Lifting related options is a simulation. -/
private theorem Sim.ofOption {o : Option α} {o' : Option β} {Q : α → β → Prop}
    (h : ∀ a, o = some a → ∃ b, o' = some b ∧ Q a b) : Sim (M.ofOption o) (M.ofOption o') Q := by
  refine Sim.of_stuck (fun se a se' he sr => ?_) fun se x se' he => ?_ <;> cases o
  · cases he
  · cases he
    obtain ⟨b, rfl, hq⟩ := h a rfl
    exact ⟨b, sr, CanReach.of_eq rfl, hq⟩
  · cases he; rfl
  · cases he

/-- `require` is simulated by a `require` of a weaker condition. -/
private theorem Sim.require {b : Bool} {b' : Bool} (h : b = true → b' = true) :
    Sim (Imperative.Monadic.require ExecRuntime b) (Imperative.Monadic.require Ref b')
      (fun _ _ => True) := by
  refine Sim.of_stuck (fun se a se' he sr => ?_) fun se x se' he => ?_ <;> cases b
  · cases he
  · rw [h rfl]
    exact ⟨⟨⟩, sr, CanReach.of_eq rfl, trivial⟩
  · cases he; rfl
  · cases he

/-- A computation that never returns is simulated by any computation. -/
private theorem Sim.stuck {cr : MachM Ref β} {Q : α → β → Prop} :
    Sim (M.stuck : MachM ExecRuntime α) cr Q :=
  Sim.of_stuck (fun _ _ _ he => by cases he) fun _ _ _ he => by cases he; rfl

end Sim

/-! ## Values and stores -/

section Values

variable {F : Expression.Factory}

/-- Executable and reference environments of the machine agree. -/
abbrev REnvAgrees (F : Expression.Factory) (ρe : REnv Expression ExecRuntime)
    (ρ : REnv Expression Ref) : Prop :=
  EnvAgrees F ρe ρ.toEnv

/-- A runtime value denotes at most one value. -/
private theorem _root_.Imperative.InterpLang.Denotes.unique {w : Expression.Expr}
    {a b : Expression.Val} (ha : InterpLang.Denotes F w a) (hb : InterpLang.Denotes F w b) :
    a = b :=
  Option.some.inj (ha.symm.trans hb)

/-- A store denotes another exactly when, at each variable, both are unbound or the first binds
    a value denoting the value the second binds. -/
private theorem storeDenotes_iff_pt {σe : RStore Expression ExecRuntime} {σ : CoreStore} :
    StoreDenotes F σe σ ↔ ∀ y, (σe y = none ∧ σ y = none) ∨
      ∃ r v, σe y = some r ∧ σ y = some v ∧ InterpLang.Denotes F r v := by
  refine ⟨fun h y => ?_, fun h => ⟨fun y => ?_, fun y r v hr hv => ?_⟩⟩
  · cases hs : σ y with
    | none => exact .inl ⟨(h.1 y).1 hs, rfl⟩
    | some v =>
      cases he : σe y with
      | none => exact nomatch hs.symm.trans ((h.1 y).2 he)
      | some r => exact .inr ⟨r, v, rfl, rfl, h.2 y r v he hs⟩
  · rcases h y with ⟨h1, h2⟩ | ⟨_, _, h1, h2, -⟩ <;> simp [h1, h2]
  · rcases h y with ⟨h1, -⟩ | ⟨r', v', h1, h2, hd⟩
    · cases hr.symm.trans h1
    · cases hr.symm.trans h1
      cases hv.symm.trans h2
      exact hd

/-- Agreeing stores bind the same variables. -/
private theorem _root_.Imperative.StoreDenotes.isSome {σe : RStore Expression ExecRuntime}
    {σ : CoreStore} (h : StoreDenotes F σe σ) (x : CoreIdent) :
    (σe x).isSome = (σ x).isSome := by
  rcases storeDenotes_iff_pt.1 h x with ⟨h1, h2⟩ | ⟨_, _, h1, h2, -⟩ <;> simp [h1, h2]

/-- Agreeing stores leave the same variables unbound. -/
private theorem _root_.Imperative.StoreDenotes.isNone {σe : RStore Expression ExecRuntime}
    {σ : CoreStore} (h : StoreDenotes F σe σ) (x : CoreIdent) :
    (σe x).isNone = (σ x).isNone := by
  rcases storeDenotes_iff_pt.1 h x with ⟨h1, h2⟩ | ⟨_, _, h1, h2, -⟩ <;> simp [h1, h2]

/-- A variable bound in the executable store is bound in a denoted store to a denoted value. -/
private theorem _root_.Imperative.StoreDenotes.some {σe : RStore Expression ExecRuntime}
    {σ : CoreStore} (h : StoreDenotes F σe σ) {x : CoreIdent} {v : Expression.Expr}
    (hx : σe x = some v) : ∃ sv, σ x = some sv ∧ InterpLang.Denotes F v sv := by
  cases hs : σ x with
  | none => exact nomatch ((h.1 x).1 hs).symm.trans hx
  | some sv => exact ⟨sv, rfl, h.2 x v sv hx hs⟩

/-- Updating agreeing stores with agreeing values keeps them agreeing. -/
private theorem _root_.Imperative.StoreDenotes.update {σe : RStore Expression ExecRuntime}
    {σ : RStore Expression Ref} (h : StoreDenotes F σe σ) {w : Expression.Expr}
    {w' : Expression.Val} (hw : InterpLang.Denotes F w w') (x : CoreIdent) :
    StoreDenotes F (σe.update x w) (σ.update x w') := by
  refine storeDenotes_iff_pt.2 fun y => ?_
  simp only [Monadic.RStore.update]
  split
  · exact .inr ⟨w, w', rfl, rfl, hw⟩
  · exact storeDenotes_iff_pt.1 h y

/-- Projecting agreeing stores through agreeing parents keeps them agreeing. -/
private theorem _root_.Imperative.StoreDenotes.project {σpe σie : RStore Expression ExecRuntime}
    {σp σi : RStore Expression Ref}
    (hp : StoreDenotes F σpe σp) (hi : StoreDenotes F σie σi) :
    StoreDenotes F (σpe.project σie) (σp.project σi) := by
  refine storeDenotes_iff_pt.2 fun y => ?_
  simp only [Monadic.RStore.project, hp.isSome y]
  split
  · exact storeDenotes_iff_pt.1 hi y
  · exact .inl ⟨rfl, rfl⟩

/-- Adding `old` snapshots to agreeing stores keeps them agreeing. -/
private theorem _root_.Imperative.StoreDenotes.withOld {σe : RStore Expression ExecRuntime}
    {σ : RStore Expression Ref} (h : StoreDenotes F σe σ) (xs : List CoreIdent) :
    StoreDenotes F (σe.withOld xs) (σ.withOld xs) := by
  refine storeDenotes_iff_pt.2 fun y => ?_
  simp only [Monadic.RStore.withOld]
  split
  · exact storeDenotes_iff_pt.1 h _
  · exact storeDenotes_iff_pt.1 h y

/-- The empty stores agree. -/
private theorem storeDenotes_empty : StoreDenotes F (fun _ => none) (fun _ => none) :=
  ⟨fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ _ h => nomatch h⟩

/-- A classically decided true proposition decides to `true`. -/
private theorem cdecide_true {p : Prop} (h : p) : (open Classical in decide p) = true := by simp [h]

/-- The reference value of an Int literal has type `int`. -/
private theorem valueOfTy_intTy (i : Int) :
    HasVal.valueOfTy F (SemValue.ofInt F.model.tcInterp i) intTy :=
  ⟨rfl, rfl⟩

/-- The reference value of a Boolean literal has type `bool`. -/
private theorem valueOfTy_boolTy (b : Bool) :
    HasVal.valueOfTy F (SemValue.ofBool F.model.tcInterp b) boolTy :=
  ⟨rfl, rfl⟩

/-- An executable value of a type denotes a reference value of that type. -/
private theorem ofTy_agree {w : Expression.Expr} {ty : Expression.Ty}
    (h : ExecRuntime.ofTy F.factory w ty = true) :
    ∃ w', InterpLang.Denotes F w w' ∧ Ref.ofTy F w' ty = true := by
  simp only [ExecRuntime, Bool.and_eq_true] at h
  obtain ⟨w', hd, hty⟩ := replayValueOps_typedSound.hasType F w ty h.1 h.2
  exact ⟨w', hd, cdecide_true hty⟩

/-- The type test of an agreeing value. -/
private theorem ofTy_agree' {w : Expression.Expr} {w' : Expression.Val} {ty : Expression.Ty}
    (h : ExecRuntime.ofTy F.factory w ty = true) (hw : InterpLang.Denotes F w w') :
    Ref.ofTy F w' ty = true := by
  obtain ⟨w'', hw'', ht⟩ := ofTy_agree (F := F) h
  rwa [hw.unique hw'']

/-- An executable value with the stored type of a previous value denotes a reference value of
    the stored type of the value the previous value denotes. -/
private theorem storedTy_agree {prev w : Expression.Expr} {prev' : Expression.Val}
    (h : ExecRuntime.storedTy F.factory prev w = true) (hp : InterpLang.Denotes F prev prev') :
    ∃ w', InterpLang.Denotes F w w' ∧ Ref.storedTy F prev' w' = true := by
  simp only [ExecRuntime, Bool.and_eq_true] at h
  have hs : (prev.typeCheckWith F.factory [] == w.typeCheckWith F.factory []) = true := by
    revert h; split <;> simp_all
  obtain ⟨ty, hty⟩ := LawfulHasVal.value_typed F prev' (isValue_hasVal F prev prev' hp)
  obtain ⟨w', hd, hw⟩ := replayValueOps_typedSound.sameType F prev w prev' ty hp hty h.1 hs
  exact ⟨w', hd, cdecide_true ⟨ty, hty, hw⟩⟩

/-- Agreeing values with a stored type in the executable runtime have it in the reference
    runtime. -/
private theorem storedTy_agree' {prev w : Expression.Expr} {prev' w' : Expression.Val}
    (h : ExecRuntime.storedTy F.factory prev w = true) (hp : InterpLang.Denotes F prev prev')
    (hw : InterpLang.Denotes F w w') : Ref.storedTy F prev' w' = true := by
  obtain ⟨w'', hw'', hs⟩ := storedTy_agree h hp
  rwa [hw.unique hw'']

/-- A reference value that an executable one denotes is a value of `F`. -/
private theorem isVal_agree {w : Expression.Expr} {w' : Expression.Val}
    (hw : InterpLang.Denotes F w w') : Ref.isVal F w' = true :=
  cdecide_true (isValue_hasVal F w w' hw)

/-- Distinct Boolean literals have distinct reference values. -/
private theorem ofBool_false_ne_true :
    (SemValue.ofBool F.model.tcInterp false) ≠ SemValue.ofBool F.model.tcInterp true :=
  fun h => by injection h with _ _ h3; exact Bool.false_ne_true h3

/-- The reference Boolean of the reference value of a Boolean literal is that literal. -/
private theorem asBool_ofBool (b : Bool) :
    Ref.asBool F (SemValue.ofBool F.model.tcInterp b) = some b := by
  cases b <;> simp [Ref, Runtime.ofPure, HasBool.ttVal, HasBool.ffVal, ofBool_false_ne_true]

/-- A runtime value read as a Boolean is a Boolean literal. -/
private theorem execAsBool_eq {w : Expression.Expr} {b : Bool} (h : execAsBool w = some b) :
    ∃ m, w = .boolConst m b := by
  match w, h with
  | .const m (.boolConst _), h => cases h; exact ⟨m, rfl⟩

/-- A Boolean literal denotes the reference value of that Boolean. -/
private theorem denotes_boolConst {m : ExpressionMetadata} {b : Bool} {w' : Expression.Val}
    (h : InterpLang.Denotes F (.boolConst m b) w') : w' = SemValue.ofBool F.model.tcInterp b :=
  h.unique (denotes_literal LExpr.denoteEval_boolConst rfl)

/-- An executable Boolean of an agreeing value is its reference Boolean. -/
private theorem asBool_agree {f : @Lambda.Factory CoreLParams} {w : Expression.Expr}
    {w' : Expression.Val} {b : Bool} (h : ExecRuntime.asBool f w = some b)
    (hw : InterpLang.Denotes F w w') : Ref.asBool F w' = some b := by
  obtain ⟨m, rfl⟩ := execAsBool_eq h
  rw [denotes_boolConst hw]
  exact asBool_ofBool _

/-- The executable inhabitant of a type denotes a reference value of that type. -/
private theorem inhabitant_agree {f : @Lambda.Factory CoreLParams} {ty : Expression.Ty}
    {w : Expression.Expr} (h : ExecRuntime.inhabitant f ty = some w) :
    ∃ w', InterpLang.Denotes F w w' ∧ Ref.ofTy F w' ty = true := by
  simp only [ExecRuntime] at h
  split at h
  · rename_i hty
    cases h
    exact ⟨_, denotes_literal LExpr.denoteEval_intConst rfl, cdecide_true (hty ▸ valueOfTy_intTy 0)⟩
  · split at h
    · rename_i hty
      cases h
      exact ⟨_, denotes_literal LExpr.denoteEval_boolConst rfl,
        cdecide_true (hty ▸ valueOfTy_boolTy false)⟩
    · cases h

end Values

/-! ## Primitives -/

section Prims

variable {F : Expression.Factory}

/-- Reading agreeing stores gives agreeing values. -/
private theorem readValuesO_agree {σe : RStore Expression ExecRuntime} {σ : RStore Expression Ref}
    (hσ : StoreDenotes F σe σ) :
    ∀ {xs : List CoreIdent} {ws : List Expression.Expr},
      readValuesO ExecRuntime F.factory σe xs = some ws →
      ∃ ws', readValuesO Ref F σ xs = some ws' ∧ List.Rel₂ (InterpLang.Denotes F) ws ws'
  | [], _, h => by cases h; exact ⟨[], rfl, .nil⟩
  | x :: xs, ws, h => by
    simp only [readValuesO] at h ⊢
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain ⟨ws₁, hws₁, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨w', hw', ha⟩ := hσ.some hw
      obtain ⟨ws', hws', hall⟩ := readValuesO_agree hσ hws₁
      refine ⟨w' :: ws', ?_, .cons ha hall⟩
      rw [hw']
      simp only [Option.bind_some, isVal_agree ha, ↓reduceIte, hws', Option.map_some]
    · cases h

/-- Initializing agreeing stores with agreeing values gives agreeing stores. -/
private theorem initStatesO_agree :
    ∀ {σe : RStore Expression ExecRuntime} {σ : RStore Expression Ref}, StoreDenotes F σe σ →
    ∀ {xs : List CoreIdent} {ws : List Expression.Expr} {ws' : List Expression.Val},
      List.Rel₂ (InterpLang.Denotes F) ws ws' → ∀ {σ₁}, initStatesO ExecRuntime σe xs ws = some σ₁ →
      ∃ σ₁', initStatesO Ref σ xs ws' = some σ₁' ∧ StoreDenotes F σ₁ σ₁'
  | _, _, hσ, [], _, _, .nil, _, h => by cases h; exact ⟨_, rfl, hσ⟩
  | _, _, _, [], _, _, .cons _ _, _, h => by cases h
  | _, _, _, _ :: _, _, _, .nil, _, h => by cases h
  | _, _, hσ, x :: xs, _, _, .cons ha hall, _, h => by
    simp only [initStatesO] at h ⊢
    rw [← hσ.isNone x]
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact initStatesO_agree (hσ.update ha x) hall h
    · cases h

/-- Updating agreeing stores with agreeing values gives agreeing stores. -/
private theorem updateStatesO_agree :
    ∀ {σe : RStore Expression ExecRuntime} {σ : RStore Expression Ref}, StoreDenotes F σe σ →
    ∀ {xs : List CoreIdent} {ws : List Expression.Expr} {ws' : List Expression.Val},
      List.Rel₂ (InterpLang.Denotes F) ws ws' →
      ∀ {σ₁}, updateStatesO ExecRuntime σe xs ws = some σ₁ →
      ∃ σ₁', updateStatesO Ref σ xs ws' = some σ₁' ∧ StoreDenotes F σ₁ σ₁'
  | _, _, hσ, [], _, _, .nil, _, h => by cases h; exact ⟨_, rfl, hσ⟩
  | _, _, _, [], _, _, .cons _ _, _, h => by cases h
  | _, _, _, _ :: _, _, _, .nil, _, h => by cases h
  | _, _, hσ, x :: xs, _, _, .cons ha hall, _, h => by
    simp only [updateStatesO] at h ⊢
    rw [← hσ.isSome x]
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact updateStatesO_agree (hσ.update ha x) hall h
    · cases h

/-- Stored types of agreeing values in agreeing stores agree. -/
private theorem storedTys_agree {σe : RStore Expression ExecRuntime} {σ : RStore Expression Ref}
    (hσ : StoreDenotes F σe σ) :
    ∀ {xs : List CoreIdent} {ws : List Expression.Expr} {ws' : List Expression.Val},
      List.Rel₂ (InterpLang.Denotes F) ws ws' → storedTys ExecRuntime F.factory σe xs ws = true →
      storedTys Ref F σ xs ws' = true
  | [], _, _, .nil, _ => rfl
  | [], _, _, .cons _ _, h => by cases h
  | _ :: _, _, _, .nil, h => by cases h
  | x :: xs, _, _, .cons ha hall, h => by
    simp only [storedTys, Bool.and_eq_true] at h ⊢
    refine ⟨?_, storedTys_agree hσ hall h.2⟩
    have h1 := h.1
    split at h1
    · rename_i prev hprev
      obtain ⟨prev', hprev', hpa⟩ := hσ.some hprev
      rw [hprev']
      exact storedTy_agree' h1 hpa ha
    · cases h1

end Prims

/-! ## Events -/

section Events

variable {F : Expression.Factory}

/-- An executed event agrees with a reference event: they have the same kind, the same label and
    the same metadata, the reference reading accepts the reference event when the executable
    reading accepts the executed one, and rejects it when the executed event's condition is
    `false`. -/
@[expose] def EventAgrees (e : ExecEvent) (e' : Imperative.Event Expression) : Prop :=
  e.kind = Ref.kind e' ∧ e.label = e'.condition.label ∧ e.metadata = e'.condition.metadata ∧
    (chk e = true → chkEval e' = true) ∧ (e.truth = some false → chkEval e' = false)

/-- Related lists under `List.map` of functions that agree pointwise. -/
private theorem rel₂_map {γ α' : Type} {β' : Type 1} {R : α' → β' → Prop} {l : List γ} {g : γ → α'}
    {g' : γ → β'} (h : ∀ x ∈ l, R (g x) (g' x)) : List.Rel₂ R (l.map g) (l.map g') := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    exact .cons (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Concatenations of related lists are related. -/
private theorem rel₂_append {α' : Type} {β' : Type 1} {R : α' → β' → Prop} {l₁ l₂ : List α'}
    {m₁ m₂ : List β'} (h₁ : List.Rel₂ R l₁ m₁) (h₂ : List.Rel₂ R l₂ m₂) :
    List.Rel₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hab _ ih => exact .cons hab ih

/-- Related lists under `List.flatMap` of functions that give related lists pointwise. -/
private theorem rel₂_flatMap {γ α' : Type} {β' : Type 1} {R : α' → β' → Prop} {l : List γ}
    {g : γ → List α'} {g' : γ → List β'} (h : ∀ x ∈ l, List.Rel₂ R (g x) (g' x)) :
    List.Rel₂ R (l.flatMap g) (l.flatMap g') := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    exact rel₂_append (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

end Events

/-! ## Commands -/

section Commands

/-- A branch choice is simulated by a branch choice at the same site. -/
private theorem pickBranch_sim (site : Site Expression) :
    Sim (pickBranch ExecRuntime site) (pickBranch Ref site) (fun b b' => b.down = b'.down) :=
  Sim.of_stuck (fun _ b _ _ sr => ⟨⟨b.down⟩, _, pickBranch_reach sr site b.down, rfl⟩)
    fun _ _ _ he => by cases he


end Commands

/-! ## The machine -/

section Machine

variable {F : Expression.Factory}

/-- Appending agreeing events to the trace and checking them is simulated. -/
private theorem checkEvent_sim {e : ExecEvent} {e' : Imperative.Event Expression}
    (h : EventAgrees e e') :
    Sim (modify (fun st => { st with trace := st.trace ++ [e] }) >>= fun _ =>
        checkEvent ExecRuntime chk e)
      (modify (fun st => { st with trace := st.trace ++ [e'] }) >>= fun _ =>
        checkEvent Ref chkEval e') (fun _ _ => True) := by
  obtain ⟨hk, hl, hm, hc, hf⟩ := h
  have hstep : ∀ (ge : Bool → ExecEvent → MachM ExecRuntime PUnit)
      (gr : Bool → Imperative.Event Expression → MachM Ref PUnit)
      (xe : ExecEvent → Exit PEmpty.{1} ExecEvent)
      (xr : Imperative.Event Expression → Exit PEmpty.{2} (Imperative.Event Expression))
      (be br : Bool),
      (∀ b ev st, ge b ev st = if b then some (.ok ⟨⟩, st) else some (.error (xe ev), st)) →
      (∀ b ev st, gr b ev st = if b then some (.ok ⟨⟩, st) else some (.error (xr ev), st)) →
      (be = true → br = true) → (be = false → FalseReject (xe e) → br = false) →
      (∀ tr, RejectAgrees (xe e) (xr e') (tr ++ [e'])) →
      Sim (modify (fun st => { st with trace := st.trace ++ [e] }) >>= fun _ => ge be e)
        (modify (fun st => { st with trace := st.trace ++ [e'] }) >>= fun _ => gr br e')
        (fun _ _ => True) := by
    intro ge gr xe xr be br hge hgr hb hfb hx
    refine ⟨fun se a se' he sr => ?_, fun se x se' he hxe sr => ?_⟩ <;>
      rw [M.modify_bind_apply, hge] at he <;>
      cases hbe : be <;> simp only [hbe, Bool.false_eq_true, ↓reduceIte] at he <;> cases he
    · exact ⟨⟨⟩, _, CanReach.of_eq (by rw [M.modify_bind_apply, hgr, hb hbe]; rfl), trivial⟩
    · exact ⟨xr e', _, CanReach.of_eq (by rw [M.modify_bind_apply, hgr, hfb hbe hxe]; rfl), hx _⟩
  unfold Imperative.Monadic.checkEvent
  change Sim (_ >>= fun _ => match e.kind with
    | .assert => M.check (chk e) e | .check => M.check (chk e) e
    | .assume => M.assume (chk e) e | .cover => pure ⟨⟩) _ _
  rw [hk]
  have hagr : ∀ tr, RejectAgrees (.failed e) (.failed e') (tr ++ [e']) :=
    fun tr => ⟨hk, hl, hm, List.getLast?_concat⟩
  cases Ref.kind e' with
  | assert =>
    exact hstep M.check M.check .failed .failed _ _ (fun b _ _ => by cases b <;> rfl)
      (fun b _ _ => by cases b <;> rfl) hc (fun _ => hf) hagr
  | check =>
    exact hstep M.check M.check .failed .failed _ _ (fun b _ _ => by cases b <;> rfl)
      (fun b _ _ => by cases b <;> rfl) hc (fun _ => hf) hagr
  | assume =>
    exact hstep M.assume M.assume .blocked .blocked _ _ (fun b _ _ => by cases b <;> rfl)
      (fun b _ _ => by cases b <;> rfl) hc (fun _ => hf) hagr
  | cover =>
    exact hstep M.check M.check .failed .failed true true (fun b _ _ => by cases b <;> rfl)
      (fun b _ _ => by cases b <;> rfl) id (fun h => nomatch h) hagr

/-- Committing agreeing events is simulated. -/
private theorem commit_sim : ∀ {evs : List ExecEvent} {evs' : List (Imperative.Event Expression)},
    List.Rel₂ EventAgrees evs evs' →
    Sim (commit ExecRuntime chk evs) (commit Ref chkEval evs') (fun _ _ => True)
  | _, _, .nil => Sim.pure trivial
  | _, _, .cons he hall => by
    have h := Sim.bind (checkEvent_sim he)
      (Local.bind (Local.modifyTrace (· ++ [_])) fun _ => Local.checkEvent _ _)
      fun _ _ _ => commit_sim hall
    simp only [bind_assoc] at h
    unfold Imperative.Monadic.commit
    exact h

end Machine

/-! ## Primitives and events on a sound factory -/

section SoundPrims

variable {F : Expression.Factory} (hF : BoundedEvalSoundAt Expression F)

include hF in
/-- Evaluations in agreeing stores agree. -/
private theorem evalExprsO_agree {σe : RStore Expression ExecRuntime} {σ : RStore Expression Ref}
    (hσ : StoreDenotes F σe σ) :
    ∀ {es : List Expression.Expr} {ws : List Expression.Expr},
      evalExprsO ExecRuntime F.factory σe es = some ws →
      ∃ ws', evalExprsO Ref F σ es = some ws' ∧ List.Rel₂ (InterpLang.Denotes F) ws ws'
  | [], _, h => by cases h; exact ⟨[], rfl, .nil⟩
  | e :: es, ws, h => by
    simp only [evalExprsO] at h ⊢
    have hfv : ((HasFvars.getFvars e).all fun x => (σe x).isSome) =
        ((HasFvars.getFvars e).all fun x => (σ x).isSome) := by
      simp only [hσ.isSome]
    rw [← hfv]
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨ws₁, hws₁, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨w', hw', ha⟩ := eval_agrees F hF hσ hw
      obtain ⟨ws', hws', hall⟩ := evalExprsO_agree hσ hws₁
      exact ⟨w' :: ws', by rw [show Ref.eval F σ e = some w' from hw', Option.bind_some, hws',
        Option.map_some], .cons ha hall⟩
    · cases h

include hF in
/-- Entering a call from agreeing stores gives agreeing entry stores. -/
private theorem callEntryO_agree {σe : RStore Expression ExecRuntime} {σ : RStore Expression Ref}
    (hσ : StoreDenotes F σe σ) {p : Procedure} {args : List (CallArg Expression)}
    {σA : RStore Expression ExecRuntime}
    (h : callEntryO ExecRuntime F.factory σe p args = some σA) :
    ∃ σA', callEntryO Ref F σ p args = some σA' ∧ StoreDenotes F σA σA' := by
  simp only [callEntryO, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
  obtain ⟨ins, hins, outs, houts, σ₁, hσ₁, σ₂, hσ₂, rfl⟩ := h
  obtain ⟨ins', hins', hia⟩ := evalExprsO_agree hF hσ hins
  obtain ⟨outs', houts', hoa⟩ := readValuesO_agree hσ houts
  obtain ⟨σ₁', hσ₁', h1⟩ := initStatesO_agree storeDenotes_empty hia hσ₁
  obtain ⟨σ₂', hσ₂', h2⟩ := initStatesO_agree h1 hoa hσ₂
  exact ⟨_, ⟨ins', hins', outs', houts', σ₁', hσ₁', σ₂', hσ₂', rfl⟩, h2.withOld _⟩

/-- Exiting a call to agreeing caller stores from agreeing callee stores gives agreeing caller
    stores. -/
private theorem callExitO_agree {σe σEe : RStore Expression ExecRuntime}
    {σ σE : RStore Expression Ref}
    (hσ : StoreDenotes F σe σ) (hE : StoreDenotes F σEe σE) {p : Procedure}
    {args : List (CallArg Expression)} {σ' : RStore Expression ExecRuntime}
    (h : callExitO ExecRuntime F.factory σe p args σEe = some σ') :
    ∃ σ'', callExitO Ref F σ p args σE = some σ'' ∧ StoreDenotes F σ' σ'' := by
  simp only [callExitO] at h ⊢
  split at h
  · rename_i hnd
    simp only [hnd, ↓reduceIte]
    obtain ⟨outs, houts, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨outs', houts', hoa⟩ := readValuesO_agree hE houts
    rw [houts', Option.bind_some]
    split at h
    · rename_i hst
      simp only [storedTys_agree hσ hoa hst, ↓reduceIte]
      exact updateStatesO_agree hσ hoa h
    · cases h
  · cases h

include hF in
/-- The events of a check in agreeing stores agree. -/
private theorem event_agree {σe : RStore Expression ExecRuntime} {σ : RStore Expression Ref}
    (hσ : StoreDenotes F σe σ) (ex : Expression.Expr) (k : CheckKind) (l : String)
    (md : MetaData Expression) :
    EventAgrees (ExecRuntime.event k l ex md F.factory σe) (Ref.event k l ex md F σ) := by
  have hval : ∀ b, (ExecRuntime.eval F.factory σe ex).bind (ExecRuntime.asBool F.factory) =
      some b → Ref.eval F σ ex = some (SemValue.ofBool F.model.tcInterp b) := fun b htruth => by
    obtain ⟨w, hw, hb⟩ := Option.bind_eq_some_iff.1 htruth
    obtain ⟨sv, hsv, ha⟩ := eval_agrees F hF hσ hw
    obtain ⟨m, rfl⟩ := execAsBool_eq hb
    exact denotes_boolConst ha ▸ hsv
  refine ⟨by cases k <;> rfl, by cases k <;> rfl, by cases k <;> rfl, fun h => ?_, fun h => ?_⟩
  · have hsv := hval true (beq_iff_eq.1 h)
    cases k <;> (simp only [chkEval, decide_eq_true_eq]; exact hsv)
  · have hsv := hval false h
    cases k <;> (simp only [chkEval, decide_eq_false_iff_not]
                 exact fun h' => HasBool.ttVal_ne_ffVal F (Option.some.inj (h'.symm.trans hsv)))

include hF in
/-- The assertion and assumption events of clauses in agreeing stores agree. -/
private theorem assertThenAssumeEventsR_agree {σe : RStore Expression ExecRuntime}
    {σ : RStore Expression Ref} (hσ : StoreDenotes F σe σ)
    (assertMd assumeMd : MetaData Expression → MetaData Expression)
    (checks : ListMap String (Check Expression)) :
    List.Rel₂ EventAgrees (assertThenAssumeEventsR ExecRuntime F.factory σe assertMd assumeMd checks)
      (assertThenAssumeEventsR Ref F σ assertMd assumeMd checks) := by
  refine rel₂_flatMap fun ⟨l, c⟩ _ => rel₂_append ?_ (.cons (event_agree hF hσ _ _ _ _) .nil)
  split
  · exact .cons (event_agree hF hσ _ _ _ _) .nil
  · exact .nil

include hF in
/-- The assumption events of clauses in agreeing stores agree. -/
private theorem assumeEventsR_agree {σe : RStore Expression ExecRuntime} {σ : RStore Expression Ref}
    (hσ : StoreDenotes F σe σ) (checks : ListMap String (Check Expression)) :
    List.Rel₂ EventAgrees (assumeEventsR ExecRuntime F.factory σe checks)
      (assumeEventsR Ref F σ checks) :=
  rel₂_map fun ⟨_, _⟩ _ => event_agree hF hσ _ _ _ _

end SoundPrims

/-! ## Commands on a sound factory -/

section SoundCommands

variable {F : Expression.Factory} (hF : BoundedEvalSoundAt Expression F)

/-- `require` is simulated by a `require` of a weaker condition, and returns only when its
    condition holds. -/
private theorem Sim.require_holds {b : Bool} {b' : Bool} (h : b = true → b' = true) :
    Sim (Imperative.Monadic.require ExecRuntime b) (Imperative.Monadic.require Ref b')
      (fun _ _ => b = true) := by
  refine Sim.of_stuck (fun se a se' he sr => ?_) fun se x se' he => ?_ <;> cases b
  · cases he
  · rw [h rfl]
    exact ⟨⟨⟩, sr, CanReach.of_eq rfl, rfl⟩
  · cases he; rfl
  · cases he

/-- A value choice is simulated by a value choice whose test accepts a value related by `Q` to
    each value the executable choice can return. -/
private theorem pick_sim (site : Site Expression) {ok : Expression.Expr → Bool}
    {fb : Option Expression.Expr} {ok' : Expression.Val → Bool} {fb' : Option Expression.Val}
    {Q : Expression.Expr → Expression.Val → Prop}
    (h : ∀ w, (ok w = true ∨ fb = some w) → ∃ w', Q w w' ∧ ok' w' = true) :
    Sim (pick ExecRuntime site ok fb) (pick Ref site ok' fb') Q := by
  refine Sim.of_stuck (fun se w se' he sr => ?_) fun se x se' he => ?_ <;>
    rw [pick_apply (P := Expression)] at he
  rotate_left
  · split at he
    · cases he
    · cases fb <;> cases he; rfl
  have hw : ∃ w', Q w w' ∧ ok' w' = true := by
    split at he
    · cases he
      exact h _ (.inl (by assumption))
    · cases fb with
      | none => cases he
      | some w₀ => cases he; exact h _ (.inr rfl)
  obtain ⟨w', hw', hok⟩ := hw
  exact ⟨w', _, pick_reach sr site ok' fb' w' hok, hw'⟩

/-- A value the executable havoc of a variable holding `p` can choose denotes a reference value
    of the stored type of the value `p` denotes. -/
private theorem havocPick_agree {p w : Expression.Expr} {p' : Expression.Val}
    (hp : InterpLang.Denotes F p p')
    (hw : ExecRuntime.storedTy F.factory p w = true ∨
      (if ExecRuntime.storedTy F.factory p p = true then some p else none) = some w) :
    ∃ w', InterpLang.Denotes F w w' ∧ Ref.storedTy F p' w' = true := by
  have hst : ExecRuntime.storedTy F.factory p w = true := by
    rcases hw with hw | hw
    · exact hw
    · split at hw
      · cases hw; assumption
      · cases hw
  exact storedTy_agree hst hp

include hF in
/-- Reading a Boolean condition in agreeing environments gives the same Boolean. -/
private theorem evalBool_sim {ρe : REnv Expression ExecRuntime} {ρ : REnv Expression Ref}
    (hρ : REnvAgrees F ρe ρ) {e : Expression.Expr} :
    Sim (evalBool ExecRuntime ρe e) (evalBool Ref ρ e) (fun b b' => b.down = b'.down) := by
  obtain ⟨hfe, hf, hσ⟩ := hρ
  refine Sim.of_stuck (fun se b se' hb sr => ?_) fun se x se' hb => ?_ <;>
    unfold Imperative.Monadic.evalBool at hb
  rotate_left
  · cases hw : ExecRuntime.eval ρe.factory ρe.store e with
    | none => rw [hw] at hb; cases hb; rfl
    | some w =>
      rw [hw] at hb
      cases hc : ExecRuntime.asBool ρe.factory w <;> simp only [hc] at hb <;> cases hb
      rfl
  cases hw : ExecRuntime.eval ρe.factory ρe.store e with
  | none => rw [hw] at hb; cases hb
  | some w =>
    rw [hw] at hb
    cases hc : ExecRuntime.asBool ρe.factory w with
    | none => simp only [hc] at hb; cases hb
    | some c =>
      simp only [hc] at hb
      cases hb
      rw [hfe] at hw hc
      obtain ⟨w', hw', ha⟩ := eval_agrees F hF hσ hw
      have hc' := asBool_agree hc ha
      refine ⟨⟨c⟩, sr, CanReach.of_eq ?_, rfl⟩
      unfold Imperative.Monadic.evalBool
      have hf' : ρ.factory = F := hf
      rw [hf', show Ref.eval F ρ.store e = some w' from hw']
      simp only [show Ref.asBool F w' = some c from hc']
      rfl

include hF in
/-- A base command run in agreeing environments is simulated with agreeing final stores and
    agreeing events. -/
private theorem baseStep_sim (scope : String) (c : Cmd Expression)
    {ρe : REnv Expression ExecRuntime} {ρ : REnv Expression Ref} (hρ : REnvAgrees F ρe ρ) :
    Sim (baseStep ExecRuntime scope c ρe) (baseStep Ref scope c ρ)
      (fun r r' => StoreDenotes F r.1 r'.1 ∧ List.Rel₂ EventAgrees r.2 r'.2) := by
  obtain ⟨σe, fe⟩ := ρe
  obtain ⟨σ, f⟩ := ρ
  obtain ⟨hfe, hf, hσ⟩ := hρ
  dsimp only [REnv.toEnv] at hfe hf hσ
  subst hfe hf
  cases c with
  | init x ty e md =>
    cases e with
    | det e =>
      unfold Imperative.Monadic.baseStep
      refine Sim.bind (Sim.ofOption (Q := InterpLang.Denotes (P := Expression) f) fun w hw =>
        eval_agrees f hF hσ hw) (Local.ofOption _) fun w w' hw => ?_
      refine Sim.bind (Sim.require_holds fun h => ?_) (Local.require _) fun _ _ _ =>
        Sim.pure ⟨hσ.update hw x, .nil⟩
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨hσ.isNone x ▸ h.1, ofTy_agree' h.2 hw⟩
    | nondet =>
      unfold Imperative.Monadic.baseStep
      refine Sim.bind (Sim.require fun h => hσ.isNone x ▸ h) (Local.require _) fun _ _ _ => ?_
      refine Sim.bind (pick_sim (Q := InterpLang.Denotes (P := Expression) f) _ fun w hw => ?_)
        (Local.pick _ _ _) fun w w' hw => Sim.pure ⟨hσ.update hw x, .nil⟩
      rcases hw with hw | hw
      · exact ofTy_agree hw
      · exact inhabitant_agree hw
  | set x e md =>
    cases e with
    | det e =>
      unfold Imperative.Monadic.baseStep
      refine Sim.bind (Sim.ofOption (Q := InterpLang.Denotes (P := Expression) f) fun w hw =>
        eval_agrees f hF hσ hw) (Local.ofOption _) fun w w' hw => ?_
      refine Sim.bind (Sim.ofOption (Q := InterpLang.Denotes (P := Expression) f) fun p hp =>
        hσ.some hp) (Local.ofOption _) fun p p' hp => ?_
      exact Sim.bind (Sim.require_holds fun h => storedTy_agree' h hp hw) (Local.require _)
        fun _ _ _ => Sim.pure ⟨hσ.update hw x, .nil⟩
    | nondet =>
      unfold Imperative.Monadic.baseStep
      refine Sim.bind (Sim.ofOption (Q := InterpLang.Denotes (P := Expression) f) fun p hp =>
        hσ.some hp) (Local.ofOption _) fun p p' hp => ?_
      exact Sim.bind (pick_sim (Q := InterpLang.Denotes (P := Expression) f) _ fun w hw =>
        havocPick_agree hp hw) (Local.pick _ _ _) fun w w' hw => Sim.pure ⟨hσ.update hw x, .nil⟩
  | assert l e md =>
    exact Sim.pure ⟨hσ, .cons (event_agree hF hσ _ _ _ _) (.cons (event_agree hF hσ _ _ _ _) .nil)⟩
  | check l e md => exact Sim.pure ⟨hσ, .cons (event_agree hF hσ _ _ _ _) .nil⟩
  | assume l e md => exact Sim.pure ⟨hσ, .cons (event_agree hF hσ _ _ _ _) .nil⟩
  | cover l e md => exact Sim.pure ⟨hσ, .cons (event_agree hF hσ _ _ _ _) .nil⟩

/-- An executable havoc of the slots `xs` to some values, from a store denoting a reference
    store, has a reference havoc of `xs` to some values with an agreeing result. -/
private theorem havocWith_agree {xs : List CoreIdent} :
    ∀ {σe : RStore Expression ExecRuntime} {σ : RStore Expression Ref} {ws : List Expression.Expr}
      {σOe : RStore Expression ExecRuntime}, StoreDenotes F σe σ →
      havocWith ExecRuntime F.factory σe xs ws = some σOe →
      ∃ ws' σO, havocWith Ref F σ xs ws' = some σO ∧ StoreDenotes F σOe σO := by
  induction xs with
  | nil =>
    intro σe σ ws σOe h hw
    cases ws with
    | nil => cases hw; exact ⟨[], σ, rfl, h⟩
    | cons => cases hw
  | cons x xs ih =>
    intro σe σ ws σOe hσ hw
    cases ws with
    | nil => cases hw
    | cons w ws =>
      simp only [havocWith] at hw
      split at hw
      · rename_i p hx
        split at hw
        · rename_i hst
          obtain ⟨p', hp', hpa⟩ := hσ.some hx
          obtain ⟨w', hwa, hok⟩ := storedTy_agree hst hpa
          obtain ⟨ws', σO, h1, h2⟩ := ih (hσ.update hwa x) hw
          refine ⟨w' :: ws', σO, ?_, h2⟩
          simp only [havocWith, hp', hok, ↓reduceIte]
          exact h1
        · cases hw
      · cases hw

/-- The executable stores of a call run as its callee's contract from agreeing stores, for some
    values, have agreeing reference stores for some values. -/
private theorem opaqueStores_agree {σe σAOe : RStore Expression ExecRuntime}
    {σ σAO : RStore Expression Ref} (hσ : StoreDenotes F σe σ) (hA : StoreDenotes F σAOe σAO)
    {p : Procedure} {args : List (CallArg Expression)} {ws : List Expression.Expr}
    {r : RStore Expression ExecRuntime × RStore Expression ExecRuntime}
    (h : opaqueStores ExecRuntime F.factory σe p args σAOe ws = some r) :
    ∃ ws' r', opaqueStores Ref F σ p args σAO ws' = some r' ∧ StoreDenotes F r.1 r'.1 ∧
      StoreDenotes F r.2 r'.2 := by
  simp only [opaqueStores, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨σOe, hh, σe', hx, rfl⟩ := h
  obtain ⟨ws', σO, hh', hO⟩ := havocWith_agree hA hh
  obtain ⟨σ', hx', h'⟩ := callExitO_agree hσ hO hx
  refine ⟨ws', (σO, σ'), ?_, hO, h'⟩
  simp only [opaqueStores, hh', Option.bind_some, hx', Option.map_some]

/-- The havoc and write-back of a call run as its callee's contract from agreeing stores is
    simulated with agreeing stores. -/
private theorem opaqueCall_sim (scope : String) (call : Command)
    {σe σAOe : RStore Expression ExecRuntime} {σ σAO : RStore Expression Ref}
    (hσ : StoreDenotes F σe σ) (hA : StoreDenotes F σAOe σAO)
    (p : Procedure) (args : List (CallArg Expression)) :
    Sim (opaqueCall ExecRuntime scope call F.factory σe p args σAOe)
      (opaqueCall Ref scope call F σ p args σAO)
      (fun r r' => StoreDenotes F r.1 r'.1 ∧ StoreDenotes F r.2 r'.2) := by
  unfold Imperative.Monadic.opaqueCall
  refine Sim.bind (Q := fun ws ws' => ∀ r,
      (opaqueStores ExecRuntime F.factory σe p args σAOe ws).or ((readValuesO ExecRuntime F.factory
        σAOe (ProcedureHeader.outputParams (P := Expression) p.header)).bind
          (opaqueStores ExecRuntime F.factory σe p args σAOe)) = some r →
      ∃ r', opaqueStores Ref F σ p args σAO ws' = some r' ∧ StoreDenotes F r.1 r'.1 ∧
        StoreDenotes F r.2 r'.2) ?_ (Local.havocCandidates _ _ _) fun ws ws' hq => ?_
  · refine Sim.of_stuck (fun se ws se' he sr => ?_) fun se x se' he => ?_
    · by_cases hv : ∃ r, (opaqueStores ExecRuntime F.factory σe p args σAOe ws).or
          ((readValuesO ExecRuntime F.factory σAOe
            (ProcedureHeader.outputParams (P := Expression) p.header)).bind
              (opaqueStores ExecRuntime F.factory σe p args σAOe)) = some r
      · obtain ⟨r, hr⟩ := hv
        obtain ⟨vs, hvs⟩ : ∃ vs, opaqueStores ExecRuntime F.factory σe p args σAOe vs = some r := by
          rcases Option.or_eq_some_iff.1 hr with h | ⟨-, h⟩
          · exact ⟨ws, h⟩
          · obtain ⟨vs, -, h⟩ := Option.bind_eq_some_iff.1 h
            exact ⟨vs, h⟩
        obtain ⟨ws', r', hr', ha⟩ := opaqueStores_agree hσ hA hvs
        obtain ⟨σO, hh, -⟩ := Option.bind_eq_some_iff.1 hr'
        obtain ⟨sr', hc, -⟩ := havocCandidates_reach scope call (havocWith_length hh) sr
        exact ⟨ws', sr', hc, fun r₂ hr₂ => (Option.some.inj (hr.symm.trans hr₂)) ▸ ⟨r', hr', ha⟩⟩
      · obtain ⟨ws', sr', hc, -, -⟩ := havocCandidates_ok Ref scope call
          (ProcedureHeader.outputParams (P := Expression) p.header) sr
        exact ⟨ws', sr', CanReach.of_eq hc, fun r hr => absurd ⟨r, hr⟩ hv⟩
    · obtain ⟨ws, se'', hc, -⟩ := havocCandidates_ok ExecRuntime scope call
        (ProcedureHeader.outputParams (P := Expression) p.header) se
      rw [hc] at he
      cases he
  · cases hw : (opaqueStores ExecRuntime F.factory σe p args σAOe ws).or
        ((readValuesO ExecRuntime F.factory σAOe
          (ProcedureHeader.outputParams (P := Expression) p.header)).bind
            (opaqueStores ExecRuntime F.factory σe p args σAOe)) with
    | some r =>
      obtain ⟨r', hr', ha⟩ := hq r hw
      simp only [hr', Option.some_or]
      exact Sim.pure ha
    | none => exact Sim.of_stuck (fun _ _ _ he => nomatch he) fun _ _ _ he => by cases he; rfl

/-- Command results agree: finished commands with agreeing stores and agreeing events, or the
    same call in agreeing environments. -/
@[expose] def CmdStepAgrees (F : Expression.Factory) :
    CmdStep Expression ExecRuntime → CmdStep Expression Ref → Prop
  | .done σe evs, .done σ evs' => StoreDenotes F σe σ ∧ List.Rel₂ EventAgrees evs evs'
  | .call n tyArgs args md ρe, .call n' tyArgs' args' md' ρ =>
    n = n' ∧ tyArgs = tyArgs' ∧ args = args' ∧ md = md' ∧ REnvAgrees F ρe ρ
  | _, _ => False

include hF in
/-- A command run in agreeing environments is simulated with agreeing results. -/
private theorem cmdStep_sim (π : String → Option Procedure) (mode : CallMode) (scope : String)
    (c : Command) {ρe : REnv Expression ExecRuntime} {ρ : REnv Expression Ref}
    (hρ : REnvAgrees F ρe ρ) :
    Sim (cmdStep ExecRuntime π mode scope c ρe) (cmdStep Ref π mode scope c ρ)
      (CmdStepAgrees F) := by
  cases c with
  | cmd c =>
    unfold Imperative.Monadic.cmdStep
    exact Sim.bind (baseStep_sim hF scope c hρ) (Local.baseStep _ _ _) fun r r' hr =>
      Sim.pure (by obtain ⟨σe', evs⟩ := r; obtain ⟨σ', evs'⟩ := r'; exact hr)
  | call n tyArgs args md =>
    have hcc : ∀ p : Procedure, Sim (contractCall ExecRuntime scope n tyArgs args md ρe p)
        (contractCall Ref scope n tyArgs args md ρ p) (CmdStepAgrees F) := by
      intro p
      obtain ⟨hfe, hf, hσ⟩ := hρ
      have hf' : ρ.factory = F := hf
      unfold contractCall
      rw [hfe, hf', callEntry_eq, callEntry_eq]
      refine Sim.bind (Sim.ofOption (Q := StoreDenotes F) fun σA hA =>
        callEntryO_agree hF hσ hA) (Local.ofOption _) fun σA σA' hA => ?_
      refine Sim.bind (opaqueCall_sim _ _ hσ hA p args) (Local.opaqueCall _ _ _ _ _ _ _)
        fun r r' hr => ?_
      exact Sim.pure ⟨hr.2, rel₂_append (assertThenAssumeEventsR_agree hF hA _ _ _)
        (assumeEventsR_agree hF hr.1 _)⟩
    cases mode with
    | body =>
      unfold Imperative.Monadic.cmdStep
      dsimp only
      cases hπ : Calls.typeInstantiatedCallee π n tyArgs with
      | none => exact Sim.pure ⟨rfl, rfl, rfl, rfl, hρ⟩
      | some p =>
        dsimp only
        cases ho : p.body.isOpaque with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Sim.pure ⟨rfl, rfl, rfl, rfl, hρ⟩
        | true =>
          simp only [↓reduceIte]
          exact hcc p
    | contract =>
      unfold Imperative.Monadic.cmdStep
      dsimp only
      cases hπ : Calls.typeInstantiatedCallee π n tyArgs with
      | none => exact Sim.stuck
      | some p => exact hcc p

end SoundCommands

/-! ## Configurations and the machine -/

section Configs

variable {F : Expression.Factory} (hF : BoundedEvalSoundAt Expression F)

/-- Structured configurations agree: the same shape and statements, agreeing environments, and
    agreeing parent stores. -/
inductive MConfigAgrees (F : Expression.Factory) :
    MConfig Expression ExecRuntime Command → MConfig Expression Ref Command → Prop where
  | stmt {s : Statement} {ρe ρ} : REnvAgrees F ρe ρ → MConfigAgrees F (.stmt s ρe) (.stmt s ρ)
  | stmts {ss : List Statement} {ρe ρ} : REnvAgrees F ρe ρ →
      MConfigAgrees F (.stmts ss ρe) (.stmts ss ρ)
  | terminal {ρe ρ} : REnvAgrees F ρe ρ → MConfigAgrees F (.terminal ρe) (.terminal ρ)
  | exiting {l : String} {ρe ρ} : REnvAgrees F ρe ρ →
      MConfigAgrees F (.exiting l ρe) (.exiting l ρ)
  | block {l : Option String} {σe σ c c'} : StoreDenotes F σe σ → MConfigAgrees F c c' →
      MConfigAgrees F (.block l σe c) (.block l σ c')
  | seq {c c'} {ss : List Statement} : MConfigAgrees F c c' →
      MConfigAgrees F (.seq c ss) (.seq c' ss)

/-- Step results agree: the next configurations agree under `RC` and the events agree, or the
    same call is made in agreeing environments. -/
@[expose] def CfgStepAgrees (F : Expression.Factory) {C : Type} {D : Type 1}
    (RC : C → D → Prop) : CfgStep Expression ExecRuntime C → CfgStep Expression Ref D → Prop
  | .next c evs, .next c' evs' => RC c c' ∧ List.Rel₂ EventAgrees evs evs'
  | .call n tyArgs args md ρe, .call n' tyArgs' args' md' ρ =>
    n = n' ∧ tyArgs = tyArgs' ∧ args = args' ∧ md = md' ∧ REnvAgrees F ρe ρ
  | _, _ => False

/-- Mapping agreeing step results along functions that preserve agreement keeps them
    agreeing. -/
private theorem CfgStepAgrees.map {C C' : Type} {D D' : Type 1} {RC : C → D → Prop}
    {RC' : C' → D' → Prop} {g : C → C'} {g' : D → D'} (hg : ∀ c d, RC c d → RC' (g c) (g' d))
    {r : CfgStep Expression ExecRuntime C} {r' : CfgStep Expression Ref D}
    (h : CfgStepAgrees F RC r r') :
    CfgStepAgrees F RC' (CfgStep.map ExecRuntime g r) (CfgStep.map Ref g' r') := by
  cases r <;> cases r' <;> simp only [CfgStepAgrees, CfgStep.map] at h ⊢
  · exact ⟨hg _ _ h.1, h.2⟩
  · exact h

/-- Agreeing environments, updated with agreeing stores, agree. -/
private theorem REnvAgrees.withStore {ρe : REnv Expression ExecRuntime} {ρ : REnv Expression Ref}
    (h : REnvAgrees F ρe ρ) {σe : RStore Expression ExecRuntime} {σ : RStore Expression Ref}
    (hσ : StoreDenotes F σe σ) : REnvAgrees F { ρe with store := σe } { ρ with store := σ } :=
  ⟨h.1, h.2.1, hσ⟩

/-- Ending a block whose inner environments agree gives agreeing environments. -/
private theorem REnvAgrees.project {ρe : REnv Expression ExecRuntime} {ρ : REnv Expression Ref}
    (h : REnvAgrees F ρe ρ) {σe : RStore Expression ExecRuntime} {σ : RStore Expression Ref}
    (hσ : StoreDenotes F σe σ) :
    REnvAgrees F { ρe with store := σe.project ρe.store } { ρ with store := σ.project ρ.store } :=
  h.withStore (hσ.project h.2.2)

include hF in
/-- A structured step from agreeing configurations is simulated with agreeing results. -/
private theorem mconfig_step_sim (π : String → Option Procedure) (mode : CallMode)
    (scope : String) {c : MConfig Expression ExecRuntime Command}
    {c' : MConfig Expression Ref Command} (h : MConfigAgrees F c c') :
    Sim (MConfig.step ExecRuntime π mode scope c) (MConfig.step Ref π mode scope c')
      (CfgStepAgrees F (MConfigAgrees F)) := by
  induction h with
  | @stmt s ρe ρ hρ =>
    cases s with
    | cmd c =>
      refine Sim.map (cmdStep_sim hF π mode scope c hρ) fun r r' hr => ?_
      cases r <;> cases r' <;> simp only [CmdStepAgrees] at hr <;>
        simp only [CmdStep.toCfg, CfgStepAgrees]
      · exact ⟨.terminal (hρ.withStore hr.1), hr.2⟩
      · exact hr
    | block l ss md => exact Sim.pure ⟨.block hρ.2.2 (.stmts hρ), .nil⟩
    | ite g tss ess md =>
      cases g with
      | det e =>
        refine Sim.bind (evalBool_sim hF hρ) (Local.evalBool _ _) fun b b' hb => Sim.pure ?_
        simp only [CfgStepAgrees]
        rw [← hb]
        exact ⟨.block hρ.2.2 (.stmts hρ), .nil⟩
      | nondet =>
        refine Sim.bind (pickBranch_sim _) (Local.pickBranch _) fun b b' hb => Sim.pure ?_
        simp only [CfgStepAgrees]
        rw [← hb]
        exact ⟨.block hρ.2.2 (.stmts hρ), .nil⟩
    | loop g m inv body md =>
      cases g with
      | det e =>
        refine Sim.bind (evalBool_sim hF hρ) (Local.evalBool _ _) fun b b' hb => Sim.pure ?_
        refine ⟨?_, .nil⟩
        rw [← hb]
        split
        · exact .seq (.block hρ.2.2 (.stmts hρ))
        · exact .terminal hρ
      | nondet =>
        refine Sim.bind (pickBranch_sim _) (Local.pickBranch _) fun b b' hb => Sim.pure ?_
        refine ⟨?_, .nil⟩
        rw [← hb]
        split
        · exact .seq (.block hρ.2.2 (.stmts hρ))
        · exact .terminal hρ
    | exit => exact Sim.pure ⟨.exiting hρ, .nil⟩
  | @stmts ss ρe ρ hρ =>
    cases ss with
    | nil => exact Sim.pure ⟨.terminal hρ, .nil⟩
    | cons s ss => exact Sim.pure ⟨.seq (.stmt hρ), .nil⟩
  | terminal => exact Sim.stuck
  | exiting => exact Sim.stuck
  | @block l σe σ c c' hσ hc ih =>
    cases hc with
    | terminal hρ => exact Sim.pure ⟨.terminal (hρ.project hσ), .nil⟩
    | @exiting l' ρe ρ hρ =>
      refine Sim.pure ⟨?_, .nil⟩
      split
      · exact .terminal (hρ.project hσ)
      · exact .exiting (hρ.project hσ)
    | _ =>
      rw [MConfig.step_block ExecRuntime _ _ _ _ _ _ ⟨(by intro _ h; cases h),
          (by intro _ _ h; cases h)⟩,
        MConfig.step_block Ref _ _ _ _ _ _ ⟨(by intro _ h; cases h), (by intro _ _ h; cases h)⟩]
      exact Sim.map ih fun r r' hr => CfgStepAgrees.map (fun _ _ hcd => .block hσ hcd) hr
  | @seq c c' ss hc ih =>
    cases hc with
    | terminal hρ => exact Sim.pure ⟨.stmts hρ, .nil⟩
    | exiting hρ => exact Sim.pure ⟨.exiting hρ, .nil⟩
    | _ =>
      rw [MConfig.step_seq ExecRuntime _ _ _ _ _ ⟨(by intro _ h; cases h),
          (by intro _ _ h; cases h)⟩,
        MConfig.step_seq Ref _ _ _ _ _ ⟨(by intro _ h; cases h), (by intro _ _ h; cases h)⟩]
      exact Sim.map ih fun r r' hr => CfgStepAgrees.map (fun _ _ hcd => .seq hcd) hr

/-- CFG configurations agree: the same graph, label, commands and transfer, with agreeing
    environments. -/
inductive MCFGAgrees (F : Expression.Factory) :
    MCFGConfig Expression ExecRuntime Command → MCFGConfig Expression Ref Command → Prop where
  | atBlock {g : Imperative.DetCFG Expression Command} {t : String} {ρe ρ} :
      REnvAgrees F ρe ρ → MCFGAgrees F (.atBlock g t ρe) (.atBlock g t ρ)
  | inBlock {g : Imperative.DetCFG Expression Command} {t : String} {cs : List Command}
      {tr : TransferCmd String Expression} {ρe ρ} :
      REnvAgrees F ρe ρ → MCFGAgrees F (.inBlock g t cs tr ρe) (.inBlock g t cs tr ρ)
  | terminal {ρe ρ} : REnvAgrees F ρe ρ → MCFGAgrees F (.terminal ρe) (.terminal ρ)

include hF in
/-- A CFG step from agreeing configurations is simulated with agreeing results. -/
private theorem mcfg_step_sim (π : String → Option Procedure) (mode : CallMode)
    (scope : String) {c : MCFGConfig Expression ExecRuntime Command}
    {c' : MCFGConfig Expression Ref Command} (h : MCFGAgrees F c c') :
    Sim (MCFGConfig.step ExecRuntime π mode scope c) (MCFGConfig.step Ref π mode scope c')
      (CfgStepAgrees F (MCFGAgrees F)) := by
  cases h with
  | @atBlock g t ρe ρ hρ =>
    unfold MCFGConfig.step
    dsimp only
    cases g.blocks.lookup t with
    | none => exact Sim.stuck
    | some b => exact Sim.pure ⟨.inBlock hρ, .nil⟩
  | @inBlock g t cs tr ρe ρ hρ =>
    cases cs with
    | cons c cs =>
      refine Sim.map (cmdStep_sim hF π mode scope c hρ) fun r r' hr => ?_
      cases r <;> cases r' <;> simp only [CmdStepAgrees] at hr <;>
        simp only [CmdStep.toCfg, CfgStepAgrees]
      · exact ⟨.inBlock (hρ.withStore hr.1), hr.2⟩
      · exact hr
    | nil =>
      cases tr with
      | condGoto e lt lf md =>
        refine Sim.bind (evalBool_sim hF hρ) (Local.evalBool _ _) fun b b' hb => Sim.pure ?_
        simp only [CfgStepAgrees]
        rw [← hb]
        exact ⟨.atBlock hρ, .nil⟩
      | nondetGoto lt lf md =>
        refine Sim.bind (pickBranch_sim _) (Local.pickBranch _) fun b b' hb => Sim.pure ?_
        simp only [CfgStepAgrees]
        rw [← hb]
        exact ⟨.atBlock hρ, .nil⟩
      | finish md => exact Sim.pure ⟨.terminal hρ, .nil⟩
  | terminal => exact Sim.stuck

/-- Configurations of either kind agree. -/
inductive MAnyAgrees (F : Expression.Factory) :
    MAnyConfig Expression ExecRuntime Command → MAnyConfig Expression Ref Command → Prop where
  | stmt {c c'} : MConfigAgrees F c c' → MAnyAgrees F (.stmt c) (.stmt c')
  | cfg {c c'} : MCFGAgrees F c c' → MAnyAgrees F (.cfg c) (.cfg c')

include hF in
/-- A step of either kind from agreeing configurations is simulated with agreeing results. -/
private theorem many_step_sim (π : String → Option Procedure) (mode : CallMode)
    (scope : String) {c : MAnyConfig Expression ExecRuntime Command}
    {c' : MAnyConfig Expression Ref Command} (h : MAnyAgrees F c c') :
    Sim (MAnyConfig.step ExecRuntime π mode scope c) (MAnyConfig.step Ref π mode scope c')
      (CfgStepAgrees F (MAnyAgrees F)) := by
  cases h with
  | stmt h =>
    exact Sim.map (mconfig_step_sim hF π mode scope h) fun r r' hr =>
      CfgStepAgrees.map (fun _ _ => .stmt) hr
  | cfg h =>
    exact Sim.map (mcfg_step_sim hF π mode scope h) fun r r' hr =>
      CfgStepAgrees.map (fun _ _ => .cfg) hr

end Configs

section TheMachine

variable {F : Expression.Factory} (hF : BoundedEvalSoundAt Expression F)

/-- The active command of agreeing configurations is the same command, in agreeing
    environments. -/
private theorem MConfigAgrees.active {c : MConfig Expression ExecRuntime Command}
    {c' : MConfig Expression Ref Command} (h : MConfigAgrees F c c') {cmd : Command}
    {ρe : REnv Expression ExecRuntime} (ha : c.active = some (cmd, ρe)) :
    ∃ ρ, c'.active = some (cmd, ρ) ∧ REnvAgrees F ρe ρ := by
  induction h with
  | @stmt s ρe' ρ' hρ =>
    cases s with
    | cmd c => cases ha; exact ⟨ρ', rfl, hρ⟩
    | _ => cases ha
  | block _ _ ih => exact ih ha
  | seq _ ih => exact ih ha
  | _ => cases ha

/-- The active command of agreeing configurations of either kind is the same command, in
    agreeing environments. -/
private theorem MAnyAgrees.active {c : MAnyConfig Expression ExecRuntime Command}
    {c' : MAnyConfig Expression Ref Command} (h : MAnyAgrees F c c') {cmd : Command}
    {ρe : REnv Expression ExecRuntime} (ha : c.active = some (cmd, ρe)) :
    ∃ ρ, c'.active = some (cmd, ρ) ∧ REnvAgrees F ρe ρ := by
  cases h with
  | stmt h => exact h.active ha
  | cfg h =>
    cases h with
    | @inBlock g t cs tr ρe' ρ' hρ =>
      cases cs with
      | nil => cases ha
      | cons c cs => cases ha; exact ⟨ρ', rfl, hρ⟩
    | _ => cases ha

/-- Completing the active command of agreeing configurations in agreeing environments keeps
    them agreeing. -/
private theorem MConfigAgrees.plug {c : MConfig Expression ExecRuntime Command}
    {c' : MConfig Expression Ref Command} (h : MConfigAgrees F c c')
    {ρe : REnv Expression ExecRuntime} {ρ : REnv Expression Ref} (hρ : REnvAgrees F ρe ρ) :
    MConfigAgrees F (c.plug ρe) (c'.plug ρ) := by
  induction h with
  | @stmt s ρe' ρ' hρ' =>
    cases s with
    | cmd c => exact .terminal hρ
    | _ => exact .stmt hρ'
  | stmts h1 => exact .stmts h1
  | terminal h1 => exact .terminal h1
  | exiting h1 => exact .exiting h1
  | block h1 _ ih => exact .block h1 ih
  | seq _ ih => exact .seq ih

/-- Completing the active command of agreeing configurations of either kind in agreeing
    environments keeps them agreeing. -/
private theorem MAnyAgrees.plug {c : MAnyConfig Expression ExecRuntime Command}
    {c' : MAnyConfig Expression Ref Command} (h : MAnyAgrees F c c')
    {ρe : REnv Expression ExecRuntime} {ρ : REnv Expression Ref} (hρ : REnvAgrees F ρe ρ) :
    MAnyAgrees F (c.plug ρe) (c'.plug ρ) := by
  cases h with
  | stmt h => exact .stmt (h.plug hρ)
  | cfg h =>
    cases h with
    | @inBlock g t cs tr ρe' ρ' hρ' =>
      cases cs with
      | nil => exact .cfg (.inBlock hρ')
      | cons c cs => exact .cfg (.inBlock hρ)
    | atBlock hρ' => exact .cfg (.atBlock hρ')
    | terminal hρ' => exact .cfg (.terminal hρ')

/-- Call frames agree: agreeing callers with the same scope, the same procedure and the same
    arguments, agreeing entry stores and agreeing pending events. -/
@[expose] def FrameAgrees (F : Expression.Factory)
    (fr : Frame Expression ExecRuntime Procedure.Header)
    (fr' : Frame Expression Ref Procedure.Header) : Prop :=
  MAnyAgrees F fr.caller fr'.caller ∧ fr.callerScope = fr'.callerScope ∧
    fr.proc = fr'.proc ∧ fr.callArgs = fr'.callArgs ∧ StoreDenotes F fr.entry fr'.entry ∧
    List.Rel₂ EventAgrees fr.pending fr'.pending

/-- Machines agree: agreeing frames, the same scope and agreeing active configurations. -/
@[expose] def MachineAgrees (F : Expression.Factory)
    (m : Machine Expression ExecRuntime Procedure.Header)
    (m' : Machine Expression Ref Procedure.Header) : Prop :=
  List.Rel₂ (FrameAgrees F) m.frames m'.frames ∧ m.scope = m'.scope ∧ MAnyAgrees F m.cur m'.cur

/-- Machine step results agree: agreeing machines, or agreeing outcomes. -/
@[expose] def StepResAgrees (F : Expression.Factory) :
    Machine Expression ExecRuntime Procedure.Header ⊕ Outcome Expression ExecRuntime →
      Machine Expression Ref Procedure.Header ⊕ Outcome Expression Ref → Prop
  | .inl m, .inl m' => MachineAgrees F m m'
  | .inr o, .inr o' => OutcomeAgrees F o o'
  | _, _ => False

/-- Delivering agreeing events to agreeing machines is simulated with agreeing machines. -/
private theorem deliver_sim {m : Machine Expression ExecRuntime Procedure.Header}
    {m' : Machine Expression Ref Procedure.Header} (hm : MachineAgrees F m m')
    {evs : List ExecEvent} {evs' : List (Imperative.Event Expression)}
    (he : List.Rel₂ EventAgrees evs evs') :
    Sim (deliver ExecRuntime chk evs m) (deliver Ref chkEval evs' m') (MachineAgrees F) := by
  obtain ⟨frs, sc, cur⟩ := m
  obtain ⟨frs', sc', cur'⟩ := m'
  obtain ⟨hfr, hsc, hcur⟩ := hm
  unfold Imperative.Monadic.deliver
  dsimp only at hfr hsc hcur ⊢
  cases hfr with
  | nil =>
    exact Sim.bind (commit_sim he) (Local.commit _ _) fun _ _ _ => Sim.pure ⟨.nil, hsc, hcur⟩
  | cons hfr hrest =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hfr
    exact Sim.pure ⟨.cons ⟨h1, h2, h3, h4, h5, rel₂_append h6 he⟩ hrest, hsc, hcur⟩

include hF in
/-- Returning from agreeing frames with agreeing callee stores is simulated with agreeing
    results. -/
private theorem pop_sim {fr : Frame Expression ExecRuntime Procedure.Header}
    {fr' : Frame Expression Ref Procedure.Header} (hfr : FrameAgrees F fr fr')
    {rest : List (Frame Expression ExecRuntime Procedure.Header)}
    {rest' : List (Frame Expression Ref Procedure.Header)}
    (hrest : List.Rel₂ (FrameAgrees F) rest rest')
    {σE : RStore Expression ExecRuntime} {σE' : RStore Expression Ref}
    (hE : StoreDenotes F σE σE') :
    Sim (Machine.pop ExecRuntime chk fr rest σE) (Machine.pop Ref chkEval fr' rest' σE')
      (StepResAgrees F) := by
  obtain ⟨hcaller, hsc, hproc, hargs, -, hpend⟩ := hfr
  unfold Machine.pop
  refine Sim.bind (Q := fun p p' => p.1 = p'.1 ∧ REnvAgrees F p.2 p'.2)
    (Sim.ofOption fun p hp => ?_) (Local.ofOption _) fun p p' hpp => ?_
  · obtain ⟨cmd, ρc⟩ := p
    obtain ⟨ρ, hρ, hρa⟩ := hcaller.active hp
    exact ⟨(cmd, ρ), hρ, rfl, hρa⟩
  obtain ⟨cmd, ρc⟩ := p
  obtain ⟨cmd', ρc'⟩ := p'
  obtain ⟨rfl, hρc⟩ := hpp
  dsimp only
  have hf' : ρc'.factory = F := hρc.2.1
  rw [callExit_eq, callExit_eq, hρc.1, hf', ← hproc, ← hargs]
  refine Sim.bind (Sim.ofOption (Q := StoreDenotes F) fun σ₁ h₁ =>
    callExitO_agree hρc.2.2 hE h₁) (Local.ofOption _) fun σ₁ σ₁' h₁ => ?_
  refine Sim.map (Q := MachineAgrees F)
    (deliver_sim ⟨hrest, hsc, hcaller.plug ⟨rfl, rfl, h₁⟩⟩
      (rel₂_append hpend (assertThenAssumeEventsR_agree hF hE id (·.setCallSiteFileRange (callMd cmd)) _))) fun _ _ h => h

include hF in
/-- Advancing agreeing machines is simulated with agreeing results. -/
private theorem advance_sim (π : String → Option Procedure) (mode : CallMode)
    {m : Machine Expression ExecRuntime Procedure.Header}
    {m' : Machine Expression Ref Procedure.Header} (hm : MachineAgrees F m m') :
    Sim (Machine.advance ExecRuntime π mode chk m) (Machine.advance Ref π mode chkEval m')
      (StepResAgrees F) := by
  obtain ⟨frs, sc, cur⟩ := m
  obtain ⟨frs', sc', cur'⟩ := m'
  obtain ⟨hfr, hsc, hcur⟩ := hm
  dsimp only at hfr hsc hcur
  subst hsc
  unfold Machine.advance
  refine Sim.bind (many_step_sim hF π mode sc hcur) (Local.manyStep _ _ _ _)
    fun r r' hr => ?_
  cases r with
  | next c evs =>
    cases r' with
    | next c' evs' =>
      exact Sim.map (Q := MachineAgrees F) (deliver_sim ⟨hfr, rfl, hr.1⟩ hr.2)
        fun _ _ h => h
    | call => exact hr.elim
  | call n tyArgs args md ρe =>
    cases r' with
    | next => exact hr.elim
    | call n' tyArgs' args' md' ρ =>
      obtain ⟨rfl, rfl, rfl, rfl, hfe, hf, hσ⟩ := hr
      dsimp only [Machine.afterStep, Machine.push]
      cases hπ : Calls.typeInstantiatedCallee π n tyArgs with
      | none => exact Sim.stuck
      | some p =>
        have hf' : ρ.factory = F := hf
        dsimp only
        rw [callEntry_eq, callEntry_eq, hfe, hf']
        refine Sim.bind (Sim.ofOption (Q := StoreDenotes F) fun σA hA =>
          callEntryO_agree hF hσ hA) (Local.ofOption _)
          fun σA σA' hA => Sim.pure ?_
        refine ⟨.cons ⟨hcur, rfl, rfl, rfl, hA,
          assertThenAssumeEventsR_agree hF hA (·.setCallSiteFileRange md) id _⟩ hfr, rfl, ?_⟩
        dsimp only
        cases p.body with
        | structured ss => exact .stmt (.stmt ⟨rfl, rfl, hA⟩)
        | cfg g => exact .cfg (.atBlock ⟨rfl, rfl, hA⟩)
        | abstract => exact .stmt (.stmt ⟨rfl, rfl, hA⟩)

include hF in
/-- A machine step from agreeing machines is simulated with agreeing results. -/
private theorem machine_step_sim (π : String → Option Procedure) (mode : CallMode)
    {m : Machine Expression ExecRuntime Procedure.Header}
    {m' : Machine Expression Ref Procedure.Header} (hm : MachineAgrees F m m') :
    Sim (Machine.step ExecRuntime π mode chk m) (Machine.step Ref π mode chkEval m')
      (StepResAgrees F) := by
  obtain ⟨frs, sc, cur⟩ := m
  obtain ⟨frs', sc', cur'⟩ := m'
  have hm' := hm
  obtain ⟨hfr, hsc, hcur⟩ := hm
  dsimp only at hfr hsc hcur
  have hadv : cur.NonFinal → cur'.NonFinal →
      Sim (Machine.step ExecRuntime π mode chk ⟨frs, sc, cur⟩)
        (Machine.step Ref π mode chkEval ⟨frs', sc', cur'⟩) (StepResAgrees F) := fun h h' => by
    rw [Machine.step_nonFinal ExecRuntime π mode chk _ h,
      Machine.step_nonFinal Ref π mode chkEval _ h']
    exact advance_sim hF π mode hm'
  cases hcur with
  | stmt hc =>
    cases hc with
    | terminal hρ =>
      cases hfr with
      | nil => exact Sim.pure hρ
      | cons hfr hrest => exact pop_sim hF hfr hrest hρ.2.2
    | exiting hρ =>
      cases hfr with
      | nil => exact Sim.pure ⟨rfl, hρ⟩
      | cons => exact Sim.stuck
    | _ =>
      exact hadv ⟨fun _ h => (nomatch h), fun _ _ h => nomatch h⟩
        ⟨fun _ h => (nomatch h), fun _ _ h => nomatch h⟩
  | cfg hc =>
    cases hc with
    | terminal hρ =>
      cases hfr with
      | nil => exact Sim.pure hρ
      | cons hfr hrest =>
        exact pop_sim hF hfr hrest (hfr.2.2.2.2.1.project hρ.2.2)
    | _ => exact hadv (fun _ h => nomatch h) (fun _ h => nomatch h)

include hF in
/-- Fuelled runs of agreeing machines are simulated with agreeing outcomes. -/
private theorem iterFuel_sim (π : String → Option Procedure) (mode : CallMode) :
    ∀ (fuel : Nat) {m : Machine Expression ExecRuntime Procedure.Header}
      {m' : Machine Expression Ref Procedure.Header}, MachineAgrees F m m' →
      Sim (iterFuel (Machine.step ExecRuntime π mode chk) fuel m)
        (iterFuel (Machine.step Ref π mode chkEval) fuel m') (OutcomeAgrees F)
  | 0, _, _, _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => nomatch he⟩
  | fuel + 1, _, _, hm => by
    refine Sim.bind (machine_step_sim hF π mode hm) (Machine.step_local _ _ _ _)
      fun r r' hr => ?_
    cases r with
    | inl m =>
      cases r' with
      | inl m' => exact iterFuel_sim π mode fuel hr
      | inr => exact hr.elim
    | inr o =>
      cases r' with
      | inl => exact hr.elim
      | inr o' => exact Sim.pure hr

end TheMachine

/-! ## Runs -/

/-- **executable ⇒ reference**, returning runs: on a factory `F` where Core's bounded evaluator
    is sound (`BoundedEvalSoundAt`), an executable run of a statement, from an environment
    agreeing with `ρ`, that returns an outcome (a normal end or an exit) is matched, for some
    oracle, by a reference run with an agreeing outcome and the same fuel. Runs that end with
    `failed` or `blocked` are covered by `run_transfer_reject`; runs that end with `stuck` or
    run out of fuel are not covered. -/
theorem run_transfer (p : Program) (mode : CallMode) (scope : String) (fuel : Nat)
    (F : Expression.Factory) (hF : BoundedEvalSoundAt Expression F) (s : Statement)
    (ρe : REnv Expression ExecRuntime) (ρ : Imperative.Env Expression) (hρ : EnvAgrees F ρe ρ)
    (ωe : Oracle Expression ExecRuntime) (r : Outcome Expression ExecRuntime)
    (se : MState Expression ExecRuntime)
    (hrun : run p mode scope fuel s ρe ωe = some (.ok r, se)) :
    ∃ (ω : Oracle Expression Ref) (r' : Outcome Expression Ref) (s' : MState Expression Ref),
      Imperative.Monadic.run Ref p.findProcByString? mode chkEval scope fuel
          (MAnyConfig.ofConfig (.stmt (.stmt s ρ))) (MState.init ω) = some (.ok r', s') ∧
      OutcomeAgrees F r r' := by
  have hm : MachineAgrees F ⟨[], scope, .stmt (.stmt s ρe)⟩
      ⟨[], scope, MAnyConfig.ofConfig (.stmt (.stmt s ρ))⟩ :=
    ⟨.nil, rfl, .stmt (.stmt hρ)⟩
  let ω₀ : Oracle Expression Ref := ⟨fun _ _ => HasBool.ttVal F, fun _ _ => true⟩
  obtain ⟨r', s', ⟨ω, -, hω⟩, hra⟩ :=
    (iterFuel_sim hF p.findProcByString? mode fuel hm).1 _ r se hrun (MState.init ω₀)
  exact ⟨ω, r', s', hω, hra⟩

/-- **executable ⇒ reference**, rejected checks: on a factory `F` where Core's bounded evaluator
    is sound (`BoundedEvalSoundAt`), an executable run of a statement, from an environment
    agreeing with `ρ`, that ends with a rejected assertion (`failed`) or a rejected assumption
    (`blocked`) at an event whose condition the executable evaluator reads as `false`
    (`FalseReject`) is matched, for some oracle, by a reference run with the same fuel that ends
    the same way, at an event of the same kind and the same assertion id (the same label and the
    same metadata) that is the last event of the reference trace (`RejectAgrees`). -/
theorem run_transfer_reject (p : Program) (mode : CallMode) (scope : String) (fuel : Nat)
    (F : Expression.Factory) (hF : BoundedEvalSoundAt Expression F) (s : Statement)
    (ρe : REnv Expression ExecRuntime) (ρ : Imperative.Env Expression) (hρ : EnvAgrees F ρe ρ)
    (ωe : Oracle Expression ExecRuntime) (x : Exit PEmpty.{1} ExecEvent)
    (se : MState Expression ExecRuntime)
    (hrun : run p mode scope fuel s ρe ωe = some (.error x, se)) (hx : FalseReject x) :
    ∃ (ω : Oracle Expression Ref) (x' : Exit PEmpty.{2} (Imperative.Event Expression))
      (s' : MState Expression Ref),
      Imperative.Monadic.run Ref p.findProcByString? mode chkEval scope fuel
          (MAnyConfig.ofConfig (.stmt (.stmt s ρ))) (MState.init ω) = some (.error x', s') ∧
      RejectAgrees x x' s'.trace := by
  have hm : MachineAgrees F ⟨[], scope, .stmt (.stmt s ρe)⟩
      ⟨[], scope, MAnyConfig.ofConfig (.stmt (.stmt s ρ))⟩ :=
    ⟨.nil, rfl, .stmt (.stmt hρ)⟩
  let ω₀ : Oracle Expression Ref := ⟨fun _ _ => HasBool.ttVal F, fun _ _ => true⟩
  obtain ⟨x', s', ⟨ω, -, hω⟩, hxa⟩ :=
    (iterFuel_sim hF p.findProcByString? mode fuel hm).2 _ x se hrun hx (MState.init ω₀)
  exact ⟨ω, x', s', hω, hxa⟩

/-- **executable ⇒ relational**, terminating body-mode runs: on a factory `F` where Core's
    bounded evaluator is sound (`BoundedEvalSoundAt`), a terminating executable run of a
    statement, from an environment agreeing with `ρ`, gives a terminating relational run from
    `ρ` to an environment agreeing with the executable one. -/
theorem run_relational (p : Program) (scope : String) (fuel : Nat)
    (F : Expression.Factory) (hF : BoundedEvalSoundAt Expression F) (s : Statement)
    (ρe : REnv Expression ExecRuntime) (ρ : Imperative.Env Expression) (hρ : EnvAgrees F ρe ρ)
    (hwf : WellFormedSemanticEvalVar (P := Expression) ρ.factory)
    (ωe : Oracle Expression ExecRuntime) (ρe' : REnv Expression ExecRuntime)
    (se : MState Expression ExecRuntime)
    (hrun : run p .body scope fuel s ρe ωe = some (.ok (.normal ρe'), se)) :
    ∃ ρ' tr, CoreStepStarE p.findProcByString? (.stmt s ρ) tr (.terminal ρ') ∧
      EnvAgrees F ρe' ρ' := by
  obtain ⟨ω, r', s', hrun', hra⟩ := run_transfer p .body scope fuel F hF s ρe ρ hρ ωe _ se hrun
  cases r' with
  | exiting => exact hra.elim
  | normal ρm =>
    have hd : denoteStmt p .body chkEval scope s ρ (MState.init ω) = some (.ok (.normal ρm), s') :=
      (denote_eq_some_iff (P := Expression) _ _ _ _ _ _ _ _).2 ⟨fuel, hrun'⟩
    have hs' := denoteStmt_sound p .body chkEval scope s ρ ω hwf
    rw [hd] at hs'
    simp only [Obs.ofRun] at hs'
    generalize s'.trace = T at hs'
    cases hs' with
    | normal hrel hterm _ =>
      obtain ⟨c', rfl, hr⟩ := starAnyE_stmt hrel
      rcases c' with _ | _ | ρ' | _ | _ | _ <;> simp only [AnyConfig.TerminalAt] at hterm
      subst hterm
      exact ⟨_, T, hr, hra⟩

end -- public section

end Core.Monadic.Exec
