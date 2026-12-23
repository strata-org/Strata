/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.CopyAssignedInputsProps
import all Strata.Languages.Cortex.CopyAssignedInputs
import all Strata.Languages.Cortex.CopyAssignedInputsProps
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.TypedRunProps
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCallSim
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsSteps
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsMain
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsInitWF
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsFrameOK
public import Strata.Languages.Cortex.TrivialPassesCorrect
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Strata.Languages.Core.IdentifiersProps

/-! # The runs of the input of `CopyAssignedInputs` simulated by the output's

A run of a body of the input is simulated by a run of its lowering: the lowering runs the copies
of the inputs the body assigns first, and then each command of the body renamed, from a state
whose store holds the copies (`StRel`).

## Key definitions

- `SimCtx`: the facts about an ordered program and its output the simulation reads.
- `StRel`, `FrRel`, `CfgRel`: the relations of states, frames and configurations.

## Key theorems

- `trace_sim`: the runs of a frame of the input, through blocks, calls and exceptions, are
  simulated, by mutual induction.
- `frame_start`: the output's run of a lowered body reaches the input's entry block.
-/

namespace Cortex.CopyAssignedInputs

open Imperative Lambda Cortex.Sem
open Cortex.HeapExplicit (TypedStore declAnn CallArgsTyped step_one ident_ext)

public section

/-! ## The context -/

/-- The facts about an ordered program `prog` and the output `prog'` of the pass on it that the
simulation reads: the output's context is the input's with other procedures, the contexts have no
constrained types and no globals, the input has no state-reading functions, the output's
procedures are the input's lowered, the input is typed, and its parameters, the variables of its
postconditions and of its bodies have no prefix of the copies, no parameter has the prefix
`old `, no body declares an input, the inputs of a body are distinct, no input a body copies
is named `$heap`, and no parameter and no variable of a postcondition or a body is a stamp name
(`IsStampName`). -/
structure SimCtx (prog prog' : Program) : Prop where
  ctx' : prog'.ctx = { prog.ctx with procedures := prog'.ctx.procedures }
  cons : prog.ctx.constrained = []
  cons' : prog'.ctx.constrained = []
  glob : prog.ctx.globals = []
  glob' : prog'.ctx.globals = []
  noState : prog.ctx.stateFunctions = []
  procs : List.Rel₂ (fun p p' => copyInputs p = .ok p') prog.ctx.procedures prog'.ctx.procedures
  arrays : ArrayTysKept prog.ctx prog'.ctx.procedures
  typed : ProgTyped prog.ctx = true
  params : ∀ p ∈ prog.ctx.procedures, ∀ xt ∈ p.inputs ++ p.outputs,
    copyPrefix.isPrefixOf xt.1.name = false ∧ Core.CoreIdent.oldStr.isPrefixOf xt.1.name = false
  posts : ∀ p ∈ prog.ctx.procedures, ∀ post ∈ p.ensures,
    ∀ x ∈ HasFvars.getFvars (P := CortexExpression) post.cond, copyPrefix.isPrefixOf x.name = false
  bodyNames : ∀ p ∈ prog.ctx.procedures, ∀ b, p.body = some b →
    ∀ x ∈ b.used ++ b.declared, copyPrefix.isPrefixOf x.name = false
  undecl : ∀ p ∈ prog.ctx.procedures, ∀ b, p.body = some b → ∀ xt ∈ p.inputs, xt.1 ∉ b.declared
  nodup : ∀ p ∈ prog.ctx.procedures, ∀ b, p.body = some b → (p.inputs.map Prod.fst).Nodup
  heapIn : ∀ p ∈ prog.ctx.procedures, ∀ b, p.body = some b → ∀ xt ∈ copiedInputs p b,
    xt.1.name ≠ readHeapVar
  stamps : ∀ p ∈ prog.ctx.procedures,
    (∀ xt ∈ p.inputs ++ p.outputs, IsStampName xt.1 = false) ∧
    (∀ post ∈ p.ensures, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) post.cond,
      IsStampName x = false) ∧
    ∀ b, p.body = some b → ∀ x ∈ b.used ++ b.declared, IsStampName x = false

/-! ## Names and stores -/

/-- The copy of a name, or the name, as `renameVar` renames it. -/
theorem renameVar_eq (xs : List String) (x : Core.Expression.Ident) :
    renameVar xs x = if x.name ∈ xs then copyName x else x := by
  simp [renameVar]

/-- In a store that holds the copies, a name without the prefix of the copies, renamed, holds the
name's value. -/
theorem Holds.read {xs : List String} {σ σ' : Store} (h : Holds xs σ σ') {x : Core.Expression.Ident}
    (hx : copyPrefix.isPrefixOf x.name = false) : σ' (renameVar xs x) = σ x := by
  rw [renameVar_eq]
  split
  · exact h.2 x ‹_›
  · exact h.1 x hx ‹_›

/-- Writing a value to a name without the prefix of the copies, and to its renaming, keeps the
copies held. -/
theorem Holds.write {xs : List String} {σ σ' : Store} (h : Holds xs σ σ')
    {x : Core.Expression.Ident}
    (hx : copyPrefix.isPrefixOf x.name = false) (v : SemValue) :
    Holds xs (σ.update x v) (σ'.update (renameVar xs x) v) := by
  rw [renameVar_eq]
  refine ⟨fun y hy hyn => ?_, fun z hz => ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      simp [SemanticStore.update, hyn]
    · have hne : y ≠ (if x.name ∈ xs then copyName x else x) := by
        split
        · exact ne_copyName hy
        · exact hyx
      simp only [SemanticStore.update, hne, hyx, ↓reduceIte]
      exact h.1 y hy hyn
  · by_cases hzx : z = x
    · subst hzx
      simp [SemanticStore.update, hz]
    · have hne : copyName z ≠ (if x.name ∈ xs then copyName x else x) := by
        split
        · exact fun he => hzx (copyName_inj he)
        · exact fun he => by rw [← he, copyName_isCopy] at hx; cases hx
      simp only [SemanticStore.update, hne, hzx, ↓reduceIte]
      exact h.2 z hz

/-- If `v` has the type of the value `x` holds in `σ`, and `x'` holds the same value in `σ'`, then
`v` has the type of the value `x'` holds in `σ'`. -/
private theorem storedTy_at {f : Fac} {σ σ' : Store} {x x' : Core.Expression.Ident} {v : SemValue}
    (h : HasVal.valueOfStoredTy (P := Core.Expression) f σ x v) (hx : σ' x' = σ x) :
    HasVal.valueOfStoredTy (P := Core.Expression) f σ' x' v := by
  obtain ⟨prev, ty, hp, h1, h2⟩ := h
  exact ⟨prev, ty, hx.trans hp, h1, h2⟩

/-- An initialization is the update of an unbound name. -/
private theorem initState_eq {σ σ₁ : Store} {x : Core.Expression.Ident} {v : SemValue}
    (h : InitState Core.Expression σ x v σ₁) : σ x = none ∧ σ₁ = σ.update x v := by
  cases h with
  | init hn hs hr =>
    refine ⟨hn, funext fun y => ?_⟩
    by_cases hy : y = x
    · subst hy; simp [SemanticStore.update, hs]
    · simp [SemanticStore.update, hy, hr y (Ne.symm hy)]

/-- An update is the update of a bound name. -/
private theorem updateState_eq {σ σ₁ : Store} {x : Core.Expression.Ident} {v : SemValue}
    (h : UpdateState Core.Expression σ x v σ₁) : (σ x).isSome ∧ σ₁ = σ.update x v := by
  cases h with
  | update hn hs hr =>
    refine ⟨by simp [hn], funext fun y => ?_⟩
    by_cases hy : y = x
    · subst hy; simp [SemanticStore.update, hs]
    · simp [SemanticStore.update, hy, hr y (Ne.symm hy)]

/-- The update of an unbound name is an initialization. -/
theorem initState_update {σ : Store} {x : Core.Expression.Ident} (v : SemValue) (h : σ x = none) :
    InitState Core.Expression σ x v (σ.update x v) :=
  .init h (by simp [SemanticStore.update]) fun y hy => by simp [SemanticStore.update, Ne.symm hy]

/-- The update of a bound name is an update. -/
theorem updateState_update {σ : Store} {x : Core.Expression.Ident} (v : SemValue) {w : SemValue}
    (h : σ x = some w) : UpdateState Core.Expression σ x v (σ.update x v) :=
  .update h (by simp [SemanticStore.update]) fun y hy => by simp [SemanticStore.update, Ne.symm hy]

/-! ## Events -/

/-- The event `e'` is the event `e` up to its condition: the same kind, label, metadata and
factory, and a condition with the same value in its store. -/
@[expose] def SameCond : Event Core.Expression → Event Core.Expression → Prop
  | .assert a, .assert b | .check a, .check b | .assume a, .assume b | .cover a, .cover b =>
    b.label = a.label ∧ b.metadata = a.metadata ∧ b.factory = a.factory ∧
      Core.Expression.eval b.factory b.store b.expr = Core.Expression.eval a.factory a.store a.expr
  | _, _ => False

/-- The output's events are the input's up to the values of the conditions (`SameCond`). -/
@[expose] def EvRel (evs evs' : Trace Core.Expression) : Prop := List.Rel₂ SameCond evs evs'

/-- Related events compose. -/
theorem EvRel.append {a a' b b' : Trace Core.Expression} (h : EvRel a a') (h' : EvRel b b') :
    EvRel (a ++ b) (a' ++ b') :=
  HeapExplicit.rel₂_append h h'

/-- The empty traces are related. -/
theorem EvRel.nil : EvRel [] [] := List.Rel₂.nil

/-- An event is the same as itself up to its condition. -/
theorem SameCond.refl (e : Event Core.Expression) : SameCond e e := by
  cases e <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- A trace is related to itself. -/
theorem EvRel.refl : ∀ l : Trace Core.Expression, EvRel l l
  | [] => .nil
  | e :: l => .cons (SameCond.refl e) (EvRel.refl l)

/-! ## Base commands -/

/-- The variables of a command have no prefix of the copies, and the variables it declares are
not renamed; its expressions have snapshot labels without `$` (`labelsClean`) and variables that
are no stamp name (`IsStampName`), and the expressions of a command other than an annotation have
no time binder. -/
@[expose] def CmdOK (xs : List String) (c : IRCmd) : Prop :=
  (∀ e ∈ c.exprs, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e,
    copyPrefix.isPrefixOf x.name = false) ∧
  (∀ x ∈ c.updated, copyPrefix.isPrefixOf x.name = false) ∧
  (∀ x ∈ c.declared, copyPrefix.isPrefixOf x.name = false ∧ x.name ∉ xs) ∧
  (∀ e ∈ c.exprs, labelsClean e = true ∧
    ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, IsStampName x = false) ∧
  match c with
  | .cmd (.assert ..) | .cmd (.check ..) | .cmd (.assume ..) | .cmd (.cover ..) => True
  | c => c.exprs.all (·.timePure) = true

/-- An expression of a command of the input that is no check: its free variables have no prefix of
the copies and are no `IsStampName`, and it has no time binder. -/
@[expose] def PureOK (e : Expr) : Prop :=
  (∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, copyPrefix.isPrefixOf x.name = false) ∧
    e.timePure = true ∧ ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, IsStampName x = false

/-- An expression of a command of the input whose expressions have no time binder is `PureOK`. -/
private theorem CmdOK.pure {xs : List String} {c : IRCmd} (hok : CmdOK xs c)
    (hp : c.exprs.all (·.timePure) = true) (e : Expr) (he : e ∈ c.exprs) : PureOK e :=
  ⟨hok.1 e he, List.all_eq_true.1 hp e he, (hok.2.2.2.1 e he).2⟩

/-- A name the erasure of an expression reads, when the erasure reads no `old` name, is no name
at a snapshot label. -/
private theorem hfvs_not_label_of_noOld {Γ : UnorderedProgram} {e : Expr}
    (h : (HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ e)).any
      (fun x => x.name == readHeapVar || Core.CoreIdent.isOldIdent x) = false) :
    ∀ x ∈ LocExpr.hfvs e .current Γ.sfReads, ¬ ∃ l w, x = labelIdent l w := by
  rintro x hx ⟨l, w, rfl⟩
  have h1 := List.any_eq_false.1 h _ ((getFvars_eraseExpr Γ e _).2 hx)
  exact h1 (Bool.or_eq_true_iff.2 (.inr ((Core.isOldIdent_iff_exists_mkOld _).2 ⟨_, rfl⟩)))

/-- **A base command of the input is simulated by its renaming.** From a store that holds the
copies, the renamed base command runs to a store that holds the copies of the input's, with
events of conditions of the same values; the stores change at most at a name without the prefix
of the copies and at its renaming, by the same value. The program has no state-reading function. -/
private theorem baseCmd_sim {Γ Γ' : UnorderedProgram} (he : eraseExpr Γ' = eraseExpr Γ)
    (ht : eraseTy Γ' = eraseTy Γ) (hS : Γ.stateFunctions = []) {f : Fac} {xs : List String}
    (hh : NamesKept xs)
    {σ σ' σ₁ : Store} {c : Cmd CortexExpression} {evs : Trace Core.Expression}
    (h : EvalCmdE Core.Expression f σ (eraseCmd Γ c) σ₁ evs) (hσ : Holds xs σ σ')
    (hok : CmdOK xs (.cmd c)) (hrh : (eraseCmd Γ c).readsHeap = false) :
    ∃ σ₁' evs', EvalCmdE Core.Expression f σ' (eraseCmd Γ' (renameBaseCmd xs c)) σ₁' evs' ∧
      EvRel evs evs' ∧
      ((σ₁ = σ ∧ σ₁' = σ') ∨ ∃ x v, copyPrefix.isPrefixOf x.name = false ∧
        σ₁ = σ.update x v ∧ σ₁' = σ'.update (renameVar xs x) v) := by
  obtain ⟨hexp, hupd, hdec, hsn, hpure⟩ := hok
  have hev : ∀ e ∈ (IRCmd.cmd c).exprs,
      (∀ x ∈ LocExpr.hfvs e .current Γ.sfReads, ¬ ∃ l w, x = labelIdent l w) →
      Core.Expression.eval f σ' (eraseExpr Γ' (renameExpr xs e)) =
        Core.Expression.eval f σ (eraseExpr Γ e) := fun e hm hno => by
    rw [he]; exact eval_renameExpr hS hσ hh (hexp e hm) (hsn e hm) hno
  have hpv : ∀ e ∈ (IRCmd.cmd c).exprs, e.timePure = true →
      Core.Expression.eval f σ' (eraseExpr Γ' (renameExpr xs e)) =
        Core.Expression.eval f σ (eraseExpr Γ e) := fun e hm hp =>
    hev e hm (hfvs_not_label_of_timePure hS hp (hsn e hm).2)
  cases c with
  | init x ty e md =>
    obtain ⟨hx, hxs⟩ := hdec x (by simp [IRCmd.declared])
    have hr : renameVar xs x = x := by simp [renameVar, hxs]
    cases e with
    | det e =>
      cases h with
      | eval_init hv hi hty hvar =>
        obtain ⟨hn, rfl⟩ := initState_eq hi
        refine ⟨σ'.update x _, [], ?_, List.Rel₂.nil, .inr ⟨x, _, hx, rfl, by rw [hr]⟩⟩
        simp only [renameBaseCmd, eraseCmd, eraseRhs, mapExprOrNondet, hr, ht]
        exact .eval_init ((hpv e (by simp [IRCmd.exprs])
          (List.all_eq_true.1 hpure e (by simp [IRCmd.exprs]))).trans hv)
          (initState_update _ ((hσ.1 x hx hxs).trans hn)) hty hvar
    | nondet =>
      cases h with
      | eval_init_unconstrained hi hty hvar =>
        obtain ⟨hn, rfl⟩ := initState_eq hi
        refine ⟨σ'.update x _, [], ?_, List.Rel₂.nil, .inr ⟨x, _, hx, rfl, by rw [hr]⟩⟩
        simp only [renameBaseCmd, eraseCmd, eraseRhs, mapExprOrNondet, hr, ht]
        exact .eval_init_unconstrained (initState_update _ ((hσ.1 x hx hxs).trans hn)) hty hvar
  | set l e md =>
    cases l with
    | field _ _ | elem _ _ | stateAt _ _ =>
      cases h
      exact ⟨σ', _, .eval_assume, .cons ⟨rfl, rfl, rfl,
        LExpr.denoteEval_congr _ fun _ _ hx => by simp at hx⟩ List.Rel₂.nil, .inl ⟨rfl, rfl⟩⟩
    | var x =>
      have hx := hupd x (by simp [IRCmd.updated, Location.assigned])
      cases e with
      | det e =>
        cases h with
        | eval_set hv hu hst hvar =>
          obtain ⟨hs, rfl⟩ := updateState_eq hu
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
          refine ⟨_, [], ?_, List.Rel₂.nil, .inr ⟨_, _, hx, rfl, rfl⟩⟩
          simp only [renameBaseCmd, renameLoc, eraseCmd, eraseRhs, mapExprOrNondet]
          exact .eval_set ((hpv e (by simp [IRCmd.exprs])
            (List.all_eq_true.1 hpure e (by simp [IRCmd.exprs]))).trans hv)
            (updateState_update _ ((hσ.read hx).trans hw))
            (storedTy_at hst (hσ.read hx)) hvar
      | nondet =>
        cases h with
        | eval_set_nondet hu hst hvar =>
          obtain ⟨hs, rfl⟩ := updateState_eq hu
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
          refine ⟨_, [], ?_, List.Rel₂.nil, .inr ⟨_, _, hx, rfl, rfl⟩⟩
          simp only [renameBaseCmd, renameLoc, eraseCmd, eraseRhs, mapExprOrNondet]
          exact .eval_set_nondet (updateState_update _ ((hσ.read hx).trans hw))
            (storedTy_at hst (hσ.read hx)) hvar
  | assert l e md =>
    cases h
    have hv := hev e (by simp [IRCmd.exprs]) (hfvs_not_label_of_noOld hrh)
    exact ⟨σ', _, .eval_assert, .cons ⟨rfl, rfl, rfl, hv⟩ (.cons ⟨rfl, rfl, rfl, hv⟩ .nil),
      .inl ⟨rfl, rfl⟩⟩
  | check l e md =>
    cases h
    refine ⟨σ', _, .eval_check, .cons ⟨rfl, rfl, rfl, ?_⟩ List.Rel₂.nil, .inl ⟨rfl, rfl⟩⟩
    exact hev e (by simp [IRCmd.exprs]) (hfvs_not_label_of_noOld hrh)
  | assume l e md =>
    cases h
    refine ⟨σ', _, .eval_assume, .cons ⟨rfl, rfl, rfl, ?_⟩ List.Rel₂.nil, .inl ⟨rfl, rfl⟩⟩
    exact hev e (by simp [IRCmd.exprs]) (hfvs_not_label_of_noOld hrh)
  | cover l e md =>
    cases h
    refine ⟨σ', _, .eval_cover, .cons ⟨rfl, rfl, rfl, ?_⟩ List.Rel₂.nil, .inl ⟨rfl, rfl⟩⟩
    exact hev e (by simp [IRCmd.exprs]) (hfvs_not_label_of_noOld hrh)

/-! ## The relations of the simulation -/

/-- A state recorded by the output holds the one recorded by the input with the copies of the
names `xs`: the same heap, and a store that holds the copies (`Holds`). -/
@[expose] def SnapHolds (xs : List String) (E E' : EntryVals) : Prop :=
  E'.heap = E.heap ∧ Holds xs E.store E'.store

/-- The output's state `s'` holds the input's `s` with the copies of the names `xs`: the same
factory, heap and exception, a store that holds the copies (`Holds`), and an input store that
binds no name with the prefix of the copies and binds every name of `xs`; the same entry state,
whose store binds every name of `xs`, and snapshots under the same labels, each holding the
input's with the copies (`SnapHolds`). -/
structure StRel (xs : List String) (s s' : CState) : Prop where
  factory : s'.env.factory = s.env.factory
  heap : s'.heap = s.heap
  exn : s'.exn = s.exn
  holds : Holds xs s.env.store s'.env.store
  free : ∀ y : Core.Expression.Ident, copyPrefix.isPrefixOf y.name = true → s.env.store y = none
  bound : ∀ y : Core.Expression.Ident, y.name ∈ xs → (s.env.store y).isSome
  heapKept : NamesKept xs
  entry : s'.times.entry = s.times.entry
  snaps : ∀ l, Option.Rel (SnapHolds xs) (s.times.snapshots l) (s'.times.snapshots l)
  entryBound : ∀ y : Core.Expression.Ident, y.name ∈ xs → (s.times.entry.store y).isSome

/-- Related states with the same new heap are related. -/
theorem StRel.withHeap {xs : List String} {s s' : CState} (h : StRel xs s s') (hp : SemValue) :
    StRel xs { s with heap := hp } { s' with heap := hp } :=
  ⟨h.factory, rfl, h.exn, h.holds, h.free, h.bound, h.heapKept, h.entry, h.snaps, h.entryBound⟩

/-- Related states with the same new exception are related. -/
theorem StRel.withExn {xs : List String} {s s' : CState} (h : StRel xs s s') (e : Option SemValue) :
    StRel xs { s with exn := e } { s' with exn := e } :=
  ⟨h.factory, h.heap, rfl, h.holds, h.free, h.bound, h.heapKept, h.entry, h.snaps, h.entryBound⟩

/-- The frame `fr'` of the output runs the body of the input's frame `fr` with the names `xs`
renamed: the same `throws` clause, no constrained variables and no checks of a normal return in
both, the renamed block at each target of a transfer of the input's body; the variables of the
input's body have no prefix of the copies, its declarations are not renamed, neither body has
handlers, no computation of the input's body has a time binder, no variable of it is a stamp name
(`IsStampName`), and the snapshot labels of the expressions of its commands have no `$`
(`labelsClean`). -/
structure FrRel (xs : List String) (fr fr' : Fr) : Prop where
  throws : fr'.throws = fr.throws
  vars : fr.vars = []
  vars' : fr'.vars = []
  exits : fr.exits = []
  exits' : fr'.exits = []
  later : ∀ t blk, (∃ lb ∈ fr.body.cfg.blocks, t ∈ lb.2.transfer.targets) →
    fr.body.cfg.blocks.lookup t = some blk →
      fr'.body.cfg.blocks.lookup t = some (renameBlock xs blk)
  names : ∀ x ∈ fr.body.used ++ fr.body.declared, copyPrefix.isPrefixOf x.name = false
  undecl : ∀ x ∈ fr.body.declared, x.name ∉ xs
  handlers : fr.body.handlers = []
  handlers' : fr'.body.handlers = []
  pure : fr.body.computationsTimePure = true
  stamps : ∀ x ∈ fr.body.used ++ fr.body.declared, IsStampName x = false
  labels : ∀ lb ∈ fr.body.cfg.blocks, ∀ c ∈ lb.2.cmds, ∀ e ∈ c.exprs, labelsClean e = true

/-- The output's configuration related to the input's, in the CFGs of the frames `fr` and `fr'`
with the renamed names `xs`. Before a block, the output reaches, without events, the renamed
commands of every block the input fetches, in a related state, at a label of the output's body.
In a block, the output runs the renamed remaining commands and transfer of a block of the input's
body, at a label of the output's body. A return and an exception are related by their states. -/
@[expose] def CfgRel (prog prog' : Program) (xs : List String) (fr fr' : Fr) :
    CConfig → CConfig → Prop
  | .atBlock cfg t s, c' => cfg = fr.cfg prog.ctx ∧ ∀ blk, fr.body.cfg.blocks.lookup t = some blk →
      ∃ s', (fr'.body.cfg.blocks.lookup t).isSome ∧
        ReflTransTrace (StepCortex prog'.ctx (EvalIRCmd prog'.ctx)) c' []
          (.inBlock (fr'.cfg prog'.ctx) t ((blk.cmds.map chk).map (renameCmd xs))
            (renameTransfer xs blk.transfer) s') ∧
        StRel xs s s'
  | .inBlock cfg t cs tr s, .inBlock cfg' t' cs' tr' s' => cfg = fr.cfg prog.ctx ∧
      cfg' = fr'.cfg prog'.ctx ∧ t' = t ∧ cs' = cs.map (renameCmd xs) ∧
      tr' = renameTransfer xs tr ∧ StRel xs s s' ∧ (fr'.body.cfg.blocks.lookup t).isSome ∧
      (∀ c ∈ cs, ∃ lb ∈ fr.body.cfg.blocks, ∃ c₀ ∈ lb.2.cmds, c = chk c₀) ∧
      ∃ lb ∈ fr.body.cfg.blocks, lb.2.transfer = tr
  | .returned s, .returned s' => StRel xs s s'
  | .raised s v, .raised s' v' => v' = v ∧ StRel xs s s'
  | _, _ => False

/-! ## The copies -/

/-- `chk` leaves the copies unchanged. -/
private theorem copyCmds_chk (ins : List (Core.Expression.Ident × Core.Expression.Ty)) :
    (copyCmds ins).map chk = copyCmds ins := by
  simp only [copyCmds, List.map_map]
  rfl

/-- **The copies run.** From a state that binds each copied input to a safe value of its type and
binds none of the copies, the copies run without events and bind each copy to its input's value,
and keep every other name. -/
private theorem copies_run {prog' : Program} {f : Fac}
    (hvar : WellFormedSemanticEvalVar (P := Core.Expression) f) (cfg : CFG Label IBlock)
    (t : Label) (tr : TransferCmd Label CortexExpression) (rest : List IRCmd) :
    ∀ (ins : List (Core.Expression.Ident × Core.Expression.Ty)) (s : CState),
      (ins.map Prod.fst).Nodup → s.env.factory = f → s.exn = none →
      (∀ xt ∈ ins, ∃ v, s.env.store xt.1 = some v ∧
        HasVal.valueOfTy (P := Core.Expression) f v (eraseTy prog'.ctx xt.2) ∧ SafeRef f s.heap v) →
      (∀ xt ∈ ins, s.env.store (copyName xt.1) = none) →
      (∀ xt ∈ ins, copyPrefix.isPrefixOf xt.1.name = false) →
      ∃ σ₁, ReflTransTrace (StepCortex prog'.ctx (EvalIRCmd prog'.ctx))
          (.inBlock cfg t (copyCmds ins ++ rest) tr s) []
          (.inBlock cfg t rest tr { s with env := { s.env with store := σ₁ } }) ∧
        (∀ y, (∀ xt ∈ ins, y ≠ copyName xt.1) → σ₁ y = s.env.store y) ∧
        ∀ xt ∈ ins, σ₁ (copyName xt.1) = s.env.store xt.1
  | [], s, _, _, _, _, _, _ => ⟨s.env.store, .refl _, fun _ _ => rfl, nofun⟩
  | (x, ty) :: ins, s, hnd, hf, hs, hins, hfree, hcp => by
    obtain ⟨v, hv, hty, hsafe⟩ := hins (x, ty) (.head _)
    have hn := hfree (x, ty) (.head _)
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    let s₁ : CState := { s with env := { s.env with store := s.env.store.update (copyName x) v } }
    have hstep : StepCortex prog'.ctx (EvalIRCmd prog'.ctx)
        (.inBlock cfg t (copyCmds ((x, ty) :: ins) ++ rest) tr s) []
        (.inBlock cfg t (copyCmds ins ++ rest) tr s₁) := by
      refine stepCmd (EvalIRCmd.base (evs := []) ?_ (fun z w hz hzn => ?_)
        (fun _ _ _ h => nomatch h) rfl) rfl hs
      · subst hf
        exact .eval_init (LExpr.denoteEval_fvar hv hty.1) (initState_update v hn) hty hvar
      · by_cases hzx : z = copyName x
        · subst hzx
          simp only [SemanticStore.update, ↓reduceIte, Option.some.injEq] at hz
          subst hz
          exact hf ▸ hsafe
        · simp only [SemanticStore.update, hzx, ↓reduceIte] at hz
          exact absurd hz hzn
    have hne : ∀ xt ∈ ins, xt.1 ≠ copyName x := fun xt hxt =>
      ne_copyName (hcp xt (.tail _ hxt))
    obtain ⟨σ₁, htr, hkeep, hcopy⟩ := copies_run hvar cfg t tr rest ins s₁ hnd.2 hf hs
      (fun xt hxt => by
        obtain ⟨w, hw, hwt, hws⟩ := hins xt (.tail _ hxt)
        exact ⟨w, by simp [s₁, SemanticStore.update, hne xt hxt, hw], hwt, hws⟩)
      (fun xt hxt => by
        have hxx : copyName xt.1 ≠ copyName x := fun he =>
          hnd.1 ⟨xt, hxt, copyName_inj he⟩
        simp [s₁, SemanticStore.update, hxx, hfree xt (.tail _ hxt)])
      (fun xt hxt => hcp xt (.tail _ hxt))
    refine ⟨σ₁, .step _ _ _ _ _ hstep htr, fun y hy => ?_, fun xt hxt => ?_⟩
    · rw [hkeep y fun xt hxt => hy xt (.tail _ hxt)]
      simp [s₁, SemanticStore.update, hy (x, ty) (.head _)]
    · rcases List.mem_cons.1 hxt with rfl | hxt
      · have hk : ∀ xt ∈ ins, copyName x ≠ copyName xt.1 := fun xt hxt he =>
          hnd.1 ⟨xt, hxt, (copyName_inj he).symm⟩
        rw [hkeep _ hk]
        simp [s₁, SemanticStore.update, hv]
      · rw [hcopy xt hxt]
        simp [s₁, SemanticStore.update, hne xt hxt]

/-- The copies keep a store that binds no name with the prefix of the copies held: the store after
them holds the copies of the copied names. -/
private theorem copies_holds {xs : List String} {ins : List (Core.Expression.Ident × Core.Expression.Ty)}
    (hxs : xs = ins.map (·.1.name)) {σ σ₁ : Store}
    (hkeep : ∀ y, (∀ xt ∈ ins, y ≠ copyName xt.1) → σ₁ y = σ y)
    (hcopy : ∀ xt ∈ ins, σ₁ (copyName xt.1) = σ xt.1) : Holds xs σ σ₁ := by
  subst hxs
  refine ⟨fun y hy _ => hkeep y fun xt _ => ne_copyName hy, fun x hx => ?_⟩
  obtain ⟨xt, hxt, he⟩ := List.mem_map.1 hx
  rw [← ident_ext he]
  exact hcopy xt hxt

/-- A store that binds each name of `ins` binds every name of their names. -/
private theorem bound_of_ins {xs : List String}
    {ins : List (Core.Expression.Ident × Core.Expression.Ty)} (hxs : xs = ins.map (·.1.name))
    {σ : Store} (hins : ∀ xt ∈ ins, (σ xt.1).isSome)
    (y : Core.Expression.Ident) (hy : y.name ∈ xs) : (σ y).isSome := by
  subst hxs
  obtain ⟨xt, hxt, he⟩ := List.mem_map.1 hy
  rw [← ident_ext he]; exact hins xt hxt

/-- A store holds the copies of no names of itself. -/
private theorem holds_nil (σ : Store) : Holds [] σ σ := ⟨fun _ _ _ => rfl, nofun⟩

/-- A block of a frame without constrained variables and checks of a normal return, in a context
without constrained types, is fetched with its commands, each with its checks, in a state with no
exception. -/
private theorem fetch_frame {Γ : UnorderedProgram} (hcons : Γ.constrained = []) {fr : Fr}
    (hv : fr.vars = []) (he : fr.exits = []) {t : Label} {blk : LBlock}
    (hl : fr.body.cfg.blocks.lookup t = some blk) {s : CState} (hs : s.exn = none) :
    StepCortex Γ (EvalIRCmd Γ) (.atBlock (fr.cfg Γ) t s) []
      (.inBlock (fr.cfg Γ) t (blk.cmds.map chk) blk.transfer s) := by
  have hl' : List.lookup t (fr.cfg Γ).blocks = some _ := lookup_frCfg.2 ⟨blk, hl, rfl⟩
  have h := stepFetch (Γ := Γ) (E := EvalIRCmd Γ) hl' hs
  rw [blockCmds_nil hcons hv he] at h
  exact h

/-- An unconditional jump goes to its target, in a state with no exception. -/
private theorem step_goto {Γ : UnorderedProgram}
    {E : CState → IRCmd → CState → Trace Core.Expression → Prop} {cfg : CFG Label IBlock}
    {t l : Label} {md : MD} {s : CState} (hs : s.exn = none) :
    StepCortex Γ E (.inBlock cfg t [] (.jump l md) s) [] (.atBlock cfg l s) := by
  obtain ⟨⟨σ, f₀⟩, h₀, e₀, T⟩ := s
  dsimp only at hs
  subst hs
  exact .base (StepCFGGeneric.goto_true (smallStep := cortexConfig)
    (EvalBranchCond := cortexGuard Γ)
    (EvalCommand := cortexCommand E) (f := f₀) (m := (σ, h₀, T))
    ((Core.coreEvaluator_WellFormedSemanticEvalVal f₀).eval_tt σ))

/-- **The output's run of a lowered body reaches the input's entry block.** From the output's
entry, with a state that records no exception, binds each copied input to a safe value of its type,
binds no name with the prefix of the copies and records no snapshot, the output runs, without
events, the copies and reaches the renamed commands of the input's entry block, at a label of the
output's body, in a state related to the input's entry state. -/
theorem frame_start {prog' : Program} (hcons' : prog'.ctx.constrained = []) {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f) {xs : List String}
    {ins : List (Core.Expression.Ident × Core.Expression.Ty)} {b b' : Body}
    (hlow : (xs = [] ∧ b' = b) ∨
      (xs = ins.map (·.1.name) ∧ b' = withCopies (renameBody xs b) (copyCmds ins)))
    {fr' : Fr} (hb' : fr'.body = b') (hv : fr'.vars = []) (he : fr'.exits = []) {s₀ : CState}
    (hf : s₀.env.factory = f) (hs₀ : s₀.exn = none) (hnd : (ins.map Prod.fst).Nodup)
    (hins : ∀ xt ∈ ins, ∃ v, s₀.env.store xt.1 = some v ∧
      HasVal.valueOfTy (P := Core.Expression) f v (eraseTy prog'.ctx xt.2) ∧ SafeRef f s₀.heap v)
    (hcp : ∀ xt ∈ ins, copyPrefix.isPrefixOf xt.1.name = false)
    (hhp : ∀ xt ∈ ins, xt.1.name ≠ readHeapVar)
    (hop : ∀ xt ∈ ins, ∀ y, xt.1.name ≠ (oldIdent y).name)
    (hfree : ∀ y : Core.Expression.Ident, copyPrefix.isPrefixOf y.name = true →
      s₀.env.store y = none) (hent : ∀ xt ∈ ins, (s₀.times.entry.store xt.1).isSome)
    (hsnap : ∀ l, s₀.times.snapshots l = none) :
    ∀ blk, b.cfg.blocks.lookup b.cfg.entry = some blk → ∃ s',
      (b'.cfg.blocks.lookup b.cfg.entry).isSome ∧
      ReflTransTrace (StepCortex prog'.ctx (EvalIRCmd prog'.ctx))
        (.atBlock (fr'.cfg prog'.ctx) b'.cfg.entry s₀) []
        (.inBlock (fr'.cfg prog'.ctx) b.cfg.entry ((blk.cmds.map chk).map (renameCmd xs))
          (renameTransfer xs blk.transfer) s') ∧ StRel xs s₀ s' := by
  intro blk hl
  have hfr : ∀ xt ∈ ins, s₀.env.store (copyName xt.1) = none := fun xt _ =>
    hfree _ (copyName_isCopy _)
  have hren : ((blk.cmds.map (renameCmd xs)).map chk) = (blk.cmds.map chk).map (renameCmd xs) := by
    simp only [List.map_map]
    exact List.map_congr_left fun c _ => chk_renameCmd xs c
  subst hb'
  rcases hlow with ⟨rfl, hb⟩ | ⟨hxs, hb⟩
  · refine ⟨s₀, by rw [hb, hl]; rfl, ?_, ⟨rfl, rfl, rfl, holds_nil _, hfree, nofun, ⟨nofun,
      fun _ => nofun⟩, rfl, fun l => hsnap l ▸ .none, nofun⟩⟩
    have hs := fetch_frame hcons' hv he (hb ▸ hl) hs₀
    rw [hb] at hs ⊢
    simpa only [show renameCmd [] = id from funext renameCmd_nil, List.map_id,
      renameTransfer_nil] using step_one hs
  · have hst : ∀ σ₁ : Store, (∀ y, (∀ xt ∈ ins, y ≠ copyName xt.1) → σ₁ y = s₀.env.store y) →
        (∀ xt ∈ ins, σ₁ (copyName xt.1) = s₀.env.store xt.1) →
        StRel xs s₀ { s₀ with env := { s₀.env with store := σ₁ } } := fun σ₁ hkeep hcopy =>
      ⟨rfl, rfl, rfl, copies_holds hxs hkeep hcopy, hfree, bound_of_ins hxs fun xt h => by
        obtain ⟨v, hv, -⟩ := hins xt h; simp [hv], ⟨fun h => by
        obtain ⟨xt, hxt, he⟩ := List.mem_map.1 (hxs ▸ h); exact hhp xt hxt he, fun y h => by
        obtain ⟨xt, hxt, he⟩ := List.mem_map.1 (hxs ▸ h); exact hop xt hxt y he⟩, rfl,
        fun l => hsnap l ▸ .none, bound_of_ins hxs hent⟩
    by_cases hany : (((renameBody xs b).cfg.blocks.any fun (_, blk) =>
        blk.transfer.targets.contains (renameBody xs b).cfg.entry) ||
        (renameBody xs b).invariants.any (·.header == (renameBody xs b).cfg.entry)) = true
    · obtain ⟨hl₀, hl₁⟩ := withCopies_entryB (cs := copyCmds ins) hany
      have hs₀' := fetch_frame (Γ := prog'.ctx) hcons' hv he (hb ▸ hl₀) hs₀
      dsimp only at hs₀'
      rw [copyCmds_chk] at hs₀'
      obtain ⟨σ₁, htr, hkeep, hcopy⟩ := copies_run (prog' := prog') hwf.var (fr'.cfg prog'.ctx)
        fr'.body.cfg.entry (.jump b.cfg.entry) [] ins s₀ hnd hf hs₀ hins hfr hcp
      rw [List.append_nil] at htr
      have hs₁ := fetch_frame (Γ := prog'.ctx) hcons' hv he (hb ▸ hl₁ blk hl)
        (s := { s₀ with env := { s₀.env with store := σ₁ } }) hs₀
      refine ⟨_, by rw [hb, hl₁ blk hl]; rfl, ?_, hst σ₁ hkeep hcopy⟩
      rw [← hren]
      exact .step _ _ _ _ _ hs₀' (.trans _ htr (.step _ _ _ _ _
        (step_goto (s := { s₀ with env := { s₀.env with store := σ₁ } }) hs₀) (step_one hs₁)))
    · obtain ⟨hentry, hl₁⟩ := withCopies_entryA (cs := copyCmds ins) (Bool.eq_false_iff.2 hany)
      have hs₀' := fetch_frame (Γ := prog'.ctx) hcons' hv he (hb ▸ hl₁ blk hl) hs₀
      dsimp only [renameBlock] at hs₀'
      rw [List.map_append, copyCmds_chk] at hs₀'
      obtain ⟨σ₁, htr, hkeep, hcopy⟩ := copies_run (prog' := prog') hwf.var _ _ _
        ((blk.cmds.map (renameCmd xs)).map chk) ins s₀ hnd hf hs₀ hins hfr hcp
      refine ⟨_, by rw [hb, hl₁ blk hl]; rfl, ?_, hst σ₁ hkeep hcopy⟩
      rw [hb, hentry, ← hren]
      exact .step _ _ _ _ _ hs₀' htr

/-! ## Facts about the context -/

namespace SimCtx

variable {prog prog' : Program} (hc : SimCtx prog prog')
include hc

/-- The output's context erases expressions as the input's. -/
private theorem eraseExpr_eq : eraseExpr prog'.ctx = eraseExpr prog.ctx := by
  rw [hc.ctx']; exact eraseExpr_procs

/-- The output's context erases types as the input's. -/
theorem eraseTy_eq : eraseTy prog'.ctx = eraseTy prog.ctx := by
  rw [hc.ctx']; exact eraseTy_procs

/-- The output's context reads the entry values of postconditions as the input's. -/
theorem entryOld_eq : entryOld prog'.ctx = entryOld prog.ctx := by
  funext ins outs σ x; simp only [entryOld, hc.glob, hc.glob']

/-- The output's context gives values the classes the input's gives them. -/
private theorem semDynType_eq : semDynType prog'.ctx = semDynType prog.ctx := by
  rw [hc.ctx']; rfl

/-- The output's context evaluates as the input's. -/
private theorem ceval_eq : ceval prog'.ctx = ceval prog.ctx := by
  rw [hc.ctx']; exact ceval_procs

/-- The output's context has the composites of the input's. -/
private theorem findComposite_eq : prog'.ctx.findComposite? = prog.ctx.findComposite? := by
  rw [hc.ctx']; rfl

/-- The output's context has the fields of the input's. -/
private theorem findField_eq : prog'.ctx.findField? = prog.ctx.findField? := by
  rw [hc.ctx']; rfl

/-- The output's context types the fields as the input's. -/
private theorem fieldMonoTy_eq : fieldMonoTy prog'.ctx = fieldMonoTy prog.ctx := by
  rw [hc.ctx']; exact fieldMonoTy_procs

/-- The output's context has the subtyping of the input's. -/
private theorem isSubtypeTy_eq : prog'.ctx.isSubtypeTy = prog.ctx.isSubtypeTy := by
  rw [hc.ctx']; exact isSubtypeTy_procs

/-- The output's context closes heaps as the input's. -/
private theorem heapClosed_eq : HeapClosed prog'.ctx = HeapClosed prog.ctx := by
  rw [hc.ctx']; exact heapClosed_procs hc.arrays

/-- The output's context checks the constraints of values as the input's. -/
private theorem checkedConstraint_eq :
    CheckedConstraint prog'.ctx = CheckedConstraint prog.ctx := by
  rw [hc.ctx']; exact checkedConstraint_procs

/-- The output's context constrains the fields of objects as the input's. -/
private theorem objConstrained_eq : ObjConstrained prog'.ctx = ObjConstrained prog.ctx := by
  rw [hc.ctx']; exact objConstrained_procs

/-- The output's context grows heaps in calls without a body as the input's. -/
private theorem cortexGrows_eq : CortexGrows prog'.ctx = CortexGrows prog.ctx := by
  rw [hc.ctx']; exact cortexGrows_procs hc.arrays

/-- The output's context tags heaps as the input's. -/
theorem wellTagged_eq : WellTagged prog'.ctx = WellTagged prog.ctx := by
  rw [hc.ctx']; rfl

/-- The output's context dispatches as the input's. -/
private theorem dispatch_eq : prog'.ctx.dispatch = prog.ctx.dispatch := by
  rw [hc.ctx']
  refine dispatch_procs fun n => ?_
  rcases find_rel₂ hc.procs n with ⟨h1, h2⟩ | ⟨p, p', h1, h2, -⟩
  · rw [← hc.ctx']
    simp only [UnorderedProgram.findProcedure?] at h1 h2 ⊢
    rw [h1, h2]
  · rw [← hc.ctx']
    simp only [UnorderedProgram.findProcedure?] at h1 h2 ⊢
    rw [h1, h2]; rfl

/-- A procedure of the input found by name is found lowered in the output. -/
theorem find {n : ProcName} {p : Procedure} (h : prog.ctx.findProcedure? n = some p) :
    ∃ p', prog'.ctx.findProcedure? n = some p' ∧ copyInputs p = .ok p' ∧
      p ∈ prog.ctx.procedures := by
  rcases find_rel₂ hc.procs n with ⟨h1, -⟩ | ⟨p₁, p', h1, h2, h3⟩
  · exact absurd (h.symm.trans h1) (by simp)
  · cases h.symm.trans h1
    exact ⟨p', h2, h3, List.mem_of_find?_eq_some h1⟩

/-- The output's context writes the fields of an allocation as the input's. -/
private theorem newWrites_eq : NewWrites prog'.ctx = NewWrites prog.ctx := by
  rw [hc.ctx']; exact newWrites_procs

/-- The output's context gives a new object the fields the input's gives it. -/
private theorem newFields_eq : newFields prog'.ctx = newFields prog.ctx := by
  rw [hc.ctx']; exact newFields_procs

/-- The output's context gives a `new` the fields to write the input's gives it. -/
private theorem listedFields_eq : listedFields prog'.ctx = listedFields prog.ctx := by
  rw [hc.ctx']; exact listedFields_procs

/-- The output's context tests types as the input's. -/
private theorem typeTest_eq : TypeTest prog'.ctx = TypeTest prog.ctx := by
  rw [hc.ctx']; exact typeTest_procs

/-- The output's context tests components as the input's. -/
private theorem componentTest_eq : ComponentTest prog'.ctx = ComponentTest prog.ctx := by
  rw [hc.ctx']; exact componentTest_procs

/-- The output's context gives values the types the input's gives them. -/
private theorem semDynTy_eq : semDynTy prog'.ctx = semDynTy prog.ctx := by
  rw [hc.ctx']; rfl

/-- The output's context erases monotypes as the input's. -/
private theorem eraseMono_eq : eraseMono prog'.ctx = eraseMono prog.ctx := by
  rw [hc.ctx']; exact eraseMono_procs

/-- The output's context checks indices as the input's. -/
private theorem boundsEvents_eq : boundsEvents prog'.ctx = boundsEvents prog.ctx := by
  rw [hc.ctx']; exact boundsEvents_procs

/-- The output's context checks lengths as the input's. -/
private theorem negLenEvents_eq : negLenEvents prog'.ctx = negLenEvents prog.ctx := by
  rw [hc.ctx']; exact negLenEvents_procs

/-- The output's context inhabits element types as the input's. -/
private theorem elemInhabited_eq : ElemInhabited prog'.ctx = ElemInhabited prog.ctx := by
  rw [hc.ctx']; exact elemInhabited_procs

/-- The output's context fails unwraps as the input's. -/
private theorem unwrapFails_eq : UnwrapFails prog'.ctx = UnwrapFails prog.ctx := by
  rw [hc.ctx']; exact unwrapFails_procs

/-- The output's context gives a failed unwrap the event the input's gives it. -/
private theorem unwrapEvent_eq : unwrapEvent prog'.ctx = unwrapEvent prog.ctx := by
  rw [hc.ctx']; exact unwrapEvent_procs

/-- The output's context gives checks the events the input's gives them. -/
private theorem checkEvents_eq : checkEvents prog'.ctx = checkEvents prog.ctx := by
  rw [hc.ctx']; exact checkEvents_procs

/-- The output's context checks values of a type as the input's. -/
private theorem checkOf_eq : checkOf prog'.ctx = checkOf prog.ctx := by
  rw [hc.ctx']; rfl

/-- An array type of the input's context is one of the output's. -/
private theorem arrayTys_mem {t : LMonoTy} (h : t ∈ arrayTys prog.ctx) : t ∈ arrayTys prog'.ctx := by
  rw [hc.ctx']; exact (hc.arrays t).2 h

/-- A call passes no global in the input's context. -/
private theorem callGlobals_nil (p : Procedure) : callGlobals prog.ctx p = [] := by
  simp [callGlobals, hc.glob]

/-- A call passes no global in the output's context. -/
private theorem callGlobals_nil' (p : Procedure) : callGlobals prog'.ctx p = [] := by
  simp [callGlobals, hc.glob']

end SimCtx

/-- The names a procedure body's lowering renames: those of its copied inputs. -/
@[expose] def xsOf (p : Procedure) (b : Body) : List String := (copiedInputs p b).map (·.1.name)

/-! ## Commands -/

/-- A command of the input from `s` is simulated by its renaming in the output from a related
state, to a related state, which records the same exception. -/
@[expose] def CmdGoal (prog prog' : Program) (s : CState) (c : IRCmd) (s₁ : CState)
    (evs : Trace Core.Expression) : Prop :=
  ∀ xs s' ann, CmdOK xs c → CmdTyped prog.ctx ann c →
    TypedStore s.env.factory ann s.env.store →
    WellFormedSemanticEval (P := Core.Expression) s.env.factory → StRel xs s s' →
    ∃ s₁' evs', EvalIRCmd prog'.ctx s' (renameCmd xs c) s₁' evs' ∧ EvRel evs evs' ∧
      StRel xs s₁ s₁'

/-- A call of the input from `s` is simulated by its renaming in the output from a related state,
to a related state, which records the same exception. -/
@[expose] def CallGoal (prog prog' : Program) (s : CState) (lhs : List Core.Expression.Ident)
    (n : ProcName) (args : List Expr) (md : MD) (s₁ : CState) (evs : Trace Core.Expression) :
    Prop :=
  ∀ xs s' ann, (∀ x ∈ lhs, copyPrefix.isPrefixOf x.name = false) → (∀ e ∈ args, PureOK e) →
    CallArgsTyped prog.ctx ann lhs n args → TypedStore s.env.factory ann s.env.store →
    WellFormedSemanticEval (P := Core.Expression) s.env.factory → StRel xs s s' →
    ∃ s₁' evs', CallProc prog'.ctx s' (lhs.map (renameVar xs)) n (args.map (renameExpr xs)) md
      s₁' evs' ∧ EvRel evs evs' ∧ StRel xs s₁ s₁'

/-- The output's result of a body holds the input's with the copies of the names `xs`: both
return normally, or both end with the same exception, in related states. -/
@[expose] def ResRel (xs : List String) : RunResult → RunResult → Prop
  | .returned s, .returned s' => StRel xs s s'
  | .raised s v, .raised s' v' => v' = v ∧ StRel xs s s'
  | _, _ => False

/-- A run of a body of a procedure of the input, from an entry state that records no exception,
binds the inputs, the inputs at values of their types, only safe references and no name with the
prefix of the copies, whose entry stamps bind the inputs and which records no snapshot, is
simulated by a run of the lowered procedure from the same state, to a related result. -/
@[expose] def BodyGoal (prog prog' : Program) (p : Procedure) (s₀ : CState)
    (evs : Trace Core.Expression) (r : RunResult) : Prop :=
  ∀ p' b, p ∈ prog.ctx.procedures → copyInputs p = .ok p' →
    p.body = some b → WellFormedSemanticEval (P := Core.Expression) s₀.env.factory →
    s₀.exn = none → TypedStore s₀.env.factory (declAnn prog.ctx p b) s₀.env.store →
    StoreSafe s₀.env.factory s₀.heap s₀.env.store →
    (∀ xt ∈ p.inputs, ∀ v, s₀.env.store xt.1 = some v →
      HasVal.valueOfTy (P := Core.Expression) s₀.env.factory v (eraseTy prog.ctx xt.2)) →
    (∀ xt ∈ p.inputs, (s₀.env.store xt.1).isSome) →
    (∀ xt ∈ p.inputs, (s₀.times.entry.store xt.1).isSome) →
    (∀ l, s₀.times.snapshots l = none) →
    (∀ y : Core.Expression.Ident, copyPrefix.isPrefixOf y.name = true → s₀.env.store y = none) →
    ∃ r' evs', RunBody prog'.ctx p' s₀ evs' r' ∧ EvRel evs evs' ∧ ResRel (xsOf p b) r r'

/-- A run of the input in the CFG of a frame, from a configuration that records no exception, is
simulated by a run of the output in the CFG of a related frame from a related configuration, to a
related configuration. -/
@[expose] def CfgGoal (prog prog' : Program) (c : CConfig) (evs : Trace Core.Expression)
    (c₂ : CConfig) : Prop :=
  ∀ xs fr fr' f ann, FrRel xs fr fr' → WellFormedSemanticEval (P := Core.Expression) f →
    c.NoExn → c.Typed prog.ctx f ann → ∀ c', CfgRel prog prog' xs fr fr' c c' →
    ∃ c₂' evs', ReflTransTrace (StepCortex prog'.ctx (EvalIRCmd prog'.ctx)) c' evs' c₂' ∧
      EvRel evs evs' ∧ CfgRel prog prog' xs fr fr' c₂ c₂'

/-- The copy of a name is not named `readHeapVar`. -/
private theorem copyName_ne_heap (y : Core.Expression.Ident) : (copyName y).name ≠ readHeapVar :=
  fun he => by
    have h := congrArg String.toList he
    simp [copyName, copyPrefix, readHeapVar, String.toList_append] at h

/-- The copy of a name is neither named `readHeapVar` nor an `old` name. -/
private theorem copyName_not_heapOld (y : Core.Expression.Ident) :
    ((copyName y).name == readHeapVar || Core.CoreIdent.isOldIdent (copyName y)) = false := by
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨copyName_ne_heap y,
    Bool.eq_false_iff.2 (Core.not_isOldIdent_of_ne_mkOld _ fun s he => ?_)⟩
  have h := congrArg (fun i => i.name.toList) he
  simp [copyName, copyPrefix, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr,
    String.toList_append] at h

/-- The heap variable has no prefix of the copies. -/
theorem heap_noCopy : copyPrefix.isPrefixOf heapIdent.name = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  unfold String.isPrefixOf at h
  rw [String.startsWith_string_iff] at h
  simp [copyPrefix, heapIdent] at h

/-- The copy of a name is not the heap variable. -/
private theorem copyName_ne_heapIdent (y : Core.Expression.Ident) : copyName y ≠ heapIdent :=
  fun he => copyName_ne_heap y (by rw [he]; rfl)

/-- A name of `xs`, without the heap variable, is not the heap variable. -/
private theorem ne_heapIdent {xs : List String} (hh : heapIdent.name ∉ xs)
    {y : Core.Expression.Ident} (hy : y.name ∈ xs) : y ≠ heapIdent :=
  fun he => hh (he ▸ hy)

/-- The heap variable, renamed by names without it, is itself. -/
theorem renameVar_heapIdent {xs : List String} (hh : heapIdent.name ∉ xs) :
    renameVar xs heapIdent = heapIdent := by
  simp [renameVar, hh]

/-- Renaming names without the heap variable and the `old` names (`NamesKept`) keeps whether an
erased expression reads `$heap` or an `old` name, for an expression whose snapshot labels have no
`$` (`labelsClean`) and whose variables are no `IsStampName`. The program has no state-reading
function. -/
private theorem anyHeap_rename (Γ : UnorderedProgram) (hS : Γ.stateFunctions = [])
    {xs : List String} (hh : NamesKept xs) {e : Expr} (hl : labelsClean e = true)
    (hn : ∀ y ∈ LocExpr.fvs e, IsStampName y = false) :
    (HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ (renameExpr xs e))).any
        (fun x => x.name == readHeapVar || Core.CoreIdent.isOldIdent x) =
      (HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ e)).any
        (fun x => x.name == readHeapVar || Core.CoreIdent.isOldIdent x) := by
  have hold : ∀ l w, (Core.CoreIdent.isOldIdent (labelIdent l w)) = true := fun _ _ =>
    (Core.isOldIdent_iff_exists_mkOld _).2 ⟨_, rfl⟩
  rw [eraseExpr_renameExpr Γ hS hh hl hn]
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, HasFvars.getFvars]
  rw [getVars_eq_freeVars_idents, getVars_eq_freeVars_idents]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨⟨x, ty⟩, hx, rfl⟩, hxe⟩
    rcases LExpr.mem_freeVars_substFvarsBy hx with ⟨h, -⟩ | ⟨y, tyy, r, hy, hl, hr⟩
    · exact ⟨x, ⟨(x, ty), h, rfl⟩, hxe⟩
    · simp only [renameLook, Option.map_eq_some_iff] at hl
      obtain ⟨y', hy', rfl⟩ := hl
      simp only [LExpr.freeVars_read, LocShape.toVar?_identifier, Option.toList_some,
        List.map_cons, List.map_nil, LocShape.children_identifier, List.flatMap_nil,
        List.append_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hr
      refine ⟨y, ⟨(y, tyy), hy, rfl⟩, ?_⟩
      unfold renamed? at hy'
      split at hy'
      · cases hy'
        rw [hr.1, copyName_not_heapOld] at hxe
        cases hxe
      · split at hy'
        · next l w hlw => rw [labelOf?_sound hlw, hold, Bool.or_true]
        · cases hy'
  · rintro ⟨_, ⟨⟨x, ty⟩, hx, rfl⟩, hxe⟩
    have hn : x.name ∉ xs := by
      rcases Bool.or_eq_true_iff.1 hxe with h | h
      · rw [beq_iff_eq.1 h]; exact hh.1
      · obtain ⟨s, rfl⟩ := (Core.isOldIdent_iff_exists_mkOld _).1 h
        exact hh.2 ⟨s, ()⟩
    cases hr : renamed? xs x with
    | none =>
      exact ⟨x, ⟨(x, ty), (LExpr.mem_freeVars_substFvarsBy_of hx).1 (by simp [renameLook, hr]),
        rfl⟩, hxe⟩
    | some x' =>
      refine ⟨x', ⟨(x', none), (LExpr.mem_freeVars_substFvarsBy_of hx).2
        (.read Core.coreLoc x' none)
        (by simp [renameLook, hr]) _ (by simp), rfl⟩, ?_⟩
      unfold renamed? at hr
      rw [ite_eq_right (by simpa using hn)] at hr
      split at hr
      · split at hr
        · cases hr
          rw [hold, Bool.or_true]
        · cases hr
      · cases hr

/-- Renaming names without the heap variable keeps whether the erasure of a base command reads
`$heap`, for a command whose expressions have snapshot labels without `$` (`labelsClean`) and
variables that are no `IsStampName`. The program has no state-reading function. -/
theorem readsHeap_rename {Γ Γ' : UnorderedProgram} (he : eraseExpr Γ' = eraseExpr Γ)
    (hS : Γ.stateFunctions = [])
    {xs : List String} (hh : NamesKept xs) {c : Cmd CortexExpression}
    (hsn : ∀ e ∈ (IRCmd.cmd c).exprs, labelsClean e = true ∧
      ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, IsStampName x = false) :
    (eraseCmd Γ' (renameBaseCmd xs c)).readsHeap = (eraseCmd Γ c).readsHeap := by
  cases c with
  | init => rfl
  | set l _ _ => cases l <;> rfl
  | assert _ e _ | check _ e _ | assume _ e _ | cover _ e _ =>
    simp only [renameBaseCmd, eraseCmd, Cmd.readsHeap, he]
    have h := hsn e (by simp [IRCmd.exprs])
    exact anyHeap_rename Γ hS hh h.1 h.2

mutual
/-- Renaming at a stamp keeps whether an expression at that stamp reads a location that is not a
variable. -/
theorem hasRead_renameExpr (xs : List String) (rd : ReadsOf) :
    ∀ (e : Expr) (s : StateLabel := .current),
    LocExpr.hasRead (renameExpr xs e s) s rd = LocExpr.hasRead e s rd
  | .const _ _, _ | .op _ _ _, _ | .bvar _ _, _ => by simp [renameExpr, LocExpr.hasRead]
  | .read m l ty, s => hasRead_renameExpr_read xs rd m ty l s
  | .abs _ _ _ e, s => by simp only [renameExpr, LocExpr.hasRead, hasRead_renameExpr xs rd e s]
  | .quant _ _ _ _ a b, s | .app _ a b, s | .eq _ a b, s => by
    simp only [renameExpr, LocExpr.hasRead, hasRead_renameExpr xs rd a s,
      hasRead_renameExpr xs rd b s]
  | .ite _ c a b, s => by
    simp only [renameExpr, LocExpr.hasRead, hasRead_renameExpr xs rd c s,
      hasRead_renameExpr xs rd a s, hasRead_renameExpr xs rd b s]
/-- Renaming at a stamp keeps whether a read at that stamp reads a location that is not a
variable. -/
theorem hasRead_renameExpr_read (xs : List String) (rd : ReadsOf) (m : Core.ExpressionMetadata)
    (ty : Option LMonoTy) : ∀ (l : Location) (s : StateLabel := .current),
    LocExpr.hasRead (renameExpr xs (.read m l ty) s) s rd = LocExpr.hasRead (.read m l ty) s rd
  | .var z, s => by
    cases s <;> by_cases hc : z.name ∈ xs <;>
      simp [renameExpr, renameRead, hc, LocExpr.hasRead, Location.hasRead]
  | .field .., _ | .elem .., _ => by
    simp [renameExpr, renameRead, LocExpr.hasRead, Location.hasRead]
  | .stateAt e t, _ => by
    simpa [renameExpr, renameRead, LocExpr.hasRead, Location.hasRead] using
      hasRead_renameExpr xs rd e t
end

/-- Renaming keeps whether a base command reads a location that is not a variable. -/
theorem cmdHasRead_rename (xs : List String) (rd : ReadsOf) (c : Cmd CortexExpression) :
    cmdHasRead (renameBaseCmd xs c) rd = cmdHasRead c rd := by
  cases c with
  | init _ _ e _ | set _ e _ =>
    cases e <;> simp [renameBaseCmd, cmdHasRead, rhsHasRead, mapExprOrNondet, hasRead_renameExpr]
  | assert | check | assume | cover => simp [renameBaseCmd, cmdHasRead, hasRead_renameExpr]

/-- Renaming keeps a base command from writing a location that is not a variable. -/
theorem NoLocWrite.rename {xs : List String} {c : Cmd CortexExpression} (h : NoLocWrite c) :
    NoLocWrite (renameBaseCmd xs c) := by
  intro l r md hc hn
  cases c with
  | set l₀ e md₀ =>
    obtain ⟨x, rfl⟩ := h.set_var
    cases hc
    simp [renameLoc, CortexExpression, Location.toIdent?] at hn
  | _ => cases hc

/-- The input and the output read the same names at each read key. -/
theorem SimCtx.sfReads_eq {prog prog' : Program} (hc : SimCtx prog prog') :
    prog'.ctx.sfReads = prog.ctx.sfReads := by
  rw [hc.ctx']
  exact UnorderedProgram.sfReads_congr rfl
    (binderTags_congr (HeapExplicit.eraseMono_congr rfl rfl) rfl)
    (quantRange_congr (HeapExplicit.eraseMono_congr rfl rfl) rfl rfl rfl)

/-- A base command of the input is simulated (`CmdGoal`). -/
private theorem cmdGoal_base {prog prog' : Program} (hc : SimCtx prog prog') {s s₁ : CState}
    {c : Cmd CortexExpression} {evs : Trace Core.Expression}
    (h : EvalCState s.env.factory s (eraseCmd prog.ctx c) s₁ evs)
    (hsafe : ∀ x v, s₁.env.store x = some v → s.env.store x ≠ some v →
      WriteSafe s.env.factory s.heap v)
    (hr : (eraseCmd prog.ctx c).readsHeap = false) (hn : NoLocWrite c)
    (hrd : cmdHasRead c prog.ctx.sfReads = false ∨ s.env.store heapIdent ≠ none) :
    CmdGoal prog prog' s (.cmd c) s₁ evs := by
  rintro xs s' ann hok - - - hst
  obtain ⟨σ₁, hE, rfl⟩ := evalCState_iff.1 h
  have ht : eraseTy prog'.ctx = eraseTy prog.ctx := hc.eraseTy_eq
  obtain ⟨σ₁', evs', hE', hrel, hw⟩ :=
    baseCmd_sim hc.eraseExpr_eq ht hc.noState hst.heapKept hE hst.holds hok hr
  rw [← hst.factory] at hE'
  refine ⟨_, _, .baseState (evalCState_iff.2 ⟨_, hE', rfl⟩) (fun z w hz hzn => ?_)
    (by rw [readsHeap_rename hc.eraseExpr_eq hc.noState hst.heapKept hok.2.2.2.1, hr])
      (NoLocWrite.rename hn) ?_, hrel,
    ⟨hst.factory, hst.heap, hst.exn, ?_, ?_, ?_, hst.heapKept, hst.entry, hst.snaps,
      hst.entryBound⟩⟩
  · rcases hw with ⟨-, rfl⟩ | ⟨x, v, hx, rfl, rfl⟩
    · exact absurd hz hzn
    · by_cases hzx : z = renameVar xs x
      · subst hzx
        simp only [SemanticStore.update, ↓reduceIte, Option.some.injEq] at hz
        subst hz
        rw [hst.factory, hst.heap]
        refine (hsafe x _ (by simp [SemanticStore.update]) fun he => hzn ?_)
        exact (hst.holds.read hx).trans he
      · simp only [SemanticStore.update, hzx, ↓reduceIte] at hz
        exact absurd hz hzn
  · rw [hc.sfReads_eq, cmdHasRead_rename, ← renameVar_heapIdent hst.heapKept.1,
      hst.holds.read heap_noCopy]
    exact hrd
  · rcases hw with ⟨rfl, rfl⟩ | ⟨x, v, hx, rfl, rfl⟩
    · exact hst.holds
    · exact hst.holds.write hx v
  · intro y hy
    rcases hw with ⟨rfl, -⟩ | ⟨x, v, hx, rfl, -⟩
    · exact hst.free y hy
    · have hyx : y ≠ x := fun he => by rw [he, hx] at hy; cases hy
      simp only [SemanticStore.update, hyx, ↓reduceIte]
      exact hst.free y hy
  · intro y hy
    rcases hw with ⟨rfl, -⟩ | ⟨x, v, -, rfl, -⟩
    · exact hst.bound y hy
    · by_cases hyx : y = x
      · simp [SemanticStore.update, hyx]
      · simp only [SemanticStore.update, hyx, ↓reduceIte]
        exact hst.bound y hy

/-- The stores with `$heap` bound to a heap where they do not bind it hold the copies of the
names `xs` when the stores do and the input's binds every name of `xs`. -/
private theorem Holds.heapStore {xs : List String} {σ σ' : Store} (h : Holds xs σ σ')
    (hb : ∀ y : Core.Expression.Ident, y.name ∈ xs → (σ y).isSome) (hp : SemValue) :
    Holds xs (heapStore σ hp) (heapStore σ' hp) := by
  refine ⟨fun y hy hn => by simp only [Sem.heapStore, h.1 y hy hn], fun x hx => ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hb x hx)
  simp only [Sem.heapStore, h.2 x hx, hv, Option.some_or, copyName_ne_heap x]

/-- Two names are the same when their `old` names are. -/
private theorem oldIdent_inj {z w : Core.Expression.Ident} (h : oldIdent z = oldIdent w) : z = w :=
  HeapExplicit.ident_ext (by simpa [oldIdent, Core.CoreIdent.mkOld] using h)

/-- The stores of an annotation (`Stamps.bind`) at stamps `T` and `T'` with the same entry state,
from stores that hold the copies of the names `xs` (`Holds`), hold them at a name without the
prefix of the copies that is no name at a snapshot label and the `old` name only of names without
that prefix: for names `xs` without the heap variable and the `old` names, whose entry values `T`
binds. -/
private theorem Holds.bind {xs : List String} {σ σ' : Store} (h : Holds xs σ σ')
    (hh : NamesKept xs) {T T' : Stamps} (hT : T'.entry = T.entry)
    (hE : ∀ y : Core.Expression.Ident, y.name ∈ xs → (T.entry.store y).isSome)
    {x : Core.Expression.Ident} (hx : copyPrefix.isPrefixOf x.name = false)
    (hl : ¬ ∃ l w, x = labelIdent l w)
    (ho : ∀ z, x = oldIdent z → copyPrefix.isPrefixOf z.name = false) :
    (x.name ∉ xs → T'.bind σ' x = T.bind σ x) ∧
      (x.name ∈ xs → T'.bind σ' (copyName x) = T.bind σ x) := by
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · unfold Stamps.bind
    rw [hT]
    split
    · next l w h' => exact absurd ⟨l, w, labelOf?_sound h'⟩ hl
    · split
      · next z hz =>
        simp only [EntryVals.read]
        split
        · rfl
        · by_cases hzn : z.name ∈ xs
          · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hE _ hzn)
            simp [hv]
          · rw [h.1 _ (ho _ (oldOf?_sound hz)) hzn]
      · exact h.1 x hx hn
  · rw [Stamps.bind_of_ne (copyName_ne_oldIdent x),
      Stamps.bind_of_ne fun z hz => hh.2 z (hz ▸ hn)]
    exact h.2 x hn

/-- The stores of an annotation (`Stamps.bind`) at stamps whose snapshots hold the input's with
the copies of the names `xs` (`SnapHolds`), from stores that hold the copies, have at the name at
a snapshot label without `$` of the renaming of a name without the prefix of the copies the value
the input's has at the name at that label of the name, for names `xs` without the heap
variable. -/
private theorem Holds.bindLabel {xs : List String} {σ σ' : Store} (h : Holds xs σ σ')
    (hh : NamesKept xs) {T T' : Stamps}
    (hT : ∀ l, Option.Rel (SnapHolds xs) (T.snapshots l) (T'.snapshots l)) {l : String}
    (hl : '$' ∉ l.toList) {y : Core.Expression.Ident}
    (hy : copyPrefix.isPrefixOf y.name = false) :
    T'.bind σ' (labelIdent l (renameVar xs y)) = T.bind σ (labelIdent l y) := by
  rw [Stamps.bind_labelIdent _ _ hl, Stamps.bind_labelIdent _ _ hl]
  have h3 := hT l
  revert h3
  cases T.snapshots l <;> cases T'.snapshots l <;> intro h3 <;> cases h3
  · exact h.read hy
  · rename_i E E' hE
    simp only [EntryVals.read]
    by_cases hyx : y.name ∈ xs
    · have h1 : renameVar xs y = copyName y := by simp [renameVar, hyx]
      rw [h1, ite_eq_right (copyName_ne_heapIdent y), ite_eq_right (ne_heapIdent hh.1 hyx),
        hE.2.2 y hyx,
        h.2 y hyx]
    · have h1 : renameVar xs y = y := by simp [renameVar, hyx]
      rw [h1, hE.2.1 y hy hyx, h.1 y hy hyx, hE.1]

mutual
/-- A name that the erasure of an expression whose snapshot labels have no `$` (`labelsClean`)
reads at the ambient stamp `s` is the name (`StateLabel.ident`) at a stamp of a variable the
expression reads or of the heap, where the stamp is `s` or has no label with `$`. -/
private theorem hfvs_label {rd : ReadsOf} (hrd : ∀ n, ∀ y ∈ rd n, y = heapIdent) :
    ∀ (e : Expr) (s : StateLabel) (x : Core.Expression.Ident), x ∈ LocExpr.hfvs e s rd →
    labelsClean e = true →
    ∃ t y, x = t.ident y ∧ (y ∈ LocExpr.fvs e ∨ y = heapIdent) ∧
      (t = s ∨ ∀ l, t = .custom l → '$' ∉ l.toList)
  | .const _ _, _, x, h, _ | .bvar _ _, _, x, h, _ => by simp [LocExpr.hfvs] at h
  | .op _ _ _, s, x, h, _ => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (by simpa [LocExpr.hfvs] using h)
    exact ⟨s, y, rfl, .inr (hrd _ y hy), .inl rfl⟩
  | .read m l ty, s, x, h, hc => hfvs_labelLoc hrd m ty l s x (by simpa [LocExpr.hfvs] using h) hc
  | .abs _ _ _ e, s, x, h, hc => by
    obtain ⟨t, y, h1, h2, h3⟩ := hfvs_label hrd e s x (by simpa [LocExpr.hfvs] using h) hc
    exact ⟨t, y, h1, by simpa [LocExpr.fvs] using h2, h3⟩
  | .quant _ _ _ _ a b, s, x, h, hc => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    simp only [labelsClean, Bool.and_eq_true] at hc
    rcases h with (h | h) | h
    · obtain ⟨t, y, h1, h2, h3⟩ := hfvs_label hrd a s x h hc.1
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      exact ⟨s, y, rfl, .inr (hrd _ y hy), .inl rfl⟩
    · obtain ⟨t, y, h1, h2, h3⟩ := hfvs_label hrd b s x h hc.2
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
  | .app _ a b, s, x, h, hc | .eq _ a b, s, x, h, hc => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    simp only [labelsClean, Bool.and_eq_true] at hc
    rcases h with h | h
    · obtain ⟨t, y, h1, h2, h3⟩ := hfvs_label hrd a s x h hc.1
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
    · obtain ⟨t, y, h1, h2, h3⟩ := hfvs_label hrd b s x h hc.2
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
  | .ite _ c a b, s, x, h, hc => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    simp only [labelsClean, Bool.and_eq_true] at hc
    rcases h with (h | h) | h
    · obtain ⟨t, y, h1, h2, h3⟩ := hfvs_label hrd c s x h hc.1.1
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
    · obtain ⟨t, y, h1, h2, h3⟩ := hfvs_label hrd a s x h hc.1.2
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
    · obtain ⟨t, y, h1, h2, h3⟩ := hfvs_label hrd b s x h hc.2
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
/-- `hfvs_label` for the read of a location. -/
private theorem hfvs_labelLoc {rd : ReadsOf} (hrd : ∀ n, ∀ y ∈ rd n, y = heapIdent)
    (m : Core.ExpressionMetadata) (ty : Option Lambda.LMonoTy) :
    ∀ (l : Location) (s : StateLabel) (x : Core.Expression.Ident), x ∈ Location.hfvs l s rd →
    labelsCleanLoc l = true →
    ∃ t y, x = t.ident y ∧ (y ∈ LocExpr.fvs (.read m l ty) ∨ y = heapIdent) ∧
      (t = s ∨ ∀ l, t = .custom l → '$' ∉ l.toList)
  | .var z, s, x, h, _ => by
    simp only [Location.hfvs, List.mem_singleton] at h
    exact ⟨s, z, h, .inl (by simp [LocShape.vars, Location.selfVars]), .inl rfl⟩
  | .field r f, s, x, h, hc => by
    simp only [Location.hfvs, List.mem_cons] at h
    simp only [labelsCleanLoc] at hc
    rcases h with rfl | h
    · exact ⟨s, heapIdent, rfl, .inr rfl, .inl rfl⟩
    · obtain ⟨t, y, h1, h2, h3⟩ := hfvs_label hrd r s x h hc
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [h2], h3⟩
  | .elem a i, s, x, h, hc => by
    simp only [Location.hfvs, List.mem_cons, List.mem_append] at h
    simp only [labelsCleanLoc, Bool.and_eq_true] at hc
    rcases h with rfl | h | h
    · exact ⟨s, heapIdent, rfl, .inr rfl, .inl rfl⟩
    · obtain ⟨t, y, h1, h2, h3⟩ := hfvs_label hrd a s x h hc.1
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [h2], h3⟩
    · obtain ⟨t, y, h1, h2, h3⟩ := hfvs_label hrd i s x h hc.2
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [h2], h3⟩
  | .stateAt e t, s, x, h, hc => by
    simp only [Location.hfvs] at h
    have ht : labelsClean e = true ∧ ∀ l, t = .custom l → '$' ∉ l.toList := by
      cases t <;> simp_all [labelsCleanLoc]
    obtain ⟨t', y, h1, h2, h3⟩ := hfvs_label hrd e t x h ht.1
    refine ⟨t', y, h1, by rcases h2 with h2 | h2 <;> simp [h2], .inr ?_⟩
    rcases h3 with rfl | h3
    · exact ht.2
    · exact h3
end

/-- The stores of an annotation (`Stamps.bind`) of related states, with `$heap` bound to the
heap, have at the renaming (`renamed?`) of a name the erasure of an expression reads the value the
input's has at the name, for an expression whose snapshot labels have no `$` (`labelsClean`) and
whose variables have no prefix of the copies and are no `IsStampName`. -/
private theorem StRel.bind {xs : List String} {s s' : CState} (hst : StRel xs s s') {e : Expr}
    (hl : labelsClean e = true)
    (hcf : ∀ x ∈ LocExpr.fvs e, copyPrefix.isPrefixOf x.name = false)
    (hsn : ∀ x ∈ LocExpr.fvs e, IsStampName x = false) {x : Core.Expression.Ident}
    {rd : ReadsOf} (hrd : ∀ n, ∀ y ∈ rd n, y = heapIdent) (hx : x ∈ LocExpr.hfvs e .current rd) :
    s'.times.bind (heapStore s'.env.store s'.heap) ((renamed? xs x).getD x) =
      s.times.bind (heapStore s.env.store s.heap) x := by
  have hH := hst.holds.heapStore hst.bound s.heap
  rw [hst.heap]
  obtain ⟨t, y, rfl, hy, ht⟩ := hfvs_label hrd e .current x hx hl
  have hyc : copyPrefix.isPrefixOf y.name = false ∧ IsStampName y = false := by
    rcases hy with hy | rfl
    · exact ⟨hcf y hy, hsn y hy⟩
    · exact ⟨heap_noCopy, isStampName_heap⟩
  have ht' : ∀ l, t = .custom l → '$' ∉ l.toList := by
    rcases ht with rfl | ht
    · exact fun _ => nofun
    · exact ht
  rw [renamed?_stamp hst.heapKept ht' hyc.2]
  cases t with
  | entry =>
    rw [ite_eq_left rfl]
    refine (hH.bind hst.heapKept hst.entry hst.entryBound (copyPrefix_oldIdent y)
      (fun ⟨l, w, he⟩ => oldIdent_ne_labelIdent hyc.2 l w he) fun z hz => ?_).1
      (hst.heapKept.2 y)
    rw [← oldIdent_inj hz]
    exact hyc.1
  | current =>
    rw [ite_eq_right nofun]
    have hb := hH.bind hst.heapKept hst.entry hst.entryBound hyc.1 (not_labelIdent hyc.2)
      fun z hz => copyPrefix_of_oldIdent hyc.2 hz
    by_cases hyx : y.name ∈ xs
    · simpa [renameVar, hyx] using hb.2 hyx
    · simpa [renameVar, hyx] using hb.1 hyx
  | custom l =>
    rw [ite_eq_right nofun]
    exact hH.bindLabel hst.heapKept hst.snaps (ht' l rfl) hyc.1


/-- A name that the erasure of an expression without a snapshot label reads, when the variables
of the expression have no prefix of the copies and are no `IsStampName`, has no prefix of the
copies, is no name at a snapshot label and is the `old` name only of names without the prefix of
the copies. -/
private theorem hfvs_stampOK {e : Expr} (hnc : e.noCustomStamp = true)
    (hcf : ∀ x ∈ LocExpr.fvs e, copyPrefix.isPrefixOf x.name = false)
    (hsn : ∀ x ∈ LocExpr.fvs e, IsStampName x = false) {x : Core.Expression.Ident}
    {rd : ReadsOf} (hrd : ∀ n, ∀ y ∈ rd n, y = heapIdent) (hx : x ∈ LocExpr.hfvs e .current rd) :
    copyPrefix.isPrefixOf x.name = false ∧ (¬ ∃ l w, x = labelIdent l w) ∧
      ∀ z, x = oldIdent z → copyPrefix.isPrefixOf z.name = false := by
  have hheap : IsStampName heapIdent = false := by
    simp only [IsStampName, Bool.or_eq_false_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> refine Bool.eq_false_iff.2 fun h => ?_ <;>
      simpa [heapIdent] using isPrefixOf_iff.1 h
  obtain ⟨t, y, rfl, hy, ht⟩ := LocExpr.hfvs_stamp hrd e .current x hx hnc
  have hyc : copyPrefix.isPrefixOf y.name = false ∧ IsStampName y = false := by
    rcases hy with hy | rfl
    · exact ⟨hcf y hy, hsn y hy⟩
    · exact ⟨heap_noCopy, hheap⟩
  have hcur : copyPrefix.isPrefixOf y.name = false ∧ (¬ ∃ l w, y = labelIdent l w) ∧
      ∀ z, y = oldIdent z → copyPrefix.isPrefixOf z.name = false :=
    ⟨hyc.1, not_labelIdent hyc.2, fun z hz => copyPrefix_of_oldIdent hyc.2 hz⟩
  rcases ht with rfl | rfl | rfl
  · exact hcur
  · refine ⟨copyPrefix_oldIdent y, fun ⟨l, w, he⟩ => oldIdent_ne_labelIdent hyc.2 l w he,
      fun z hz => ?_⟩
    rw [← oldIdent_inj hz]
    exact hyc.1
  · exact hcur

/-- A check of the input that reads `$heap` is simulated (`CmdGoal`), by a check that reads
`$heap`, which the renaming keeps, in the store with `$heap` bound and the names of the time
stamps bound (`Stamps.bind`), which the related states share. -/
private theorem cmdGoal_check {prog prog' : Program} (hc : SimCtx prog prog') {s : CState}
    {c : Cmd CortexExpression} {σ : Store} {evs : Trace Core.Expression}
    (hr : (eraseCmd prog.ctx c).readsHeap = true)
    (h : EvalCmdE Core.Expression s.env.factory (s.checkStore (heapStore s.env.store s.heap))
      (eraseCmd prog.ctx c) σ evs) :
    CmdGoal prog prog' s (.cmd c) s evs := by
  rintro xs s' ann hok - - - hst
  have hr' : (eraseCmd prog'.ctx (renameBaseCmd xs c)).readsHeap = true := by
    rw [readsHeap_rename hc.eraseExpr_eq hc.noState hst.heapKept hok.2.2.2.1, hr]
  unfold CState.checkStore at h
  obtain ⟨hcf, -, -, hsn, -⟩ := hok
  have hev : ∀ e, e ∈ (IRCmd.cmd c).exprs →
      Core.Expression.eval s'.env.factory (s'.times.bind (heapStore s'.env.store s'.heap))
        (eraseExpr prog'.ctx (renameExpr xs e)) =
      Core.Expression.eval s.env.factory (s.times.bind (heapStore s.env.store s.heap))
        (eraseExpr prog.ctx e) := fun e he => by
    rw [hst.factory, hc.eraseExpr_eq]
    refine eval_renameExpr_on hc.noState hst.heapKept (hsn e he).1 (hsn e he).2 fun x hx => ?_
    exact hst.bind (hsn e he).1 (hcf e he) (hsn e he).2
      (fun _ _ h => mem_sfReads_nil hc.noState h) hx
  cases c with
  | init _ _ _ _ => simp [eraseCmd, Cmd.readsHeap] at hr
  | set x _ _ => cases x <;> simp [eraseCmd, Cmd.readsHeap, HasFvars.getFvars] at hr
  | assert l e md =>
    cases h
    refine ⟨_, _, .check hr' .eval_assert, ?_, hst⟩
    exact .cons ⟨rfl, rfl, hst.factory, hev e (.head _)⟩
      (.cons ⟨rfl, rfl, hst.factory, hev e (.head _)⟩ .nil)
  | check l e md =>
    cases h
    refine ⟨_, _, .check hr' .eval_check, ?_, hst⟩
    exact .cons ⟨rfl, rfl, hst.factory, hev e (.head _)⟩ .nil
  | assume l e md =>
    cases h
    refine ⟨_, _, .check hr' .eval_assume, ?_, hst⟩
    exact .cons ⟨rfl, rfl, hst.factory, hev e (.head _)⟩ .nil
  | cover l e md =>
    cases h
    refine ⟨_, _, .check hr' .eval_cover, ?_, hst⟩
    exact .cons ⟨rfl, rfl, hst.factory, hev e (.head _)⟩ .nil


/-- A snapshot of the input is simulated (`CmdGoal`): the input and its renaming record their
related states under the same label. -/
private theorem cmdGoal_snapshot {prog prog' : Program} {s : CState} {l : String} {md : MD} :
    CmdGoal prog prog' s (.snapshot l md)
      { s with times := s.times.record l s.env.store s.heap } [] := by
  intro xs s' _ _ _ _ _ hst
  refine ⟨_, [], .snapshot, .nil, { hst with snaps := fun l' => ?_ }⟩
  simp only [Stamps.record]
  split
  · exact .some ⟨hst.heap, hst.holds⟩
  · exact hst.snaps l'

/-- A call command of the input is simulated (`CmdGoal`), when its call is (`CallGoal`). -/
private theorem cmdGoal_call {prog prog' : Program} {s s₁ : CState} {lhs : List Core.Expression.Ident}
    {n : ProcName} {args : List Expr} {md : MD} {evs : Trace Core.Expression}
    (ih : CallGoal prog prog' s lhs n args md s₁ evs) :
    CmdGoal prog prog' s (.call lhs n args md) s₁ evs := by
  intro xs s' ann hok hty hts hwf hst
  obtain ⟨s₁', evs', hcall, hrel, hst'⟩ := ih xs s' ann (fun x hx => hok.2.1 x hx)
    (fun e he => hok.pure hok.2.2.2.2 e he) hty.2.1 hts hwf hst
  exact ⟨s₁', evs', .call hcall, hrel, hst'⟩

/-- Writing a value to a name without the prefix of the copies, and to its renaming, in related
states gives related states. -/
theorem StRel.write {xs : List String} {s s' : CState} (h : StRel xs s s')
    {x : Core.Expression.Ident} (hx : copyPrefix.isPrefixOf x.name = false) (v : SemValue) :
    StRel xs { s with env := { s.env with store := s.env.store.update x v } }
      { s' with env := { s'.env with store := s'.env.store.update (renameVar xs x) v } } := by
  refine ⟨h.factory, h.heap, h.exn, h.holds.write hx v, fun y hy => ?_, fun y hy => ?_,
    h.heapKept, h.entry, h.snaps, h.entryBound⟩
  · have hyx : y ≠ x := fun he => by rw [he, hx] at hy; cases hy
    simp only [SemanticStore.update, hyx, ↓reduceIte]
    exact h.free y hy
  · by_cases hyx : y = x
    · simp [SemanticStore.update, hyx]
    · simp only [SemanticStore.update, hyx, ↓reduceIte]
      exact h.bound y hy

/-- A write of a value to a name without the prefix of the copies is simulated by its write to
the renamed name, as for an assignment, to related states with the same heap after. -/
private theorem write_sim {xs : List String} {s s' : CState} (hrel : StRel xs s s')
    {x : Core.Expression.Ident} (hx : copyPrefix.isPrefixOf x.name = false) {w : SemValue}
    {σ₁ : Store} (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x w)
    (hu : UpdateState Core.Expression s.env.store x w σ₁) :
    ∃ σ₁', HasVal.valueOfStoredTy (P := Core.Expression) s'.env.factory s'.env.store
        (renameVar xs x) w ∧ UpdateState Core.Expression s'.env.store (renameVar xs x) w σ₁' ∧
      StRel xs { s with env := { s.env with store := σ₁ } }
        { s' with env := { s'.env with store := σ₁' } } := by
  obtain ⟨hs, rfl⟩ := updateState_eq hu
  obtain ⟨u, hu'⟩ := Option.isSome_iff_exists.1 hs
  exact ⟨_, by rw [hrel.factory]; exact storedTy_at hst (hrel.holds.read hx),
    updateState_update _ ((hrel.holds.read hx).trans hu'), hrel.write hx w⟩

/-- A renamed expression of the output evaluates in a related state as the input's. -/
private theorem ceval_sim {prog prog' : Program} (hc : SimCtx prog prog') {xs : List String}
    {s s' : CState} (hrel : StRel xs s s') {e : Expr}
    (he : PureOK e)
    {v : SemValue} (hv : ceval prog.ctx s.env.factory s.env.store e = some v) :
    ceval prog'.ctx s'.env.factory s'.env.store (renameExpr xs e) = some v := by
  rw [hc.ceval_eq, hrel.factory, ceval]
  exact (eval_renameExpr_pure hc.noState hrel.holds hrel.heapKept he.1 he.2.1 he.2.2).trans hv

/-- The initializer of a renamed list is the renamed initializer. -/
private theorem lookup_rename (xs : List String) (r : FieldRef) :
    ∀ inits : List (FieldRef × Expr),
      (inits.map fun (r, e) => (r, renameExpr xs e)).lookup r = (inits.lookup r).map (renameExpr xs)
  | [] => rfl
  | (a, e) :: inits => by
    simp only [List.map_cons, List.lookup_cons]
    split <;> simp [lookup_rename xs r inits]

/-- Renaming the initializers keeps the listed fields. -/
private theorem listedFields_rename (Γ : UnorderedProgram) (ty : TypeName) (xs : List String)
    (inits : List (FieldRef × Expr)) :
    listedFields Γ ty (inits.map fun (r, e) => (r, renameExpr xs e)) = listedFields Γ ty inits := by
  simp only [listedFields, lookup_rename, Option.isSome_map]

/-- An initializer found in a list is one of its expressions. -/
private theorem lookup_mem {r : FieldRef} {e : Expr} :
    ∀ {inits : List (FieldRef × Expr)}, inits.lookup r = some e → e ∈ inits.map Prod.snd
  | [], h => by cases h
  | (a, e') :: inits, h => by
    simp only [List.lookup_cons] at h
    split at h
    · cases h; exact .head _
    · exact .tail _ (lookup_mem h)

/-- The field writes of an allocation of the input are those of the renamed allocation in a
store that holds the copies. The program has no state-reading function. -/
private theorem newWrites_sim {Γ : UnorderedProgram} (hS : Γ.stateFunctions = []) {f : Fac}
    {xs : List String} {σ σ' : Store} (hσ : Holds xs σ σ') (hh : NamesKept xs)
    {h o : SemValue} {inits : List (FieldRef × Expr)}
    (hfv : ∀ e ∈ inits.map Prod.snd, PureOK e) :
    ∀ {fs : List (FieldRef × FieldDecl)} {h₁ h' : SemValue}, NewWrites Γ f σ h o inits fs h₁ h' →
      NewWrites Γ f σ' h o (inits.map fun (r, e) => (r, renameExpr xs e)) fs h₁ h'
  | [], _, _, hw => hw
  | (r, d) :: fs, _, _, ⟨e, w, h₂, hfd, hie, hev, hs, hty, hwr, hrest⟩ => by
    have hp := hfv _ (lookup_mem hie)
    exact ⟨renameExpr xs e, w, h₂, hfd, by rw [lookup_rename, hie]; rfl,
      (eval_renameExpr_pure hS hσ hh hp.1 hp.2.1 hp.2.2).trans hev, hs, hty, hwr,
      newWrites_sim hS hσ hh hfv hrest⟩

/-- The conjunction operator of Cortex expressions. -/
private theorem boolAnd_opExprL :
    (boolAndFunc (T := Core.CoreLParams)).opExprL (L := Location) =
      .op default ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))) := rfl

/-- Renaming the array and the index of a bounds check renames the check. -/
private theorem renameExpr_inBoundsT (xs : List String) (a i : Expr) :
    renameExpr xs (inBoundsT a i) = inBoundsT (renameExpr xs a) (renameExpr xs i) := by
  simp [renameExpr, inBoundsT, andT, intLeT, intLtT, lengthT, intLitT, apiCall, LExpr.mkApp,
    boolAnd_opExprL]

/-- The variables of the bounds check of `a` at `i` are those of `a` and of `i`. -/
theorem inBoundsT_fv {a i : Expr} {x : Core.Expression.Ident}
    (hx : x ∈ HasFvars.getFvars (P := CortexExpression) (inBoundsT a i)) :
    x ∈ HasFvars.getFvars (P := CortexExpression) a ∨
      x ∈ HasFvars.getFvars (P := CortexExpression) i := by
  simp [HasFvars.getFvars, inBoundsT, andT, intLeT, intLtT, lengthT, intLitT, apiCall,
    LExpr.mkApp, boolAnd_opExprL] at hx
  exact hx.symm

/-- The events of an element access of the input are related to those of the renamed access in
a related state. -/
private theorem boundsEvents_rel {prog prog' : Program} (hc : SimCtx prog prog')
    {xs : List String} {s s' : CState} (hrel : StRel xs s s') {a i : Expr}
    (ha : PureOK a) (hi : PureOK i) (f : Fac) (md : MD) :
    EvRel (boundsEvents prog.ctx f s.env.store s.heap a i md)
      (boundsEvents prog'.ctx f s'.env.store s'.heap (renameExpr xs a) (renameExpr xs i) md) := by
  unfold boundsEvents
  rw [hc.eraseExpr_eq, hrel.heap, ← renameExpr_inBoundsT]
  have hp : LocExpr.timePure (inBoundsT a i) = true := by
    simp [inBoundsT, andT, intLeT, intLtT, lengthT, intLitT, apiCall, LExpr.mkApp, boolAnd_opExprL,
      LocExpr.timePure, ha.2.1, hi.2.1]
  refine .cons ⟨rfl, rfl, rfl, eval_renameExpr_pure hc.noState
    (hrel.holds.heapStore hrel.bound s.heap) hrel.heapKept (fun x hx => ?_) hp fun x hx => ?_⟩ .nil
  · exact (inBoundsT_fv hx).elim (ha.1 x) (hi.1 x)
  · exact (inBoundsT_fv hx).elim (ha.2.2 x) (hi.2.2 x)

/-- An allocation of the input is simulated (`CmdGoal`). -/
private theorem cmdGoal_new {prog prog' : Program} (hc : SimCtx prog prog') {s : CState}
    {x : Core.Expression.Ident} {ty : TypeName} {inits : List (FieldRef × Expr)} {md : MD}
    {cd : CompositeDecl} {v h₁ h' : SemValue} {σ' : Store}
    (hcd : prog.ctx.findComposite? ty = some cd) (hn : NewObj s.env.factory s.heap ty v h₁)
    (hw : NewWrites prog.ctx s.env.factory s.env.store s.heap v inits
      (listedFields prog.ctx ty inits) h₁ h')
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x v)
    (hu : UpdateState Core.Expression s.env.store x v σ')
    (hov : ObjConstrained prog.ctx s.env.factory h' v) :
    CmdGoal prog prog' s (.new x ty inits md)
      { s with env := { s.env with store := σ' }, heap := h' } [] := by
  intro xs s' ann hok _ _ _ hrel
  obtain ⟨σ₁', hst', hu', hrel'⟩ := write_sim hrel (hok.2.1 x (.head _)) hst hu
  have hw' := newWrites_sim hc.noState hrel.holds hrel.heapKept
    (fun e he => hok.pure hok.2.2.2.2 e he) hw
  rw [← hrel.factory, ← hrel.heap] at hn hw'
  rw [← hc.newWrites_eq, ← hc.listedFields_eq, ← listedFields_rename _ _ xs inits] at hw'
  rw [← hrel.factory, ← hc.objConstrained_eq] at hov
  exact ⟨_, [], .new (hc.findComposite_eq ▸ hcd) hn hw' hst' hu' hov, EvRel.nil,
    hrel'.withHeap h'⟩

/-- The views of states with the same heap hold the copies when their stores do, for names `xs`
without the heap variable. -/
private theorem Holds.view {xs : List String} {s s' : CState}
    (h : Holds xs s.env.store s'.env.store) (hp : s'.heap = s.heap) (hh : NamesKept xs) :
    Holds xs s.view s'.view := by
  refine ⟨fun y hy hn => ?_, fun x hx => ?_⟩
  · simp only [CState.view, hp, h.1 y hy hn]
  · simp only [CState.view, ne_heapIdent hh.1 hx, copyName_ne_heapIdent x, ↓reduceIte]
    exact h.2 x hx

/-- The stores after a command run in the views of states hold the copies, for names `xs` without
the heap variable, when the stores of the states and the stores after the command do. -/
private theorem Holds.unview {xs : List String} {s s' : CState} {σ σ' : Store}
    (h : Holds xs s.env.store s'.env.store) (h₁ : Holds xs σ σ') (hh : NamesKept xs) :
    Holds xs (s.unview σ) (s'.unview σ') := by
  refine ⟨fun y hy hn => ?_, fun x hx => ?_⟩
  · by_cases hy' : y = heapIdent
    · subst hy'
      simp only [CState.unview, ↓reduceIte]
      exact h.1 _ heap_noCopy hh.1
    · simp only [CState.unview, hy', ↓reduceIte]
      exact h₁.1 y hy hn
  · simp only [CState.unview, ne_heapIdent hh.1 hx, copyName_ne_heapIdent x, ↓reduceIte]
    exact h₁.2 x hx

/-- A base command of the input that reads a location that is not a variable is simulated
(`CmdGoal`), in the views of the states. -/
private theorem cmdGoal_baseHeap {prog prog' : Program} (hc : SimCtx prog prog') {s : CState}
    {c : Cmd CortexExpression} {σ₁ : Store} {evs : Trace Core.Expression}
    (hrd : cmdHasRead c prog.ctx.sfReads = true) (hnone : s.env.store heapIdent = none)
    (h : EvalCmdE Core.Expression s.env.factory s.view (eraseCmd prog.ctx c) σ₁ evs)
    (hsafe : ∀ x v, σ₁ x = some v → s.view x ≠ some v → WriteSafe s.env.factory s.heap v)
    (hn : NoLocWrite c) (hr : (eraseCmd prog.ctx c).readsHeap = false) :
    CmdGoal prog prog' s (.cmd c) { s with env := { s.env with store := s.unview σ₁ } } evs := by
  rintro xs s' ann hok - - - hst
  have hh := hst.heapKept
  have hv := hst.holds.view hst.heap hh
  obtain ⟨σ₁', evs', hE', hrel, hw⟩ := baseCmd_sim hc.eraseExpr_eq hc.eraseTy_eq hc.noState hh h hv
      hok hr
  rw [← hst.factory] at hE'
  have hnone' : s'.env.store heapIdent = none := by
    rw [← renameVar_heapIdent hh.1, hst.holds.read heap_noCopy, hnone]
  refine ⟨_, _, .baseHeap (by rw [hc.sfReads_eq, cmdHasRead_rename]; exact hrd)
      hnone' hE' (fun z w hz hzn => ?_)
    (NoLocWrite.rename hn)
    (by rw [readsHeap_rename hc.eraseExpr_eq hc.noState hh hok.2.2.2.1, hr]), hrel,
    ⟨hst.factory, hst.heap, hst.exn, ?_, fun y hy => ?_, fun y hy => ?_, hh, hst.entry, hst.snaps,
      hst.entryBound⟩⟩
  · rcases hw with ⟨-, rfl⟩ | ⟨x, v, hx, rfl, rfl⟩
    · exact absurd hz hzn
    · by_cases hzx : z = renameVar xs x
      · subst hzx
        simp only [SemanticStore.update, ↓reduceIte, Option.some.injEq] at hz
        subst hz
        rw [hst.factory, hst.heap]
        exact hsafe x _ (by simp [SemanticStore.update]) fun he => hzn ((hv.read hx).trans he)
      · simp only [SemanticStore.update, hzx, ↓reduceIte] at hz
        exact absurd hz hzn
  · refine Holds.unview hst.holds ?_ hh
    rcases hw with ⟨rfl, rfl⟩ | ⟨x, v, hx, rfl, rfl⟩
    · exact hv
    · exact hv.write hx v
  · have hyh : y ≠ heapIdent := fun he => by rw [he, heap_noCopy] at hy; cases hy
    simp only [CState.unview, hyh, ↓reduceIte]
    rcases hw with ⟨rfl, -⟩ | ⟨x, v, hx, rfl, -⟩
    · simp only [CState.view, hyh, ↓reduceIte]
      exact hst.free y hy
    · have hyx : y ≠ x := fun he => by rw [he, hx] at hy; cases hy
      simp only [SemanticStore.update, hyx, CState.view, hyh, ↓reduceIte]
      exact hst.free y hy
  · have hyh : y ≠ heapIdent := ne_heapIdent hh.1 hy
    simp only [CState.unview, hyh, ↓reduceIte]
    rcases hw with ⟨rfl, -⟩ | ⟨x, v, -, rfl, -⟩
    · simp only [CState.view, hyh, ↓reduceIte]
      exact hst.bound y hy
    · by_cases hyx : y = x
      · simp [SemanticStore.update, hyx]
      · simp only [SemanticStore.update, hyx, CState.view, hyh, ↓reduceIte]
        exact hst.bound y hy

/-- A write of a location of the input that is not a variable is simulated (`CmdGoal`). -/
private theorem cmdGoal_setLoc {prog prog' : Program} (hc : SimCtx prog prog') {s s₁ : CState}
    {loc : Location} {rhs : ExprOrNondet CortexExpression} {md : MD}
    (hn : CortexExpression.toIdent? loc = none)
    (h : EvalCLoc prog.ctx s.env.factory s (.set loc rhs md) s₁ []) :
    CmdGoal prog prog' s (.cmd (.set loc rhs md)) s₁ [] := by
  rintro xs s' ann hok - - - hst
  have hv := hst.holds.view hst.heap hst.heapKept
  have hev : ∀ e, e ∈ IRCmd.exprs (.cmd (.set loc rhs md)) → ∀ {v},
      ceval prog.ctx s.env.factory s.view e = some v →
      ceval prog'.ctx s'.env.factory s'.view (renameExpr xs e) = some v := fun e he v hv' => by
    rw [hc.ceval_eq, hst.factory, ceval]
    have hp := hok.pure hok.2.2.2.2 e he
    exact (eval_renameExpr_pure hc.noState hv hst.heapKept hp.1 hp.2.1 hp.2.2).trans hv'
  have hn' : CortexExpression.toIdent? (renameLoc xs loc) = none := by
    cases loc <;> first | rfl | cases hn
  have hw : ∀ {v}, CState.WriteLoc prog.ctx s.env.factory s loc v s₁ →
      ∃ s₁', CState.WriteLoc prog'.ctx s'.env.factory s' (renameLoc xs loc) v s₁' ∧
        StRel xs s₁ s₁' := by
    intro v hw
    cases hw with
    | field a b c d e g k =>
      have a' := hev _ (by cases rhs <;> simp [IRCmd.exprs, Location.exprs]) a
      rw [← hst.factory] at b d e g k
      rw [← hst.heap] at b d g
      rw [← hc.fieldMonoTy_eq] at e g
      rw [← hc.checkedConstraint_eq] at k
      exact ⟨_, .field a' b (hc.findField_eq ▸ c) d e g k, hst.withHeap _⟩
  rcases h with hb | ⟨_, he, hwr, hwf⟩ | ⟨_, hwr, hwf⟩
  · exact (EvalCmdStateE.not_set_loc hn hb).elim
  · obtain ⟨s₁', hw', hrel⟩ := hw hwr
    rw [← hst.factory] at hwf
    exact ⟨s₁', [], .setLoc hn' (.eval_set_loc hn' (hev _ (by simp [IRCmd.exprs]) he) hw' hwf),
      .nil, hrel⟩
  · obtain ⟨s₁', hw', hrel⟩ := hw hwr
    rw [← hst.factory] at hwf
    exact ⟨s₁', [], .setLoc hn' (.eval_set_loc_nondet hn' hw' hwf), .nil, hrel⟩

/-- A type test of the input is simulated (`CmdGoal`). -/
private theorem cmdGoal_instanceOf {prog prog' : Program} (hc : SimCtx prog prog') {s : CState}
    {x : Core.Expression.Ident} {obj : Expr} {ty : LTy} {md : MD} {v : SemValue}
    {mty : LMonoTy} {b : Bool} {σ' : Store} (hm : LTy.toMonoType? ty = some mty)
    (hv : ceval prog.ctx s.env.factory s.env.store obj = some v)
    (htt : TypeTest prog.ctx s.env.factory v mty b)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b))
    (hu : UpdateState Core.Expression s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b) σ') :
    CmdGoal prog prog' s (.instanceOf x obj ty md) { s with env := { s.env with store := σ' } }
      [] := by
  intro xs s' ann hok _ _ _ hrel
  obtain ⟨σ₁', hst', hu', hrel'⟩ := write_sim hrel (hok.2.1 x (.head _)) hst hu
  have hv' := ceval_sim hc hrel (hok.pure hok.2.2.2.2 obj (.head _)) hv
  rw [← hrel.factory, ← hc.typeTest_eq] at htt
  rw [← hrel.factory] at hst' hu'
  exact ⟨_, [], .instanceOf hm hv' htt hst' hu', EvRel.nil, hrel'⟩

/-- An array allocation of the input is simulated (`CmdGoal`). -/
private theorem cmdGoal_newArray {prog prog' : Program} (hc : SimCtx prog prog') {s : CState}
    {x : Core.Expression.Ident} {ety : LTy} {len : Expr} {md : MD} {t : LMonoTy}
    {n v h' : SemValue} {σ' : Store} (hm : LTy.toMonoType? ety = some t)
    (hat : arrayTy t ∈ arrayTys prog.ctx) (hin : ElemInhabited prog.ctx s.env.factory t)
    (hl : ceval prog.ctx s.env.factory s.env.store len = some n) (hn : IsOfTy s.env.factory n .int)
    (hna : NewArr prog.ctx s.env.factory s.heap t n v h')
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x v)
    (hu : UpdateState Core.Expression s.env.store x v σ') :
    CmdGoal prog prog' s (.newArray x ety len md)
      { s with env := { s.env with store := σ' }, heap := h' }
      (negLenEvents prog.ctx s.env.factory n md) := by
  intro xs s' ann hok _ _ _ hrel
  obtain ⟨σ₁', hst', hu', hrel'⟩ := write_sim hrel (hok.2.1 x (.head _)) hst hu
  have hl' := ceval_sim hc hrel (hok.pure hok.2.2.2.2 len (.head _)) hl
  have hna' : NewArr prog'.ctx s.env.factory s.heap t n v h' := by
    simp only [NewArr, hc.heapClosed_eq] at hna ⊢; exact hna
  rw [← hrel.factory, ← hrel.heap] at hna'
  rw [← hrel.factory, ← hc.elemInhabited_eq] at hin
  rw [← hrel.factory] at hn
  refine ⟨_, _, .newArray hm (hc.arrayTys_mem hat) hin hl' hn hna' hst' hu', ?_, hrel'.withHeap h'⟩
  rw [hc.negLenEvents_eq, hrel.factory]
  exact EvRel.refl _

/-- An element read of the input is simulated (`CmdGoal`). -/
private theorem cmdGoal_readElem {prog prog' : Program} (hc : SimCtx prog prog') {s : CState}
    {x : Core.Expression.Ident} {arr idx : Expr} {ety : LTy} {md : MD} {a i : SemValue}
    {t : LMonoTy} {w : SemValue} {σ' : Store}
    (ha : ceval prog.ctx s.env.factory s.env.store arr = some a)
    (hal : apiHolds s.env.factory [("$h", s.heap), ("$o", a)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (hi : ceval prog.ctx s.env.factory s.env.store idx = some i) (hit : IsOfTy s.env.factory i .int)
    (hm : LTy.toMonoType? ety = some t) (hat : arrayTy t ∈ arrayTys prog.ctx)
    (hrd : apiEval s.env.factory [("$h", s.heap), ("$o", a), ("$i", i)]
      (elemReadT (eraseMono prog.ctx t)) = some w)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x w)
    (hu : UpdateState Core.Expression s.env.store x w σ') :
    CmdGoal prog prog' s (.readElem x arr idx ety md) { s with env := { s.env with store := σ' } }
      (boundsEvents prog.ctx s.env.factory s.env.store s.heap arr idx md) := by
  intro xs s' ann hok _ _ _ hrel
  obtain ⟨σ₁', hst', hu', hrel'⟩ := write_sim hrel (hok.2.1 x (.head _)) hst hu
  have ha' := ceval_sim hc hrel (hok.pure hok.2.2.2.2 arr (.head _)) ha
  have hi' := ceval_sim hc hrel (hok.pure hok.2.2.2.2 idx (.tail _ (.head _))) hi
  rw [← hrel.factory, ← hrel.heap] at hal hrd
  rw [← hrel.factory] at hit
  rw [← hc.eraseMono_eq] at hrd
  refine ⟨_, _, .readElem ha' hal hi' hit hm (hc.arrayTys_mem hat) hrd hst' hu', ?_, hrel'⟩
  rw [hrel.factory]
  exact boundsEvents_rel hc hrel (hok.pure hok.2.2.2.2 arr (.head _))
    (hok.pure hok.2.2.2.2 idx (.tail _ (.head _))) _ md

/-- A program without constrained types checks no constraint. -/
private theorem checkOf_nil {Γ : UnorderedProgram} (h : Γ.constrained = []) (b : Bool)
    (t : String) (e : Expr) (md : MD) : checkOf Γ b t e md = [] := by
  simp [checkOf, semConstrained, h, pred, atomsFuel, conjoin]

/-- An element write of the input is simulated (`CmdGoal`). -/
private theorem cmdGoal_writeElem {prog prog' : Program} (hc : SimCtx prog prog') {s : CState}
    {arr idx rhs : Expr} {ety : LTy} {md : MD} {a i w : SemValue} {t : LMonoTy} {h' : SemValue}
    (ha : ceval prog.ctx s.env.factory s.env.store arr = some a)
    (hal : apiHolds s.env.factory [("$h", s.heap), ("$o", a)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (hi : ceval prog.ctx s.env.factory s.env.store idx = some i) (hit : IsOfTy s.env.factory i .int)
    (hw : ceval prog.ctx s.env.factory s.env.store rhs = some w)
    (hsafe : SafeRef s.env.factory s.heap w)
    (hm : LTy.toMonoType? ety = some t) (hat : arrayTy t ∈ arrayTys prog.ctx)
    (hwt : IsOfTy s.env.factory w (eraseMono prog.ctx t))
    (hwr : apiEval s.env.factory [("$h", s.heap), ("$o", a), ("$i", i), ("$w", w)]
      (elemWriteT (eraseMono prog.ctx t)) = some h') :
    CmdGoal prog prog' s (.writeElem arr idx rhs ety md) { s with heap := h' }
      (boundsEvents prog.ctx s.env.factory s.env.store s.heap arr idx md ++
        checkEvents prog.ctx (checkOf prog.ctx true (mangle t) rhs md) s.env.factory
          (heapStore s.env.store s.heap)) := by
  intro xs s' ann hok _ _ _ hrel
  have ha' := ceval_sim hc hrel (hok.pure hok.2.2.2.2 arr (.head _)) ha
  have hi' := ceval_sim hc hrel (hok.pure hok.2.2.2.2 idx (.tail _ (.head _))) hi
  have hw' := ceval_sim hc hrel (hok.pure hok.2.2.2.2 rhs (.tail _ (.tail _ (.head _)))) hw
  have hev := boundsEvents_rel hc hrel (hok.pure hok.2.2.2.2 arr (.head _))
    (hok.pure hok.2.2.2.2 idx (.tail _ (.head _)))
    s.env.factory md
  rw [← hrel.factory, ← hrel.heap] at hal hwr hsafe
  rw [← hrel.factory] at hit hwt
  rw [← hc.eraseMono_eq] at hwr hwt
  refine ⟨_, _, .writeElem ha' hal hi' hit hw' hsafe hm (hc.arrayTys_mem hat) hwt hwr, ?_,
    hrel.withHeap h'⟩
  rw [checkOf_nil hc.cons, checkOf_nil hc.cons', hrel.factory]
  simpa only [checkEvents, List.flatMap_nil, List.append_nil] using hev

/-- An array length read of the input is simulated (`CmdGoal`). -/
private theorem cmdGoal_arrayLength {prog prog' : Program} (hc : SimCtx prog prog') {s : CState}
    {x : Core.Expression.Ident} {arr : Expr} {md : MD} {a n : SemValue} {σ' : Store}
    (ha : ceval prog.ctx s.env.factory s.env.store arr = some a)
    (hal : apiHolds s.env.factory [("$h", s.heap), ("$o", a)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (hn : apiEval s.env.factory [("$h", s.heap), ("$o", a)] lengthReadT = some n)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x n)
    (hu : UpdateState Core.Expression s.env.store x n σ') :
    CmdGoal prog prog' s (.arrayLength x arr md) { s with env := { s.env with store := σ' } }
      [] := by
  intro xs s' ann hok _ _ _ hrel
  obtain ⟨σ₁', hst', hu', hrel'⟩ := write_sim hrel (hok.2.1 x (.head _)) hst hu
  have ha' := ceval_sim hc hrel (hok.pure hok.2.2.2.2 arr (.head _)) ha
  rw [← hrel.factory, ← hrel.heap] at hal hn
  exact ⟨_, [], .arrayLength ha' hal hn hst' hu', EvRel.nil, hrel'⟩

/-- A component test of the input is simulated (`CmdGoal`). -/
private theorem cmdGoal_instanceOfComponent {prog prog' : Program} (hc : SimCtx prog prog')
    {s : CState} {x : Core.Expression.Ident} {obj arr : Expr} {md : MD} {v a : SemValue} {b : Bool}
    {σ' : Store} (hv : ceval prog.ctx s.env.factory s.env.store obj = some v)
    (ha : ceval prog.ctx s.env.factory s.env.store arr = some a)
    (hct : ComponentTest prog.ctx s.env.factory v a b)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b))
    (hu : UpdateState Core.Expression s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b) σ') :
    CmdGoal prog prog' s (.instanceOfComponent x obj arr md)
      { s with env := { s.env with store := σ' } } [] := by
  intro xs s' ann hok _ _ _ hrel
  obtain ⟨σ₁', hst', hu', hrel'⟩ := write_sim hrel (hok.2.1 x (.head _)) hst hu
  have hv' := ceval_sim hc hrel (hok.pure hok.2.2.2.2 obj (.head _)) hv
  have ha' := ceval_sim hc hrel (hok.pure hok.2.2.2.2 arr (.tail _ (.head _))) ha
  rw [← hrel.factory, ← hc.componentTest_eq] at hct
  rw [← hrel.factory] at hst' hu'
  exact ⟨_, [], .instanceOfComponent hv' ha' hct hst' hu', EvRel.nil,
    hrel'⟩

/-- A throw of the input is simulated (`CmdGoal`). -/
private theorem cmdGoal_throw {prog prog' : Program} (hc : SimCtx prog prog') {s : CState} {e : Expr}
    {md : MD} {v : SemValue} (hv : ceval prog.ctx s.env.factory s.env.store e = some v)
    (hsafe : SafeRef s.env.factory s.heap v) :
    CmdGoal prog prog' s (.throw e md) { s with exn := some v } [] := by
  intro xs s' ann hok _ _ _ hrel
  have hv' := ceval_sim hc hrel (hok.pure hok.2.2.2.2 e (.head _)) hv
  rw [← hrel.factory, ← hrel.heap] at hsafe
  exact ⟨_, [], .throw hv' hsafe, EvRel.nil, hrel.withExn (some v)⟩

/-- A virtual call of the input is simulated (`CmdGoal`), when its call is (`CallGoal`). -/
private theorem cmdGoal_vcall {prog prog' : Program} (hc : SimCtx prog prog') {s s₁ : CState}
    {lhs : List Core.Expression.Ident} {owner meth : String} {r : Expr} {rs : List Expr}
    {md : MD} {v : SemValue} {t : LMonoTy} {evs : Trace Core.Expression}
    (hv : ceval prog.ctx s.env.factory s.env.store r = some v)
    (hdt : semDynTy prog.ctx s.env.factory v = some t)
    (ih : CallGoal prog prog' s lhs (prog.ctx.dispatch owner meth t) (r :: rs) md s₁ evs) :
    CmdGoal prog prog' s (.virtualCall lhs owner meth (r :: rs) md) s₁
      (stateCheckEvents prog.ctx (callPreChecks prog.ctx (implName owner meth) (r :: rs) md) s ++
        evs) := by
  intro xs s' ann hok hty hts hwf hst
  have hv' := ceval_sim hc hst (hok.pure hok.2.2.2.2 r (.head _)) hv
  obtain ⟨s₁', evs', hcall, hrel, hst'⟩ := ih xs s' ann (fun x hx => hok.2.1 x hx)
    (fun e he => hok.pure hok.2.2.2.2 e he)
    (hty.2.1 _ (by cases prog <;> exact HeapExplicit.dispatch_mem _ _ _ _))
    hts hwf hst
  rw [← hst.factory, ← hc.semDynTy_eq] at hdt
  rw [← hc.dispatch_eq] at hcall
  refine ⟨s₁', _, .virtualCall hv' hdt hcall, ?_, hst'⟩
  rw [callPreChecks_nil hc.cons, callPreChecks_nil hc.cons']
  simpa only [stateCheckEvents, List.flatMap_nil, List.nil_append] using hrel

/-! ## Calls -/

/-- The context of a program is its own context as an unordered program. -/
private theorem ctx_ctx' (prog : Program) : (Program.unordered prog.ctx).ctx = prog.ctx := by
  cases prog <;> simp only [Program.ctx]

/-- The targets of the outputs that are not inputs, renamed, are the renamed targets. -/
private theorem outOnlyLhs_map (p : Procedure) (g : Core.Expression.Ident → Core.Expression.Ident)
    (lhs : List Core.Expression.Ident) : outOnlyLhs p (lhs.map g) = (outOnlyLhs p lhs).map g := by
  unfold outOnlyLhs
  generalize p.outputs.map Prod.fst = os
  induction lhs generalizing os with
  | nil => rfl
  | cons x lhs ih =>
    cases os with
    | nil => rfl
    | cons o os =>
      simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
      split <;> simp [ih]

/-- Reading renamed names without the prefix of the copies in a store that holds the copies
reads the values of the names. -/
private theorem readValues_rename {f : Fac} {xs : List String} {σ σ' : Store} (hσ : Holds xs σ σ') :
    ∀ {ys : List Core.Expression.Ident} {vs : List SemValue}, ReadValues f σ ys vs →
      (∀ y ∈ ys, copyPrefix.isPrefixOf y.name = false) → ReadValues f σ' (ys.map (renameVar xs)) vs
  | _, _, .read_none, _ => .read_none
  | _, _, .read_some hx hv hr, hy =>
    .read_some ((hσ.read (hy _ (.head _))).trans hx) hv
      (readValues_rename hσ hr fun y h => hy y (.tail _ h))

/-- Values of the types of the values names without the prefix of the copies hold have, renamed,
the types of the values held in a store that holds the copies. -/
private theorem storedTys_rename {f : Fac} {xs : List String} {σ σ' : Store} (hσ : Holds xs σ σ') :
    ∀ {ys : List Core.Expression.Ident} {vs : List SemValue},
      List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) f σ) ys vs →
      (∀ y ∈ ys, copyPrefix.isPrefixOf y.name = false) →
      List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) f σ') (ys.map (renameVar xs)) vs
  | _, _, .nil, _ => .nil
  | _, _, .cons h₁ hr, hy =>
    .cons (storedTy_at h₁ (hσ.read (hy _ (.head _))))
      (storedTys_rename hσ hr fun y h => hy y (.tail _ h))

/-- Updating names without the prefix of the copies, and their renamings, keeps the copies held. -/
private theorem updateStates_rename {xs : List String} :
    ∀ {σ σ' σL : Store} {ys : List Core.Expression.Ident} {vs : List SemValue},
      Holds xs σ σ' → UpdateStates σ ys vs σL →
      (∀ y ∈ ys, copyPrefix.isPrefixOf y.name = false) →
      ∃ σL', UpdateStates σ' (ys.map (renameVar xs)) vs σL' ∧ Holds xs σL σL'
  | _, _, _, _, _, hσ, .update_none, _ => ⟨_, .update_none, hσ⟩
  | σ, σ', _, _, _, hσ, .update_some hu hus, hy => by
    obtain ⟨hs, rfl⟩ := updateState_eq hu
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
    have hx := hy _ (.head _)
    obtain ⟨σL', hus', hL⟩ := updateStates_rename (hσ.write hx _) hus fun y h => hy y (.tail _ h)
    exact ⟨σL', .update_some (updateState_update _ ((hσ.read hx).trans hw)) hus', hL⟩

/-- An update of names keeps every name without the prefix of the copies unbound if it is. -/
private theorem updateStates_free {σ σL : Store} {ys : List Core.Expression.Ident} {vs : List SemValue}
    (h : UpdateStates σ ys vs σL) (hy : ∀ y ∈ ys, copyPrefix.isPrefixOf y.name = false)
    (hf : ∀ y : Core.Expression.Ident, copyPrefix.isPrefixOf y.name = true → σ y = none) :
    ∀ y : Core.Expression.Ident, copyPrefix.isPrefixOf y.name = true → σL y = none := by
  intro y hc
  rw [HeapExplicit.updateStates_keep h fun hm => by rw [hy y hm] at hc; cases hc]
  exact hf y hc

/-- The renaming keeps distinct names without the prefix of the copies distinct. -/
private theorem nodup_rename {xs : List String} :
    ∀ {ys : List Core.Expression.Ident}, ys.Nodup →
      (∀ y ∈ ys, copyPrefix.isPrefixOf y.name = false) → (ys.map (renameVar xs)).Nodup
  | [], _, _ => .nil
  | y :: ys, hnd, hy => by
    rw [List.nodup_cons] at hnd
    refine List.nodup_cons.2 ⟨fun hm => ?_, nodup_rename hnd.2 fun z h => hy z (.tail _ h)⟩
    obtain ⟨z, hz, he⟩ := List.mem_map.1 hm
    have hzc := hy z (.tail _ hz)
    have hyc := hy y (.head _)
    have hzy : z = y := by
      rw [renameVar_eq, renameVar_eq] at he
      split at he <;> split at he
      · exact copyName_inj he
      · exact absurd he.symm (ne_copyName hyc)
      · exact absurd he (ne_copyName hzc)
      · exact he
    exact hnd.1 (hzy ▸ hz)

/-- Expressions whose variables have no prefix of the copies evaluate, renamed, in a store that
holds the copies, as they do. The program has no state-reading function. -/
private theorem evalExpressions_rename {Γ : UnorderedProgram} (hS : Γ.stateFunctions = [])
    {f : Fac} {xs : List String} {σ σ' : Store}
    (hσ : Holds xs σ σ') (hh : NamesKept xs) :
    ∀ {es : List Expr} {vs : List SemValue}, EvalExpressions f σ (es.map (eraseExpr Γ)) vs →
      (∀ e ∈ es, PureOK e) →
      EvalExpressions f σ' ((es.map (renameExpr xs)).map (eraseExpr Γ)) vs
  | [], _, h, _ => by cases h; exact .eval_none
  | e :: es, _, h, he => by
    cases h with
    | eval_some _ hv hr =>
      have hp := he e (.head _)
      have hv' := (eval_renameExpr_pure (Γ := Γ) (f := f) hS hσ hh hp.1 hp.2.1 hp.2.2).trans hv
      refine .eval_some (fun x hx => ?_) hv'
        (evalExpressions_rename hS hσ hh hr fun e h => he e (.tail _ h))
      obtain ⟨u, hu, -⟩ := LExpr.denoteEval_defines hv' x hx
      simp [hu]

/-- A call frame from a store, entered with renamed arguments and targets from a store that holds
the copies, is the same frame, in a context without globals. -/
private theorem callFrame_rename {prog prog' : Program} (hc : SimCtx prog prog') {f : Fac}
    {xs : List String}
    {σ σ' σ₀ : Store} (hσ : Holds xs σ σ') (hh : NamesKept xs) {p p' : Procedure}
    {args : List Expr}
    {lhs : List Core.Expression.Ident} (h : CallFrame prog.ctx f σ p args lhs σ₀)
    (hin : p'.inputs = p.inputs) (hout : p'.outputs = p.outputs)
    (hl : ∀ x ∈ lhs, copyPrefix.isPrefixOf x.name = false)
    (ha : ∀ e ∈ args, PureOK e) :
    CallFrame prog'.ctx f σ' p' (args.map (renameExpr xs)) (lhs.map (renameVar xs)) σ₀ := by
  obtain ⟨gvals, ins, outs, σG, σI, hrg, hig, hev, hii, hro, hio⟩ := h
  rw [hc.callGlobals_nil] at hrg hig
  cases hrg
  cases hig
  have hch : chosenOutputs p' = chosenOutputs p := by simp only [chosenOutputs, hin, hout]
  have hoo : outOnlyLhs p' = outOnlyLhs p := by funext l; simp only [outOnlyLhs, hin, hout]
  refine ⟨[], ins, outs, _, σI, by rw [hc.callGlobals_nil']; exact .read_none,
    by rw [hc.callGlobals_nil']; exact .init_none, ?_, by rw [hin]; exact hii, ?_,
    by rw [hch]; exact hio⟩
  · rw [hc.eraseExpr_eq]
    exact evalExpressions_rename hc.noState hσ hh hev ha
  · rw [hoo, outOnlyLhs_map]
    refine readValues_rename hσ hro fun y hy => hl y ?_
    simp only [outOnlyLhs, List.mem_map, List.mem_filter] at hy
    obtain ⟨⟨y', o⟩, ⟨hm, -⟩, rfl⟩ := hy
    exact (List.of_mem_zip hm).1

/-- Lists of one length pair each element of the second with one of the first. -/
private theorem exists_mem_zip {α β : Type _} :
    ∀ {as : List α} {bs : List β}, as.length = bs.length → ∀ b ∈ bs, ∃ a, (a, b) ∈ as.zip bs
  | [], [], _, _, h => nomatch h
  | a :: as, b' :: bs, hl, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, .head _⟩
    · obtain ⟨a', ha'⟩ := exists_mem_zip (as := as) (by simpa using hl) b hb
      exact ⟨a', .tail _ ha'⟩

/-- Evaluated expressions have one value each. -/
private theorem evalExpressions_length {f : Fac} {σ : Store} :
    ∀ {es : List CExpr} {vs : List SemValue}, EvalExpressions f σ es vs → es.length = vs.length
  | _, _, .eval_none => rfl
  | _, _, .eval_some _ _ h => by simp [evalExpressions_length h]

/-- The entry store of a well-typed call of the input binds each input of the callee to a value
of its erased type, binds the inputs, and binds no name with the prefix of the copies. -/
private theorem callFrame_entry {prog prog' : Program} (hc : SimCtx prog prog') {f : Fac}
    {σ σ₀ : Store} {n : ProcName} {p : Procedure} {args : List Expr}
    {lhs : List Core.Expression.Ident} {ann : Core.Expression.Ident → Option LMonoTy}
    (hfp : prog.ctx.findProcedure? n = some p) (hcf : CallFrame prog.ctx f σ p args lhs σ₀)
    (hts : TypedStore f ann σ) (hca : CallArgsTyped prog.ctx ann lhs n args) :
    (∀ xt ∈ p.inputs, ∀ v, σ₀ xt.1 = some v →
      HasVal.valueOfTy (P := Core.Expression) f v (eraseTy prog.ctx xt.2)) ∧
    (∀ xt ∈ p.inputs, (σ₀ xt.1).isSome) ∧
    ∀ y : Core.Expression.Ident, copyPrefix.isPrefixOf y.name = true → σ₀ y = none := by
  have hp : p ∈ prog.ctx.procedures := List.mem_of_find?_eq_some hfp
  have hty := callFrame_inputs_typed hfp hcf hts hca
  have hlen : args.length = p.inputs.length := by
    obtain ⟨_, ins, _, _, _, _, _, hev, hii, _, _⟩ := hcf
    have h1 := evalExpressions_length hev
    have h2 := HeapExplicit.initStates_length hii
    simp only [List.length_map] at h1 h2
    exact h1.trans h2.symm
  refine ⟨fun xt hxt v hv => ?_, fun xt hxt => HeapExplicit.callFrame_inputs hcf _
    (List.mem_map_of_mem hxt), fun y hy => ?_⟩
  · obtain ⟨e, he⟩ := exists_mem_zip hlen xt hxt
    obtain ⟨τ, hτ, -⟩ := (hca p hfp).1 e xt he
    have h := hty xt hxt v τ hv hτ
    exact ⟨h.1, hτ.trans h.2⟩
  · rw [← ctx_ctx' prog] at hcf
    obtain ⟨-, -, -, ins, outs, -, -, hval⟩ := HeapExplicit.callFrame_facts hcf
    refine Option.eq_none_iff_forall_ne_some.2 fun v hv => ?_
    rcases hval y v hv with ⟨hg, -⟩ | ⟨xt, hxt, rfl⟩ | ⟨xt, hxt, rfl⟩
    · rw [ctx_ctx', hc.callGlobals_nil] at hg; cases hg
    · rw [(hc.params p hp xt (List.mem_append_left _ (List.of_mem_zip hxt).1)).1] at hy; cases hy
    · have hxo : xt ∈ p.outputs := (List.mem_filter.1 (List.of_mem_zip hxt).1).1
      rw [(hc.params p hp xt (List.mem_append_right _ hxo)).1] at hy; cases hy

/-- A name of a procedure's outputs is not renamed in its body. -/
private theorem output_not_xs {p : Procedure} {b : Body} {o : Core.Expression.Ident × Core.Expression.Ty}
    (ho : o ∈ p.outputs) : o.1.name ∉ xsOf p b := by
  intro hm
  obtain ⟨xt, hxt, he⟩ := List.mem_map.1 hm
  simp only [copiedInputs, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hxt
  have h3 : (p.outputs.map (·.1.name)).contains xt.1.name = true :=
    List.contains_iff_mem.2 (he ▸ List.mem_map.2 ⟨o, ho, rfl⟩)
  rw [h3] at hxt
  cases hxt.2.2

/-- Updates keep the names a store binds bound. -/
private theorem updateStates_isSome {σ σ' : Store} {ys : List Core.Expression.Ident}
    {vs : List SemValue} (h : UpdateStates σ ys vs σ') {y : Core.Expression.Ident}
    (hy : (σ y).isSome) : (σ' y).isSome := by
  induction h with
  | update_none => exact hy
  | update_some hu _ ih =>
    apply ih
    obtain ⟨-, rfl⟩ := updateState_eq hu
    simp only [SemanticStore.update]
    split <;> simp_all

/-- A copied input of a body is an input of its procedure that is not an output. -/
theorem copied_spec {p : Procedure} {b : Body} {xt : Core.Expression.Ident × Core.Expression.Ty}
    (h : xt ∈ copiedInputs p b) : xt ∈ p.inputs ∧ xt.1 ∉ p.outputs.map Prod.fst := by
  simp only [copiedInputs, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, fun hm => ?_⟩
  obtain ⟨o, ho, he⟩ := List.mem_map.1 hm
  have h3 : (p.outputs.map (·.1.name)).contains xt.1.name = true :=
    List.contains_iff_mem.2 (List.mem_map.2 ⟨o, ho, by rw [he]⟩)
  rw [h3] at h
  cases h.2.2

/-- A renamed name of a body is a copied input. -/
theorem xsOf_mem {p : Procedure} {b : Body} {y : Core.Expression.Ident} (h : y.name ∈ xsOf p b) :
    ∃ xt ∈ copiedInputs p b, xt.1 = y := by
  obtain ⟨xt, hxt, he⟩ := List.mem_map.1 h
  exact ⟨xt, hxt, ident_ext he⟩

/-- The name `old ` followed by a name has the prefix `old `. -/
private theorem oldStr_mkOld (g : String) :
    Core.CoreIdent.oldStr.isPrefixOf (Core.CoreIdent.mkOld g).name = true := by
  unfold String.isPrefixOf
  rw [String.startsWith_string_iff]
  simp [Core.CoreIdent.mkOld, String.toList_append]

/-- A postcondition of a procedure of the input reads the entry value of a renamed name of its
body. -/
theorem entryOld_copied {prog prog' : Program} (hc : SimCtx prog prog') {p : Procedure}
    (hp : p ∈ prog.ctx.procedures) {b : Body} {σ₀ : Store} {y : Core.Expression.Ident}
    (hy : y.name ∈ xsOf p b) :
    entryOld prog.ctx (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀ y = σ₀ y := by
  obtain ⟨xt, hxt, rfl⟩ := xsOf_mem hy
  obtain ⟨hin, hout⟩ := copied_spec hxt
  have hold := (hc.params p hp xt (List.mem_append_left _ hin)).2
  simp only [entryOld, hc.glob, List.map_nil, List.nil_append]
  rw [List.find?_eq_none.mpr fun g _ => by
    simp only [beq_iff_eq]
    exact fun he => by rw [← he, oldStr_mkOld] at hold; cases hold]
  simp [List.mem_map_of_mem hin, hout]

/-- The stores with the heap bound to `hp` where they do not bind the heap variable hold the
copies when the stores do, for names `xs` without the heap variable. -/
theorem Holds.bindHeap {xs : List String} {σ σ' : Store} (h : Holds xs σ σ')
    (hh : NamesKept xs) (hp : SemValue) :
    Holds xs (Sem.bindHeap σ hp) (Sem.bindHeap σ' hp) := by
  refine ⟨fun y hy hn => ?_, fun x hx => ?_⟩
  · simp only [Sem.bindHeap, h.1 y hy hn]
  · simp only [Sem.bindHeap, ne_heapIdent hh.1 hx, copyName_ne_heapIdent x, ↓reduceIte]
    exact h.2 x hx

/-- The postconditions of a procedure the pass lowers read no state at a snapshot label, and their
variables are no `IsStampName`. -/
theorem posts_stamp {prog prog' : Program} (hc : SimCtx prog prog') {p p' : Procedure}
    (hp : p ∈ prog.ctx.procedures) (hcp : copyInputs p = .ok p') {b : Body}
    (hb : p.body = some b) : ∀ post ∈ p.ensures, post.cond.noCustomStamp = true ∧
      ∀ x ∈ HasFvars.getFvars (P := CortexExpression) post.cond, IsStampName x = false := by
  have h := copyInputs_contracts hcp hb
  simp only [contractsNoCustomStamp, Bool.and_eq_true, List.all_eq_true] at h
  exact fun post hpost => ⟨h.2 post hpost, (hc.stamps p hp).2.1 post hpost⟩

/-- The snapshot labels of the expressions of the commands of the body of a procedure the pass
lowers have no `$` (`labelsClean`). -/
theorem body_labels {p p' : Procedure} (hcp : copyInputs p = .ok p') {b : Body}
    (hb : p.body = some b) :
    ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ∀ e ∈ c.exprs, labelsClean e = true := by
  have h := copyInputs_labelsClean hcp hb
  simp only [bodyLabelsClean, Bool.and_eq_true, List.all_eq_true] at h
  exact fun lb hlb c hc => (h.1 lb hlb c hc).2

/-- Postconditions whose variables have no prefix of the copies and are no `IsStampName`, and that
read no state at a snapshot label, read at related states and with entry values for the renamed
names the same values, in the store of a postcondition without a time binder and in the store
that binds the names of the time stamps (`Stamps.bind`). -/
theorem ensures_rel {prog prog' : Program} (hc : SimCtx prog prog') {xs : List String}
    {ens : List Postcondition} {ins outs : List Core.Expression.Ident} {σ₀ : Store}
    (hposts : ∀ post ∈ ens, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) post.cond,
      copyPrefix.isPrefixOf x.name = false)
    (hstamp : ∀ post ∈ ens, post.cond.noCustomStamp = true ∧
      ∀ x ∈ HasFvars.getFvars (P := CortexExpression) post.cond, IsStampName x = false)
    (hold : ∀ y : Core.Expression.Ident, y.name ∈ xs → (entryOld prog.ctx ins outs σ₀ y).isSome)
    {s s' : CState} (hst : StRel xs s s') :
    EvRel (ensuresEvents prog.ctx ens ins outs σ₀ s)
      (ensuresEvents prog'.ctx ens ins outs σ₀ s') := by
  unfold EvRel ensuresEvents postEventsAt
  rw [hc.entryOld_eq, hc.eraseExpr_eq, hst.factory, hst.heap]
  induction ens with
  | nil => exact .nil
  | cons post L ih =>
    have ih' := ih (fun q hq => hposts q (.tail _ hq)) fun q hq => hstamp q (.tail _ hq)
    simp only [List.filter_cons]
    split
    · refine .cons ⟨rfl, rfl, rfl, LExpr.denoteEval_congr _ fun x ty hx => ?_⟩ ih'
      have hx' : x ∈ LocExpr.hfvs post.cond .current prog.ctx.sfReads :=
        (getFvars_eraseExpr prog.ctx _ x).1 (by
        simp only [HasFvars.getFvars]
        rw [getVars_eq_freeVars_idents]
        exact List.mem_map.2 ⟨_, hx, rfl⟩)
      obtain ⟨hxc, hxl, hxo⟩ := hfvs_stampOK (hstamp post (.head _)).1 (hposts post (.head _))
        (hstamp post (.head _)).2 (fun _ _ h => mem_sfReads_nil hc.noState h) hx'
      have hb := hst.holds.bindHeap hst.heapKept s.heap
      by_cases hxs : x.name ∈ xs
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hold x hxs)
        simp [postStore, hw]
      · simp only [postStore]
        rw [(hb.bind hst.heapKept hst.entry hst.entryBound hxc hxl hxo).1 hxs]
    · exact ih'

/-- **A call of the input whose callee returns is simulated** (`CallGoal`), when the callee's run
is (`BodyGoal`). -/
private theorem callGoal_normal {prog prog' : Program} (hc : SimCtx prog prog') {s : CState}
    {lhs : List Core.Expression.Ident} {n : ProcName} {args : List Expr} {md : MD} {p : Procedure}
    {σ₀ : Store} {evs : Trace Core.Expression} {sE : CState} {outs : List SemValue} {σG σ' : Store}
    (hfp : prog.ctx.findProcedure? n = some p) (habs : p.isAbstract = false)
    (hcf : CallFrame prog.ctx s.env.factory s.env.store p args lhs σ₀)
    (hss : StoreSafe s.env.factory s.heap σ₀)
    (hnu : n = nullableValueName → ∀ pre ∈ p.requires, pre.free = false →
      Core.Expression.eval s.env.factory (bindHeap σ₀ s.heap) (eraseExpr prog.ctx pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) s.env.factory)) (hnd : lhs.Nodup)
    (hrd : ReadValues s.env.factory sE.env.store (p.outputs.map Prod.fst) outs)
    (hgb : GlobalsBack prog.ctx s.env.factory p s.env.store sE.env.store σG)
    (hrel : List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory σG) lhs outs)
    (hup : UpdateStates σG lhs outs σ')
    (ih : BodyGoal prog prog' p (CState.init ⟨σ₀, s.env.factory⟩ s.heap) evs (.returned sE)) :
    CallGoal prog prog' s lhs n args md
      { s with env := { s.env with store := σ' }, heap := sE.heap }
      (requiresEvents prog.ctx p md s.env.factory (bindHeap σ₀ s.heap) ++
        checkEvents prog.ctx (entryChecks prog.ctx p) s.env.factory (heapStore σ₀ s.heap) ++ evs ++
        ensuresEvents prog.ctx p.ensures (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀
          sE) := by
  rintro xs s' ann hl ha hca hts hwf hst
  obtain ⟨p', hfp', hcp, hp⟩ := hc.find hfp
  obtain ⟨hname, hin, hout, hreq, hens, -, habs', -⟩ := copyInputs_same hcp
  obtain ⟨b, hb⟩ := body_of_concrete habs
  have hσG : σG = s.env.store := by
    obtain ⟨gv, hr, hu⟩ := hgb
    rw [hc.callGlobals_nil] at hr hu
    cases hr; cases hu; rfl
  subst hσG
  have hga : HeapExplicit.GlobalsAnn prog.ctx ann := fun g hg => by rw [hc.glob] at hg; cases hg
  have hts₀ := callFrame_typed' hc.typed (Γ := prog.ctx) (ctx_ctx' prog ▸ hfp) hb
    (ctx_ctx' prog ▸ hcf) hts hga hca
  obtain ⟨hinTy, hinB, hfree⟩ := callFrame_entry hc hfp hcf hts hca
  obtain ⟨r', evs', hrb', hrelE, hres⟩ := ih p' b hp hcp hb hwf rfl
    (by simpa only [ctx_ctx', CState.init] using hts₀) hss hinTy hinB hinB (fun _ => rfl) hfree
  obtain ⟨sE', rfl, hstE⟩ : ∃ sE', r' = .returned sE' ∧ StRel (xsOf p b) sE sE' := by
    cases r' with
    | returned sE' => exact ⟨sE', rfl, hres⟩
    | raised => exact absurd hres id
  have hcf' := callFrame_rename hc hst.holds hst.heapKept hcf hin hout hl ha
  rw [← hst.factory] at hcf'
  have hsel : ∀ y ∈ p.outputs.map Prod.fst, sE'.env.store y = sE.env.store y := by
    intro y hy
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hy
    exact hstE.holds.1 o.1 (hc.params p hp o (List.mem_append_right _ ho)).1 (output_not_xs ho)
  have hrd' : ReadValues s'.env.factory sE'.env.store (p'.outputs.map Prod.fst) outs := by
    rw [hout, hst.factory]
    clear hrel hup hcf hcf'
    generalize p.outputs.map Prod.fst = os at hrd hsel
    induction hrd with
    | read_none => exact .read_none
    | read_some hx hv _ ih =>
      exact .read_some ((hsel _ (.head _)).trans hx) hv (ih fun y h => hsel y (.tail _ h))
  have hrel' : List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) s'.env.factory
      s'.env.store) (lhs.map (renameVar xs)) outs := by
    rw [hst.factory]
    exact storedTys_rename hst.holds hrel hl
  obtain ⟨σL', hup', hL⟩ := updateStates_rename hst.holds hup hl
  have hss' : StoreSafe s'.env.factory s'.heap σ₀ := by rw [hst.factory, hst.heap]; exact hss
  have hrb'' : RunBody prog'.ctx p' (CState.init ⟨σ₀, s'.env.factory⟩ s'.heap) evs'
      (.returned sE') := by
    rw [hst.factory, hst.heap]; exact hrb'
  have hgb' : GlobalsBack prog'.ctx s'.env.factory p' s'.env.store sE'.env.store s'.env.store :=
    ⟨[], by rw [hc.callGlobals_nil']; exact .read_none,
      by rw [hc.callGlobals_nil']; exact .update_none⟩
  have hnu' : n = nullableValueName → ∀ pre ∈ p'.requires, pre.free = false →
      Core.Expression.eval s'.env.factory (bindHeap σ₀ s'.heap) (eraseExpr prog'.ctx pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) s'.env.factory) := fun hn pre hpre hfr => by
    rw [hc.eraseExpr_eq, hst.factory, hst.heap]; exact hnu hn pre (hreq ▸ hpre) hfr
  refine ⟨_, _, .normal hfp' (habs'.trans habs) hcf' hss' hnu' hrb'' (nodup_rename hnd hl) hrd' hgb'
    hrel' hup', ?_, ⟨hst.factory, hstE.heap, hst.exn, hL,
      updateStates_free hup hl hst.free, fun y hy => updateStates_isSome hup (hst.bound y hy),
      hst.heapKept, hst.entry, hst.snaps, hst.entryBound⟩⟩
  have hreqE : requiresEvents prog'.ctx p' md s'.env.factory (bindHeap σ₀ s'.heap) =
      requiresEvents prog.ctx p md s.env.factory (bindHeap σ₀ s.heap) := by
    simp only [requiresEvents, hreq, hname, hc.eraseExpr_eq, hst.factory, hst.heap]
  rw [hreqE, entryChecks_nil hc.cons', entryChecks_nil hc.cons, hens, hin, hout]
  refine ((EvRel.refl _).append (EvRel.refl _) |>.append hrelE).append
    (ensures_rel hc (hc.posts p hp) (posts_stamp hc hp hcp hb) (fun y hy => ?_) hstE)
  rw [entryOld_copied hc hp hy]
  obtain ⟨xt, hxt, rfl⟩ := xsOf_mem hy
  exact hinB xt (copied_spec hxt).1

/-- **A call of the input whose callee ends with an exception is simulated** (`CallGoal`), when the
callee's run is (`BodyGoal`). -/
private theorem callGoal_raised {prog prog' : Program} (hc : SimCtx prog prog') {s : CState}
    {lhs : List Core.Expression.Ident} {n : ProcName} {args : List Expr} {md : MD} {p : Procedure}
    {σ₀ : Store} {evs : Trace Core.Expression} {sE : CState} {v : SemValue} {σG : Store}
    (hfp : prog.ctx.findProcedure? n = some p) (habs : p.isAbstract = false)
    (hcf : CallFrame prog.ctx s.env.factory s.env.store p args lhs σ₀)
    (hss : StoreSafe s.env.factory s.heap σ₀)
    (hnu : n = nullableValueName → ∀ pre ∈ p.requires, pre.free = false →
      Core.Expression.eval s.env.factory (bindHeap σ₀ s.heap) (eraseExpr prog.ctx pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) s.env.factory)) (hnd : lhs.Nodup)
    (hgb : GlobalsBack prog.ctx s.env.factory p s.env.store sE.env.store σG)
    (ih : BodyGoal prog prog' p (CState.init ⟨σ₀, s.env.factory⟩ s.heap) evs (.raised sE v)) :
    CallGoal prog prog' s lhs n args md
      { s with env := { s.env with store := σG }, heap := sE.heap, exn := some v }
      (requiresEvents prog.ctx p md s.env.factory (bindHeap σ₀ s.heap) ++
        checkEvents prog.ctx (entryChecks prog.ctx p) s.env.factory (heapStore σ₀ s.heap) ++ evs) := by
  rintro xs s' ann hl ha hca hts hwf hst
  obtain ⟨p', hfp', hcp, hp⟩ := hc.find hfp
  obtain ⟨hname, hin, hout, hreq, -, -, habs', -⟩ := copyInputs_same hcp
  obtain ⟨b, hb⟩ := body_of_concrete habs
  have hσG : σG = s.env.store := by
    obtain ⟨gv, hr, hu⟩ := hgb
    rw [hc.callGlobals_nil] at hr hu
    cases hr; cases hu; rfl
  subst hσG
  have hga : HeapExplicit.GlobalsAnn prog.ctx ann := fun g hg => by rw [hc.glob] at hg; cases hg
  have hts₀ := callFrame_typed' hc.typed (Γ := prog.ctx) (ctx_ctx' prog ▸ hfp) hb
    (ctx_ctx' prog ▸ hcf) hts hga hca
  obtain ⟨hinTy, hinB, hfree⟩ := callFrame_entry hc hfp hcf hts hca
  obtain ⟨r', evs', hrb', hrelE, hres⟩ := ih p' b hp hcp hb hwf rfl
    (by simpa only [ctx_ctx', CState.init] using hts₀) hss hinTy hinB hinB (fun _ => rfl) hfree
  obtain ⟨sE', rfl, hstE⟩ : ∃ sE', r' = .raised sE' v ∧ StRel (xsOf p b) sE sE' := by
    cases r' with
    | returned => exact absurd hres id
    | raised sE' v' => obtain ⟨rfl, h⟩ := hres; exact ⟨sE', rfl, h⟩
  have hcf' := callFrame_rename hc hst.holds hst.heapKept hcf hin hout hl ha
  rw [← hst.factory] at hcf'
  have hss' : StoreSafe s'.env.factory s'.heap σ₀ := by rw [hst.factory, hst.heap]; exact hss
  have hrb'' : RunBody prog'.ctx p' (CState.init ⟨σ₀, s'.env.factory⟩ s'.heap) evs'
      (.raised sE' v) := by
    rw [hst.factory, hst.heap]; exact hrb'
  have hgb' : GlobalsBack prog'.ctx s'.env.factory p' s'.env.store sE'.env.store s'.env.store :=
    ⟨[], by rw [hc.callGlobals_nil']; exact .read_none,
      by rw [hc.callGlobals_nil']; exact .update_none⟩
  have hnu' : n = nullableValueName → ∀ pre ∈ p'.requires, pre.free = false →
      Core.Expression.eval s'.env.factory (bindHeap σ₀ s'.heap) (eraseExpr prog'.ctx pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) s'.env.factory) := fun hn pre hpre hfr => by
    rw [hc.eraseExpr_eq, hst.factory, hst.heap]; exact hnu hn pre (hreq ▸ hpre) hfr
  refine ⟨_, _, .raised hfp' (habs'.trans habs) hcf' hss' hnu' hrb'' (nodup_rename hnd hl) hgb', ?_,
    ⟨hst.factory, hstE.heap, rfl, hst.holds, hst.free, hst.bound, hst.heapKept, hst.entry,
      hst.snaps, hst.entryBound⟩⟩
  have hreqE : requiresEvents prog'.ctx p' md s'.env.factory (bindHeap σ₀ s'.heap) =
      requiresEvents prog.ctx p md s.env.factory (bindHeap σ₀ s.heap) := by
    simp only [requiresEvents, hreq, hname, hc.eraseExpr_eq, hst.factory, hst.heap]
  rw [hreqE, entryChecks_nil hc.cons', entryChecks_nil hc.cons]
  exact (EvRel.refl _).append (EvRel.refl _) |>.append hrelE

/-- **A call of the input of an abstract procedure is simulated** (`CallGoal`). -/
private theorem callGoal_abstract {prog prog' : Program} (hc : SimCtx prog prog') {s : CState}
    {lhs : List Core.Expression.Ident} {n : ProcName} {args : List Expr} {md : MD} {p : Procedure}
    {σ₀ σ₁ : Store} {outs : List SemValue} {σG σ' : Store} {h' : SemValue}
    (hfp : prog.ctx.findProcedure? n = some p) (habs : p.isAbstract = true)
    (hcf : CallFrame prog.ctx s.env.factory s.env.store p args lhs σ₀)
    (hss : StoreSafe s.env.factory s.heap σ₀) (hhav : Havoc prog.ctx s.env.factory p σ₀ σ₁)
    (hht : IsOfTy s.env.factory h' heapTy) (hgr : CortexGrows prog.ctx s.env.factory s.heap h')
    (hss₁ : StoreSafe s.env.factory h' σ₁) (hnd : lhs.Nodup)
    (hrd : ReadValues s.env.factory σ₁ (p.outputs.map Prod.fst) outs)
    (hgb : GlobalsBack prog.ctx s.env.factory p s.env.store σ₁ σG)
    (hrel : List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory σG) lhs outs)
    (hup : UpdateStates σG lhs outs σ') :
    CallGoal prog prog' s lhs n args md { s with env := { s.env with store := σ' }, heap := h' }
      (requiresEvents prog.ctx p md s.env.factory (bindHeap σ₀ s.heap) ++
        checkEvents prog.ctx (entryChecks prog.ctx p) s.env.factory (heapStore σ₀ s.heap) ++
        assumeEnsuresEvents prog.ctx p s.env.factory σ₀ s.heap (bindHeap σ₁ h')) := by
  rintro xs s' ann hl ha - - - hst
  obtain ⟨p', hfp', hcp, -⟩ := hc.find hfp
  obtain ⟨hname, hin, hout, hreq, hens, -, habs', -⟩ := copyInputs_same hcp
  have hσG : σG = s.env.store := by
    obtain ⟨gv, hr, hu⟩ := hgb
    rw [hc.callGlobals_nil] at hr hu
    cases hr; cases hu; rfl
  subst hσG
  have hcf' := callFrame_rename hc hst.holds hst.heapKept hcf hin hout hl ha
  rw [← hst.factory] at hcf'
  obtain ⟨σL', hup', hL⟩ := updateStates_rename hst.holds hup hl
  have hhav' : Havoc prog'.ctx s'.env.factory p' σ₀ σ₁ := by
    simp only [Havoc, writtenGlobals, hc.glob, hc.glob', hout, hst.factory] at hhav ⊢
    exact hhav
  have hgr' : CortexGrows prog'.ctx s'.env.factory s'.heap h' := by
    rw [hc.cortexGrows_eq, hst.factory, hst.heap]; exact hgr
  have hgb' : GlobalsBack prog'.ctx s'.env.factory p' s'.env.store σ₁ s'.env.store :=
    ⟨[], by rw [hc.callGlobals_nil']; exact .read_none,
      by rw [hc.callGlobals_nil']; exact .update_none⟩
  have hrd' : ReadValues s'.env.factory σ₁ (p'.outputs.map Prod.fst) outs := by
    rw [hout, hst.factory]; exact hrd
  have hrel' := storedTys_rename hst.holds hrel hl
  rw [← hst.factory] at hrel' hht hss₁ hss
  rw [← hst.heap] at hss
  refine ⟨_, _, .abstract hfp' (habs'.trans habs) hcf' hss hhav' hht hgr' hss₁
    (nodup_rename hnd hl) hrd' hgb' hrel' hup', ?_, ⟨hst.factory, rfl, hst.exn, hL,
      updateStates_free hup hl hst.free, fun y hy => updateStates_isSome hup (hst.bound y hy),
      hst.heapKept, hst.entry, hst.snaps, hst.entryBound⟩⟩
  have hreqE : requiresEvents prog'.ctx p' md s'.env.factory (bindHeap σ₀ s'.heap) =
      requiresEvents prog.ctx p md s.env.factory (bindHeap σ₀ s.heap) := by
    simp only [requiresEvents, hreq, hname, hc.eraseExpr_eq, hst.factory, hst.heap]
  have hensE : assumeEnsuresEvents prog'.ctx p' s'.env.factory σ₀ s'.heap (bindHeap σ₁ h') =
      assumeEnsuresEvents prog.ctx p s.env.factory σ₀ s.heap (bindHeap σ₁ h') := by
    simp only [assumeEnsuresEvents, postEventsAt, hens, hin, hout, hc.eraseExpr_eq, hc.entryOld_eq,
      hst.factory, hst.heap]
  rw [hreqE, hensE, entryChecks_nil hc.cons', entryChecks_nil hc.cons]
  exact EvRel.refl _

/-! ## Bodies -/

/-- The frames of a body of a procedure of the input and of its lowering are related. -/
private theorem procFrame_rel {prog prog' : Program} (hc : SimCtx prog prog') {p p' : Procedure}
    (hp : p ∈ prog.ctx.procedures) (hcp : copyInputs p = .ok p') {b b' : Body}
    (hb : p.body = some b)
    (hlow : (xsOf p b = [] ∧ b' = b) ∨ (xsOf p b = (copiedInputs p b).map (·.1.name) ∧
      b' = withCopies (renameBody (xsOf p b) b) (copyCmds (copiedInputs p b)))) :
    FrRel (xsOf p b) (procFrame prog.ctx p b) (procFrame prog'.ctx p' b') := by
  obtain ⟨-, -, -, -, -, hthr, -, -⟩ := copyInputs_same hcp
  have hh : b.handlers = [] := by
    rcases copyInputs_cases hcp with ⟨hn, -⟩ | ⟨b₀, hb₀, hh, -⟩
    · rw [hn] at hb; cases hb
    · rw [hb₀] at hb; cases hb; exact hh
  refine ⟨hthr, procVars_nil hc.cons p, procVars_nil hc.cons' p', exitChecks_nil hc.cons p,
    exitChecks_nil hc.cons' p', fun t blk hT hl => ?_, hc.bodyNames p hp b hb,
    fun x hx hxs => ?_, hh, ?_, copyInputs_timePure hcp hb, (hc.stamps p hp).2.2 b hb,
    body_labels hcp hb⟩
  · rcases hlow with ⟨hx, rfl⟩ | ⟨-, rfl⟩
    · rw [hx, renameBlock_nil]; exact hl
    · exact withCopies_lookup hT hl
  · obtain ⟨xt, hxt, rfl⟩ := xsOf_mem hxs
    exact hc.undecl p hp b hb xt (copied_spec hxt).1 hx
  · rcases hlow with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hh
    · show (withCopies _ _).handlers = []
      rw [withCopies_handlers]; exact hh

/-- The lowering of a body of a procedure: the body itself when it copies nothing, else the
renamed body with the copies first. -/
theorem lowered_body {p p' : Procedure} (hcp : copyInputs p = .ok p') {b : Body}
    (hb : p.body = some b) : ∃ b', p'.body = some b' ∧ ((xsOf p b = [] ∧ b' = b) ∨
      (xsOf p b = (copiedInputs p b).map (·.1.name) ∧
        b' = withCopies (renameBody (xsOf p b) b) (copyCmds (copiedInputs p b)))) := by
  rcases copyInputs_cases hcp with ⟨hn, -⟩ | ⟨b₀, hb₀, -, h⟩
  · rw [hn] at hb; cases hb
  · rw [hb₀] at hb
    injection hb with hb
    subst hb
    rcases h with ⟨he, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨b₀, hb₀, .inl ⟨by simp [xsOf, he], rfl⟩⟩
    · exact ⟨_, rfl, .inr ⟨rfl, rfl⟩⟩

/-- A run of a body of the input in the CFG of its frame, simulated in the frame (`CfgGoal`),
from an entry state that records no exception, binds the inputs, the inputs at values of their
types, only safe references and no name with the prefix of the copies, is simulated by a run of
the lowered body in the CFG of its frame from the same state, which runs the copies first. -/
theorem body_core {prog prog' : Program} (hc : SimCtx prog prog') {p p' : Procedure}
    {b : Body} {s₀ : CState} {evs : Trace Core.Expression} {c₂ : CConfig}
    (hp : p ∈ prog.ctx.procedures) (hcp : copyInputs p = .ok p') (hb : p.body = some b)
    (hwf : WellFormedSemanticEval (P := Core.Expression) s₀.env.factory) (hs₀ : s₀.exn = none)
    (hts : TypedStore s₀.env.factory (declAnn prog.ctx p b) s₀.env.store)
    (hss : StoreSafe s₀.env.factory s₀.heap s₀.env.store)
    (hinTy : ∀ xt ∈ p.inputs, ∀ v, s₀.env.store xt.1 = some v →
      HasVal.valueOfTy (P := Core.Expression) s₀.env.factory v (eraseTy prog.ctx xt.2))
    (hinB : ∀ xt ∈ p.inputs, (s₀.env.store xt.1).isSome)
    (hinE : ∀ xt ∈ p.inputs, (s₀.times.entry.store xt.1).isSome)
    (hsnap : ∀ l, s₀.times.snapshots l = none)
    (hfree : ∀ y : Core.Expression.Ident, copyPrefix.isPrefixOf y.name = true →
      s₀.env.store y = none)
    (ih : CfgGoal prog prog' (.atBlock ((procFrame prog.ctx p b).cfg prog.ctx) b.cfg.entry s₀)
      evs c₂) :
    ∃ b', p'.body = some b' ∧ ∃ c₂' evs', ReflTransTrace (StepCortex prog'.ctx
      (EvalIRCmd prog'.ctx)) (.atBlock ((procFrame prog'.ctx p' b').cfg prog'.ctx) b'.cfg.entry s₀)
      evs' c₂' ∧ EvRel evs evs' ∧ CfgRel prog prog' (xsOf p b) (procFrame prog.ctx p b)
        (procFrame prog'.ctx p' b') c₂ c₂' := by
  obtain ⟨b', hb', hlow⟩ := lowered_body hcp hb
  have hfr := procFrame_rel hc hp hcp hb hlow
  have hnd : ((copiedInputs p b).map Prod.fst).Nodup :=
    (hc.nodup p hp b hb).sublist (List.filter_sublist.map Prod.fst)
  have hstart := frame_start hc.cons' hwf (ins := copiedInputs p b) hlow
    (fr' := procFrame prog'.ctx p' b') rfl (procVars_nil hc.cons' p')
    (exitChecks_nil hc.cons' p') rfl hs₀ hnd (fun xt hxt => by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hinB xt (copied_spec hxt).1)
      exact ⟨v, hv, hc.eraseTy_eq ▸ hinTy xt (copied_spec hxt).1 v hv, hss _ v hv⟩)
    (fun xt hxt => (hc.params p hp xt (List.mem_append_left _ (copied_spec hxt).1)).1)
    (fun xt hxt => hc.heapIn p hp b hb xt hxt)
    (fun xt hxt => ne_oldIdent (hc.params p hp xt (List.mem_append_left _ (copied_spec hxt).1)).2)
    hfree (fun xt hxt => hinE xt (copied_spec hxt).1) hsnap
  obtain ⟨c₂', evs', htr', hrel, hcfg⟩ := ih _ _ _ _ _ hfr hwf hs₀
    ⟨frTyped_cfg (procFrame_typed hc.typed hp hb), rfl, hts⟩ _ ⟨rfl, hstart⟩
  exact ⟨b', hb', c₂', evs', htr', hrel, hcfg⟩

/-- **A body of the input that returns is simulated** (`BodyGoal`), when its run in the CFG of its
frame is (`CfgGoal`). -/
private theorem bodyGoal_returned {prog prog' : Program} (hc : SimCtx prog prog') {p : Procedure}
    {b₀ : Body} {s₀ sE : CState} {evs : Trace Core.Expression} (hb₀ : p.body = some b₀)
    (ih : CfgGoal prog prog' (.atBlock ((procFrame prog.ctx p b₀).cfg prog.ctx) b₀.cfg.entry s₀)
      evs (.returned sE)) :
    BodyGoal prog prog' p s₀ evs (.returned sE) := by
  intro p' b hp hcp hb hwf hs₀ hts hss hinTy hinB hinE hsnap hfree
  rw [hb] at hb₀
  injection hb₀ with hb₀
  subst hb₀
  obtain ⟨b', hb', c₂', evs', htr', hrel, hcfg⟩ :=
    body_core hc hp hcp hb hwf hs₀ hts hss hinTy hinB hinE hsnap hfree ih
  cases c₂' <;> simp only [CfgRel] at hcfg
  exact ⟨_, evs', .returned hb' htr', hrel, hcfg⟩

/-- **A body of the input that ends with an exception is simulated** (`BodyGoal`), when its run in
the CFG of its frame is (`CfgGoal`). -/
private theorem bodyGoal_raised {prog prog' : Program} (hc : SimCtx prog prog') {p : Procedure}
    {b₀ : Body} {s₀ sE : CState} {v : SemValue} {evs : Trace Core.Expression}
    (hb₀ : p.body = some b₀)
    (ih : CfgGoal prog prog' (.atBlock ((procFrame prog.ctx p b₀).cfg prog.ctx) b₀.cfg.entry s₀)
      evs (.raised sE v)) :
    BodyGoal prog prog' p s₀ evs (.raised sE v) := by
  intro p' b hp hcp hb hwf hs₀ hts hss hinTy hinB hinE hsnap hfree
  rw [hb] at hb₀
  injection hb₀ with hb₀
  subst hb₀
  obtain ⟨b', hb', c₂', evs', htr', hrel, hcfg⟩ :=
    body_core hc hp hcp hb hwf hs₀ hts hss hinTy hinB hinE hsnap hfree ih
  cases c₂' <;> simp only [CfgRel] at hcfg
  obtain ⟨rfl, hst⟩ := hcfg
  exact ⟨_, evs', .raised hb' htr', hrel, rfl, hst⟩

/-! ## Steps -/

/-- The empty run is simulated. -/
private theorem CfgGoal.refl {prog prog' : Program} (c : CConfig) : CfgGoal prog prog' c [] c :=
  fun _ _ _ _ _ _ _ _ _ c' h => ⟨c', [], .refl _, EvRel.nil, h⟩

/-- A simulated step followed by a simulated run is simulated. -/
private theorem CfgGoal.trans {prog prog' : Program} (hc : SimCtx prog prog') {c c₁ c₂ : CConfig}
    {e e' : Trace Core.Expression} (hs : StepCortex prog.ctx (EvalIRCmd prog.ctx) c e c₁)
    (h : CfgGoal prog prog' c e c₁) (h' : CfgGoal prog prog' c₁ e' c₂) :
    CfgGoal prog prog' c (e ++ e') c₂ := by
  intro xs fr fr' f ann hfr hwf hn hty c' hrel
  obtain ⟨c₁', e₁, hr₁, ht₁, hc₁⟩ := h xs fr fr' f ann hfr hwf hn hty c' hrel
  obtain ⟨c₂', e₂, hr₂, ht₂, hc₂⟩ := h' xs fr fr' f ann hfr hwf hs.noExn
    (trace_typed hc.typed (step_one hs) hn hty) c₁' hc₁
  exact ⟨c₂', e₁ ++ e₂, .trans _ hr₁ hr₂, ht₁.append ht₂, hc₂⟩

/-- The commands of a block of a frame of the input in a context without constrained types. -/
theorem SimCtx.blockCmds {prog prog' : Program} (hc : SimCtx prog prog') {xs : List String}
    {fr fr' : Fr} (hfr : FrRel xs fr fr') (blk : LBlock) :
    fr.blockCmds prog.ctx blk = blk.cmds.map chk ∧
      fr'.blockCmds prog'.ctx (renameBlock xs blk) = (blk.cmds.map chk).map (renameCmd xs) := by
  refine ⟨blockCmds_nil hc.cons hfr.vars hfr.exits blk, ?_⟩
  rw [blockCmds_nil hc.cons' hfr.vars' hfr.exits']
  simp only [renameBlock, List.map_map]
  exact List.map_congr_left fun c _ => chk_renameCmd xs c

/-- A block at a target of a transfer of the input's body is fetched by the output from a related
state that records no exception. -/
private theorem atBlock_rel {prog prog' : Program} (hc : SimCtx prog prog') {xs : List String}
    {fr fr' : Fr} (hfr : FrRel xs fr fr') {t : Label} (hT : ∃ lb ∈ fr.body.cfg.blocks,
      t ∈ lb.2.transfer.targets) {s s' : CState} (hst : StRel xs s s') (hs : s.exn = none) :
    CfgRel prog prog' xs fr fr' (.atBlock (fr.cfg prog.ctx) t s)
      (.atBlock (fr'.cfg prog'.ctx) t s') := by
  refine ⟨rfl, fun blk hl => ⟨s', by rw [hfr.later t blk hT hl]; rfl, ?_, hst⟩⟩
  have hl' : List.lookup t (fr'.cfg prog'.ctx).blocks = some _ :=
    lookup_frCfg.2 ⟨_, hfr.later t blk hT hl, rfl⟩
  have hs' := stepFetch (Γ := prog'.ctx) (E := EvalIRCmd prog'.ctx) hl' (hst.exn.trans hs)
  rw [(hc.blockCmds hfr blk).2] at hs'
  exact step_one hs'

/-- A fetch of the input is simulated. -/
private theorem fetch_goal {prog prog' : Program} (hc : SimCtx prog prog') {cfg : CFG Label IBlock}
    {t : Label} {s : CState} {blk : IBlock} (hl : List.lookup t cfg.blocks = some blk) :
    CfgGoal prog prog' (.atBlock cfg t s) [] (.inBlock cfg t blk.cmds blk.transfer s) := by
  rintro xs fr fr' f ann hfr - - - c' ⟨rfl, hrel⟩
  obtain ⟨b, hb, rfl⟩ := lookup_frCfg.1 hl
  obtain ⟨s', hsome, htr, hst⟩ := hrel b hb
  have hmem := mem_of_lookup hb
  have hcs := (hc.blockCmds hfr b).1
  refine ⟨_, [], htr, EvRel.nil, rfl, rfl, rfl, by rw [hcs], rfl, hst, hsome,
    fun c hc' => ?_, ⟨_, hmem, rfl⟩⟩
  rw [hcs] at hc'
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc'
  exact ⟨_, hmem, c₀, hc₀, rfl⟩

/-- In a body without a computation with a time binder (`Body.computationsTimePure`), a
variable that an expression of a command reads is one the command uses. -/
theorem fvs_mem_usedVars_pure {b : Body} (hp : b.computationsTimePure = true)
    {lb : Label × LBlock} (hlb : lb ∈ b.cfg.blocks) {c : IRCmd} (hc : c ∈ lb.2.cmds) {e : Expr}
    (he : e ∈ c.exprs) {x : Core.CoreIdent} (hx : x ∈ LocExpr.fvs e) : x ∈ c.usedVars := by
  obtain ⟨l, blk⟩ := lb
  have hc' := List.all_eq_true.1 (Bool.and_eq_true_iff.1 (List.all_eq_true.1 hp _ hlb)).1 c hc
  have hh : c.exprs.all (·.timePure) = true → x ∈ c.exprs.flatMap LocExpr.hfvs := fun ho =>
    List.mem_flatMap.2 ⟨e, he, LocExpr.fvs_sub_hfvs e x (List.all_eq_true.1 ho e he) hx⟩
  have hf : x ∈ c.exprs.flatMap LocExpr.fvs := List.mem_flatMap.2 ⟨e, he, hx⟩
  unfold IRCmd.usedVars
  cases c with
  | cmd k =>
    cases k with
    | set l => cases l <;> first | exact hf | exact hh hc'
    | _ => exact hf
  | _ => exact hh hc'

/-- In a body without a computation with a time binder (`Body.computationsTimePure`), the
condition of a jump has no time binder. -/
theorem guard_pure {b : Body} (hp : b.computationsTimePure = true)
    {lb : Label × LBlock} (hlb : lb ∈ b.cfg.blocks) {e : Expr} (he : e ∈ lb.2.transfer.guards) :
    e.timePure = true := by
  obtain ⟨l, blk⟩ := lb
  exact List.all_eq_true.1 (Bool.and_eq_true_iff.1 (List.all_eq_true.1 hp _ hlb)).2 e he

/-- In a body without a computation with a time binder (`Body.computationsTimePure`), the
arguments of a call have no time binder. -/
theorem callArgs_pure {b : Body} (hp : b.computationsTimePure = true) {lb : Label × LBlock}
    (hlb : lb ∈ b.cfg.blocks) :
    ∀ lhs q args md, IRCmd.call lhs q args md ∈ lb.2.cmds → ∀ e ∈ args, e.timePure = true :=
  fun _ _ _ _ hcm e he => by
    obtain ⟨l, blk⟩ := lb
    exact List.all_eq_true.1
      (List.all_eq_true.1 (Bool.and_eq_true_iff.1 (List.all_eq_true.1 hp _ hlb)).1 _ hcm) e he

/-- The variables of a command of a block of a body are variables of the body: those it updates
and declares, and, when no computation of the body has a time binder, those its expressions
read. -/
private theorem cmd_vars {b : Body} {lb : Label × LBlock} (hlb : lb ∈ b.cfg.blocks) {c : IRCmd}
    (hc : c ∈ lb.2.cmds) :
    (b.computationsTimePure = true →
      ∀ e ∈ c.exprs, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, x ∈ b.used) ∧
    (∀ x ∈ c.updated, x ∈ b.used) ∧ ∀ x ∈ c.declared, x ∈ b.declared := by
  refine ⟨fun hp e he x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · refine List.mem_flatMap.2 ⟨lb, hlb, List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, ?_⟩)⟩
    exact List.mem_append_left _ (fvs_mem_usedVars_pure hp hlb hc he hx)
  · refine List.mem_flatMap.2 ⟨lb, hlb, List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, ?_⟩)⟩
    exact List.mem_append_right _ hx
  · exact List.mem_flatMap.2 ⟨lb, hlb, List.mem_flatMap.2 ⟨c, hc, hx⟩⟩

/-- The variables of a command of the input's body, as the relation runs it, have no prefix of
the copies, and its declarations are not renamed. -/
private theorem cmdOK_chk {xs : List String} {fr fr' : Fr} (hfr : FrRel xs fr fr')
    {lb : Label × LBlock} (hlb : lb ∈ fr.body.cfg.blocks) {c₀ : IRCmd} (hc₀ : c₀ ∈ lb.2.cmds) :
    CmdOK xs (chk c₀) := by
  obtain ⟨he, hu, hd⟩ := cmd_vars hlb hc₀
  have hn : ∀ x ∈ fr.body.used, copyPrefix.isPrefixOf x.name = false := fun x hx =>
    hfr.names x (List.mem_append_left _ hx)
  have hk : (chk c₀).exprs = c₀.exprs ∧ (chk c₀).updated = c₀.updated ∧
      (chk c₀).declared = c₀.declared := by
    cases c₀ <;> exact ⟨rfl, rfl, rfl⟩
  have hcp := List.all_eq_true.1 (Bool.and_eq_true_iff.1
    (List.all_eq_true.1 hfr.pure lb hlb)).1 c₀ hc₀
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hk.1]; exact fun e h x hx => hn x (he hfr.pure e h x hx)
  · rw [hk.2.1]; exact fun x h => hn x (hu x h)
  · rw [hk.2.2]
    exact fun x h => ⟨hfr.names x (List.mem_append_right _ (hd x h)), hfr.undecl x (hd x h)⟩
  · rw [hk.1]
    exact fun e h => ⟨hfr.labels lb hlb c₀ hc₀ e h,
      fun x hx => hfr.stamps x (List.mem_append_left _ (he hfr.pure e h x hx))⟩
  · cases c₀ with
    | cmd k => cases k <;> first | trivial | exact hcp
    | _ => exact hcp

/-- A command step of the input in a block, to a state that records no exception, is simulated,
when the command is (`CmdGoal`). -/
private theorem stepCmd_goal {prog prog' : Program} {cfg : CFG Label IBlock} {t : Label}
    {c : IRCmd} {cs : List IRCmd} {tr : TransferCmd Label CortexExpression} {s r : CState}
    {evs : Trace Core.Expression} (hr : r.exn = none) (ih : CmdGoal prog prog' s c r evs) :
    CfgGoal prog prog' (.inBlock cfg t (c :: cs) tr s) evs (.inBlock cfg t cs tr r) := by
  intro xs fr fr' f ann hfr hwf hn hty c' hrel
  cases c' <;> simp only [CfgRel] at hrel
  obtain ⟨rfl, rfl, rfl, rfl, rfl, hst, hsome, hcs, htr⟩ := hrel
  obtain ⟨-, hcT, hf, hts⟩ := hty
  obtain ⟨lb, hlb, c₀, hc₀, rfl⟩ := hcs _ (.head _)
  obtain ⟨s₁', evs', hE, hrel', hst'⟩ := ih xs _ ann (cmdOK_chk hfr hlb hc₀)
    (hcT _ (.head _)) (hf ▸ hts) (hf ▸ hwf) hst
  have hs' : _ = none := hst.exn.trans hn
  exact ⟨_, evs', step_one (stepCmd hE (hst'.exn.trans (hr.trans hs'.symm)) hs'), hrel', rfl, rfl,
    rfl, rfl, rfl, hst', hsome, fun c h => hcs c (.tail _ h), htr⟩

/-- The condition of a transfer of a block of a body without a computation with a time binder
reads variables of the body. -/
private theorem cond_vars {b : Body} (hp : b.computationsTimePure = true) {lb : Label × LBlock}
    (hlb : lb ∈ b.cfg.blocks) {c : Expr}
    {lt lf : Label} {md : MetaData CortexExpression} (ht : lb.2.transfer = .condGoto c lt lf md) :
    ∀ x ∈ HasFvars.getFvars (P := CortexExpression) c, x ∈ b.used := fun x hx =>
  List.mem_flatMap.2 ⟨lb, hlb, List.mem_append_right _ (by
    rw [ht]
    exact LocExpr.fvs_sub_hfvs c x (guard_pure hp hlb (by simp [ht, TransferCmd.guards])) hx)⟩

/-- A jump of the input is simulated. -/
private theorem goto_goal {prog prog' : Program} (hc : SimCtx prog prog') {cfg : CFG Label IBlock}
    {t : Label} {c : Expr} {lt lf l : Label} {md : MetaData CortexExpression} {s : CState} {v : Bool}
    (hcond : ceval prog.ctx s.env.factory s.env.store c =
      some (cond v (HasBool.ttVal (P := Core.Expression) s.env.factory)
        (HasBool.ffVal (P := Core.Expression) s.env.factory)))
    (hl : l = if v then lt else lf) :
    CfgGoal prog prog' (.inBlock cfg t [] (.condGoto c lt lf md) s) [] (.atBlock cfg l s) := by
  intro xs fr fr' f ann hfr _ hn _ c' hrel
  cases c' with
  | inBlock fr₁ t₁ cs₁ tr₁ s' =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, hst, -, -, lb, hlb, htr⟩ := hrel
    have hcv : ceval prog'.ctx s'.env.factory s'.env.store (renameExpr xs c) =
        ceval prog.ctx s.env.factory s.env.store c := by
      rw [hst.factory]
      simp only [ceval, hc.eraseExpr_eq]
      exact eval_renameExpr_pure hc.noState hst.holds hst.heapKept
        (fun x hx => hfr.names x (List.mem_append_left _ (cond_vars hfr.pure hlb htr x hx)))
        (guard_pure hfr.pure hlb (by simp [htr, TransferCmd.guards]))
        fun x hx => hfr.stamps x (List.mem_append_left _ (cond_vars hfr.pure hlb htr x hx))
    have hT : ∃ lb ∈ fr.body.cfg.blocks, l ∈ lb.2.transfer.targets := by
      refine ⟨lb, hlb, ?_⟩
      rw [htr]
      simp only [TransferCmd.targets]
      subst hl
      cases v <;> split <;> simp_all
    refine ⟨_, [], step_one ?_, EvRel.nil, atBlock_rel hc hfr hT hst hn⟩
    subst hl
    exact stepGoto (b := v) (hcv.trans (by rw [hcond, hst.factory]; cases v <;> rfl))
      (hst.exn.trans hn)
  | _ => simp only [CfgRel] at hrel

/-- A nondeterministic jump of the input is simulated. -/
private theorem nondet_goal {prog prog' : Program} (hc : SimCtx prog prog')
    {cfg : CFG Label IBlock} {t lt lf l : Label} {md : MetaData CortexExpression} {s : CState}
    (v : Bool) (hl : l = if v then lt else lf) :
    CfgGoal prog prog' (.inBlock cfg t [] (.nondetGoto lt lf md) s) [] (.atBlock cfg l s) := by
  intro xs fr fr' f ann hfr _ hn _ c' hrel
  cases c' with
  | inBlock fr₁ t₁ cs₁ tr₁ s' =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, hst, -, -, lb, hlb, htr⟩ := hrel
    have hT : ∃ lb ∈ fr.body.cfg.blocks, l ∈ lb.2.transfer.targets := by
      refine ⟨lb, hlb, ?_⟩
      rw [htr]
      subst hl
      cases v <;> simp
    refine ⟨_, [], step_one ?_, EvRel.nil, atBlock_rel hc hfr hT hst hn⟩
    subst hl
    exact stepNondet v (hst.exn.trans hn)
  | _ => simp only [CfgRel] at hrel

/-- A `finish` of the input is simulated. -/
private theorem finish_goal {prog prog' : Program} {cfg : CFG Label IBlock} {t : Label}
    {md : MetaData CortexExpression} {s : CState} :
    CfgGoal prog prog' (.inBlock cfg t [] (.finish md) s) [] (.returned s) := by
  intro xs fr fr' f ann hfr _ hn _ c' hrel
  cases c' <;> simp only [CfgRel] at hrel
  obtain ⟨rfl, rfl, rfl, rfl, rfl, hst, -⟩ := hrel
  exact ⟨_, _, step_one (stepFinish (hst.exn.trans hn)), EvRel.nil, hst⟩

/-! ## Exceptions -/

/-- The summary of an exception that escapes a renamed command is the command's. -/
private theorem raiseSummary_rename {prog prog' : Program} (hc : SimCtx prog prog')
    (xs : List String) (c : IRCmd) :
    raiseSummary prog'.ctx (renameCmd xs c) = raiseSummary prog.ctx c := by
  have hcs : ∀ q, raiseSummary.callSummary prog'.ctx q = raiseSummary.callSummary prog.ctx q := by
    intro q
    unfold raiseSummary.callSummary
    rcases find_rel₂ hc.procs q with ⟨h1, h2⟩ | ⟨p, p', h1, h2, h3⟩
    · simp only [UnorderedProgram.findProcedure?] at h1 h2 ⊢
      rw [h1, h2]
    · simp only [UnorderedProgram.findProcedure?] at h1 h2 ⊢
      rw [h1, h2, Option.bind_some, Option.bind_some, (copyInputs_same h3).2.2.2.2.2.1]
  cases c with
  | cmd c => cases c <;> rfl
  | call lhs q args md => exact hcs q
  | virtualCall lhs o m args md => exact hcs _
  | _ => rfl

/-- No exception of the input is caught: a block of a frame of the input has no handlers. -/
private theorem caught_goal {prog prog' : Program} {cfg : CFG Label IBlock} {t : Label}
    {c : IRCmd} {cs : List IRCmd} {tr : TransferCmd Label CortexExpression} {s : CState}
    {ty : LMonoTy} {h : Handler} {blk : IBlock} {evs : Trace Core.Expression} {c₂ : CConfig}
    (hl : List.lookup t cfg.blocks = some blk) (hh : blk.handlerFor? prog.ctx ty = some h) :
    CfgGoal prog prog' (.inBlock cfg t (c :: cs) tr s) evs c₂ := by
  intro xs fr fr' f ann hfr _ _ _ c' hrel
  cases c' <;> simp only [CfgRel] at hrel
  obtain ⟨rfl, -⟩ := hrel
  obtain ⟨b, -, rfl⟩ := lookup_frCfg.1 hl
  simp [IBlock.handlerFor?, hfr.handlers] at hh

/-- A command of the input that ends with an exception, in a block of a frame of the input, in a
related configuration, steps in the output to the same exception: the command's simulation gives
the output's run of the renamed command, and the output's block has no handlers and the input's
`throws` clause. -/
private theorem raise_sim {prog prog' : Program} (hc : SimCtx prog prog') {xs : List String}
    {fr fr' : Fr} (hfr : FrRel xs fr fr') {f : Fac} {ann : Core.Expression.Ident → Option LMonoTy}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f) {t : Label} {c : IRCmd}
    {cs : List IRCmd} {tr : TransferCmd Label CortexExpression} {s s₁ : CState} {v : SemValue}
    {evs : Trace Core.Expression} {ty : LMonoTy} (hx : s₁.exn = some v)
    (hdt : semDynTy prog.ctx s.env.factory v = some ty)
    (hty : CConfig.Typed prog.ctx f ann (.inBlock (fr.cfg prog.ctx) t (c :: cs) tr s))
    (ih : CmdGoal prog prog' s c s₁ evs) {c' : CConfig}
    (hrel : CfgRel prog prog' xs fr fr' (.inBlock (fr.cfg prog.ctx) t (c :: cs) tr s) c') :
    ∃ cs' tr' s' s₁' evs' blk',
      c' = .inBlock (fr'.cfg prog'.ctx) t (renameCmd xs c :: cs') tr' s' ∧
      EvalIRCmd prog'.ctx s' (renameCmd xs c) s₁' evs' ∧ s₁'.exn = some v ∧
      semDynTy prog'.ctx s'.env.factory v = some ty ∧
      List.lookup t (fr'.cfg prog'.ctx).blocks = some blk' ∧
      blk'.handlerFor? prog'.ctx ty = none ∧ blk'.throws = fr.throws ∧ EvRel evs evs' ∧
      StRel xs s₁ s₁' := by
  cases c' <;> simp only [CfgRel] at hrel
  obtain ⟨-, rfl, rfl, rfl, rfl, hst, hsome, hcs, -⟩ := hrel
  obtain ⟨-, hcT, hf, hts⟩ := hty
  obtain ⟨lb, hlb, c₀, hc₀, rfl⟩ := hcs _ (.head _)
  obtain ⟨s₁', evs', hE, hrel', hst'⟩ := ih xs _ ann (cmdOK_chk hfr hlb hc₀)
    (hcT _ (.head _)) (hf ▸ hts) (hf ▸ hwf) hst
  rw [← hst.factory, ← hc.semDynTy_eq] at hdt
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hsome
  exact ⟨_, _, _, s₁', evs', _, rfl, hE, hst'.exn.trans hx, hdt, lookup_frCfg.2 ⟨b', hb', rfl⟩,
    by simp [IBlock.handlerFor?, hfr.handlers'], hfr.throws, hrel', hst'⟩

/-- An exception of the input that escapes a procedure with `throws` is simulated, when its
command is (`CmdGoal`). -/
private theorem throws_goal {prog prog' : Program} (hc : SimCtx prog prog') {cfg : CFG Label IBlock}
    {t : Label} {c : IRCmd} {cs : List IRCmd} {tr : TransferCmd Label CortexExpression}
    {s s₁ : CState} {v : SemValue} {evs : Trace Core.Expression} {ty : LMonoTy} {th : TypeName}
    {blk : IBlock} (hx : s₁.exn = some v) (hdt : semDynTy prog.ctx s.env.factory v = some ty)
    (hl : List.lookup t cfg.blocks = some blk) (hth : blk.throws = some th)
    (ih : CmdGoal prog prog' s c s₁ evs) :
    CfgGoal prog prog' (.inBlock cfg t (c :: cs) tr s) evs (.raised s₁ v) := by
  intro xs fr fr' f ann hfr hwf _ hty c' hrel
  obtain ⟨rfl, -⟩ : cfg = fr.cfg prog.ctx ∧ True := by
    cases c' <;> simp only [CfgRel] at hrel
    exact ⟨hrel.1, trivial⟩
  obtain ⟨b, -, rfl⟩ := lookup_frCfg.1 hl
  obtain ⟨cs', tr', s', s₁', evs', blk', rfl, hE, hx', hdt', hl', hh', hth', hrel', hst'⟩ :=
    raise_sim hc hfr hwf hx hdt hty ih hrel
  exact ⟨_, evs', step_one (StepCortex.cmd_uncaught_throws hE hx' hdt' hl' hh' (hth'.trans hth)),
    hrel', rfl, hst'⟩

/-- An exception of the input that escapes a procedure without `throws` is simulated, when its
command is (`CmdGoal`). -/
private theorem nothrows_goal {prog prog' : Program} (hc : SimCtx prog prog')
    {cfg : CFG Label IBlock} {t : Label} {c : IRCmd} {cs : List IRCmd}
    {tr : TransferCmd Label CortexExpression} {s s₁ : CState} {v : SemValue}
    {evs : Trace Core.Expression} {ty : LMonoTy} {blk : IBlock} (hx : s₁.exn = some v)
    (hdt : semDynTy prog.ctx s.env.factory v = some ty)
    (hl : List.lookup t cfg.blocks = some blk) (hth : blk.throws = none)
    (ih : CmdGoal prog prog' s c s₁ evs) :
    CfgGoal prog prog' (.inBlock cfg t (c :: cs) tr s)
      (evs ++ uncaughtEvents prog.ctx s₁.env.factory s₁.env.store c)
      (.returned { s₁ with exn := none }) := by
  intro xs fr fr' f ann hfr hwf _ hty c' hrel
  obtain ⟨rfl, -⟩ : cfg = fr.cfg prog.ctx ∧ True := by
    cases c' <;> simp only [CfgRel] at hrel
    exact ⟨hrel.1, trivial⟩
  obtain ⟨b, -, rfl⟩ := lookup_frCfg.1 hl
  obtain ⟨cs', tr', s', s₁', evs', blk', rfl, hE, hx', hdt', hl', hh', hth', hrel', hst'⟩ :=
    raise_sim hc hfr hwf hx hdt hty ih hrel
  refine ⟨_, _, step_one (StepCortex.cmd_uncaught_nothrows hE hx' hdt' hl' hh' (hth'.trans hth)),
    hrel'.append ?_, hst'.withExn none⟩
  unfold EvRel uncaughtEvents
  rw [md_renameCmd, raiseSummary_rename hc, hst'.factory]
  refine .cons ⟨rfl, rfl, rfl, ?_⟩ (.cons ⟨rfl, rfl, rfl, ?_⟩ .nil) <;>
    exact LExpr.denoteEval_congr _ fun _ _ hx => by simp at hx

/-- An unwrap of a null reference of the input is simulated by the renamed call. -/
private theorem unwrap_goal {prog prog' : Program} (hc : SimCtx prog prog')
    {cfg : CFG Label IBlock} {t : Label} {lhs : List Core.Expression.Ident} {args : List Expr}
    {md : MD} {cs : List IRCmd} {tr : TransferCmd Label CortexExpression} {s : CState}
    {p : Procedure} {a : Expr} {n : SemValue} {x : Core.Expression.Ident}
    {ty : Core.Expression.Ty} {pre : Precondition} {y : Core.Expression.Ident} {w : SemValue}
    {σ₁ : Store}
    (hfp : prog.ctx.findProcedure? nullableValueName = some p) (hpi : p.inputs = [(x, ty)])
    (hargs : args = [a]) (ha : ceval prog.ctx s.env.factory s.env.store a = some n)
    (hpre : pre ∈ p.requires) (hfail : UnwrapFails prog.ctx s.env.factory x n pre)
    (hl : lhs = [y])
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store y w)
    (hsafe : SafeRef s.env.factory s.heap w)
    (hu : UpdateState Core.Expression s.env.store y w σ₁) :
    CfgGoal prog prog' (.inBlock cfg t (.call lhs nullableValueName args md :: cs) tr s)
      [unwrapEvent prog.ctx s.env.factory x n pre md]
      (.inBlock cfg t cs tr ⟨{ s.env with store := σ₁ }, s.heap, none, s.times⟩) := by
  intro xs fr fr' f ann hfr _ _ _ c' hrel
  cases c' <;> simp only [CfgRel] at hrel
  obtain ⟨rfl, rfl, rfl, rfl, rfl, hrel, hsome, hcs, htr⟩ := hrel
  obtain ⟨lb, hlb, c₀, hc₀, hce⟩ := hcs _ (.head _)
  have hok := cmdOK_chk hfr hlb hc₀
  rw [← hce] at hok
  subst hargs hl
  obtain ⟨p', hfp', hcp, -⟩ := hc.find hfp
  obtain ⟨-, hin, -, hreq, -⟩ := copyInputs_same hcp
  have ha' := ceval_sim hc hrel (hok.pure hok.2.2.2.2 a (.head _)) ha
  obtain ⟨σ₁', hst', hu', hrel'⟩ := write_sim hrel (hok.2.1 y (.head _)) hst hu
  rw [← hrel.factory, ← hc.unwrapFails_eq] at hfail
  rw [← hrel.factory, ← hrel.heap] at hsafe
  refine ⟨_, _, step_one (StepCortex.unwrapNull hfp' (hin.trans hpi) rfl ha' (hreq ▸ hpre) hfail
    rfl hst' hsafe hu'), ?_, rfl, rfl, rfl, rfl, rfl,
    ⟨hrel'.factory, hrel.heap, rfl, hrel'.holds, hrel'.free, hrel'.bound, hrel'.heapKept,
      hrel'.entry, hrel'.snaps, hrel'.entryBound⟩, hsome,
    fun c h => hcs c (.tail _ h), htr⟩
  rw [hc.unwrapEvent_eq, hrel.factory]
  exact EvRel.refl _

/-! ## The simulation -/

/-- **The runs of a frame of the input are simulated.** Every run of the input in the CFG of a
frame, through blocks, calls and exceptions, is simulated by a run of the output in the CFG of the
lowered frame (`CfgGoal`): by mutual induction over commands, calls, bodies and steps. -/
theorem trace_sim {prog prog' : Program} (hc : SimCtx prog prog') {c c' : CConfig}
    {evs : Trace Core.Expression}
    (h : ReflTransTrace (StepCortex prog.ctx (EvalIRCmd prog.ctx)) c evs c') :
    CfgGoal prog prog' c evs c' := by
  refine EvalIRCmd.rec_1
    (motive_1 := fun s c s₁ evs _ => CmdGoal prog prog' s c s₁ evs)
    (motive_2 := fun s lhs n args md s₁ evs _ => CallGoal prog prog' s lhs n args md s₁ evs)
    (motive_3 := fun p s₀ evs r _ => BodyGoal prog prog' p s₀ evs r)
    (motive_4 := fun c evs c' _ => CfgGoal prog prog' c evs c')
    (motive_5 := fun c evs c' _ => CfgGoal prog prog' c evs c')
    (motive_6 := fun c evs c' _ => CfgGoal prog prog' c evs c')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ h
  · exact fun hev hsafe hr hn hrd => cmdGoal_base hc hev hsafe hr hn hrd
  · exact fun hr hev => cmdGoal_check hc hr hev
  · exact fun hrd hnone hev hsafe hn hr => cmdGoal_baseHeap hc hrd hnone hev hsafe hn hr
  · exact fun hn hl => cmdGoal_setLoc hc hn hl
  · exact fun hcd hn hw hst hu hov => cmdGoal_new hc hcd hn hw hst hu hov
  · exact fun hm hv htt hst hu => cmdGoal_instanceOf hc hm hv htt hst hu
  · exact fun hm hat hin hl hn hna hst hu => cmdGoal_newArray hc hm hat hin hl hn hna hst hu
  · exact fun ha hal hi hit hm hat hrd hst hu =>
      cmdGoal_readElem hc ha hal hi hit hm hat hrd hst hu
  · exact fun ha hal hi hit hw hs hm hat hwt hwr =>
      cmdGoal_writeElem hc ha hal hi hit hw hs hm hat hwt hwr
  · exact fun ha hal hn hst hu => cmdGoal_arrayLength hc ha hal hn hst hu
  · exact fun hv ha hct hst hu => cmdGoal_instanceOfComponent hc hv ha hct hst hu
  · exact fun hv hs => cmdGoal_throw hc hv hs
  · exact cmdGoal_snapshot
  · exact fun _ ih => cmdGoal_call ih
  · exact fun hv hdt _ ih => cmdGoal_vcall hc hv hdt ih
  · exact fun hfp habs hcf hss hnu _ hnd' hrd hgb hrel hup ih =>
      callGoal_normal hc hfp habs hcf hss hnu hnd' hrd hgb hrel hup ih
  · exact fun hfp habs hcf hss hnu _ hnd' hgb ih =>
      callGoal_raised hc hfp habs hcf hss hnu hnd' hgb ih
  · exact fun hfp habs hcf hss hhav hht hgr hss₁ hnd' hrd hgb hrel hup =>
      callGoal_abstract hc hfp habs hcf hss hhav hht hgr hss₁ hnd' hrd hgb hrel hup
  · exact fun hb _ ih => bodyGoal_returned hc hb ih
  · exact fun hb _ ih => bodyGoal_raised hc hb ih
  · exact fun c => CfgGoal.refl c
  · exact fun _ _ _ _ _ hs _ ih ih' => CfgGoal.trans hc hs ih ih'
  · exact fun _ ih => ih
  · exact fun _ _ _ hl hh _ _ => caught_goal hl hh
  · exact fun _ hx hdt hl _ hth ih => throws_goal hc hx hdt hl hth ih
  · exact fun _ hx hdt hl _ hth ih => nothrows_goal hc hx hdt hl hth ih
  · exact fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => unwrap_goal hc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  · exact fun hl => fetch_goal hc hl
  · exact fun _ ih => stepCmd_goal rfl ih
  · exact fun hcond => goto_goal hc (v := true) (s := ⟨⟨_, _⟩, _, none, _⟩) hcond rfl
  · exact fun hcond => goto_goal hc (v := false) (s := ⟨⟨_, _⟩, _, none, _⟩) hcond rfl
  · exact nondet_goal hc true rfl
  · exact nondet_goal hc false rfl
  · exact finish_goal

/-- A name a body assigns is the name of a variable the body updates or declares. -/
theorem assigned_mem {b : Body} {n : String} (h : n ∈ b.assignedNames) :
    ∃ z ∈ b.used ++ b.declared, z.name = n := by
  obtain ⟨lb, hlb, hn⟩ := List.mem_flatMap.1 h
  obtain ⟨c, hc, hn⟩ := List.mem_flatMap.1 hn
  obtain ⟨-, hu, hd⟩ := cmd_vars hlb hc
  have key : ∃ z ∈ c.updated ++ c.declared, z.name = n := by
    cases c with
    | cmd c =>
      cases c <;> simp_all [Cortex.assignedNames, IRCmd.updated, IRCmd.declared]
    | _ => simp_all [Cortex.assignedNames, IRCmd.updated, IRCmd.declared]
  obtain ⟨z, hz, rfl⟩ := key
  rcases List.mem_append.1 hz with hz | hz
  · exact ⟨z, List.mem_append_left _ (hu z hz), rfl⟩
  · exact ⟨z, List.mem_append_right _ (hd z hz), rfl⟩

end -- public section

end Cortex.CopyAssignedInputs
