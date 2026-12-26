/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.CFGSemantics
public import Strata.DL.Imperative.StmtSemanticsProps
import all Strata.DL.Imperative.Cmd
import Strata.Util.ListUtilsProps

public section

namespace Imperative

/-! # CFG small-step semantics: properties

Property lemmas about `StepCFGE`/`StepCFGStarE`, kept separate from any single
transform's correctness proof so they can be reused by any CFG client.

Key theorems:
  * `StepCFGGeneric.imp` — `StepCFGGeneric` is monotone in its command relation.
  * `StepCFGE.deterministic` — one-step determinism of `StepCFGE`.
  * `StepCFGE.imp` — `StepCFGE` is monotone in its command relation.
  * `StepCFGE.preserves_factory` / `StepCFGStarE.preserves_factory` — one-step
    and traced CFG executions preserve the environment's expression factory.
  * `StepCFGE.events_factory` / `StepCFGStarE.events_factory` — one-step and
    traced CFG executions emit only events captured under the environment's
    factory, when commands do.
  * `StepCFGE.mapFactory` / `StepCFGStarE.mapFactory` — one-step and traced CFG
    executions stay executions with the factory replaced by its image under `φ`.
  * `storeAgreement_through_projectStore'` — store agreement survives a
    block-exit projection.
  * `StepCFGE.semanticWF_evalCmdE` / `StepCFGStarE.semanticWF_evalCmdE` — CFG
    runs from well-formed stores emit semantically well-formed event snapshots.
  * `cfg_run_keeps_of_not_modified` — a CFG run keeps the value of a variable no command of
    the CFG modifies (`CFGKeeps`).
  * `cfg_run_preserves_typedAt` — a CFG run keeps a typed slot at its type.
  * `CmdsRun.append_rest` / `CmdsRun.trans` / `CmdsRun.append` — runs of command lists
    extend and compose.
  * `StepCFGStarE.inBlock_append` — a run from inside a block runs a prefix of its first
    commands, or all of them and then goes on. -/

/-- Monotonicity of `StepCFGGeneric` in the command relation: a step for `EvalCommand` is a step
for any `EvalCommand'` that holds whenever `EvalCommand` holds. Only the command rule reads the
relation. -/
theorem StepCFGGeneric.imp {Label Command : Type} [BEq Label] {P : PureExpr} {Block : Type}
    {Mutable : Type _} {Config : Type _} {EventT : Type _} [BlockLike Label Command P Block]
    {smallStep : CFGConfigGeneric Label Command P Block Mutable Config}
    {EvalBranchCond : P.Factory → Mutable → P.Expr → Bool → Prop}
    {EvalCommand EvalCommand' : P.Factory → Mutable → Command → Mutable → List EventT → Prop}
    (hE : ∀ f m c m' evs, EvalCommand f m c m' evs → EvalCommand' f m c m' evs)
    {c : Config} {evs : List EventT} {c' : Config}
    (h : StepCFGGeneric smallStep EvalBranchCond EvalCommand c evs c') :
    StepCFGGeneric smallStep EvalBranchCond EvalCommand' c evs c' := by
  cases h with
  | step_cmd h => exact .step_cmd (hE _ _ _ _ _ h)
  | fetch h => exact .fetch h
  | goto_true h => exact .goto_true h
  | goto_false h => exact .goto_false h
  | nondet_true => exact .nondet_true
  | nondet_false => exact .nondet_false
  | finish => exact .finish

/-- `StepCFGE` is deterministic: from a single source config, at most one target
    and event list are reachable in one step.  The shared source config carries
    the factory in its `Env` (`ρ.factory`), which pins each `condGoto` condition
    to one value, so `goto_true` and `goto_false` cannot both fire;
    `fetch`/`finish` are structurally functional and `step_cmd` inherits
    determinism from the command relation (`hcmd`).  This machine-checks the
    determinism the `StepCFGE` docstring relies on, guarding against a later
    constructor addition silently reintroducing nondeterminism. A nondeterministic jump
    (`nondetGoto`) is the one step with two targets, so the source must not be one
    (`hnd`). -/
theorem StepCFGE.deterministic
    {l CmdT : Type} {EventT : Type _} [BEq l] {P : PureExpr} {EvalCmd : EvalCmdParamE P CmdT EventT}
    [HasBool P] [HasBoolOps P] [HasVal P] [HasFvars P]
    {s t₁ t₂ : CFGConfig l CmdT P} {tr₁ tr₂ : List EventT}
    (hcmd : ∀ σ c σ₁ e₁ σ₂ e₂,
      EvalCmd s.getEnv.factory σ c σ₁ e₁ →
      EvalCmd s.getEnv.factory σ c σ₂ e₂ → σ₁ = σ₂ ∧ e₁ = e₂)
    (hnd : ∀ g t lt lf md ρ, s ≠ .inBlock g t [] (.nondetGoto lt lf md) ρ)
    (h₁ : StepCFGE P EvalCmd s tr₁ t₁)
    (h₂ : StepCFGE P EvalCmd s tr₂ t₂) :
    t₁ = t₂ ∧ tr₁ = tr₂ := by
  cases h₁ <;> cases h₂ <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl (hnd _ _ _ _ _ _) | skip
  case fetch.fetch =>
    -- `List.lookup` is functional: the two fetched blocks agree.
    simp_all
  case step_cmd.step_cmd =>
    -- The command relation is deterministic (`hcmd`) under the shared factory.
    rename_i h₁ _ h₂
    obtain ⟨rfl, rfl⟩ := hcmd _ _ _ _ _ _ h₁ h₂
    exact ⟨rfl, rfl⟩
  case goto_true.goto_false =>
    -- The shared source config pins the condition, so `tt = ff` — impossible.
    exact absurd
      ((‹P.eval _ _ _ = some (HasBool.ttVal _)›).symm.trans ‹P.eval _ _ _ = some (HasBool.ffVal _)›)
      (by simp [HasBool.ttVal_ne_ffVal])
  case goto_false.goto_true =>
    exact absurd
      ((‹P.eval _ _ _ = some (HasBool.ttVal _)›).symm.trans ‹P.eval _ _ _ = some (HasBool.ffVal _)›)
      (by simp [HasBool.ttVal_ne_ffVal])

/-- Store-agreement transport through a `.block`-step projection, tolerant of
factory restoration: the outer env's factory field may be restored to any parent
factory `f` (as it is by `step_block_done`/`step_block_exit_match` in mainline),
since store agreement only depends on the store field.  Given a record-update
equality showing the outer store is the projection of the inner store, and an
agreement between the inner store and a CFG store, derive agreement between the
outer store and the CFG store. -/
theorem storeAgreement_through_projectStore' {P : PureExpr}
    {σ_parent : SemanticStore P} {ρ_inner ρ_blk : Env P}
    {σ_cfg : SemanticStore P}
    (h_ρ_blk_eq : ρ_blk = { ρ_inner with store := projectStore σ_parent ρ_inner.store })
    (h_agree_body : StoreAgreement ρ_inner.store σ_cfg) :
    StoreAgreement ρ_blk.store σ_cfg := by
  have h_store : ρ_blk.store = projectStore σ_parent ρ_inner.store := by rw [h_ρ_blk_eq]
  rw [h_store]
  exact StoreAgreement.trans (StoreAgreement.of_projectStore _ _) h_agree_body

/-! ## `StepCFGE`: monotonicity and factory preservation -/

section StepCFGE

variable {l CmdT : Type} {EventT : Type _} [BEq l] {P : PureExpr}
  {EvalCmd : EvalCmdParamE P CmdT EventT}
  [HasBool P] [HasBoolOps P] [HasVal P] [HasFvars P]
  {cfg : CFG l (BasicBlock l CmdT P)}

/-- Monotonicity of `StepCFGE` in the command relation: if `EvalCmd` implies
`EvalCmd'` pointwise, every `StepCFGE` step for `EvalCmd` is a `StepCFGE` step
for `EvalCmd'`.  The control-flow rules are command-agnostic; only `step_cmd`
uses the hypothesis. -/
theorem StepCFGE.imp
    {EvalCmd' : EvalCmdParamE P CmdT EventT}
    (h_imp : ∀ fac σ c σ' emitted, EvalCmd fac σ c σ' emitted → EvalCmd' fac σ c σ' emitted)
    {c : CFGConfig l CmdT P} {tr : List EventT} {c' : CFGConfig l CmdT P}
    (h : StepCFGE P EvalCmd c tr c') :
    StepCFGE P EvalCmd' c tr c' :=
  StepCFGGeneric.imp h_imp h

/-- A CFG event step preserves the expression factory in its environment. -/
theorem StepCFGE.preserves_factory
    {c : CFGConfig l CmdT P} {tr : List EventT} {c' : CFGConfig l CmdT P}
    (h : StepCFGE P EvalCmd c tr c') :
    c.getEnv.factory = c'.getEnv.factory := by
  cases h <;> rfl

/-- A traced CFG execution preserves the expression factory. -/
theorem StepCFGStarE.preserves_factory
    {c : CFGConfig l CmdT P} {tr : List EventT} {c' : CFGConfig l CmdT P}
    (h : StepCFGStarE P EvalCmd c tr c') :
    c.getEnv.factory = c'.getEnv.factory := by
  induction h with
  | refl => rfl
  | step _ _ _ _ _ hstep _ ih => exact hstep.preserves_factory.trans ih

/-- A CFG event step emits only events captured under the environment's factory, given a
command evaluator that does (`h_cmd`). -/
theorem StepCFGE.events_factory {fac : EventT → P.Factory}
    (h_cmd : ∀ {f : P.Factory} {σ σ' : SemanticStore P} {c : CmdT} {emitted : List EventT},
      EvalCmd f σ c σ' emitted → ∀ ev ∈ emitted, fac ev = f)
    {c : CFGConfig l CmdT P} {tr : List EventT} {c' : CFGConfig l CmdT P}
    (h : StepCFGE P EvalCmd c tr c') :
    ∀ ev ∈ tr, fac ev = c.getEnv.factory := by
  cases h with
  | step_cmd h => exact h_cmd h
  | _ => simp

/-- A traced CFG execution emits only events captured under the factory of its initial
environment, given a command evaluator that does (`h_cmd`). -/
theorem StepCFGStarE.events_factory {fac : EventT → P.Factory}
    (h_cmd : ∀ {f : P.Factory} {σ σ' : SemanticStore P} {c : CmdT} {emitted : List EventT},
      EvalCmd f σ c σ' emitted → ∀ ev ∈ emitted, fac ev = f)
    {c : CFGConfig l CmdT P} {tr : List EventT} {c' : CFGConfig l CmdT P}
    (h : StepCFGStarE P EvalCmd c tr c') :
    ∀ ev ∈ tr, fac ev = c.getEnv.factory := by
  induction h with
  | refl => simp
  | step _ _ _ _ _ hstep _ ih =>
    intro ev hev
    rcases List.mem_append.mp hev with h | h
    · exact hstep.events_factory h_cmd ev h
    · exact (ih ev h).trans hstep.preserves_factory.symm

/-- **A CFG step is a step with the factory replaced by its image under `φ`**, as
    `StepStmtE.mapFactory`. -/
theorem StepCFGE.mapFactory {EventT' : Type _} {φ : P.Factory → P.Factory}
    (hφ : FactoryMapPreservesSemantics φ)
    {EvalCmd' : EvalCmdParamE P CmdT EventT'} {g : EventT → EventT'}
    (hE : ∀ f σ c σ' evs, EvalCmd f σ c σ' evs → EvalCmd' (φ f) σ c σ' (evs.map g))
    {c : CFGConfig l CmdT P} {tr : List EventT} {c' : CFGConfig l CmdT P}
    (h : StepCFGE P EvalCmd c tr c') :
    StepCFGE P EvalCmd' (c.mapFactory φ) (tr.map g) (c'.mapFactory φ) := by
  cases h with
  | fetch h => exact .fetch h
  | step_cmd h => exact .step_cmd (hE _ _ _ _ _ h)
  | goto_true h =>
    exact .goto_true (by simp only [CFGBranchCond, Bool.cond_true, hφ.eval, hφ.ttVal] at h ⊢; exact h)
  | goto_false h =>
    exact .goto_false (by simp only [CFGBranchCond, Bool.cond_false, hφ.eval, hφ.ffVal] at h ⊢; exact h)
  | nondet_true => exact .nondet_true
  | nondet_false => exact .nondet_false
  | finish => exact .finish

/-- **A CFG run is a run with the factory replaced by its image under `φ`**, as
    `StepCFGE.mapFactory`. -/
theorem StepCFGStarE.mapFactory {EventT' : Type _} {φ : P.Factory → P.Factory}
    (hφ : FactoryMapPreservesSemantics φ)
    {EvalCmd' : EvalCmdParamE P CmdT EventT'} {g : EventT → EventT'}
    (hE : ∀ f σ c σ' evs, EvalCmd f σ c σ' evs → EvalCmd' (φ f) σ c σ' (evs.map g))
    {c : CFGConfig l CmdT P} {tr : List EventT} {c' : CFGConfig l CmdT P}
    (h : StepCFGStarE P EvalCmd c tr c') :
    StepCFGStarE P EvalCmd' (c.mapFactory φ) (tr.map g) (c'.mapFactory φ) := by
  induction h with
  | refl => exact .refl _
  | step _ _ _ _ _ hs _ ih =>
    rw [List.map_append]
    exact .step _ _ _ _ _ (StepCFGE.mapFactory hφ hE hs) ih

end StepCFGE

section CFGEventSnapshots

variable {l : Type} [BEq l] {P : PureExpr}
  [HasFvar P] [HasFvars P] [HasBoolOps P] [LawfulHasVal P]

/-- A base-command CFG step preserves store well-formedness and emits only
well-formed event snapshots. -/
theorem StepCFGE.semanticWF_evalCmdE
    {c c' : CFGConfig l (Cmd P) P} {trace : Trace P}
    (hstep : StepCFGE P (EvalCmdE P) c trace c')
    (hval : WellFormedSemanticEvalVal c.getEnv.factory)
    (hcongr : WellFormedSemanticEvalExprCongr c.getEnv.factory)
    (hstore : WellFormedStore c.getEnv.store c.getEnv.factory) :
    WellFormedStore c'.getEnv.store c'.getEnv.factory ∧ Trace.semanticWF trace := by
  cases hstep with
  | step_cmd heval =>
      refine ⟨evalCmdE_storeWellDefined hval heval hstore, ?_⟩
      rw [heval.emitted_eq]
      exact Cmd.emittedEvents_semanticWF _ _ _ hstore hcongr
  | _ => exact ⟨hstore, by simp [Trace.semanticWF]⟩

/-- A base-command CFG run from a well-formed store emits only well-formed
event snapshots. -/
theorem StepCFGStarE.semanticWF_evalCmdE
    {c c' : CFGConfig l (Cmd P) P} {trace : Trace P}
    (hrun : StepCFGStarE P (EvalCmdE P) c trace c')
    (hval : WellFormedSemanticEvalVal c.getEnv.factory)
    (hcongr : WellFormedSemanticEvalExprCongr c.getEnv.factory)
    (hstore : WellFormedStore c.getEnv.store c.getEnv.factory) :
    Trace.semanticWF trace := by
  induction hrun with
  | refl => simp [Trace.semanticWF]
  | step _ _ _ _ _ hstep _ ih =>
      have hfactory := hstep.preserves_factory
      obtain ⟨hstore', hhead⟩ := hstep.semanticWF_evalCmdE hval hcongr hstore
      exact Trace.semanticWF_append hhead
        (ih (hfactory ▸ hval) (hfactory ▸ hcongr) hstore')

end CFGEventSnapshots

section CFGKeeps

/-- **A run of a CFG keeps a variable no command of the CFG modifies**, when a command that does
    not modify the variable keeps its value. -/
theorem cfg_run_keeps_of_not_modified {l CmdT : Type} {EventT : Type _} [BEq l] [LawfulBEq l]
    {P : PureExpr} [HasBool P] [HasBoolOps P] [HasVal P] [HasFvars P] [HasVarsImp P CmdT]
    {EvalCmd : EvalCmdParamE P CmdT EventT} {cfg : CFG l (BasicBlock l CmdT P)} {y : P.Ident}
    {v : P.Val}
    (hkeep : ∀ {f σ c σ' evs}, EvalCmd f σ c σ' evs → σ y = some v →
      y ∉ HasVarsImp.modifiedVars (P := P) c → σ' y = some v)
    (hmod : ∀ t b, (t, b) ∈ cfg.blocks → ∀ c ∈ b.cmds, y ∉ HasVarsImp.modifiedVars (P := P) c)
    {c c' : CFGConfig l CmdT P} {tr : List EventT}
    (hrun : ReflTransTrace (StepCFGE P EvalCmd) c tr c')
    (hc : CFGKeeps cfg y v c) : CFGKeeps cfg y v c' := by
  induction hrun with
  | refl => exact hc
  | step _ _ _ _ _ hstep _ ih =>
    refine ih ?_
    cases hstep with
    | @fetch g t _ _ b hlk =>
      obtain ⟨rfl, hy⟩ := hc
      exact ⟨rfl, hmod t b (List.mem_of_lookup_eq_some hlk), hy⟩
    | step_cmd hc' =>
      obtain ⟨rfl, hcs, hy⟩ := hc
      exact ⟨rfl, fun c hcm => hcs c (List.mem_cons_of_mem _ hcm),
        hkeep hc' hy (hcs _ List.mem_cons_self)⟩
    | goto_true => exact ⟨hc.1, hc.2.2⟩
    | goto_false => exact ⟨hc.1, hc.2.2⟩
    | nondet_true => exact ⟨hc.1, hc.2.2⟩
    | nondet_false => exact ⟨hc.1, hc.2.2⟩
    | finish => exact hc.2.2

/-- **A run of a CFG keeps a slot holding a value of type `ty` at that type**, when every
    command does. -/
theorem cfg_run_preserves_typedAt {l CmdT : Type} {EventT : Type _} [BEq l]
    {P : PureExpr} [HasBool P] [HasBoolOps P] [HasVal P] [HasFvars P]
    {EvalCmd : EvalCmdParamE P CmdT EventT} {y : P.Ident} {ty : P.Ty}
    (hcmd : ∀ {f σ c σ' evs}, EvalCmd f σ c σ' evs →
      (∃ v, σ y = some v ∧ HasVal.valueOfTy f v ty) →
      ∃ v, σ' y = some v ∧ HasVal.valueOfTy f v ty)
    {c c' : CFGConfig l CmdT P} {tr : List EventT}
    (hrun : ReflTransTrace (StepCFGE P EvalCmd) c tr c')
    (hc : ∃ v, c.getEnv.store y = some v ∧ HasVal.valueOfTy c.getEnv.factory v ty) :
    ∃ v, c'.getEnv.store y = some v ∧ HasVal.valueOfTy c'.getEnv.factory v ty := by
  induction hrun with
  | refl => exact hc
  | step _ _ _ _ _ hstep _ ih =>
    refine ih ?_
    cases hstep with
    | step_cmd hc' => exact hcmd hc' hc
    | _ => exact hc

end CFGKeeps

section CmdsRun

variable {P : PureExpr} {CmdT : Type} {EventT : Type _} {EvalCmd : EvalCmdParamE P CmdT EventT}
  {f : P.Factory}

/-- A run of a prefix of `cs` that leaves `rest` is a run of a prefix of `cs ++ cs'` that leaves
    `rest ++ cs'`. -/
theorem CmdsRun.append_rest {σ σ' : SemanticStore P} {cs rest : List CmdT} {tr : List EventT}
    (h : CmdsRun EvalCmd f σ cs tr σ' rest) (cs' : List CmdT) :
    CmdsRun EvalCmd f σ (cs ++ cs') tr σ' (rest ++ cs') := by
  induction h with
  | stop σ cs => exact .stop σ (cs ++ cs')
  | step hc _ ih => exact .step hc ih

/-- A run that leaves `rest`, followed by a run of a prefix of `rest`, is one run. -/
theorem CmdsRun.trans {σ σ₁ σ₂ : SemanticStore P} {cs rest rest' : List CmdT}
    {tr tr' : List EventT} (h : CmdsRun EvalCmd f σ cs tr σ₁ rest)
    (h' : CmdsRun EvalCmd f σ₁ rest tr' σ₂ rest') :
    CmdsRun EvalCmd f σ cs (tr ++ tr') σ₂ rest' := by
  induction h with
  | stop => simpa only [List.nil_append] using h'
  | step hc _ ih => simpa only [List.append_assoc] using CmdsRun.step hc (ih h')

/-- A run of all of `cs`, followed by a run of a prefix of `cs'`, is a run of a prefix of
    `cs ++ cs'`. -/
theorem CmdsRun.append {σ σ₁ σ₂ : SemanticStore P} {cs cs' rest : List CmdT}
    {tr tr' : List EventT} (h : CmdsRun EvalCmd f σ cs tr σ₁ [])
    (h' : CmdsRun EvalCmd f σ₁ cs' tr' σ₂ rest) :
    CmdsRun EvalCmd f σ (cs ++ cs') (tr ++ tr') σ₂ rest :=
  (h.append_rest cs').trans (by simpa only [List.nil_append] using h')

end CmdsRun

section CmdsPrefix

variable {l CmdT : Type} {EventT : Type _} [BEq l] {P : PureExpr} [HasBool P] [HasBoolOps P]
  [HasVal P] [HasFvars P] {EvalCmd : EvalCmdParamE P CmdT EventT}

/-- **A run from inside a block runs a prefix of its first commands, or all of them and then
    goes on**: a run from a block whose residual commands are `cs ++ rest` is a run of a prefix
    of `cs`, or a run of all of `cs` followed by a run from the block with the residual
    commands `rest`. -/
theorem StepCFGStarE.inBlock_append {G : CFG l (BasicBlock l CmdT P)} {t : l}
    {tr : TransferCmd l P} {rest : List CmdT} :
    ∀ (cs : List CmdT) {ρ : Env P} {trace : List EventT} {c : CFGConfig l CmdT P},
      StepCFGStarE P EvalCmd (.inBlock G t (cs ++ rest) tr ρ) trace c →
      (∃ σ' rest', CmdsRun EvalCmd ρ.factory ρ.store cs trace σ' rest') ∨
      ∃ σ₁ t₁ t₂, trace = t₁ ++ t₂ ∧ CmdsRun EvalCmd ρ.factory ρ.store cs t₁ σ₁ [] ∧
        StepCFGStarE P EvalCmd (.inBlock G t rest tr { store := σ₁, factory := ρ.factory }) t₂ c
  | [], ρ, trace, c, h => .inr ⟨ρ.store, [], trace, rfl, .stop _ _, by cases ρ; exact h⟩
  | x :: cs, ρ, trace, c, h => by
    cases h with
    | refl => exact .inl ⟨ρ.store, x :: cs, .stop _ _⟩
    | step _ evs c₁ rest₁ _ hs hr =>
      cases hs with
      | step_cmd hx =>
        rcases StepCFGStarE.inBlock_append cs hr with ⟨σ', r', hrun⟩ | ⟨σ₁, t₁, t₂, rfl, h1, h2⟩
        · exact .inl ⟨σ', r', .step hx hrun⟩
        · exact .inr ⟨σ₁, evs ++ t₁, t₂, by simp, .step hx h1, h2⟩

end CmdsPrefix

end Imperative
