/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Monadic.Runtime

/-! # Configurations, oracles and states of the monadic semantics

A monadic configuration mirrors a relational one over the stores of a runtime: `MConfig`
mirrors `Config` (structured statements) and `MCFGConfig` mirrors `CFGConfig`; `MAnyConfig` is
either. For the reference runtime the two sides are in bijection (`ofConfig`/`toConfig`).
The mirror is separate because `Config P` and `CFGConfig` hold an `Env P`, whose store holds
`P.Val` and whose factory is a `P.Factory`, while a runtime's stores hold `R.Val` and its
factories are `R.Fac` (Lambda expressions and Lambda factories for the executable runtime).
Making `Config` generic over the store and factory types would change `Env`, `Config`,
`CFGConfig` and every rule of `StepStmtE` and `StepCFGE`. Instantiating `Config` at a `PureExpr`
whose values are the runtime's does not help either: its statements would be `Stmt` over that
`PureExpr`, not the program's.

Nondeterministic choices read an *oracle* at a *site* (the syntactic place of the choice) and
the number of earlier visits of that site, kept in the monad state `MState` together with the
trace of checked events.

Key definitions: `MConfig`, `MCFGConfig`, `AnyConfig`, `MAnyConfig`, `Site`, `Oracle`,
`MState`, `Outcome`, `MAnyConfig.active`, `MAnyConfig.plug`.
-/

namespace Imperative.Monadic

public section

universe u v

/-- A structured-statement configuration over the stores of a runtime (as `Config`). -/
inductive MConfig (P : PureExpr.{u}) (R : Runtime.{u, v} P) (CmdT : Type) : Type v where
  | stmt : Stmt P CmdT → REnv P R → MConfig P R CmdT
  | stmts : List (Stmt P CmdT) → REnv P R → MConfig P R CmdT
  | terminal : REnv P R → MConfig P R CmdT
  | exiting : String → REnv P R → MConfig P R CmdT
  | block : Option String → RStore P R → MConfig P R CmdT → MConfig P R CmdT
  | seq : MConfig P R CmdT → List (Stmt P CmdT) → MConfig P R CmdT

/-- A CFG configuration over the stores of a runtime (as `CFGConfig`). -/
inductive MCFGConfig (P : PureExpr.{u}) (R : Runtime.{u, v} P) (CmdT : Type) : Type v where
  | atBlock : DetCFG P CmdT → String → REnv P R → MCFGConfig P R CmdT
  | inBlock : DetCFG P CmdT → String → List CmdT → TransferCmd String P → REnv P R →
      MCFGConfig P R CmdT
  | terminal : REnv P R → MCFGConfig P R CmdT

/-- A relational configuration of either body kind. -/
inductive AnyConfig (P : PureExpr.{u}) (CmdT : Type) : Type u where
  | stmt : Config P CmdT → AnyConfig P CmdT
  | cfg : CFGConfig String CmdT P → AnyConfig P CmdT

/-- The environment of a configuration of either kind. -/
@[expose] def AnyConfig.getEnv {P : PureExpr.{u}} {CmdT : Type} : AnyConfig P CmdT → Env P
  | .stmt c => c.getEnv
  | .cfg c => c.getEnv

/-- A monadic configuration of either body kind. -/
inductive MAnyConfig (P : PureExpr.{u}) (R : Runtime.{u, v} P) (CmdT : Type) : Type v where
  | stmt : MConfig P R CmdT → MAnyConfig P R CmdT
  | cfg : MCFGConfig P R CmdT → MAnyConfig P R CmdT

/-- The syntactic place of a nondeterministic choice, with the procedure it belongs to: a
    statement, the havoc of an output formal at a contract call, or the nondeterministic jump
    (`nondetGoto`) that ends a CFG block, by the block's label. -/
inductive Site (P : PureExpr.{u}) where
  | stmt (scope : String) (s : Stmt P (CmdExt P))
  | havoc (scope : String) (call : CmdExt P) (formal : P.Ident)
  | jump (scope : String) (label : String)

instance {P : PureExpr.{u}} [DecidableEq P.Expr] [DecidableEq P.Ty] : DecidableEq (Site P) :=
  fun a b => match a, b with
  | .stmt s₁ t₁, .stmt s₂ t₂ =>
    if h : s₁ = s₂ ∧ t₁ = t₂ then isTrue (h.1 ▸ h.2 ▸ rfl)
    else isFalse fun e => by cases e; exact h ⟨rfl, rfl⟩
  | .havoc s₁ c₁ x₁, .havoc s₂ c₂ x₂ =>
    if h : s₁ = s₂ ∧ c₁ = c₂ ∧ x₁ = x₂ then isTrue (h.1 ▸ h.2.1 ▸ h.2.2 ▸ rfl)
    else isFalse fun e => by cases e; exact h ⟨rfl, rfl, rfl⟩
  | .jump s₁ l₁, .jump s₂ l₂ =>
    if h : s₁ = s₂ ∧ l₁ = l₂ then isTrue (h.1 ▸ h.2 ▸ rfl)
    else isFalse fun e => by cases e; exact h ⟨rfl, rfl⟩
  | .stmt .., .havoc .. | .stmt .., .jump .. | .havoc .., .jump .. => isFalse nofun
  | .havoc .., .stmt .. | .jump .., .stmt .. | .jump .., .havoc .. => isFalse nofun

/-- The resolution of every nondeterministic choice: a value and a branch for each site and
    visit number. -/
structure Oracle (P : PureExpr.{u}) (R : Runtime.{u, v} P) : Type v where
  /-- The value chosen at the `n`-th visit of a site. -/
  value : Site P → Nat → R.Val
  /-- The branch chosen at the `n`-th visit of a site. -/
  branch : Site P → Nat → Bool

/-- The monad state: the oracle, the number of visits of each site, and the trace of the
    events committed at top level. -/
structure MState (P : PureExpr.{u}) (R : Runtime.{u, v} P) : Type v where
  /-- The oracle resolving the run's nondeterministic choices. -/
  oracle : Oracle P R
  /-- The number of earlier visits of each site. -/
  visits : Site P → Nat
  /-- The committed events, in order. -/
  trace : List R.Event

/-- The initial state over the oracle `ω`: no visits and an empty trace. -/
@[expose] def MState.init {P : PureExpr.{u}} {R : Runtime.{u, v} P} (ω : Oracle P R) :
    MState P R :=
  ⟨ω, fun _ => 0, []⟩

/-- The normal results of a run: a final environment, or an exit with its label. -/
inductive Outcome (P : PureExpr.{u}) (R : Runtime.{u, v} P) : Type v where
  | normal (ρ : REnv P R)
  | exiting (label : String) (ρ : REnv P R)

section
variable {P : PureExpr.{u}} {R : Runtime.{u, v} P} {CmdT : Type}

/-- The environment of an outcome. -/
@[expose] def Outcome.env : Outcome P R → REnv P R
  | .normal ρ => ρ
  | .exiting _ ρ => ρ

/-- The active command of a structured configuration and its environment, through `seq` and
    `block` contexts. -/
@[expose] def MConfig.active : MConfig P R CmdT → Option (CmdT × REnv P R)
  | .stmt (.cmd c) ρ => some (c, ρ)
  | .seq inner _ => inner.active
  | .block _ _ inner => inner.active
  | _ => none

/-- Replace the active command of a structured configuration by `.terminal ρ'`. -/
@[expose] def MConfig.plug (ρ' : REnv P R) : MConfig P R CmdT → MConfig P R CmdT
  | .stmt (.cmd _) _ => .terminal ρ'
  | .seq inner ss => .seq (inner.plug ρ') ss
  | .block l σ inner => .block l σ (inner.plug ρ')
  | c => c

/-- The active command of a configuration of either kind and its environment. -/
@[expose] def MAnyConfig.active : MAnyConfig P R CmdT → Option (CmdT × REnv P R)
  | .stmt c => c.active
  | .cfg (.inBlock _ _ (c :: _) _ ρ) => some (c, ρ)
  | .cfg _ => none

/-- Complete the active command of a configuration of either kind with the environment `ρ'`. -/
@[expose] def MAnyConfig.plug (ρ' : REnv P R) : MAnyConfig P R CmdT → MAnyConfig P R CmdT
  | .stmt c => .stmt (c.plug ρ')
  | .cfg (.inBlock g t (_ :: cs) tr _) => .cfg (.inBlock g t cs tr ρ')
  | c => c

end

section
variable {P : PureExpr.{u}} [HasBool P] {CmdT : Type}

/-- The reference-runtime configuration of a structured configuration. -/
@[expose] def MConfig.ofConfig : Config P CmdT → MConfig P (Runtime.ofPure P) CmdT
  | .stmt s ρ => .stmt s (.ofEnv ρ)
  | .stmts ss ρ => .stmts ss (.ofEnv ρ)
  | .terminal ρ => .terminal (.ofEnv ρ)
  | .exiting l ρ => .exiting l (.ofEnv ρ)
  | .block l σ c => .block l σ (MConfig.ofConfig c)
  | .seq c ss => .seq (MConfig.ofConfig c) ss

/-- The structured configuration of a reference-runtime configuration. -/
@[expose] def MConfig.toConfig : MConfig P (Runtime.ofPure P) CmdT → Config P CmdT
  | .stmt s ρ => .stmt s ρ.toEnv
  | .stmts ss ρ => .stmts ss ρ.toEnv
  | .terminal ρ => .terminal ρ.toEnv
  | .exiting l ρ => .exiting l ρ.toEnv
  | .block l σ c => .block l σ c.toConfig
  | .seq c ss => .seq c.toConfig ss

/-- `MConfig.toConfig` inverts `MConfig.ofConfig`. -/
@[simp] theorem MConfig.toConfig_ofConfig (c : Config P CmdT) :
    (MConfig.ofConfig c).toConfig = c := by
  induction c <;> simp_all [MConfig.ofConfig, MConfig.toConfig]

/-- `MConfig.ofConfig` inverts `MConfig.toConfig`. -/
@[simp] theorem MConfig.ofConfig_toConfig (c : MConfig P (Runtime.ofPure P) CmdT) :
    MConfig.ofConfig c.toConfig = c := by
  induction c <;> simp_all [MConfig.ofConfig, MConfig.toConfig]

/-- The reference-runtime configuration of a CFG configuration. -/
@[expose] def MCFGConfig.ofConfig : CFGConfig String CmdT P → MCFGConfig P (Runtime.ofPure P) CmdT
  | .atBlock g t ρ => .atBlock g t (.ofEnv ρ)
  | .inBlock g t cs tr ρ => .inBlock g t cs tr (.ofEnv ρ)
  | .terminal ρ => .terminal (.ofEnv ρ)

/-- The CFG configuration of a reference-runtime CFG configuration. -/
@[expose] def MCFGConfig.toConfig : MCFGConfig P (Runtime.ofPure P) CmdT → CFGConfig String CmdT P
  | .atBlock g t ρ => .atBlock g t ρ.toEnv
  | .inBlock g t cs tr ρ => .inBlock g t cs tr ρ.toEnv
  | .terminal ρ => .terminal ρ.toEnv

/-- `MCFGConfig.toConfig` inverts `MCFGConfig.ofConfig`. -/
@[simp] theorem MCFGConfig.toConfig_ofConfig (c : CFGConfig String CmdT P) :
    (MCFGConfig.ofConfig c).toConfig = c := by
  cases c <;> rfl

/-- `MCFGConfig.ofConfig` inverts `MCFGConfig.toConfig`. -/
@[simp] theorem MCFGConfig.ofConfig_toConfig (c : MCFGConfig P (Runtime.ofPure P) CmdT) :
    MCFGConfig.ofConfig c.toConfig = c := by
  cases c <;> rfl

/-- The reference-runtime configuration of a configuration of either kind. -/
@[expose] def MAnyConfig.ofConfig : AnyConfig P CmdT → MAnyConfig P (Runtime.ofPure P) CmdT
  | .stmt c => .stmt (.ofConfig c)
  | .cfg c => .cfg (.ofConfig c)

/-- The configuration of either kind of a reference-runtime configuration. -/
@[expose] def MAnyConfig.toConfig : MAnyConfig P (Runtime.ofPure P) CmdT → AnyConfig P CmdT
  | .stmt c => .stmt c.toConfig
  | .cfg c => .cfg c.toConfig

/-- `MAnyConfig.toConfig` inverts `MAnyConfig.ofConfig`. -/
@[simp] theorem MAnyConfig.toConfig_ofConfig (c : AnyConfig P CmdT) :
    (MAnyConfig.ofConfig c).toConfig = c := by
  cases c <;> simp [MAnyConfig.ofConfig, MAnyConfig.toConfig]

/-- `MAnyConfig.ofConfig` inverts `MAnyConfig.toConfig`. -/
@[simp] theorem MAnyConfig.ofConfig_toConfig (c : MAnyConfig P (Runtime.ofPure P) CmdT) :
    MAnyConfig.ofConfig c.toConfig = c := by
  cases c <;> simp [MAnyConfig.ofConfig, MAnyConfig.toConfig]

end

end -- public section

end Imperative.Monadic
