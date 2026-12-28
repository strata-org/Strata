/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.Typing.Core
public import Strata.Languages.Core.PathExplorer.TreeRun.Scope
import all Strata.Languages.Core.PathExplorer.Typing.Core
import all Strata.Languages.Core.PathExplorer.TreeRun.Step
import all Strata.Languages.Core.PathExplorer.TreeRun.Names
import all Strata.Languages.Core.PathExplorer.TreeRun.Tree
import all Strata.Languages.Core.PathExplorer.TreeRun.Scope
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Imperative.InterpreterConfig
import all Strata.DL.Imperative.Interpreter
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimStructured
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.SymExec
import all Strata.Languages.Core.SymExecProps
import Strata.Languages.Core.PathExplorerProps
import Strata.Languages.Core.PathExplorer.Triple

/-! # What keeps the tree's definitions typed

Every definition at a point of the tree is `DefTy` (`NodesT`). A path still to run keeps its
configuration typed by its declared types and its path state `PathT` (`LiveT`), and a body's
steps keep `LiveT` (`StepTyped`); `Typing.LoopAny` runs the explorer's loop over them. The
hypotheses on the body's steps are private.
-/

namespace Core.SymExec

open Imperative Lambda
open ForkM (Triple)

public section

/-- Every definition at a point of the tree, a node's start or an obligation's, is `DefTy`. -/
@[expose] def NodesT (nodes : Array Node) : Prop :=
  ∀ (i : Nat) n, nodes[i]? = some n →
    (∀ d ∈ n.startDefs, DefTy d) ∧ ∀ o ∈ n.obls.toList, ∀ d ∈ o.defs, DefTy d

/-- `NodesT` depends only on the nodes' parts. -/
private theorem NodesT.strip {a b : Array Node} (h : Strip a b) (hb : NodesT b) : NodesT a := by
  intro i n hi
  obtain ⟨m, hm, he⟩ := h.get hi
  obtain ⟨-, h2, h3, -, -⟩ := strip_eq he
  have h2' : m.startDefs = n.startDefs := congrArg Prod.snd h2
  rw [← h2', ← h3]
  exact hb i m hm

section Loop

variable {scfg : ExploreCfg} {C σ : Type}

/-- What a path still to run keeps, for the symbol prefix `pre` and a typing `Ty` of
    configurations by declared types: its configuration is `Ty` its declared types, it is
    `PathT`, and no declared type is a symbol's. -/
private def LiveT (pre : String) (Ty : Std.TreeMap CoreIdent LMonoTy identCmp → C → Prop)
    (k : C × PathState) : Prop :=
  Ty k.2.types k.1 ∧ PathT k.2 ∧ TKeys pre k.2.types

/-- What the typing needs of a body's steps, for a typing `Ty` of configurations by declared
    types and a property `In` of configurations by a factory and a set of names: every outcome
    of a step from the step input of a `LiveT` path whose configuration is `In` some names is
    `PathT`, and a continuing one, without its obligations, is `LiveT`. -/
private def StepTyped (sh : ProcBodyShape scfg C)
    (Ty : Std.TreeMap CoreIdent LMonoTy identCmp → C → Prop)
    (In : Lambda.Factory CoreLParams → NameSet → C → Prop) : Prop :=
  ∀ (F : Lambda.Factory CoreLParams) (n : NameSet) fuel (k : C) (st : PathState) seed,
    LiveT scfg.pre Ty (k, st) → In F n k →
    ∀ o ∈ sh.step fuel k scfg (stepInput sh k st seed),
      PathT o.2 ∧ ∀ k', o.1 = .ok k' → LiveT scfg.pre Ty (k', { o.2 with segment := [] })

end Loop

end -- public section

end Core.SymExec
