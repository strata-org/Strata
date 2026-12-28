/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.TreeRun.Step
public import Strata.Languages.Core.PathExplorer.TreeRun.Names
public import Strata.Languages.Core.PathExplorer.TreeRun.Tree
public import Strata.Languages.Core.PathExplorer.TreeRun.Scope
public import Strata.Languages.Core.PathExplorer.TreeRun.ScopeAny
public import Strata.Languages.Core.PathExplorer.TreeRun.Structured
public import Strata.Languages.Core.PathExplorer.TreeRun.CFG

/-! # The path explorer's runs: tree shape, scoping, typing facts

The facts about the path explorer's runs that the obligation program relies on, in parts:
* `TreeRun.Step`: the relations on path states a step keeps (`StepRel`, `Grows`,
  `CounterGrows`) and what the tree and the scoping need of a body's steps (`StepGrows`,
  `StepRels`).
* `TreeRun.Names`: the names a path knows (`KnownNames`, `PathIn`) and what the scoping needs of
  them (`StepKnown`).
* `TreeRun.Tree`: what one step does to the tree's shape (`placeInTree_shape`).
* `TreeRun.LoopInv`: an invariant of the explorer's loop, kept to its end (`LoopInv.go`).
* `TreeRun.TreeMerge`: the point a merged path continues from extends the fork node's last
  point (`mergeBranches_extends`).
* `TreeRun.TreeAny`: the tree of a run is shaped under any merge policy
  (`exploreWith_treeShaped`).
* `TreeRun.MergeNames`, `TreeRun.MergeNamesCFG`: merges keep a path's scoping
  (`mergeBranches_pathIn`, `structured_mergeBranches_pathIn`, `cfg_mergeBranches_pathIn`).
* `TreeRun.OblKnown`: the obligations a path follows mention only names it knows
  (`structured_step_oblKnown`, `mergeBranches_oblKnown`, `OblKnown.vars`).
* `TreeRun.StepGround`, `TreeRun.StepGroundCFG`: steps keep a path's choices and grounded path
  condition (`structured_step_choicesFrom_pcGround`, `cfg_step_choicesFrom_pcGround`), and a
  CFG step its known obligations (`cfg_step_oblKnown`).
* `TreeRun.Scope`: what it is for the tree of a run to be scoped and the run typed
  (`TreeScoped`, `RunTyped`).
* `TreeRun.ScopeAny`: the tree of a run is scoped and the run typed under any merge policy
  (`exploreWith_structured_scoped`, `exploreProcWith_structured_typed`,
  `exploreWith_cfg_scoped`, `exploreProcWith_cfg_typed`).
* `TreeRun.Structured`: the instances for structured bodies and the procedure-level results
  under any merge policy (`exploreProcWith_structured_treeShaped`,
  `exploreProcWith_structured_rootEmpty`).
* `TreeRun.CFG`: the instances for CFG bodies and the procedure-level results under any merge
  policy (`exploreProcWith_cfg_treeShaped`, `exploreProcWith_cfg_rootEmpty`).
-/
