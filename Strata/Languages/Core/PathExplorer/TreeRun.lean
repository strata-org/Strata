/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.TreeRun.Step
public import Strata.Languages.Core.PathExplorer.TreeRun.Names
public import Strata.Languages.Core.PathExplorer.TreeRun.Tree
public import Strata.Languages.Core.PathExplorer.TreeRun.Scope
public import Strata.Languages.Core.PathExplorer.TreeRun.Structured
public import Strata.Languages.Core.PathExplorer.TreeRun.CFG

/-! # The path explorer's runs: tree shape, scoping, typing facts

The facts about the path explorer's runs that the obligation program relies on, in parts:
* `TreeRun.Step`: the relations on path states a step keeps (`StepRel`, `Grows`,
  `CounterGrows`) and what the tree and the scoping need of a body's steps (`StepGrows`,
  `StepRels`).
* `TreeRun.Names`: the names a path knows (`KnownNames`, `PathIn`) and what the scoping needs of
  them (`StepKnown`).
* `TreeRun.Tree`: the tree of a run is shaped, and its root starts at the empty point.
* `TreeRun.Scope`: the tree of a run is scoped and the run typed (`TreeScoped`, `RunTyped`,
  `exploreWith_scoped`).
* `TreeRun.Structured`: the instances for structured bodies and the procedure-level results
  (`exploreProcWith_structured_treeShaped`, `exploreProcWith_structured_typed`,
  `exploreProcWith_structured_scoped`, `exploreProcWith_structured_rootEmpty`).
* `TreeRun.CFG`: the instances for CFG bodies and the procedure-level results
  (`exploreProcWith_cfg_treeShaped`, `exploreProcWith_cfg_typed`, `exploreProcWith_cfg_scoped`,
  `exploreProcWith_cfg_rootEmpty`).
-/
