/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.Typing.Core
public import Strata.Languages.Core.PathExplorer.Typing.Loop
public import Strata.Languages.Core.PathExplorer.Typing.Structured
public import Strata.Languages.Core.PathExplorer.Typing.CFG
public import Strata.Languages.Core.PathExplorer.Typing.LoopAny

/-! # The path explorer keeps its symbolic stores and definitions typed

In parts: one step (`Typing.Core`), what a path still to run keeps (`Typing.Loop`), structured
bodies (`Typing.Structured`), CFG bodies (`Typing.CFG`), merges (`Typing.Merge`,
`Typing.MergeCFG`), and the explorer's loop under any merge policy (`Typing.LoopAny`,
`exploreProcWith_structured_nodesT`, `exploreProcWith_cfg_nodesT`).
-/
