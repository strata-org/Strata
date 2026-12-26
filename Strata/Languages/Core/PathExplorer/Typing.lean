/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.Typing.Core
public import Strata.Languages.Core.PathExplorer.Typing.Loop
public import Strata.Languages.Core.PathExplorer.Typing.Structured
public import Strata.Languages.Core.PathExplorer.Typing.CFG

/-! # The path explorer keeps its symbolic stores and definitions typed

In parts: one step (`Typing.Core`), the explorer's loop (`Typing.Loop`), structured bodies
(`Typing.Structured`, `exploreProcWith_structured_nodesT`) and CFG bodies (`Typing.CFG`,
`exploreProcWith_cfg_nodesT`).
-/
