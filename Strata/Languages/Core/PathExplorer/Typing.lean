/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.Typing.Core
public import Strata.Languages.Core.PathExplorer.Typing.Loop
public import Strata.Languages.Core.PathExplorer.Typing.Structured

/-! # The path explorer keeps its symbolic stores and definitions typed

In parts: one step (`Typing.Core`), the explorer's loop (`Typing.Loop`) and structured bodies
(`Typing.Structured`, `exploreProcWith_structured_nodesT`).
-/
