/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.PhaseRun
public import Strata.Languages.Core.PathExplorer.Overapprox
public import Strata.Languages.Core.PathExplorer.OblDefUse
import Strata.DL.Imperative.MetaDataProps
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.DL.Imperative.BigStep.Adequacy
import Strata.Languages.Core.Logic.LangDefProps
import Strata.DL.Imperative.StmtCFGCallSemanticsProps
import all Strata.Languages.Core.PathExplorer.PhaseRun
import all Strata.Languages.Core.PathExplorer.Overapprox
import all Strata.Languages.Core.PathExplorer.FactorySwap
import all Strata.Languages.Core.Verifier
public import Strata.DL.Imperative.Analysis.Definitions
import Strata.Transform.PassiveVC.CFGCore
import all Strata.Transform.PassiveVCOverapproxCorrect

/-! # Marking a single check extends its metadata

The symexec phase (`--vcgen symexec`, the path explorer) marks the single checks of a
procedure's run (`markOnlyObls`); marking one (`markOnlyMd`) extends its metadata
(`markOnlyMd_ext`), the extension `PassiveVC.ClaimReflectedMdExt` allows.
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-- Marking a single check (`markOnlyMd`) extends its metadata. -/
theorem markOnlyMd_ext (counts : Std.HashMap (Imperative.AssertId Expression) Nat)
    (l : String) (md : MetaData Expression) : ∃ ext, markOnlyMd counts l md = md ++ ext := by
  unfold markOnlyMd
  split
  · exact ⟨_, MetaData.pushElem_eq_append _ _ _⟩
  · exact ⟨#[], by simp⟩

end -- public section

end Core.SymExec
