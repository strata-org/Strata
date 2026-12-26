/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.NameSets
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.PrefixesRecordedDef
import all Strata.Languages.Core.NameSets
import all Strata.Languages.Core.NameSetsProps
import all Strata.Transform.CoreTypeCheck
import all Strata.Languages.Core.PipelinePhase
public import Strata.Util.NameProofs

/-! # Known and collected identifier prefixes

Recording prefixes `L` in a program (`Program.addIdentPrefixes`) keeps its recorded prefixes and
adds those of `L` to the known ones (`mem_knownIdentPrefixes_addIdentPrefixes`). The prefixes
collected from a program (`Program.collectIdentPrefixes`) include the prefix recorded for each of
its internal names (`Strata.Name.internalPrefixOf`; `Program.internalPrefixOf_mem_collect` of
`NameSetsProps.lean`).

Key theorem: `mem_knownIdentPrefixes_addIdentPrefixes`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

/-- Adding a prefix to a list once keeps the list's prefixes and adds it. -/
private theorem mem_foldl_addOnce : ∀ (L init : List String) (y : String), y ∈ init ∨ y ∈ L →
    y ∈ L.foldl (fun l x => if l.contains x then l else l ++ [x]) init
  | [], _, _, h => by simpa using h
  | a :: L, init, y, h => by
    rw [List.foldl_cons]
    exact mem_foldl_addOnce L _ y (by split <;> grind)

/-- **Recording prefixes `L` keeps the recorded prefixes and adds those of `L`** to the known
    ones. -/
theorem mem_knownIdentPrefixes_addIdentPrefixes {q : Program} {L : List String} {y : String}
    (h : y ∈ q.usedIdentPrefixes.getD [] ∨ y ∈ L) :
    y ∈ (q.addIdentPrefixes L).knownIdentPrefixes :=
  mem_foldl_addOnce L _ y h

end Core.Specification.Analysis.WPPipeline

end -- public section
