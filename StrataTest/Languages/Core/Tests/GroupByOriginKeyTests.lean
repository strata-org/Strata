/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.Verifier

meta section

/-!
# Two assertions whose printed forms coincide stay on separate lines

`VCResults.groupByOrigin` counts the ids and indexes the lines by the values themselves, so two
different assertions are never merged, even when their label and printed metadata read alike.
The test builds such a pair by hand, one metadata of two elements and one of a single message
spelling out the other's printed form, and checks that a result for the second is not reported on
the input assertion's line.
-/

namespace Strata.GroupByOriginKeyTests

open Imperative

private abbrev MD := MetaData Core.Expression

private def el (s : String) : MetaDataElem Core.Expression := ⟨.label "k", .msg s⟩

private def printed (md : MD) : String := toString (repr md)

private def md1 : MD := #[el "a", el "b"]

/-- The printed form of a one-message metadata, around its message. -/
private def around : List String := (printed #[el "\u0001"]).splitOn "\u0001"

/-- A single message whose metadata prints as `md1` does. -/
private def md2 : MD :=
  let p := printed md1
  #[el (((p.drop (around.getD 0 "").length).dropEnd (around.getD 1 "").length).toString)]

-- The two metadata differ, and print alike.
#guard md1 != md2
#guard printed md1 == printed md2

private def result (md : MD) (valid : Bool) : Core.VCResult :=
  { obligation := { label := "x", property := .assert, assumptions := [],
                    obligation := .boolConst Core.valueLoc true, metadata := md },
    outcome := .ok { satisfiabilityProperty := .unknown,
                     validityProperty := if valid then .unsat else .sat [] } }

/-- The input's one assertion: `md1`'s. A result for `md2` is not one of its. -/
private def ids : List (AssertId Core.Expression) := [⟨"x", md1⟩]

private def lines : Core.VCResults :=
  Core.VCResults.groupByOrigin [] ids #[result md1 true, result md2 false]

-- The input's assertion keeps its own line, and it passes; the other result, which fails, is on
-- a line of its own. Keyed by the printed form, the two would share the assertion's line, which
-- would then fail.
#guard lines.size == 2
#guard lines.toList.map (·.obligation.metadata == md1) == [true, false]
#guard lines.toList.map (·.isSuccess) == [true, false]

end Strata.GroupByOriginKeyTests

end -- meta section
