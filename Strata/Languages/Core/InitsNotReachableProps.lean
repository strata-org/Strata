/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.ProcedureTypeProps
import all Strata.Languages.Core.ProcedureType
import all Strata.DL.Imperative.CFG

/-! # Soundness of the same-local reachability search

`CFG.typeCheck` rejects a body in which a reachable block that declares a local reaches, in one or
more steps, another reachable block that declares the same local (`checkInitsNotReachable`).
The guard runs `initsNotReachableB`: for each local with two or more reachable declarers, one
search from all of them at once tags each node with the declarers that reach it, keeping at most
two tags per node.

The proof that the search is sound for every input (`InitsNotReachableSound`) has three
steps; this file holds the first.

1. `initsNotReachableB` is a loop over named step functions (`InitsNotReachable.push`,
  `round`, `seed`, `search`, `check`, `group`); `initsNotReachableB_eq` unfolds it, and
  `search_eq` writes `search`'s loop over a range as a loop over a list.
-/

namespace Core
namespace Procedure

open Imperative.CFG (Edge Walk succMapSize)
open InitsNotReachable

public section

/-! ## The search, unfolded -/

/-- `initsNotReachableB` runs `group` over the groups of reachable declarers, and accepts unless
some group rejects. -/
private theorem initsNotReachableB_eq (ds : List (Expression.Ident × String))
    (reachable : Std.HashSet String) (succs : Std.HashMap String (List String)) :
    initsNotReachableB ds reachable succs = Id.run (do
      let r ← forIn (ds.groupValuesByKey reachable.contains).toList (none, ())
        (group succs (2 * succMapSize succs + 1))
      match r.fst with
      | some r => pure r
      | none => pure true) := by
  unfold initsNotReachableB; rfl

/-- `search`, with its loop over the range of rounds written as a loop over a list. -/
private theorem search_eq (succs : Std.HashMap String (List String)) (fuel : Nat)
    (srcs : List String) :
    search succs fuel srcs = (forIn (List.range' 0 fuel)
      (forIn srcs (((∅ : Std.HashMap String (List String)), []) : SearchState)
        (seed succs)).run (round succs)).run.1 := by
  unfold search
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_one_sub_one, Nat.div_one]
  rfl

end -- public section

end Procedure
end Core
