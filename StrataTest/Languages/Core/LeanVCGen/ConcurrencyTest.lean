/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core.Monadic.LeanVCGen.Driver

/-! # `mapConcurrent`, the driver's work queue

`mapConcurrent` returns its results in the order of its input, and a slow element holds up only
its own worker: with three workers and ten elements of which the first is slow, the nine others
finish before it.
-/

namespace Core.Monadic.LeanVCGen.ConcurrencyTest

open Core.Monadic.LeanVCGen

/-- info: ([0, 10, 20, 30, 40, 50, 60, 70, 80, 90], 0) -/
#guard_msgs in
#eval show IO _ from do
  let finished ← IO.mkRef (#[] : Array Nat)
  let rs ← mapConcurrent 3 (List.range 10) fun i => do
    if i == 0 then IO.sleep 1000
    finished.modify (·.push i)
    return i * 10
  return (rs, (← finished.get).back!)

/-- info: [0, 1, 4] -/
#guard_msgs in
#eval mapConcurrent 8 [0, 1, 2] fun i => pure (i * i)

end Core.Monadic.LeanVCGen.ConcurrencyTest
