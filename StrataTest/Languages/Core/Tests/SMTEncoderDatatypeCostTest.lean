/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.SMTEncoder

/-! # Cost of encoding many values of a datatype type

The SMT encoder refuses a datatype that holds a string with no SMT encoding, directly or through
another datatype, so it must know which datatypes hold one. The test builds a chain of `n`
datatypes, `D0` with an `int` field and each `D(i+1)` with a `D(i)` field, and encodes the type
of the last one `m` times, as the encoder does for each term of that type. It bounds the cost in
heartbeats (`IO.getNumHeartbeats`, deterministic: the encoding runs on this thread). The cost
must grow with `n + m`, not `n * m`: with `n = 300` and `m = 3000`, an encoder that computes the
datatypes holding such a string once costs about 0.4M heartbeats, and one that walks the chain
for every term about 95M. The bound is 2M. -/

meta section

namespace Core.SMTEncoderDatatypeCostTest

open Core _root_.Lambda Strata.SMT

/-- `D0 { MkD0(f : int) }`, and `D(i+1) { MkD(i+1)(f : D(i)) }` for `i < n - 1`. -/
private def chain (n : Nat) : @TypeFactory CoreLParams.IDMeta :=
  (List.range n).toArray.map fun i =>
    let field : LMonoTy := if i == 0 then .int else .tcons s!"D{i - 1}" []
    [{ name := s!"D{i}", typeArgs := [],
       constrs := [{ name := ⟨s!"MkD{i}", ()⟩, args := [(⟨"f", ()⟩, field)] }],
       constrs_ne := rfl }]

/-- Bound on the encoding cost in heartbeats; see the module doc. -/
private def maxHeartbeats : Nat := 2000000

/-- Encode the type of the last of `n` chained datatypes `m` times, from a context seeded with
    the chain, and report whether every encoding succeeds and whether the cost, seeding
    included, is within `maxHeartbeats`. The sizes are read back from an `IO.Ref`, so they are
    known only at run time and the encoding runs between the two heartbeat readings. -/
private def check (n m : Nat) : IO Unit := do
  let input ← IO.mkRef (n, m)
  let (n, m) ← input.get
  let h0 ← IO.getNumHeartbeats
  let ok ← IO.lazyPure fun _ =>
    let ctx := SMT.Context.default.withTypeFactory (chain n)
    let ty : LMonoTy := .tcons s!"D{n - 1}" []
    (List.range m).foldl (init := (Bool.true, ctx)) (fun (ok, ctx) _ =>
      match LMonoTy.toSMTType ty ctx with
      | .ok (_, ctx) => (ok, ctx)
      | .error _ => (Bool.false, ctx)) |>.1
  IO.println s!"encoded: {ok}"
  let h1 ← IO.getNumHeartbeats
  IO.println s!"within bound: {decide (h1 - h0 ≤ maxHeartbeats)}"

/--
info: encoded: true
within bound: true
-/
#guard_msgs in
#eval check 300 3000

end Core.SMTEncoderDatatypeCostTest

end
