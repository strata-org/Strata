/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.DL.Semantics.Monadic
import Strata.DL.Semantics.Monadic.VCGen.Tactic

/-! # Tests of the generic VC generator `wp_vcgen` on programs of the abstract monad

Programs over the state `Nat`, with string check payloads:

- `prog`: a state update, a read, a check and a conditional exit, under `EPost.noFail`;
- `countUp`: an iteration read through an invariant (`IterKind.inv`);
- `cd`: an iteration read through an invariant and a variant (`IterKind.var`), under
  `EPost.total`;
- `cstep`: an iteration of a two-label machine read through cut points (`IterKind.cuts`), and
  the same machine read through `IterKind.keyed`;
- `two`: an unannotated iteration, unfolded until it returns;
- `spin`: an unannotated iteration that never returns, which exceeds the generator's bound;
- `down`: a function defined by `partial_fixpoint`, whose spec is proved by fixpoint induction
  with `admissible_wp_spec`.
-/

namespace Strata.Semantics.Monadic.VCGenTest

/-- The monad of the tests: state `Nat`, no language exceptions, string check payloads. -/
abbrev N := M Nat Empty String

/-- Increment the state. -/
def incr : N PUnit := modify (· + 1)

/-- Increment the state, check that it exceeds `n`, and return it unless it exceeds `100`. -/
def prog (n : Nat) : N Nat := do
  incr
  let s ← get
  M.check (decide (s > n)) "gt"
  if s > 100 then M.stuck else pure s

example (n : Nat) : wp (prog n) (fun r _ => r > n) EPost.noFail n := by
  wp_vcgen
  all_goals (try simp_all [EPost.noFail, EPost.partial]) <;> omega

/-- Count up to `10`. -/
def countUp : Nat → N (Nat ⊕ Nat) := fun i =>
  if i < 10 then pure (.inl (i + 1)) else pure (.inr i)

instance : IterAnn countUp := ⟨.inv fun i _ => i ≤ 10⟩

example : wp (iter countUp 0) (fun r _ => r = 10) EPost.noFail 5 := by
  wp_vcgen
  all_goals (try simp_all [EPost.noFail, EPost.partial]) <;> omega

/-- Count down to `0`. -/
def cd : Nat → N (Nat ⊕ Unit) := fun i =>
  if i = 0 then pure (.inr ()) else pure (.inl (i - 1))

example : wp (iter cd 7) (fun _ _ => True) EPost.total 0 := by
  letI : IterAnn cd := ⟨.var (fun _ _ => True) (fun i _ => i)⟩
  wp_vcgen
  all_goals (try simp_all) <;> omega

/-- A machine with the loop head `0` and the body `1`, counting its second component to `5`. -/
def cstep : Nat × Nat → N ((Nat × Nat) ⊕ Nat)
  | (0, i) => if i < 5 then pure (.inl (1, i)) else pure (.inr i)
  | (1, i) => do M.check (decide (i < 5)) "body"; pure (.inl (0, i + 1))
  | _ => M.stuck

/-- The loop head of `cstep`. -/
def isCut (x : Nat × Nat) : Bool := x.1 == 0

example : wp (iter cstep (0, 0)) (fun r _ => r = 5) EPost.noFail 0 := by
  letI : IterAnn cstep := ⟨.cuts isCut (fun x _ => x.2 ≤ 5) Nat [fun i => (0, i)] (by
    intro a h; refine ⟨_, List.mem_singleton.2 rfl, a.2, ?_⟩
    rcases a with ⟨_ | _, _⟩ <;> simp_all [isCut])⟩
  wp_vcgen
  all_goals (try simp_all [EPost.noFail, EPost.partial]) <;> omega

example : wp (iter cstep (0, 0)) (fun r _ => r = 5) EPost.noFail 0 := by
  letI : IterAnn cstep := ⟨IterKind.keyed [0] fun x _ => x.2 ≤ 5⟩
  wp_vcgen
  all_goals (try simp_all [EPost.noFail, EPost.partial]) <;> omega

/-- Step twice, then return. -/
def two : Nat → N (Nat ⊕ Nat) := fun i => if i < 2 then pure (.inl (i + 1)) else pure (.inr i)

example : wp (iter two 0) (fun r _ => r = 2) EPost.noFail 0 := by
  wp_vcgen
  all_goals simp_all

/-- Continue forever. -/
def spin : Unit → N (Unit ⊕ Unit) := fun _ => pure (.inl ())

/-- error: wp_vcgen: bound: more than 50 rule applications -/
#guard_msgs in
example : wp (iter spin ()) (fun _ _ => True) EPost.noFail 0 := by
  wp_vcgen bound 50

/-- Count down to `0` by recursion. -/
def down (n : Nat) : N Nat := if n = 0 then pure 0 else down (n - 1)
partial_fixpoint

/-- `down` returns `0` or diverges, from every state. -/
theorem down_zero : ∀ n post s, (∀ s', post 0 s') → wp (down n) post EPost.noFail s := by
  refine down.fixpoint_induct
    (fun D => ∀ n post s, (∀ s', post 0 s') → wp (D n) post EPost.noFail s)
    (admissible_wp_spec (fun _ post _ => ∀ s', post 0 s') trivial) ?_
  intro D hD n post s h
  wp_vcgen [hD]
  all_goals simp_all

-- `reduceStructProjs` reduces the projections of fully applied structure constructors inside a
-- term: `(x, y + 1).2 + (x, y).1` becomes `y + 1 + x`.
/-- info: y✝ + 1 + x✝ -/
#guard_msgs in
open Lean Meta Elab Term in
#eval show TermElabM Unit from do
  let e ← instantiateMVars (← elabTerm (← `(fun (x y : Nat) => (x, y + 1).2 + (x, y).1)) none)
  lambdaTelescope e fun _ b => do logInfo m!"{← reduceStructProjs b}"

end Strata.Semantics.Monadic.VCGenTest
