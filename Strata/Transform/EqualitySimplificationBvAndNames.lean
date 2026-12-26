/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.CoreOp
import all Strata.Languages.Core.CoreOp
import Strata.Util.StringSplitOn

/-! # Names read as a bitvector `and`

`CoreOp.ofString` reads a name as the bitvector `and` at width `n` only when the name starts with
`Bv`, its second piece on `.` is `And`, and its first piece without `Bv` reads as `n`
(`ofString_eq_bvAnd`). `splitOn_dot` makes a split on `.` a list split that `simp` computes.

## Key results

- `splitOn_dot` — splitting on `.` is splitting the characters.
- `ofString_eq_bvAnd` — what a name read as a bitvector `and` looks like.
- `eq_of_beq_bvAnd` — `==` against a bitvector `and` holds only of it.
-/

namespace Core.EqualitySimplification

/-- The bitvector operation kind `And` is read only from its own name. -/
private theorem bvOpKind_ofString?_and {s : String}
    (h : BvOpKind.ofString? s = some .And) : s = "And" := by
  unfold BvOpKind.ofString? lookupKind at h
  split at h
  · rename_i k s' hf
    cases h
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [beq_iff_eq] at hp
    subst hp
    simpa [BvOpKind.names] using hm
  · cases h

/-- `parseBvExtract?` reads no bitvector operation other than an extraction. -/
private theorem parseBvExtract?_ne_bv {size : Nat} {rest : String} {op : BvOp} :
    parseBvExtract? size rest ≠ some (.bv op) := by
  intro h
  unfold parseBvExtract? at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    cases h
  · cases h


public section

/-- **Splitting a string on `.` is splitting its characters.** -/
theorem splitOn_dot (s : String) : s.splitOn "." = (s.toList.splitOn '.').map String.ofList := by
  have h : "." = String.singleton '.' := by apply String.ext; simp
  rw [h]; exact String.splitOn_singleton s (by decide)

/-- **A name `CoreOp.ofString` reads as the bitvector `and` at width `n`** starts with `Bv`,
    its second piece on `.` is `And`, and its first piece without `Bv` reads as `n`. -/
theorem ofString_eq_bvAnd {o : String} {n : Nat} (h : CoreOp.ofString o = .bv ⟨n, .And⟩) :
    o.startsWith "Bv" = true ∧ (o.toList.splitOn '.')[1]? = some ['A', 'n', 'd'] ∧
      (((o.splitOn ".")[0]?.getD "").drop 2).toNat? = some n := by
  unfold CoreOp.ofString at h
  split at h
  · rename_i op hop
    subst h
    unfold parseBvOp? at hop
    simp only [bind, Option.bind_eq_some_iff, guard, failure] at hop
    obtain ⟨_, h1, _, h2, sz, h3, h4⟩ := hop
    have hst : o.startsWith "Bv" = true := by
      revert h1; cases o.startsWith "Bv" <;> simp
    have hlen : ((o.splitOn ".").length == 2) = true := by
      revert h2; cases ((o.splitOn ".").length == 2) <;> simp
    have hrest : (o.splitOn ".")[1]! = "And" ∧ sz = n := by
      split at h4
      · rename_i k hk
        simp only [pure, Option.some.injEq, CoreOp.bv.injEq, BvOp.mk.injEq] at h4
        obtain ⟨rfl, rfl⟩ := h4
        exact ⟨bvOpKind_ofString?_and hk, rfl⟩
      · exact absurd h4 parseBvExtract?_ne_bv
    obtain ⟨hr, rfl⟩ := hrest
    rw [splitOn_dot] at hlen hr h3 ⊢
    simp only [List.length_map, beq_iff_eq] at hlen
    refine ⟨hst, ?_, ?_⟩
    · have h1' : 1 < (o.toList.splitOn '.').length := by omega
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h1'] at hr
      simp only [Option.map_some, Option.getD_some] at hr
      rw [List.getElem?_eq_getElem h1']
      have hl := congrArg String.toList hr
      simp only [String.toList_ofList] at hl
      rw [hl]; simp
    · have h0' : 0 < (o.toList.splitOn '.').length := by omega
      rw [List.getElem!_eq_getElem?_getD] at h3
      exact h3
  split at h
  · split at h <;> cases h
  dsimp only at h
  split at h
  · rename_i op hnum
    subst h
    obtain ⟨a, ha, hfa⟩ := List.exists_of_findSome?_eq_some hnum
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> dsimp only at hfa <;> split at hfa <;> (try split at hfa) <;>
      cases hfa
  repeat' (first | split at h | cases h)

/-- `==` against a bitvector `and` holds only of that operation. -/
theorem eq_of_beq_bvAnd {c : CoreOp} {n : Nat} (h : (c == .bv ⟨n, .And⟩) = Bool.true) :
    c = .bv ⟨n, .And⟩ := by
  cases c with
  | bv op =>
    obtain ⟨m, k⟩ := op
    have h' : ((m == n) && (k == BvOpKind.And)) = true := h
    cases k <;> simp (config := { decide := true }) only [Bool.and_eq_true, beq_iff_eq, and_true,
      CoreOp.bv.injEq, BvOp.mk.injEq] at h' ⊢ <;> exact h'
  | _ => have h0 : false = true := h; cases h0



end -- public section

end Core.EqualitySimplification
