/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.TreeRun.Step
public import Strata.Languages.Core.SymExecTreeProps
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerProps
import Strata.Util.ListUtilsProps

/-! # The point a merged path continues from

A path inside the branches of a fork `j` keeps what the fork's node had at its last point `Y`
(`JoinPt`): its path condition is its own entries, one entry (the fork's guard or its negation),
then `j.basePcLen` entries that extend `Y`'s path condition; its definitions are its own, numbered
from the fork's counter `j.baseNext` on, then definitions numbered below it that extend `Y`'s. A
step that adds entries and definitions numbered from the fork's counter on keeps it (`JoinPt.grow`),
and so does the fork that opens the join, for a path whose definitions are numbered below its
counter (`JoinPt.fork`); `JoinPt` reads only the fork's counter and path-condition length
(`JoinPt.congr`).

So the path a merge of the fork's branches continues from extends `Y` (`mergeBranches_extends`): the
merged path condition ends in the then-branch's last `j.basePcLen` entries, and the merged
definitions keep what is left of the then-branch's once its own are dropped (`Join.ownDef`), which
is what it had below the fork's counter. A merge also keeps `JoinPt` for every enclosing fork,
opened before `j` (`mergeBranches_joinPt`), and keeps the definitions below the counter after it
(`mergeBranches_defsBelow`). These are the facts the merged continuation of a fork's node needs in
the tree's shape (`TreeShaped.cont`).
-/

namespace Core.SymExec

open Imperative Lambda

/-! ## Lists of definitions -/

/-- A definition numbered below the fork's counter is not a branch's own. -/
private theorem ownDef_false {j : Join} {d : Def} (h : d.idx < j.baseNext) :
    j.ownDef d = false := by
  simp only [Join.ownDef, decide_eq_false_iff_not, Nat.not_le]
  exact h

/-- A definition `j.ownDef` keeps is numbered from the fork's counter on. -/
private theorem le_of_ownDef {j : Join} {d : Def} (h : j.ownDef d = true) : j.baseNext ≤ d.idx :=
  of_decide_eq_true h

/-- Definitions `X` numbered from the fork's counter on followed by definitions `D` numbered
    below it: dropping the branch's own ones leaves `D`. -/
private theorem dropWhile_own {j : Join} {X D : List Def} (hX : ∀ d ∈ X, j.baseNext ≤ d.idx)
    (hD : ∀ d ∈ D, d.idx < j.baseNext) : (X ++ D).dropWhile j.ownDef = D := by
  rw [List.dropWhile_append_of_pos (fun a ha => decide_eq_true (hX a ha))]
  cases D with
  | nil => rfl
  | cons d D =>
    rw [List.dropWhile_cons_of_neg (by simp [ownDef_false (hD d List.mem_cons_self)])]

/-! ## A path inside a fork's branches -/

/-- What a path with path state `st` inside the branches of the fork `j` keeps of the fork's
    point `Y`: its counter is at least the fork's; its path condition is its own entries, one
    entry, then `j.basePcLen` entries that extend `Y`'s; and its definitions are some numbered
    from the fork's counter on, then some numbered below it that extend `Y`'s. -/
private def JoinPt (j : Join) (Y : Snap) (st : PathState) : Prop :=
  j.baseNext ≤ st.next ∧
    (∃ (A : List PCEntry) (x : PCEntry) (P : List PCEntry),
      st.pc = A ++ x :: P ∧ P.length = j.basePcLen ∧ Y.1 <:+ P) ∧
    ∃ X D : List Def, st.defs = X ++ D ∧ (∀ d ∈ X, j.baseNext ≤ d.idx) ∧
      (∀ d ∈ D, d.idx < j.baseNext) ∧ Y.2 <:+ D

/-- A path state whose path condition extends `st`'s, whose definitions are `st`'s with
    definitions numbered from the fork's counter on in front, and whose counter is at least the
    fork's keeps `JoinPt`. -/
private theorem JoinPt.grow {j : Join} {Y : Snap} {st st' : PathState} (h : JoinPt j Y st)
    (hpc : st.pc <:+ st'.pc) {nd : List Def} (hd : st'.defs = nd ++ st.defs)
    (hnd : ∀ d ∈ nd, j.baseNext ≤ d.idx) (hn : j.baseNext ≤ st'.next) : JoinPt j Y st' := by
  obtain ⟨-, ⟨A, x, P, hp, hl, hy⟩, X, D, hdx, hX, hD, hyd⟩ := h
  obtain ⟨B, hB⟩ := hpc
  refine ⟨hn, ⟨B ++ A, x, P, by rw [← hB, hp, List.append_assoc], hl, hy⟩, nd ++ X, D,
    by rw [hd, hdx, List.append_assoc], fun d hd' => ?_, hD, hyd⟩
  rcases List.mem_append.1 hd' with h | h
  · exact hnd d h
  · exact hX d h

/-- The fork that opens the join `j` gives `JoinPt` to its outcomes: from a path state `st` whose
    point extends `Y` and whose definitions are numbered below its counter, the fork's counter and
    path-condition length being `st`'s, an outcome whose path condition is one entry in front of
    `st`'s, whose definitions are `st`'s with definitions numbered from `st`'s counter on in front,
    and whose counter is at least `st`'s. -/
private theorem JoinPt.fork {j : Join} {Y : Snap} {st st' : PathState} (hY : SnapExt Y st.snap)
    (hbel : ∀ d ∈ st.defs, d.idx < st.next) (hlen : j.basePcLen = st.pc.length)
    (hnx : j.baseNext = st.next) {x : PCEntry} (hpc : st'.pc = x :: st.pc) {nd : List Def}
    (hd : st'.defs = nd ++ st.defs) (hnd : ∀ d ∈ nd, st.next ≤ d.idx) (hn : st.next ≤ st'.next) :
    JoinPt j Y st' := by
  refine ⟨by rw [hnx]; exact hn, ⟨[], x, st.pc, by rw [hpc]; rfl, hlen.symm, hY.1⟩, nd, st.defs,
    hd, fun d h => by rw [hnx]; exact hnd d h, fun d h => by rw [hnx]; exact hbel d h, hY.2⟩

/-- `JoinPt` reads only the fork's counter and path-condition length. -/
private theorem JoinPt.congr {j j' : Join} {Y : Snap} {st : PathState}
    (hn : j'.baseNext = j.baseNext) (hl : j'.basePcLen = j.basePcLen) (h : JoinPt j Y st) :
    JoinPt j' Y st := by
  unfold JoinPt at h ⊢
  rw [hn, hl]; exact h

/-! ## Merging the branches of a fork -/

section Merge

variable {scfg : ExploreCfg} {C σ : Type}

/-- The definitions and path condition of the path a merge of fork `j`'s branches `a` and `b`
    continues from, at the counter `n`: definitions numbered from `n` on, then `mergeDefs` of the
    branches'; and some entries, then the entries `base` that the then-branch's path condition
    ends in after the fork's guard, `j.basePcLen` of them. -/
private theorem mergeBranches_parts {sh : ProcBodyShape scfg C} {j : Join} {n : Nat}
    {a b m : Entry C σ} {d u n' : Nat} (h : mergeBranches sh j n a b = some (m, d, u, n')) :
    (∃ new : List Def, m.st.defs = new ++ mergeDefs j a.st.defs b.st.defs ∧
      ∀ e ∈ new, n ≤ e.idx ∧ e.idx < n') ∧
    (∃ (ownA base G : List PCEntry) (la : String) (ma : MetaData Expression),
      a.st.pc = ownA ++ (la, j.guard, ma) :: base ∧ base.length = j.basePcLen ∧
        m.st.pc = G ++ base) ∧
    n ≤ n' ∧ m.st.next = n' := by
  obtain ⟨ea, eb, em, st, ds, -, -, hm, -, -, hst, -, hk⟩ := mergeBranches_eq h
  obtain ⟨-, -, -, hst', -⟩ := mergeEnvs_some hm
  obtain ⟨ownA, ownB, base, la, lb, ma, mb, hpa, hpb, hlen⟩ := mergeEnvs_shape hm
  have hpc := mergeEnvs_pc_eq hm hpa hpb hlen
  obtain ⟨new, hr, hle, -, hnew, -⟩ := nameJoinValues_spec n a.st.types b.st.types ds em st
  have hsd : st.defs = mergeDefs j a.st.defs b.st.defs := by rw [hst']
  rw [hst, hr]
  refine ⟨⟨new, by rw [← hsd], fun e he => ?_⟩, ⟨ownA, base, _, la, ma, hpa, hlen, hpc⟩,
    hk ▸ hle, hk.symm⟩
  obtain ⟨x, v, ty, k, -, h1, h2, rfl⟩ := hnew e he
  exact ⟨h1, by rw [hk]; exact h2⟩

/-- The entries after an entry of a list are a suffix of it. -/
private theorem suffix_of_eq_cons {l A P : List PCEntry} {x : PCEntry} (h : l = A ++ x :: P) :
    P <:+ l := by
  rw [h]; exact (List.suffix_cons x P).trans (List.suffix_append A _)

/-- **The path a merge continues from extends the fork's point**: for a merge of fork `j`'s
    branches `a` and `b` whose then-branch keeps `JoinPt` for `j` and the fork's point `Y`, the
    merged path's point extends `Y`. -/
private theorem mergeBranches_extends {sh : ProcBodyShape scfg C} {j : Join} {n : Nat}
    {a b m : Entry C σ} {d u n' : Nat} (h : mergeBranches sh j n a b = some (m, d, u, n'))
    {Y : Snap} (ha : JoinPt j Y a.st) : SnapExt Y m.st.snap := by
  obtain ⟨⟨new, hd, -⟩, ⟨ownA, base, G, la, ma, hpa, hlen, hpc⟩, -⟩ := mergeBranches_parts h
  obtain ⟨-, ⟨A, x, P, hp, hl, hy⟩, X, D, hdx, hX, hD, hyd⟩ := ha
  refine ⟨?_, ?_⟩
  · show Y.1 <:+ m.st.pc
    have hPb : P <:+ base := List.suffix_of_suffix_length_le (suffix_of_eq_cons hp)
      (suffix_of_eq_cons hpa) (by omega)
    rw [hpc]
    exact hy.trans (hPb.trans (List.suffix_append _ _))
  · show Y.2 <:+ m.st.defs
    rw [hd]
    unfold mergeDefs
    rw [hdx, dropWhile_own hX hD]
    simp only [← List.append_assoc]
    exact hyd.trans (List.suffix_append _ _)

/-- **A merge keeps `JoinPt` for an enclosing fork**: for a merge, at the counter `n`, of fork
    `j`'s branches `a` and `b`, where `a` keeps `JoinPt` for a fork `J` opened before `j` (with a
    shorter path condition and a counter no larger than `j`'s, at most `n`), the merged path keeps
    `JoinPt` for `J`. -/
private theorem mergeBranches_joinPt {sh : ProcBodyShape scfg C} {j : Join} {n : Nat}
    {a b m : Entry C σ} {d u n' : Nat} (h : mergeBranches sh j n a b = some (m, d, u, n'))
    {Y' : Snap} {J : Join} (hJ : JoinPt J Y' a.st)
    (hlen : J.basePcLen < j.basePcLen) (hnx : J.baseNext ≤ j.baseNext) (hn : J.baseNext ≤ n) :
    JoinPt J Y' m.st := by
  obtain ⟨⟨new, hd, hnew⟩, ⟨ownA, base, G, la, ma, hpa, hlb, hpc⟩, hle, hmn⟩ :=
    mergeBranches_parts h
  obtain ⟨-, ⟨A2, x2, P2, hp2, hl2, hy2⟩, X2, D2, hdx2, hX2, hD2, hyd2⟩ := hJ
  refine ⟨by rw [hmn]; omega, ?_, ?_⟩
  · -- The enclosing fork's entries lie within the entries the branches share.
    have hs : x2 :: P2 <:+ base := List.suffix_of_suffix_length_le
      (by rw [hp2]; exact List.suffix_append _ _) (suffix_of_eq_cons hpa)
      (by simp only [List.length_cons]; omega)
    obtain ⟨B, hB⟩ := hs
    exact ⟨G ++ B, x2, P2, by rw [hpc, ← hB, List.append_assoc], hl2, hy2⟩
  · -- Dropping `j`'s own definitions stops within `J`'s own ones.
    have hstop : D2.head?.all (! j.ownDef ·) = true := by
      cases hD : D2 with
      | nil => rfl
      | cons e _ =>
        simpa using ownDef_false (Nat.lt_of_lt_of_le (hD2 e (by simp [hD])) hnx)
    refine ⟨new ++ b.st.defs.takeWhile j.ownDef ++ a.st.defs.takeWhile j.ownDef ++
      X2.dropWhile j.ownDef, D2, ?_, fun e he => ?_, hD2, hyd2⟩
    · rw [hd]
      unfold mergeDefs
      rw [hdx2, List.dropWhile_append_stop hstop]
      simp only [List.append_assoc]
    · simp only [List.mem_append] at he
      rcases he with ((he | he) | he) | he
      · exact Nat.le_trans hn (hnew e he).1
      · exact Nat.le_trans hnx (le_of_ownDef (List.all_eq_true.1 List.all_takeWhile _ he))
      · exact Nat.le_trans hnx (le_of_ownDef (List.all_eq_true.1 List.all_takeWhile _ he))
      · exact hX2 e ((List.dropWhile_suffix _).subset he)

/-- **A merge keeps the definitions below the counter**: a merge, at the counter `n`, of branches
    whose definitions are below their counters, which are at most `n`, has definitions below its
    counter. -/
private theorem mergeBranches_defsBelow {sh : ProcBodyShape scfg C} {j : Join} {n : Nat}
    {a b m : Entry C σ} {d u n' : Nat} (h : mergeBranches sh j n a b = some (m, d, u, n'))
    (ha : ∀ e ∈ a.st.defs, e.idx < a.st.next) (hb : ∀ e ∈ b.st.defs, e.idx < b.st.next)
    (han : a.st.next ≤ n) (hbn : b.st.next ≤ n) : ∀ e ∈ m.st.defs, e.idx < m.st.next := by
  obtain ⟨⟨new, hd, hnew⟩, -, hle, hmn⟩ := mergeBranches_parts h
  intro e he
  rw [hmn]
  rw [hd] at he
  unfold mergeDefs at he
  simp only [List.mem_append] at he
  rcases he with he | ((he | he) | he)
  · exact (hnew e he).2
  · have := hb e ((List.takeWhile_prefix _).subset he); omega
  · have := ha e ((List.takeWhile_prefix _).subset he); omega
  · have := ha e ((List.dropWhile_suffix _).subset he); omega

end Merge

end Core.SymExec
