/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.BasicBlock
import Strata.Util.ListUtilsProps

/-! # Properties of transfer commands

The targets of a jump (`mem_targets_goto`, `mem_targets_condGoto`, `mem_targets_nondetGoto`,
`mem_targets_jump`), of a jump with replaced targets (`mem_targets_withTargets`,
`targets_withTargets_sublist`) and of a jump with a mapped guard (`targets_mapGuard`); the
labels of a CFG (`CFG.mem_labels_of_lookup`).
-/

public section

namespace Imperative

/-- Two equal nondeterministic jumps have the same target labels and metadata. -/
theorem TransferCmd.nondetGoto.inj {lt lf lt' lf' : Label} {md md' : MetaData P}
    (h : TransferCmd.nondetGoto (P := P) lt lf md = .nondetGoto lt' lf' md') :
    lt = lt' ∧ lf = lf' ∧ md = md' := by
  simpa using h

/-- Both labels of a jump are among its targets. -/
theorem TransferCmd.mem_targets_goto [BEq Label] [LawfulBEq Label] {c : ExprOrNondet P}
    {lt lf : Label} {md : MetaData P} :
    lt ∈ (TransferCmd.goto c lt lf md).targets ∧ lf ∈ (TransferCmd.goto c lt lf md).targets := by
  simp only [targets]; split <;> simp_all

/-- Mapping the guard of a transfer keeps its targets. -/
@[simp] theorem TransferCmd.targets_mapGuard [BEq Label] (fe : P.Expr → P.Expr)
    (tr : TransferCmd Label P) : (tr.mapGuard fe).targets = tr.targets := by
  rcases tr with ⟨c, lt, lf, md⟩ | md <;> rfl

/-- A nondeterministic jump to one label has that label as its only target. -/
@[simp] theorem TransferCmd.targets_nondetGoto_self [BEq Label] [LawfulBEq Label] (l : Label)
    (md : MetaData P) : (TransferCmd.nondetGoto l l md : TransferCmd Label P).targets = [l] := by
  simp [targets]

/-- A conditional jump to one label has that label as its only target. -/
@[simp] theorem TransferCmd.targets_condGoto_self [BEq Label] [LawfulBEq Label] (p : P.Expr)
    (l : Label) (md : MetaData P) : (TransferCmd.condGoto p l l md).targets = [l] := by
  simp [targets]

/-- The only target of an unconditional jump to `l` is `l`. -/
@[simp] theorem TransferCmd.mem_targets_jump [HasBool P] [BEq Label] [LawfulBEq Label]
    {l t : Label} {md : MetaData P} :
    t ∈ (TransferCmd.jump l md : TransferCmd Label P).targets ↔ t = l := by
  simp

/-- The targets of a nondeterministic jump are its two labels. -/
@[simp] theorem TransferCmd.mem_targets_nondetGoto [BEq Label] [LawfulBEq Label] (s lt lf : Label)
    (md : MetaData P) :
    s ∈ (TransferCmd.nondetGoto lt lf md : TransferCmd Label P).targets ↔ s = lt ∨ s = lf := by
  simp only [targets]; split <;> simp_all

/-- The targets of a conditional jump are its two labels. -/
@[simp] theorem TransferCmd.mem_targets_condGoto [BEq Label] [LawfulBEq Label] (s : Label)
    (p : P.Expr) (lt lf : Label) (md : MetaData P) :
    s ∈ (TransferCmd.condGoto p lt lf md).targets ↔ s = lt ∨ s = lf := by
  simp only [targets]; split <;> simp_all

/-- Replacing the targets of a transfer by as many targets `ts` makes `ts` its targets, up to
    order and repeats. -/
theorem TransferCmd.mem_targets_withTargets [BEq Label] [LawfulBEq Label] (tr : TransferCmd Label P)
    (ts : List Label) (hlen : tr.targets.length = ts.length) (s : Label) :
    s ∈ (tr.withTargets ts).targets ↔ s ∈ ts := by
  -- `withTargets` and `targets` do not read the condition: one case for every jump.
  rcases tr with ⟨c, lt, lf, md⟩ | md
  · match ts, hlen with
    | [a], _ => simp [withTargets, targets]
    | [a, b], _ => simp only [withTargets, targets]; split <;> simp_all
    | [], h | _ :: _ :: _ :: _, h => simp only [targets] at h; split at h <;> simp at h
  · cases ts <;> simp_all [targets, withTargets]

/-- Replacing the targets of a transfer by as many targets `ts` gives targets among `ts`, in
    order, a repeat dropped. -/
theorem TransferCmd.targets_withTargets_sublist [BEq Label] [LawfulBEq Label] (tr : TransferCmd Label P)
    (ts : List Label) (hlen : tr.targets.length = ts.length) :
    (tr.withTargets ts).targets.Sublist ts := by
  rcases tr with ⟨c, lt, lf, md⟩ | md
  · match ts, hlen with
    | [a], _ => simp [withTargets, targets]
    | [a, b], _ =>
      simp only [withTargets, targets]; split
      · exact (List.nil_sublist _).cons_cons _
      · exact .refl _
    | [], h | _ :: _ :: _ :: _, h => simp only [targets] at h; split at h <;> simp at h
  · cases ts <;> simp_all [targets, withTargets]

/-- Replacing a transfer's targets keeps whether it has a guard. -/
@[simp] theorem TransferCmd.isGuardFree_withTargets (tr : TransferCmd Label P) (ts : List Label) :
    (tr.withTargets ts).isGuardFree = tr.isGuardFree := by
  cases tr <;> rcases ts with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> rfl

/-- A label the CFG has a block for is one of its labels. -/
theorem CFG.mem_labels_of_lookup [BEq Label] [LawfulBEq Label] {cfg : CFG Label Block} {t : Label}
    {b : Block} (h : cfg.blocks.lookup t = some b) : t ∈ cfg.labels :=
  List.mem_map.2 ⟨(t, b), List.mem_of_lookup_eq_some h, rfl⟩

end Imperative

end -- public section
