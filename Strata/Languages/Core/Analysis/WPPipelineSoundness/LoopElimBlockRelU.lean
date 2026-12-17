/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid

public import Strata.Transform.LoopElimProps
import all Strata.Transform.LoopElimProps
import all Strata.Transform.CoreTransformProps
import all Strata.Transform.LoopElim
import all Strata.Transform.CoreTransform
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.Statement
import Strata.Languages.Core.ProgramProps

/-! # Loop elimination eliminates every loop, from any generator state

`Core.LoopElim.loopElim_blockRel` relates the bodies of the output of `Core.loopElim` to those of
its input by `BlockRel` from a well-formed generator state. This file proves the same relation
from any generator state (`loopElim_blockRelU`): a pass eliminates some loops of each body
(`BlockRelPartial`) whatever names it draws, and a body without loops related that way to the
input body is related to it by `BlockRel`.

Key definitions: `StmtRelPartial`, `BlockRelPartial`.

Key theorems: `BlockRelPartial.trans`, `BlockRelPartial.blockRel`, `loopElim_blockRelU`,
`BlockRelPartial.refl`. -/

public section

namespace Core.Specification.Analysis.WPPipeline.LoopElim

open Core Imperative Imperative.LoopElim

section Partial

variable {P : PureExpr} [HasFvar P] [HasFvars P] [HasBoolOps P]
variable {lp : String}

mutual
/-- `s'` is `s` with some of its loops eliminated as by `StmtRel`, and the others kept
    unchanged, body included. -/
inductive StmtRelPartial (lp : String) : Stmt P (CmdExt P) → Stmt P (CmdExt P) → Prop where
  | cmd (c : CmdExt P) : StmtRelPartial lp (.cmd c) (.cmd c)
  | exit (l : String) (md : MetaData P) : StmtRelPartial lp (.exit l md) (.exit l md)
  | block {l : String} {bss bss' : List (Stmt P (CmdExt P))} {md : MetaData P} :
      BlockRelPartial lp bss bss' → StmtRelPartial lp (.block l bss md) (.block l bss' md)
  | ite {c : ExprOrNondet P} {tss tss' ess ess' : List (Stmt P (CmdExt P))}
      {md : MetaData P} :
      BlockRelPartial lp tss tss' → BlockRelPartial lp ess ess' →
      StmtRelPartial lp (.ite c tss ess md) (.ite c tss' ess' md)
  | keep (g : ExprOrNondet P) (m : Option P.Expr) (inv : List (String × P.Expr))
      (body : List (Stmt P (CmdExt P))) (md : MetaData P) :
      StmtRelPartial lp (.loop g m inv body md) (.loop g m inv body md)
  | loop {g : ExprOrNondet P} {body body' : List (Stmt P (CmdExt P))} {md : MetaData P}
      (n : String) :
      BlockRelPartial lp body body' →
      (∀ l ∈ Block.labels body, l.startsWith lp = Bool.false) →
      StmtRelPartial lp (.loop g none [] body md)
        (Stmt.loopPassive lp n g (Block.carriedVars body) body' md)

/-- `ss'` is `ss` with some of its loops eliminated, statement by statement
    (`StmtRelPartial`). -/
inductive BlockRelPartial (lp : String) :
    List (Stmt P (CmdExt P)) → List (Stmt P (CmdExt P)) → Prop where
  | nil : BlockRelPartial lp [] []
  | cons {s s' : Stmt P (CmdExt P)} {ss ss' : List (Stmt P (CmdExt P))} :
      StmtRelPartial lp s s' → BlockRelPartial lp ss ss' →
        BlockRelPartial lp (s :: ss) (s' :: ss')
end

mutual
/-- Every statement is itself with none of its loops eliminated. -/
private theorem StmtRelPartial.refl : ∀ s : Stmt P (CmdExt P), StmtRelPartial lp s s
  | .cmd c => .cmd c
  | .exit l md => .exit l md
  | .block _ bss _ => .block (BlockRelPartial.refl bss)
  | .ite _ tss ess _ => .ite (BlockRelPartial.refl tss) (BlockRelPartial.refl ess)
  | .loop g m inv body md => .keep g m inv body md

/-- Every list is itself with none of its loops eliminated. -/
theorem BlockRelPartial.refl : ∀ ss : List (Stmt P (CmdExt P)), BlockRelPartial lp ss ss
  | [] => .nil
  | s :: ss => .cons (StmtRelPartial.refl s) (BlockRelPartial.refl ss)
end

mutual
/-- A statement without loops is related only to itself. -/
private theorem StmtRelPartial.eq_of_numLoops {s s' : Stmt P (CmdExt P)}
    (h : StmtRelPartial lp s s')
    (hn : Stmt.numLoops s = 0) : s' = s := by
  match h with
  | .cmd _ | .exit _ _ | .keep .. => rfl
  | .block hb => rw [hb.eq_of_numLoops hn]
  | .ite ht he =>
    obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.1 hn
    rw [ht.eq_of_numLoops h1, he.eq_of_numLoops h2]
  | .loop .. => simp [Stmt.numLoops] at hn

/-- A list without loops is related only to itself. -/
private theorem BlockRelPartial.eq_of_numLoops {ss ss' : List (Stmt P (CmdExt P))}
    (h : BlockRelPartial lp ss ss') (hn : Block.numLoops ss = 0) : ss' = ss := by
  match h with
  | .nil => rfl
  | .cons hs hr =>
    obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.1 hn
    rw [hs.eq_of_numLoops h1, hr.eq_of_numLoops h2]
end

/-- A list related to a concatenation is the concatenation of lists related to its parts. -/
private theorem BlockRelPartial.append_inv :
    ∀ {a b c : List (Stmt P (CmdExt P))}, BlockRelPartial lp (a ++ b) c →
      ∃ a' b', c = a' ++ b' ∧ BlockRelPartial lp a a' ∧ BlockRelPartial lp b b'
  | [], _, _, h => ⟨[], _, rfl, .nil, h⟩
  | _ :: _, _, _, .cons hs hr =>
    have ⟨a', b', h, ha, hb⟩ := BlockRelPartial.append_inv hr
    ⟨_ :: a', b', h ▸ rfl, .cons hs ha, hb⟩

/-- A statement related to the passive encoding of a loop is the passive encoding of a list
    related to the list in place of its body. -/
private theorem StmtRelPartial.loopPassive_inv {n : String} {g : ExprOrNondet P}
    {M : List P.Ident} {body : List (Stmt P (CmdExt P))} {md : MetaData P}
    {s' : Stmt P (CmdExt P)} (h : StmtRelPartial lp (Stmt.loopPassive lp n g M body md) s') :
    ∃ body', BlockRelPartial lp body body' ∧ s' = Stmt.loopPassive lp n g M body' md := by
  simp only [Stmt.loopPassive] at h ⊢
  cases h with
  | ite ht he =>
    cases he
    cases ht with
    | cons ha hr =>
      cases ha with
      | block hb =>
        obtain ⟨a', b', rfl, ha', hb'⟩ := hb.append_inv
        have hz : Block.numLoops (LoopElim.enterAssume (C := CmdExt P) n g md) = 0 ∧
            Block.numLoops (LoopElim.exitAssume (C := CmdExt P) n g md) = 0 := by
          cases g <;>
            simp [LoopElim.enterAssume, LoopElim.exitAssume, Block.numLoops, Stmt.numLoops]
        have hhv : Stmt.numLoops (P := P) (C := CmdExt P) (LoopElim.havocBlock lp n M md) = 0 :=
          havocs_numLoops M md
        rw [ha'.eq_of_numLoops (by simp [Block.numLoops, hhv, hz.1]),
          hr.eq_of_numLoops (by simp [Block.numLoops, hhv, hz.2])]
        exact ⟨b', hb', rfl⟩

mutual
/-- Eliminating some loops of a statement and then some loops of the result eliminates some
    loops of the statement. -/
private theorem StmtRelPartial.trans {a b c : Stmt P (CmdExt P)} (h₁ : StmtRelPartial lp a b)
    (h₂ : StmtRelPartial lp b c) : StmtRelPartial lp a c := by
  match h₁ with
  | .cmd _ | .exit _ _ | .keep .. => exact h₂
  | .block hb => cases h₂ with | block hb' => exact .block (hb.trans hb')
  | .ite ht he => cases h₂ with | ite ht' he' => exact .ite (ht.trans ht') (he.trans he')
  | .loop n hb hl =>
    obtain ⟨_, hb', rfl⟩ := h₂.loopPassive_inv
    exact .loop n (hb.trans hb') hl

/-- Eliminating some loops of a list and then some loops of the result eliminates some loops of
    the list. -/
theorem BlockRelPartial.trans {a b c : List (Stmt P (CmdExt P))} (h₁ : BlockRelPartial lp a b)
    (h₂ : BlockRelPartial lp b c) : BlockRelPartial lp a c := by
  match h₁ with
  | .nil => exact h₂
  | .cons hs hr => cases h₂ with | cons hs' hr' => exact .cons (hs.trans hs') (hr.trans hr')
end

mutual
/-- A statement with some loops eliminated into a statement without loops has all its loops
    eliminated. -/
private theorem StmtRelPartial.stmtRel {s s' : Stmt P (CmdExt P)} (h : StmtRelPartial lp s s')
    (hn : Stmt.numLoops s' = 0) : StmtRel lp s s' := by
  match h with
  | .cmd c => exact .cmd c
  | .exit l md => exact .exit l md
  | .block hb => exact .block (hb.blockRel hn)
  | .ite ht he =>
    obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.1 hn
    exact .ite (ht.blockRel h1) (he.blockRel h2)
  | .keep .. => simp [Stmt.numLoops] at hn
  | .loop n hb hl => exact .loop n (hb.blockRel (by rwa [Stmt.numLoops_loopPassive] at hn)) hl

/-- A list with some loops eliminated into a list without loops has all its loops
    eliminated. -/
private theorem BlockRelPartial.blockRel {ss ss' : List (Stmt P (CmdExt P))}
    (h : BlockRelPartial lp ss ss') (hn : Block.numLoops ss' = 0) : BlockRel lp ss ss' := by
  match h with
  | .nil => exact .nil
  | .cons hs hr =>
    obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.1 hn
    exact .cons (hs.stmtRel h1) (hr.blockRel h2)
end

end Partial

/-! ## The Core pass -/

variable {taken : Std.HashSet String} {lp : String}

/-- What `removeLoop` returns on a statement `s`: for a loop without invariants and measure
    whose body exits to no label starting with `lp`, its passive encoding over
    its unchanged body, numbered by some `n`; nothing when `s` is not a loop. -/
private theorem removeLoop_postU (s : Statement) :
    Transform.Post (Core.removeLoop lp taken s) fun
      | some ss => ∃ g bss md n, s = .loop g none [] bss md ∧
          (∀ l ∈ Block.labels bss, l.startsWith lp = Bool.false) ∧
          ss = [Stmt.loopPassive lp n g (Block.carriedVars bss) bss md]
      | none => ∀ g m inv bss md, s ≠ .loop g m inv bss md := by
  unfold Core.removeLoop
  split
  · rename_i g m inv bss md
    dsimp only
    split
    · exact Transform.Post.bind (Q₁ := fun _ => False) Transform.Post.throw fun _ h => h.elim
    · rename_i hinv
      refine Transform.Post.bind (Transform.Post.true _) fun n _ => ?_
      split
      · exact Transform.Post.bind (Q₁ := fun _ => False) Transform.Post.throw fun _ h => h.elim
      · rename_i hl
        refine Transform.Post.bind (Transform.Post.true _) fun _ _ => Transform.Post.pure ?_
        simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem,
          Option.isSome_iff_exists, not_or, not_exists] at hinv
        obtain rfl : inv = [] := List.eq_nil_iff_forall_not_mem.2 hinv.1
        obtain rfl : m = none := Option.eq_none_iff_forall_ne_some.2 hinv.2
        exact ⟨g, bss, md, n, rfl, fun l hl' => by
          simpa using fun h => hl (List.any_eq_true.2 ⟨l, hl', h⟩), rfl⟩
  · exact Transform.Post.pure ‹_›

/-- What one pass of `runStmtsRec removeLoop` over `ss` returns, `r`: `ss` with some loops
    eliminated (`BlockRelPartial`), with fewer loops when `r` reports a change; and `ss` has no
    loop when `r` reports none. -/
private def PassPostU (ss : List Statement) (r : Bool × List Statement) : Prop :=
  BlockRelPartial lp ss r.2 ∧ Block.numLoops r.2 ≤ Block.numLoops ss ∧
    (r.1 = Bool.true → Block.numLoops r.2 < Block.numLoops ss) ∧
    (r.1 = Bool.false → Block.numLoops ss = 0)

/-- One pass of `runStmtsRec removeLoop` over a list of size below `fuel` eliminates some of its
    loops (`BlockRelPartial`), lowering their number when it reports a change; it reports no
    change only on a list without loops. -/
private theorem runStmtsRec_removeLoopU_aux : ∀ (fuel : Nat) (ss : List Statement),
    sizeOf ss < fuel →
      Transform.Post (Transform.runStmtsRec (Core.removeLoop lp taken) ss)
        (PassPostU (lp := lp) ss)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], _ => by
    rw [Transform.runStmtsRec_eq]
    exact Transform.Post.pure ⟨.nil, Nat.le_refl _, nofun, fun _ => rfl⟩
  | fuel + 1, s :: rest, hsz => by
    have ih := runStmtsRec_removeLoopU_aux fuel
    simp only [List.cons.sizeOf_spec] at hsz
    rw [Transform.runStmtsRec_eq]
    dsimp only
    refine Transform.Post.bind (Q₁ := fun r => ∃ s', r.2 = [s'] ∧ StmtRelPartial lp s s' ∧
        Stmt.numLoops s' ≤ Stmt.numLoops s ∧
        (r.1 = Bool.true → Stmt.numLoops s' < Stmt.numLoops s) ∧
        (r.1 = Bool.false → Stmt.numLoops s = 0)) ?_ fun r hr => ?_
    · refine Transform.Post.bind (removeLoop_postU s) fun o ho => ?_
      cases o with
      | some ss =>
        obtain ⟨g, bss, md, n, rfl, hl, rfl⟩ := ho
        refine Transform.Post.pure ⟨_, rfl, .loop n (.refl bss) hl, ?_, fun _ => ?_, nofun⟩ <;>
          simp only [Stmt.numLoops, Stmt.numLoops_loopPassive] <;> omega
      | none =>
        cases s with
        | cmd _ | exit _ _ =>
          exact Transform.Post.pure ⟨_, rfl, .refl _, Nat.le_refl _, nofun, fun _ => rfl⟩
        | loop g m inv b md => exact absurd rfl (ho g m inv b md)
        | block l b md =>
          simp only [Stmt.block.sizeOf_spec] at hsz
          refine Transform.Post.bind (ih b (by omega)) fun r hb => Transform.Post.pure ?_
          exact ⟨_, rfl, .block hb.1, hb.2⟩
        | ite c t e md =>
          simp only [Stmt.ite.sizeOf_spec] at hsz
          refine Transform.Post.bind (ih t (by omega)) fun r ht => ?_
          refine Transform.Post.bind (ih e (by omega)) fun r' he => Transform.Post.pure ?_
          obtain ⟨ht, ht1, ht2, ht3⟩ := ht
          obtain ⟨he, he1, he2, he3⟩ := he
          refine ⟨_, rfl, .ite ht he, Nat.add_le_add ht1 he1, fun h => ?_, fun h => ?_⟩
          · exact (Bool.or_eq_true_iff.1 h).elim (fun h => Nat.add_lt_add_of_lt_of_le (ht2 h) he1)
              fun h => Nat.add_lt_add_of_le_of_lt ht1 (he2 h)
          · obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.1 h
            exact Nat.add_eq_zero_iff.2 ⟨ht3 h1, he3 h2⟩
    · obtain ⟨s', hs', hs, h1, h2, h3⟩ := hr
      refine Transform.Post.bind (ih rest (by omega)) fun r' hr' => Transform.Post.pure ?_
      obtain ⟨hr, h1', h2', h3'⟩ := hr'
      rw [hs']
      refine ⟨.cons hs hr, Nat.add_le_add h1 h1', fun h => ?_, fun h => ?_⟩
      · exact (Bool.or_eq_true_iff.1 h).elim (fun h => Nat.add_lt_add_of_lt_of_le (h2 h) h1')
          fun h => Nat.add_lt_add_of_le_of_lt h1 (h2' h)
      · obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.1 h
        exact Nat.add_eq_zero_iff.2 ⟨h3 h1, h3' h2⟩

/-- One pass of `runProgram removeLoop` over a program `q` whose procedure bodies are those of
    `p` with some loops eliminated returns such a program, with fewer loops than `q` when it
    reports a change and without loops when it reports none. -/
private theorem runProgram_removeLoopU {p q : Program}
    (hq : List.Rel₂ (Decl.BodyRel (BlockRelPartial lp)) p.decls q.decls) :
    Transform.Post (Transform.runProgram (Core.removeLoop lp taken) q
        (cfgCmd := some fun _ => pure none))
      fun r => List.Rel₂ (Decl.BodyRel (BlockRelPartial lp)) p.decls r.2.decls ∧
        (r.1 = Bool.true → numLoops r.2 < numLoops q) ∧
        (r.1 = Bool.false → numLoops r.2 = 0) :=
  (Transform.runProgram_post (fun ss => runStmtsRec_removeLoopU_aux _ ss (Nat.lt_succ_self _))
    (fun _ hh g γ => by cases hh; exact Transform.runCFGCmds_keep g γ)
    (fun _ hh => by cases hh) q).mono
    fun r ⟨rs, hrs, hdecls, hc⟩ => by
    obtain ⟨hrel, -, hlt, hz⟩ :=
      Transform.rel₂_declStep_bodyRel (γ := CoreGenState.emp) (γ' := CoreGenState.emp)
      (R := fun _ => BlockRelPartial lp)
      (Q := fun ss _ r _ => PassPostU (lp := lp) ss r) (μ := Block.numLoops) id
      (fun h₁ h₂ => h₁.trans h₂.1) (fun h => h.2.2) hq hrs
    rw [Core.LoopElim.numLoops_eq_sum, Core.LoopElim.numLoops_eq_sum, hdecls, hc]
    exact ⟨hrel, hlt, hz⟩

/-- **The Core pass eliminates loops as `Block.loopElim` does, up to loop numbers, from any
    generator state.** When `Core.loopElim p` succeeds with `p'`, `p'` has the declarations of
    `p` in order, except that a procedure with a structured body `ss` gets a body `ss'` that is
    `ss` with every loop replaced by its passive encoding (`BlockRel lp ss ss'`). -/
theorem loopElim_blockRelU {p p' : Program} {c : Bool} {σ σ' : Transform.CoreTransformState}
    (h : Core.loopElim p taken lp σ = (.ok (c, p'), σ')) :
    List.Rel₂ (fun d d' => match d with
      | .proc proc md => match proc.body with
        | .structured ss o =>
          ∃ ss', BlockRel lp ss ss' ∧ d' = .proc { proc with body := .structured ss' o } md
        | .cfg _ _ | .abstract => d' = d
      | _ => d' = d) p.decls p'.decls := by
  have ⟨hrel, hn⟩ := Transform.runProgramUntil_post (fun _ hq => runProgram_removeLoopU hq)
    (Decl.BodyRel.refl BlockRelPartial.refl p.decls) (Nat.lt_succ_self (numLoops p)) σ _ σ' h
  rw [Core.LoopElim.numLoops_eq_sum] at hn
  generalize p.decls = ds at hrel
  generalize p'.decls = ds' at hrel hn
  induction hrel with
  | nil => exact .nil
  | @cons d d' _ _ hd _ ih =>
    simp only [List.map_cons, List.sum_cons] at hn
    refine .cons ?_ (ih (by omega))
    cases d
    case proc proc md =>
      cases hb : proc.body
      · obtain ⟨ss', hr, rfl⟩ := (Decl.BodyRel.structured_iff hb).1 hd
        simp only [hb]
        exact ⟨ss', hr.blockRel (by simp only [Transform.declBodyMeasure] at hn; omega), rfl⟩
      · simpa only [hb] using (Decl.BodyRel.cfg_iff hb).1 hd
      · simpa only [hb] using (Decl.BodyRel.abstract_iff hb).1 hd
    all_goals exact hd

end Core.Specification.Analysis.WPPipeline.LoopElim

end -- public section
