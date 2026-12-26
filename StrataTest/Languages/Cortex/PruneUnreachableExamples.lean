/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Cortex.PruneUnreachableCorrect
import Strata.DL.Imperative.CFGProps
import all Strata.Languages.Cortex.PruneUnreachable
import all Strata.Languages.Cortex.PruneUnreachableCorrect
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.AST
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.LangDef
import all StrataTest.Languages.Cortex.InitEnvWFExamples

/-! # The premises of `pruneUnreachable_overapproximates` hold together

A program where `g`'s body has a block `u` that its entry does not reach, and `main` declares an
`int` local and calls `g`: `PruneUnreachable` accepts it, its bodies pass `Body.Prunable`, and a
run of `main`, the body of the procedure its frame names, has a well-formed initial environment.
-/

namespace Cortex.Sem.InitEnvWFExamples

open Imperative Cortex.PruneUnreachable

/-- The body of `g`: the block `b0`, which returns, and the block `u`, which no jump reaches. -/
private def gBody : Body :=
  { cfg := { entry := "b0", blocks := [("b0", { cmds := [], transfer := .finish .empty }),
      ("u", { cmds := [], transfer := .finish .empty })] },
    handlers := [] }

/-- `g` with an unreached block, and `main`. -/
private def withUnreached : UnorderedProgram :=
  { composites := [],
    procedures := [
      { name := "g", inputs := [], outputs := [], throws := none, body := some gBody },
      { name := "main", inputs := [], outputs := [], throws := none, body := some mainBody }] }

/-- A body pruned keeps its entry block. -/
private theorem pruneBlocks_head {b : Body} {blk : LBlock} {bs : List (Label × LBlock)}
    (h : b.cfg.blocks = (b.cfg.entry, blk) :: bs) :
    (pruneBlocks b).cfg.blocks = (b.cfg.entry, blk) :: (bs.filter fun (l, _) =>
      b.cfg.reachableLabels.contains l) := by
  simp only [pruneBlocks, h, List.filter_cons,
    Std.HashSet.mem_iff_contains.1 (CFG.entry_mem_reachableLabels b.cfg), ite_true]

/-- The premises of `pruneUnreachable_overapproximates` hold together: the pass accepts the
program, its bodies pass `Body.Prunable`, the frame of `main` is the body of the procedure it
names, and a run of `main` has a well-formed initial environment. -/
theorem pruneUnreachable_premises (params : Core.Logic.InitEnvWFParams) :
    (∃ q, PruneUnreachable.run withUnreached = .ok q) ∧ withUnreached.bodiesPrunable ∧
      (∃ p, withUnreached.findProcedure? mainFrame.proc = some p ∧
        p.body = some mainFrame.body) ∧
      ∃ ρ, (EventLang.cortex (.unordered withUnreached)).initEnvWF params ⟨mainFrame, []⟩ ρ := by
  have hm := pruneBlocks_head (b := mainBody) rfl
  have hmain : pruneBlocks mainBody = mainBody := by
    have h : (pruneBlocks mainBody).cfg.blocks = mainBody.cfg.blocks := by rw [hm]; rfl
    show { mainBody with cfg := { mainBody.cfg with
      blocks := (pruneBlocks mainBody).cfg.blocks } } = mainBody
    rw [h]
  refine ⟨⟨_, rfl⟩, fun p hp b hb => ?_, ⟨_, rfl, rfl⟩, env₀,
    initEnvWF_of params (by decide) nofun (by decide)
      (by simp [programFields, withUnreached, Program.ctx]) (fun p hp b hb => ?_)
      (by simp [withUnreached, Program.ctx]) rfl⟩
  · simp only [withUnreached, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> cases hb
    · refine ⟨by simp [gBody], by simp [Body.inits, gBody], by simp [Body.inits, gBody],
        fun t ht => by simp [bodyArrayTys, gBody] at ht⟩
    · refine ⟨by simp [mainBody, oneBlock], fun a ha a' ha' _ => ?_, fun a ha => ⟨a, ?_, rfl⟩,
        fun t ht => by rwa [hmain]⟩
      · simp only [Body.inits, mainBody, oneBlock, List.flatMap_cons, Option.some.injEq,
          List.filterMap_cons_some, List.filterMap_cons_none, List.filterMap_nil, List.flatMap_nil,
          List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ha ha'
        rw [ha, ha']
      · rw [hmain]; exact ha
  · simp only [withUnreached, Program.ctx, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> cases hb <;> exact ⟨.nil, .nil, rfl⟩

end Cortex.Sem.InitEnvWFExamples
