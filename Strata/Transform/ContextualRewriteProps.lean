/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.ContextualRewrite
import all Strata.Transform.ContextualRewrite

/-! # Properties of the contextual rewrite pass

The expressions of a CFG (`cfgExprs`) are those of the commands of its blocks and the conditions
of its conditional jumps: `mem_cfgExprs_cmd` and `mem_cfgExprs_guard` give each one, and
`of_mem_cfgExprs` says there are no others.
-/

namespace Core.ContextualRewrite

open Lambda Imperative

public section

/-- An expression of a command of a block of `G` is one of `G`'s expressions. -/
theorem mem_cfgExprs_cmd {G : DetCFG}
    {lb : String × BasicBlock String Command Expression} (hlb : lb ∈ G.blocks) {c : Command}
    (hc : c ∈ lb.2.cmds) {e : Expression.Expr} (he : e ∈ Statement.cmdExprs c) :
    e ∈ cfgExprs G := by
  unfold cfgExprs
  exact List.mem_flatMap.2 ⟨lb, hlb, List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, he⟩)⟩

/-- The condition of a conditional jump of a block of `G` is one of `G`'s expressions. -/
theorem mem_cfgExprs_guard {G : DetCFG}
    {lb : String × BasicBlock String Command Expression} (hlb : lb ∈ G.blocks)
    {p : Expression.Expr} {lt lf : String} {md : MetaData Expression}
    (ht : lb.2.transfer = .condGoto p lt lf md) : p ∈ cfgExprs G := by
  unfold cfgExprs
  refine List.mem_flatMap.2 ⟨lb, hlb, List.mem_append_right _ ?_⟩
  obtain ⟨l, b⟩ := lb
  dsimp only at ht ⊢
  rw [ht]
  exact List.mem_singleton_self _

/-- An expression of a CFG is an expression of a command of one of its blocks, or the condition
    of a conditional jump of one. -/
theorem of_mem_cfgExprs {G : DetCFG} {e : Expression.Expr}
    (h : e ∈ cfgExprs G) :
    ∃ lb ∈ G.blocks, (∃ c ∈ lb.2.cmds, e ∈ Statement.cmdExprs c) ∨
      ∃ lt lf md, lb.2.transfer = .condGoto e lt lf md := by
  unfold cfgExprs at h
  obtain ⟨⟨l, ⟨cmds, tr, bmd⟩⟩, hlb, h⟩ := List.mem_flatMap.1 h
  refine ⟨_, hlb, ?_⟩
  rcases List.mem_append.1 h with h | h
  · exact .inl (List.mem_flatMap.1 h)
  · rcases tr with ⟨_ | e', lt, lf, md⟩ | md <;> dsimp only at h
    · rw [List.mem_singleton] at h
      subst h
      exact .inr ⟨lt, lf, md, rfl⟩
    · exact absurd h List.not_mem_nil
    · exact absurd h List.not_mem_nil

end -- public section

end Core.ContextualRewrite
