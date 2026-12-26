/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.CoreTransformProps
import all Strata.Transform.CoreTransform

/-! # A statement-level rewrite that reports no change keeps every declaration

`runProgram f p` reports a change exactly when it rewrites a declaration, and a declaration it
does not rewrite is kept (`Transform.DeclStep`). So a run reporting no change returns the
declarations of `p` (`runProgram_unchanged`), and so does a bounded iteration of it reporting no
change, whose first pass then reported none (`runProgramUntil_unchanged`).

These theorems are about `Transform.runProgram` but stay here rather than in
`CoreTransformProps.lean`: only the WP proofs use them. Moving them would need no new import and
form no import cycle, but it would leave this module declaring nothing.

Key theorems: `runProgram_unchanged`, `runProgramUntil_unchanged`. -/

public section

namespace Core.Transform

/-- Declarations each rewritten with no change reported are kept. -/
private theorem declSteps_unchanged {Q : Statements → Bool × Statements → Prop} :
    ∀ {ds : List Decl} {rs : List (Bool × Decl)}, List.Rel₂ (DeclStep Q) ds rs →
      rs.any (·.1) = Bool.false → rs.map (·.2) = ds
  | _, _, .nil, _ => rfl
  | .proc proc md :: _, (c, d') :: _, .cons hd hr, hany => by
    obtain ⟨rfl, hany⟩ := Bool.or_eq_false_iff.1 hany
    rw [List.map_cons, declSteps_unchanged hr hany]
    rcases hd with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h <;> rfl
  | .type .. :: _, _, .cons hd hr, hany | .ax .. :: _, _, .cons hd hr, hany
  | .lemma .. :: _, _, .cons hd hr, hany | .distinct .. :: _, _, .cons hd hr, hany
  | .func .. :: _, _, .cons hd hr, hany | .recFuncBlock .. :: _, _, .cons hd hr, hany => by
    rw [show _ = _ from hd, List.map_cons, declSteps_unchanged hr (Bool.or_eq_false_iff.1 hany).2]

/-- **A run of `runProgram` reporting no change keeps every declaration**, when the rewrite of
    CFG commands, if any, reports no change and keeps the generator state. -/
theorem runProgram_unchanged {f : Statement → CoreTransformM (Option (List Statement))}
    {cfgCmd : Option (Command → CoreTransformM (Option (List Command)))}
    (hcfg : ∀ h, cfgCmd = some h → ∀ g γ,
      PostGen (· = γ) (runCFGCmds h g) fun r γ' => r.1 = false ∧ γ' = γ)
    (p : Program) :
    Post (runProgram f p (cfgCmd := cfgCmd)) fun r => r.1 = false → r.2.decls = p.decls :=
  fun σ a σ' hr hc => by
    obtain ⟨rs, hrel, hd, h1⟩ := runProgram_post (Q := fun _ _ => True)
      (fun _ _ _ _ _ => trivial) hcfg (cfgBody := none) nofun p σ a σ' hr
    rw [hd, declSteps_unchanged hrel (h1 ▸ hc)]

/-- **A bounded iteration of `runProgram` reporting no change keeps every declaration**: its
    first pass reported no change. -/
theorem runProgramUntil_unchanged {f : Statement → CoreTransformM (Option (List Statement))}
    {cfgCmd : Option (Command → CoreTransformM (Option (List Command)))}
    (hcfg : ∀ h, cfgCmd = some h → ∀ g γ,
      PostGen (· = γ) (runCFGCmds h g) fun r γ' => r.1 = false ∧ γ' = γ)
    (p : Program) (n : Nat) :
    Post (runProgramUntil f p (some n) (cfgCmd := cfgCmd))
      fun r => r.1 = false → r.2.decls = p.decls := by
  refine Post.of_postGen ?_
  simp only [runProgramUntil]
  refine PostGen.bind (Q₁ := fun s _ => s.2 = false → s.1.decls = p.decls) ?_ fun _ =>
    PostGen.pure fun _ h => h
  refine PostGen.mono (PostGen.forIn
    (I := fun _ s _ => s.2 = false → s.1.decls = p.decls) (fun _ _ h => h) ?_ _ _)
    (fun _ _ _ => rfl) (fun _ _ h => h)
  refine fun x rest s => PostGen.of_forall fun γ hi => ?_
  refine PostGen.bind (Q₁ := fun r _ => r.1 = false → r.2.decls = s.1.decls)
    ((runProgram_unchanged hcfg s.1).postGen _) fun r => ?_
  obtain ⟨_ | _, _⟩ := r
  · exact PostGen.pure fun _ h hs => (h rfl).trans (hi hs)
  · exact PostGen.pure fun _ _ h => nomatch h

end Core.Transform

end -- public section
