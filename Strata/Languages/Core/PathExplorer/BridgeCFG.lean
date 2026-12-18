/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.ProcStartCFG
import all Strata.Languages.Core.PathExplorer
import Strata.Languages.Core.PathExplorer.ProcStart
import Strata.Languages.Core.PathExplorer.Overapprox
import Strata.Languages.Core.PathExplorer.CmdRuns
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import Strata.Transform.PassiveVCBracketContractCorrect
import Strata.Transform.PassiveVC.StructuredLift
import Strata.Transform.PassiveVCGenCoreProgramProps
import Strata.Languages.Core.PathExplorerProps
import Strata.Languages.Core.StatementSemanticsProps
import Strata.DL.Imperative.CFGSemanticsProps
import Strata.DL.Imperative.BasicBlockProps
import Strata.DL.Imperative.StmtCFGCallSemanticsProps
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.Util.ListUtilsProps
import Strata.Util.NameProofs
import Strata.Util.RelationsProps
import Strata.Languages.Core.InstWellFormedSemanticsEval
import Strata.DL.Imperative.Logic.TraceRelationsProps

/-! # The passive VC generator's source of a CFG body runs as the explorer's wrapped CFG

For a procedure `q` with the CFG body `g`, the passive VC generator's source is
`V = PassiveVC.verifyCFG q g` (`bracketCfgSpec`: the parameter and snapshot declarations and the
precondition assumes before the entry block's commands, the checked postconditions after each
returning block's, or in one fresh exit block), and the path explorer runs
`W = wrapProcCFG q g` (`wrapCFG`: an entry block of the precondition assumes, `g`'s blocks with
each `finish` a jump to an exit block, and the exit block of all the postconditions, a free one
as `assume true`). `verifyCFG_bridge`: a run of `V`
claiming a failure has a run of `W` from its entry configuration claiming a failure at the same
check.

The proof frames `V`'s run to the empty store (`PassiveVC.frame_cfg_run`), reads the entry
values off the declarations (`decls_entry`), and simulates the rest of `V`'s run by `W` (`Sim`,
`sim_run`) with the same environments: `W` takes its event-free jumps eagerly, and runs the
`assume true`s of the free postconditions just before the next checked one
(`Trace.InsertsTrueAssumes`, the last event kept last: `Trace.PreservesLastEvent`).
-/

namespace Core.SymExec

open Imperative Lambda
open Core.Logic (coreCFGStep)

public section

/-! ## The postcondition checks -/

/-- The commands `ps` run the `assert`s `es` in order, with `assume true`s between them, as the
    explorer's postcondition commands (`procPosts`) run those of `PassiveVC.ensuresCmds`. Once
    `es` is done, the rest of `ps` is unconstrained. -/
private inductive PostsRel : List Command → List Command → Prop
  | nil {ps} : PostsRel [] ps
  | keep {l e md es ps} : PostsRel es ps →
      PostsRel (.cmd (.assert l e md) :: es) (.cmd (.assert l e md) :: ps)
  | skip {l md es ps} : PostsRel es ps → PostsRel es (.cmd (.assume l HasBool.tt md) :: ps)

/-- The explorer's postcondition commands run the checked ones of `verifyCFG`, with an
    `assume true` for each free postcondition. -/
private theorem posts_rel (q : Procedure) :
    PostsRel (PassiveVC.ensuresCmds q.spec) ((procPosts q).map CmdExt.cmd) := by
  rw [PassiveVC.ensuresCmds_eq]
  simp only [procPosts, Check.asserts, List.map_map]
  generalize q.spec.postconditions.toList = L
  induction L with
  | nil => exact .nil
  | cons p L ih =>
    obtain ⟨l, chk⟩ := p
    cases h : chk.attr with
    | Free =>
      simp only [List.filter_cons, List.map_cons, Function.comp_apply, h]
      exact .skip ih
    | Default =>
      simp only [List.filter_cons, h, decide_true, ite_true, List.map_cons,
        Function.comp_apply]
      exact .keep ih

/-- A command list matching `c :: es` runs some `assume true`s, then `c`, an `assert`, then a
    list matching `es`. -/
private theorem PostsRel.split {c : Command} {es ps : List Command} (h : PostsRel (c :: es) ps) :
    ∃ pre ps', ps = pre ++ c :: ps' ∧ PostsRel es ps' ∧
      (∀ x ∈ pre, ∃ l md, x = .cmd (.assume l HasBool.tt md)) ∧
      ∃ l e md, c = .cmd (.assert l e md) := by
  generalize hc : c :: es = es0 at h
  induction h with
  | nil => cases hc
  | keep h' =>
    cases hc
    exact ⟨[], _, rfl, h', fun _ h => absurd h List.not_mem_nil, _, _, _, rfl⟩
  | @skip l md es0 ps h' ih =>
    obtain ⟨pre, ps', rfl, hr, hpre, hc'⟩ := ih hc
    refine ⟨.cmd (.assume l HasBool.tt md) :: pre, ps', rfl, hr, fun x hx => ?_, hc'⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨l, md, rfl⟩
    · exact hpre x hx

/-- A run of `assume true`s at the head of a block's commands leaves the store, and emits
    assumptions that hold. -/
private theorem run_trues {π : String → Option Procedure} (G : Core.DetCFG) (t : String)
    (tr : TransferCmd String Expression) (rest : List Command) (ρ : Imperative.Env Expression) :
    ∀ pre : List Command, (∀ x ∈ pre, ∃ l md, x = .cmd (.assume l HasBool.tt md)) →
      ∃ A, ReflTransTrace (coreCFGStep π) (.inBlock G t (pre ++ rest) tr ρ) A
          (.inBlock G t rest tr ρ) ∧
        ∀ y ∈ A, ∃ c, y = .assume c ∧
          Expression.eval c.factory c.store c.expr = some (HasBool.ttVal c.factory)
  | [], _ => ⟨[], .refl _, fun _ h => absurd h List.not_mem_nil⟩
  | x :: pre, h => by
    obtain ⟨l, md, rfl⟩ := h x List.mem_cons_self
    obtain ⟨A, hA, hy⟩ := run_trues G t tr rest ρ pre fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨_, .step _ _ _ _ _ (.step_cmd (.cmd_sem EvalCmdE.eval_assume)) hA, fun y hy' => ?_⟩
    rcases List.mem_append.1 hy' with hy' | hy'
    · rw [List.mem_singleton] at hy'
      exact ⟨_, hy', (coreEvaluator_WellFormedSemanticEvalVal _).eval_tt _⟩
    · exact hy y hy'

/-- Every trace is itself with no assumption inserted, its last event kept last. -/
private theorem insTrue_refl (t : Trace Expression) :
    Trace.PreservesLastEvent (Trace.InsertsTrueAssumes (fun _ => True)) t t := by
  rcases List.eq_nil_or_concat t with rfl | ⟨pre, e, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨pre, pre, e, by simp, by simp, .refl pre⟩

/-- Inserting assumptions that hold, keeping the last event last, is closed under
    concatenation. -/
private theorem insTrue_append {a a' b b' : Trace Expression}
    (ha : Trace.PreservesLastEvent (Trace.InsertsTrueAssumes (fun _ => True)) a a')
    (hb : Trace.PreservesLastEvent (Trace.InsertsTrueAssumes (fun _ => True)) b b') :
    Trace.PreservesLastEvent (Trace.InsertsTrueAssumes (fun _ => True)) (a ++ b) (a' ++ b') := by
  rcases hb with ⟨rfl, rfl⟩ | ⟨pre, pre', e, rfl, rfl, h⟩
  · simpa using ha
  · have ha' : Trace.InsertsTrueAssumes (fun _ => True) a a' := by
      rcases ha with ⟨rfl, rfl⟩ | ⟨pa, pa', ea, rfl, rfl, h⟩
      · exact .nil
      · exact h.append (.refl [ea])
    exact Trace.PreservesLastEvent.append_left Trace.InsertsTrueAssumes.append ha'
      (.inr ⟨pre, pre', e, rfl, rfl, h⟩) (by simp)

/-- A list of assumptions that hold is the empty trace with them inserted. -/
private theorem insTrue_trues : ∀ A : List (Imperative.Event Expression),
    (∀ y ∈ A, ∃ c, y = .assume c ∧
      Expression.eval c.factory c.store c.expr = some (HasBool.ttVal c.factory)) →
    Trace.InsertsTrueAssumes (fun _ => True) [] A
  | [], _ => .nil
  | y :: A, h => by
    obtain ⟨c, rfl, hc⟩ := h y List.mem_cons_self
    exact .assume trivial hc (insTrue_trues A fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **A claimed failure survives inserting assumptions that hold** into its trace, its last
    event kept last. -/
private theorem claimK_of_insTrue {k : Bool} {a : AssertId Expression} {e : Expression.Expr}
    {s t : List (Imperative.Event Expression)} (h : WP.ClaimK k a e s)
    (hr : Trace.PreservesLastEvent (Trace.InsertsTrueAssumes (fun _ => True)) s t) :
    WP.ClaimK k a e t := by
  obtain ⟨evs, arg, rfl, hassm, hfail, he⟩ := h
  rcases hr with ⟨h0, -⟩ | ⟨pre, pre', x, hs, rfl, hi⟩
  · simp at h0
  · obtain ⟨rfl, hx⟩ := List.append_inj' hs rfl
    obtain rfl := List.singleton_inj.1 hx
    exact ⟨pre', arg, rfl, hi.assumptionsHold (fun _ _ h _ => h) hassm, hfail, he⟩

/-! ## The simulation -/

/-- The configuration `b` of the wrapped CFG `wrapCFG g pres posts` that a configuration of a run
    of the bracketed CFG `bracketCfgSpec g Rr ens` past its entry commands `Rr` corresponds to, in
    the same environment, for blocks of `g` labelled in `R`:
    * before a block of `g` other than the entry: before the same block;
    * running the commands `rs` left of the precondition assumes in the entry block: running them
      in the wrapped entry block;
    * inside a block of `g`, the commands `cs0` of it left: inside the same block, the same
      commands left, unless `cs0` is empty and the block finishes;
    * running the checked postconditions `es`, or about to jump to or run the bracket's exit
      block: running postcondition commands matching `es` (`PostsRel`) in the wrapped exit
      block. -/
private def Sim (g : Core.DetCFG) (Rr ens pres posts : List Command) (R : String → Prop) :
    CFGConfig String Command Expression → CFGConfig String Command Expression → Prop
  | .atBlock G l ρ, b => G = PassiveVC.bracketCfgSpec g Rr ens ∧
      ((R l ∧ PassiveVC.CFGLabelReach g l ∧ l ≠ g.entry ∧ b = .atBlock (wrapCFG g pres posts) l ρ) ∨
        (PassiveVC.bracketExit g ens = some l ∧
          b = .inBlock (wrapCFG g pres posts) (wrapExit g) posts (.finish #[]) ρ))
  | .inBlock G l cs tr ρ, b => G = PassiveVC.bracketCfgSpec g Rr ens ∧
      ((∃ b0 rs, l = g.entry ∧ g.blocks.lookup g.entry = some b0 ∧ rs ≠ [] ∧
          cs = rs ++ b0.cmds ++ (PassiveVC.bracketTail g ens b0).1 ∧
          tr = (PassiveVC.bracketTail g ens b0).2 ∧
          b = .inBlock (wrapCFG g pres posts) (wrapEntry g) rs (.jump g.entry) ρ) ∨
        (∃ blk cs0 trW, g.blocks.lookup l = some blk ∧ R l ∧ PassiveVC.CFGLabelReach g l ∧
          cs = cs0 ++ (PassiveVC.bracketTail g ens blk).1 ∧
          tr = (PassiveVC.bracketTail g ens blk).2 ∧ WrapT g blk trW ∧
          (cs0 = [] → ∀ md, blk.transfer ≠ .finish md) ∧
          b = .inBlock (wrapCFG g pres posts) l cs0 trW ρ) ∨
        (∃ ps md, tr = .finish md ∧ PostsRel cs ps ∧
          b = .inBlock (wrapCFG g pres posts) (wrapExit g) ps (.finish #[]) ρ) ∨
        (∃ x md, PassiveVC.bracketExit g ens = some x ∧ cs = [] ∧ tr = .jump x md ∧
          b = .inBlock (wrapCFG g pres posts) (wrapExit g) posts (.finish #[]) ρ))
  | .terminal _, _ => True

section
variable {π : String → Option Procedure} {g : Core.DetCFG} {Rr ens pres posts : List Command}
  {R : String → Prop}

/-- From a block of `g` in the wrapped CFG with the commands `cs0` left, the wrapped CFG runs,
    emitting nothing, to a configuration corresponding to the bracketed CFG inside that block
    with `cs0` and the bracket's tail left: when `cs0` is empty and the block finishes, it jumps
    to its exit block. -/
private theorem settle (hnd : (g.blocks.map Prod.fst).Nodup) (hPR : PostsRel ens posts)
    {l : String} {blk : BasicBlock String Command Expression} {cs0 : List Command}
    {trW : TransferCmd String Expression} {ρ : Imperative.Env Expression}
    (hl : g.blocks.lookup l = some blk) (hR : R l) (hL : PassiveVC.CFGLabelReach g l)
    (hW : WrapT g blk trW) :
    ∃ b₁, ReflTransTrace (coreCFGStep π) (.inBlock (wrapCFG g pres posts) l cs0 trW ρ) [] b₁ ∧
      Sim g Rr ens pres posts R
        (.inBlock (PassiveVC.bracketCfgSpec g Rr ens) l
          (cs0 ++ (PassiveVC.bracketTail g ens blk).1) (PassiveVC.bracketTail g ens blk).2 ρ)
        b₁ := by
  by_cases hfin : cs0 = [] ∧ ∃ md, blk.transfer = .finish md
  · obtain ⟨rfl, md, hmd⟩ := hfin
    have htr := hW.1 md hmd
    subst htr
    refine ⟨_, .step _ [] _ [] _
      (.goto_true ((coreEvaluator_WellFormedSemanticEvalVal _).eval_tt _))
      (.step _ [] _ [] _ (.fetch (wrapCFG_lookup_exit pres posts hnd)) (.refl _)), rfl, ?_⟩
    simp only [List.nil_append]
    unfold PassiveVC.bracketTail
    split
    · rename_i hret
      cases hx : PassiveVC.bracketExit g ens with
      | none => exact .inr (.inr (.inl ⟨posts, md, hmd, hPR, rfl⟩))
      | some x => exact .inr (.inr (.inr ⟨x, _, rfl, rfl, rfl, rfl⟩))
    · exact .inr (.inr (.inl ⟨posts, md, hmd, .nil, rfl⟩))
  · refine ⟨_, .refl _, rfl, .inr (.inl ⟨blk, cs0, trW, hl, hR, hL, rfl, rfl, hW,
      fun h0 md hmd => hfin ⟨h0, md, hmd⟩, rfl⟩)⟩

/-- From the wrapped entry block with its commands done, the wrapped CFG runs, emitting nothing,
    to a configuration corresponding to the bracketed CFG inside `g`'s entry block with its
    commands and the bracket's tail left. -/
private theorem enter (hnd : (g.blocks.map Prod.fst).Nodup) (hPR : PostsRel ens posts)
    (hRe : R g.entry) {b0 : BasicBlock String Command Expression}
    (hb0 : g.blocks.lookup g.entry = some b0) (ρ : Imperative.Env Expression) :
    ∃ b₁, ReflTransTrace (coreCFGStep π)
        (.inBlock (wrapCFG g pres posts) (wrapEntry g) [] (.jump g.entry) ρ) [] b₁ ∧
      Sim g Rr ens pres posts R
        (.inBlock (PassiveVC.bracketCfgSpec g Rr ens) g.entry
          (b0.cmds ++ (PassiveVC.bracketTail g ens b0).1) (PassiveVC.bracketTail g ens b0).2 ρ)
        b₁ := by
  obtain ⟨b', hb', hcmds, hW⟩ := wrapCFG_lookup pres posts hnd hb0
  obtain ⟨b₁, hr, hs⟩ := settle (π := π) (cs0 := b0.cmds) hnd hPR hb0 hRe (.refl _) hW (ρ := ρ)
  refine ⟨b₁, .step _ [] _ [] _ (.goto_true ((coreEvaluator_WellFormedSemanticEvalVal _).eval_tt _))
    (.step _ [] _ [] _ (.fetch hb') ?_), hs⟩
  simpa [BlockLike.commands, BlockLike.transfer, hcmds] using hr

/-- **One step of a run of the bracketed CFG is matched by a run of the wrapped CFG**: from
    corresponding configurations (`Sim`), a step of `bracketCfgSpec g Rr ens` is matched by a run
    of `wrapCFG g pres posts` whose events are the step's with assumptions that hold inserted
    (`Trace.InsertsTrueAssumes`), the last event kept last, to corresponding configurations. The
    blocks labelled in `R` exist and jump to labels in `R`, `g`'s labels are distinct and no run
    comes back to its entry. -/
private theorem sim_step (hnd : (g.blocks.map Prod.fst).Nodup) (hPR : PostsRel ens posts)
    (hent : PassiveVC.EntryNotReentered g)
    (hRex : ∀ t, R t → ∃ b, g.blocks.lookup t = some b)
    (hRcl : ∀ t b, R t → g.blocks.lookup t = some b → ∀ v ∈ b.transfer.targets, R v)
    (hRe : R g.entry)
    {c c₁ b : CFGConfig String Command Expression} {e : Trace Expression}
    (hstep : coreCFGStep π c e c₁) (hs : Sim g Rr ens pres posts R c b) :
    ∃ b₁ e', ReflTransTrace (coreCFGStep π) b e' b₁ ∧
      Trace.PreservesLastEvent (Trace.InsertsTrueAssumes (fun _ => True)) e e' ∧
      Sim g Rr ens pres posts R c₁ b₁ := by
  cases hstep with
  | @fetch G t f m blkV hl =>
    obtain ⟨rfl, ⟨hR, hL, hne, rfl⟩ | ⟨hx, rfl⟩⟩ := hs
    · obtain ⟨blk, hblk⟩ := hRex t hR
      have hV := PassiveVC.bracketCfgSpec_lookup (reqs := Rr) (ens := ens) hblk
      rw [hl] at hV
      cases hV
      obtain ⟨b', hb', hcmds, hW⟩ := wrapCFG_lookup pres posts hnd hblk
      obtain ⟨b₁, hr, hs⟩ := settle (π := π) (cs0 := blk.cmds) (Rr := Rr) hnd hPR hblk hR hL hW
        (ρ := ⟨m, f⟩)
      refine ⟨b₁, [], .step _ [] _ [] _ (.fetch hb') (by simpa [BlockLike.commands,
        BlockLike.transfer, hcmds] using hr), .inl ⟨rfl, rfl⟩, ?_⟩
      simpa [BlockLike.commands, BlockLike.transfer, PassiveVC.bracketBlock,
        beq_false_of_ne hne] using hs
    · have hV := PassiveVC.bracketCfgSpec_lookup_exit (reqs := Rr) hx
      rw [hl] at hV
      cases hV
      exact ⟨_, [], .refl _, .inl ⟨rfl, rfl⟩, rfl, .inr (.inr (.inl ⟨posts, _, rfl, hPR, rfl⟩))⟩
  | @step_cmd G t c cs tr f m m' evs hc =>
    obtain ⟨rfl, ⟨b0, rs, rfl, hb0, hrs, hcs, rfl, rfl⟩ | ⟨blk, cs0, trW, hl, hR, hL, hcs, rfl,
      hW, hfin, rfl⟩ | ⟨ps, md, rfl, hps, rfl⟩ | ⟨x, md, hx, hcs, -, -⟩⟩ := hs
    · obtain ⟨c', rs', rfl⟩ := List.exists_cons_of_ne_nil hrs
      simp only [List.cons_append, List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      by_cases hrs' : rs' = []
      · subst hrs'
        obtain ⟨b₁, hr, hs⟩ := enter (π := π) (Rr := Rr) hnd hPR hRe hb0 ⟨m', f⟩
        refine ⟨b₁, e, ?_, insTrue_refl e, by simpa using hs⟩
        simpa using ReflTransTrace.trans (coreCFGStep π) (.single (.step_cmd hc)) hr
      · exact ⟨_, e, ReflTransTrace.single (.step_cmd hc), insTrue_refl e, rfl,
          .inl ⟨b0, rs', rfl, hb0, hrs', rfl, rfl, rfl⟩⟩
    · rcases cs0 with _ | ⟨c', cs0⟩
      · have hnf := hfin rfl
        rw [PassiveVC.bracketTail_goto hnf] at hcs
        cases hcs
      · simp only [List.cons_append, List.cons.injEq] at hcs
        obtain ⟨rfl, rfl⟩ := hcs
        obtain ⟨b₁, hr, hs⟩ := settle (π := π) (cs0 := cs0) (Rr := Rr) hnd hPR hl hR hL hW
          (ρ := ⟨m', f⟩)
        refine ⟨b₁, e, ?_, insTrue_refl e, hs⟩
        simpa using ReflTransTrace.trans (coreCFGStep π) (.single (.step_cmd hc)) hr
    · obtain ⟨pre, ps', rfl, hr, hpre, l, e, md', rfl⟩ := hps.split
      obtain ⟨A, hA, hAt⟩ := run_trues (π := π) (wrapCFG g pres posts) (wrapExit g) (.finish #[])
        (.cmd (.assert l e md') :: ps') ⟨m, f⟩ pre hpre
      cases hc with
      | cmd_sem hc =>
        cases hc
        exact ⟨_, _, ReflTransTrace.trans _ hA (ReflTransTrace.single (.step_cmd
          (.cmd_sem EvalCmdE.eval_assert))), .inr ⟨[], A, _, rfl, rfl, insTrue_trues A hAt⟩, rfl,
          .inr (.inr (.inl ⟨ps', md, rfl, hr, rfl⟩))⟩
    · cases hcs
  | @goto_true G t p lt lf md f m hb | @goto_false G t p lt lf md f m hb =>
    obtain ⟨rfl, ⟨b0, rs, -, -, hrs, hcs, -, -⟩ | ⟨blk, cs0, trW, hl, hR, hL, hcs, htr,
      hW, hfin, rfl⟩ | ⟨ps, md', htr, -, -⟩ | ⟨x, md', hx, -, htr, rfl⟩⟩ := hs
    · exact absurd (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 hcs.symm).1).1 hrs
    · obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 hcs.symm
      have hnf := hfin rfl
      rw [PassiveVC.bracketTail_goto hnf] at htr
      dsimp only at htr
      have hW' := hW.2 _ _ _ _ htr.symm
      rw [← htr] at hW'
      subst hW'
      have hnot := hent _ _ hL hl
      have hmem : ∀ v, v ∈ blk.transfer.targets → R v ∧ v ≠ g.entry ∧ PassiveVC.CFGLabelReach g v :=
        fun v hv => ⟨hRcl _ _ hR hl v hv, fun he => hnot (he ▸ hv),
          ReflTrans_Transitive _ _ _ _ hL (.step _ _ _ ⟨blk, hl, hv⟩ (.refl _))⟩
      rw [← htr] at hmem
      have hlt := hmem _ TransferCmd.mem_targets_goto.1
      have hlf := hmem _ TransferCmd.mem_targets_goto.2
      first
        | exact ⟨_, [], ReflTransTrace.single (.goto_true hb), .inl ⟨rfl, rfl⟩, rfl,
            .inl ⟨hlt.1, hlt.2.2, hlt.2.1, rfl⟩⟩
        | exact ⟨_, [], ReflTransTrace.single (.goto_false hb), .inl ⟨rfl, rfl⟩, rfl,
            .inl ⟨hlf.1, hlf.2.2, hlf.2.1, rfl⟩⟩
    · cases htr
    · simp only [TransferCmd.jump_eq_condGoto, TransferCmd.goto.injEq] at htr
      obtain ⟨-, rfl, rfl, -⟩ := htr
      exact ⟨_, [], .refl _, .inl ⟨rfl, rfl⟩, rfl, .inr ⟨hx, rfl⟩⟩
  | @nondet_true G t lt lf md f m | @nondet_false G t lt lf md f m =>
    obtain ⟨rfl, ⟨b0, rs, -, -, hrs, hcs, -, -⟩ | ⟨blk, cs0, trW, hl, hR, hL, hcs, htr,
      hW, hfin, rfl⟩ | ⟨ps, md', htr, -, -⟩ | ⟨x, md', hx, -, htr, -⟩⟩ := hs
    · exact absurd (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 hcs.symm).1).1 hrs
    · obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 hcs.symm
      have hnf := hfin rfl
      rw [PassiveVC.bracketTail_goto hnf] at htr
      dsimp only at htr
      have hW' := hW.2 _ _ _ _ htr.symm
      rw [← htr] at hW'
      subst hW'
      have hnot := hent _ _ hL hl
      have hmem : ∀ v, v ∈ blk.transfer.targets → R v ∧ v ≠ g.entry ∧ PassiveVC.CFGLabelReach g v :=
        fun v hv => ⟨hRcl _ _ hR hl v hv, fun he => hnot (he ▸ hv),
          ReflTrans_Transitive _ _ _ _ hL (.step _ _ _ ⟨blk, hl, hv⟩ (.refl _))⟩
      rw [← htr] at hmem
      have hlt := hmem _ TransferCmd.mem_targets_goto.1
      have hlf := hmem _ TransferCmd.mem_targets_goto.2
      first
        | exact ⟨_, [], ReflTransTrace.single .nondet_true, .inl ⟨rfl, rfl⟩, rfl,
            .inl ⟨hlt.1, hlt.2.2, hlt.2.1, rfl⟩⟩
        | exact ⟨_, [], ReflTransTrace.single .nondet_false, .inl ⟨rfl, rfl⟩, rfl,
            .inl ⟨hlf.1, hlf.2.2, hlf.2.1, rfl⟩⟩
    · cases htr
    · simp [TransferCmd.jump_eq_condGoto] at htr
  | finish => exact ⟨b, [], .refl _, .inl ⟨rfl, rfl⟩, trivial⟩

/-- A run of the bracketed CFG from a configuration corresponding to `b` is matched by a run of
    the wrapped CFG from `b`, as `sim_step` matches one step. -/
private theorem sim_run (hnd : (g.blocks.map Prod.fst).Nodup) (hPR : PostsRel ens posts)
    (hent : PassiveVC.EntryNotReentered g)
    (hRex : ∀ t, R t → ∃ b, g.blocks.lookup t = some b)
    (hRcl : ∀ t b, R t → g.blocks.lookup t = some b → ∀ v ∈ b.transfer.targets, R v)
    (hRe : R g.entry)
    {c c' : CFGConfig String Command Expression} {e : Trace Expression}
    (hrun : ReflTransTrace (coreCFGStep π) c e c') :
    ∀ {b}, Sim g Rr ens pres posts R c b →
      ∃ b' e', ReflTransTrace (coreCFGStep π) b e' b' ∧
        Trace.PreservesLastEvent (Trace.InsertsTrueAssumes (fun _ => True)) e e' := by
  induction hrun with
  | refl => exact fun _ => ⟨_, [], .refl _, .inl ⟨rfl, rfl⟩⟩
  | step _ e₁ _ _ _ hstep _ ih =>
    intro b hs
    obtain ⟨b₁, e₁', hr₁, ht₁, hs₁⟩ := sim_step hnd hPR hent hRex hRcl hRe hstep hs
    obtain ⟨b', e', hr', ht'⟩ := ih hs₁
    exact ⟨b', e₁' ++ e', ReflTransTrace.trans _ hr₁ hr', insTrue_append ht₁ ht'⟩

end

/-! ## The bridge -/

/-- A run of a prefix of `init` commands emits no event. -/
private theorem cmdsRun_inits_nil {π : String → Option Procedure} {f : Expression.Factory}
    {σ σ' : CoreStore} {cs rest : List Command} {tr : Trace Expression}
    (hall : ∀ c ∈ cs, ∃ x ty e md, c = .cmd (.init x ty e md))
    (h : CmdsRun (EvalCommandE π) f σ cs tr σ' rest) : tr = [] := by
  induction h with
  | stop => rfl
  | step hc _ ih =>
    obtain ⟨x, ty, e, md, rfl⟩ := hall _ List.mem_cons_self
    rw [EvalCmdE.emitted_eq (evalCommandE_cmd_inv hc), ih fun c h => hall c
      (List.mem_cons_of_mem _ h)]
    rfl

/-- The parameter and snapshot declarations of `verifyCFG` are `init`s. -/
private theorem decls_inits (h : Procedure.Header) :
    ∀ c ∈ PassiveVC.headerTypeDecls h ++ PassiveVC.oldSnapshotDecls h,
      ∃ x ty e md, c = .cmd (.init x ty e md) := by
  intro c hc
  rw [PassiveVC.headerTypeDecls_eq, PassiveVC.oldSnapshotDecls_eq] at hc
  rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc <;>
    exact ⟨_, _, _, _, rfl⟩

/-- **A failing run of `verifyCFG q g` has a failing run of the wrapped CFG**: for a procedure `q`
    whose inputs are distinct, outputs distinct and none named `old x` (`ProcFormalsOK`), and a CFG
    `g` with no cycle reachable from its entry, reads scoped in `q` as the type checker scopes them
    (`CFGScopes`, which gives distinct labels) and no calls: when `PassiveVC.verifyCFG q g` meets
    the passive VC generator's source conditions (`CFGPre`: every variable it reads or writes is
    declared, one typing types it, its jumps go to its blocks, and declarations dominate reads),
    every run of it from a well-formed initial environment `ρ` (`CFGInitEnvWF`) that claims a
    failure of `t` at a check of kind `k` gives entry values for `q`'s formals at their types
    (`EntryValuesOK`) and a run of `q`'s wrapped CFG from its entry configuration over `ρ`'s
    factory, with events over that factory, that claims a failure of `t` at a check of kind `k`. -/
theorem verifyCFG_bridge {π : String → Option Procedure} {params : Core.Logic.InitEnvWFParams}
    {q : Procedure} {g : Core.DetCFG} (hfo : ProcFormalsOK q)
    (hcyc : (Imperative.CFG.cycleLabelsWith g.succMap [g.entry]).isEmpty = true)
    (hscope : CFGScopes q g) (hnc : ∀ lb ∈ g.blocks, ∀ c ∈ lb.2.cmds, ∃ c', c = .cmd c')
    {ρ : Imperative.Env Expression}
    (hwf : Core.Logic.CFGInitEnvWF params (PassiveVC.verifyCFG q g) ρ)
    (hCP : PassiveVC.CFGPre (PassiveVC.verifyCFG q g))
    {trace : Trace Expression} {c : CFGConfig String Command Expression}
    (hrun : StepCFGStarE Expression (EvalCommandE π)
      (.atBlock (PassiveVC.verifyCFG q g) (PassiveVC.verifyCFG q g).entry ρ) trace c)
    {k : Bool} {t : AssertId Expression} {e : Expression.Expr} (hk : WP.ClaimK k t e trace) :
    ∃ (ent : CoreIdent → SemValue) (trace1 : Trace Expression)
      (c1 : CFGConfig String Command Expression) (e1 : Expression.Expr),
      EntryValuesOK ρ.factory q ent ∧ (∀ ev ∈ trace1, ev.condition.factory = ρ.factory) ∧
      StepCFGStarE Expression (EvalCommandE π) (cfgEntryConfig ρ.factory q g ent) trace1 c1 ∧
      WP.ClaimK k t e1 trace1 := by
  let D := PassiveVC.headerTypeDecls q.header ++ PassiveVC.oldSnapshotDecls q.header
  let reqs := PassiveVC.requiresAssumes q.spec
  let ens := PassiveVC.ensuresCmds q.spec
  let pres := (procPres q).map CmdExt.cmd
  let posts := (procPosts q).map CmdExt.cmd
  have hV : PassiveVC.verifyCFG q g = PassiveVC.bracketCfgSpec g (D ++ reqs) ens := rfl
  have hVe : (PassiveVC.verifyCFG q g).entry = g.entry := by
    rw [hV, PassiveVC.bracketCfgSpec_eq]
  have hpres : pres = reqs := procPres_eq q
  have hlab := hscope.labelsNodup
  obtain ⟨_, _, _, R, _, -, hW⟩ := hscope
  have hRcl : ∀ t b, R t → g.blocks.lookup t = some b → ∀ v ∈ b.transfer.targets, R v := by
    intro t b hR hl v hv
    obtain ⟨ts', -, htw⟩ := hW.blocksTyped t b hR hl
    exact (TypeSpec.TransferWellTyped.targets htw v hv).1
  have hent : PassiveVC.EntryNotReentered g :=
    PassiveVC.entryNotReentered_of_cycleLabelsWith hlab hcyc
  have hPR : PostsRel ens posts := posts_rel q
  obtain ⟨b0, hb0⟩ := hW.blocksExist _ hW.entryReachable
  -- Frame the run to the empty store.
  have hncV : ∀ lb ∈ (PassiveVC.verifyCFG q g).blocks, ∀ c ∈ lb.2.cmds, ∃ c', c = .cmd c' := by
    intro lb hlb c hc
    rcases PassiveVC.bracketCfgSpec_cmds lb hlb c hc with hc | hc | ⟨lb', hlb', hc⟩
    · rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨x, ty, e, md, rfl⟩ := decls_inits q.header c hc
        exact ⟨_, rfl⟩
      · rw [PassiveVC.requiresAssumes_eq] at hc
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc
        exact ⟨_, rfl⟩
    · rw [PassiveVC.ensuresCmds_eq] at hc
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc
      exact ⟨_, rfl⟩
    · exact hnc lb' hlb' c hc
  have hdefV : ∀ x ∈ HasVarsImp.definedVars (P := Expression) (PassiveVC.verifyCFG q g) false ++
      HasVarsImp.modifiedVars (P := Expression) (PassiveVC.verifyCFG q g) ++
      HasVarsImp.readVars (P := Expression) (PassiveVC.verifyCFG q g), ρ.store x = none := by
    intro x hx
    have hd : x ∈ HasVarsImp.definedVars (P := Expression) (PassiveVC.verifyCFG q g) false := by
      rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact hx
        · exact hCP.1 x (List.mem_append_left _ hx)
      · exact hCP.1 x (List.mem_append_right _ hx)
    exact Option.isNone_iff_eq_none.1 (hwf.defsUndefined x hd)
  obtain ⟨c0, tr0, hrun0, hrel⟩ := PassiveVC.frame_cfg_run hncV hdefV hrun
  obtain ⟨e0, hk0⟩ := PassiveVC.claimK_of_evLe hk (hrel.imp fun _ _ => PassiveVC.evLe_of_evRelI)
  have hne : tr0 ≠ [] := by
    rintro rfl
    obtain ⟨evs, a, h, -⟩ := hk0
    simp at h
  -- The first step fetches `g`'s entry block, bracketed.
  rw [hVe] at hrun0
  have hlkV := PassiveVC.bracketCfgSpec_lookup (reqs := D ++ reqs) (ens := ens) hb0
  rw [← hV] at hlkV
  have hrest : StepCFGStarE Expression (EvalCommandE π)
      (.inBlock (PassiveVC.verifyCFG q g) g.entry
        (D ++ (reqs ++ b0.cmds ++ (PassiveVC.bracketTail g ens b0).1))
        (PassiveVC.bracketTail g ens b0).2 { ρ with store := fun _ => none }) tr0 c0 := by
    cases hrun0 with
    | refl => exact absurd rfl hne
    | step _ _ _ _ _ hs hr =>
      cases hs with
      | fetch hl =>
        rw [hlkV] at hl
        cases hl
        unfold StepCFGStarE
        simpa [BlockLike.commands, BlockLike.transfer, PassiveVC.bracketBlock,
          List.append_assoc] using hr
  -- The declarations run, emitting nothing, to the entry store of some entry values.
  rcases StepCFGStarE.inBlock_append D hrest with ⟨σ', r', hd⟩ | ⟨σ₁, t₁, t₂, htr, hd, hrest2⟩
  · exact absurd (cmdsRun_inits_nil (decls_inits q.header) hd) hne
  have ht₁ : t₁ = [] := cmdsRun_inits_nil (decls_inits q.header) hd
  subst ht₁
  simp only [List.nil_append] at htr
  subst htr
  have hds : StepStmtStarE Expression (EvalCommandE π)
      (.stmts (ProcBodyVerify.paramInits q.header ++ ProcBodyVerify.oldInits q.header)
        { store := fun _ => none, factory := ρ.factory }) [] (.terminal ⟨σ₁, ρ.factory⟩) := by
    have h1 := cmdsRun_stmts hd []
    rw [show D.map Stmt.cmd = _ from PassiveVC.headerDecls_map_cmd q.header, List.append_nil] at h1
    exact ReflTransTrace.trans _ h1 (.step _ [] _ [] _ .step_stmts_nil (.refl _))
  obtain ⟨hnd, hdis⟩ := inout_olds_wf hfo
  obtain ⟨ent, hentv, hρ₁⟩ := decls_entry hfo hnd hdis hds
  have hσ₁ : σ₁ = procEntryStore q ent := congrArg Imperative.Env.store hρ₁
  subst hσ₁
  -- The wrapped CFG fetches its entry block, and runs to a configuration corresponding to the
  -- bracketed CFG's.
  let ρ1 : Imperative.Env Expression := { store := procEntryStore q ent, factory := ρ.factory }
  have hfetch : coreCFGStep π (cfgEntryConfig ρ.factory q g ent) []
      (.inBlock (wrapCFG g pres posts) (wrapEntry g) pres (.jump g.entry) ρ1) :=
    .fetch (wrapCFG_lookup_entry pres posts hlab)
  have hstart : ∃ b₁, ReflTransTrace (coreCFGStep π) (cfgEntryConfig ρ.factory q g ent) []
      b₁ ∧ Sim g (D ++ reqs) ens pres posts R
        (.inBlock (PassiveVC.verifyCFG q g) g.entry
          (reqs ++ b0.cmds ++ (PassiveVC.bracketTail g ens b0).1)
          (PassiveVC.bracketTail g ens b0).2 ρ1) b₁ := by
    by_cases hr : reqs = []
    · have hpres' : pres = [] := hpres.trans hr
      have hlk := wrapCFG_lookup_entry pres posts hlab
      rw [show ({ cmds := pres, transfer := .jump g.entry } :
          BasicBlock String Command Expression) = { cmds := [], transfer := .jump g.entry } by
        rw [hpres']] at hlk
      obtain ⟨b₁, hr1, hs⟩ := enter (π := π) (Rr := D ++ reqs) hlab hPR hW.entryReachable hb0 ρ1
      refine ⟨b₁, ReflTransTrace.trans (coreCFGStep π) (.single (.fetch hlk)) hr1, ?_⟩
      rw [show reqs ++ b0.cmds ++ (PassiveVC.bracketTail g ens b0).1 =
        b0.cmds ++ (PassiveVC.bracketTail g ens b0).1 by rw [hr, List.nil_append]]
      exact hs
    · exact ⟨_, ReflTransTrace.single hfetch, rfl,
        .inl ⟨b0, pres, rfl, hb0, by rwa [hpres], by rw [hpres], rfl, rfl⟩⟩
  obtain ⟨b₁, hr1, hs1⟩ := hstart
  obtain ⟨b', e', hrW, hTr⟩ := sim_run (Rr := D ++ reqs) hlab hPR hent hW.blocksExist hRcl
    hW.entryReachable hrest2 hs1
  have hrunW : StepCFGStarE Expression (EvalCommandE π) (cfgEntryConfig ρ.factory q g ent) e'
      b' := by
    have h := ReflTransTrace.trans _ hr1 hrW
    rw [List.nil_append] at h
    exact h
  refine ⟨ent, e', b', e0, hentv, fun ev hev => ?_, hrunW, claimK_of_insTrue hk0 hTr⟩
  exact StepCFGStarE.events_factory
    (fac := fun ev : Imperative.Event Expression => ev.condition.factory)
    (fun h => EvalCmdExtE.events_factory h) hrunW ev hev

end -- public section

end Core.SymExec
