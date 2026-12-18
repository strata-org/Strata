/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Transform.CFGLoopElimCorrect
import Strata.Languages.Core
import Strata.Languages.Core.StatementSemanticsProps
import Strata.Languages.Core.FactoryOpsEvalProps.IntEvalProps
import Strata.DL.Imperative.Logic.TraceInterpProps
import StrataDDM.Integration.Lean.HashCommands
import StrataTest.Languages.Core.Tests.Logic.HoareUtils

/-! # A Hoare triple carried back through CFG loop elimination

`procedure P(x : int)` is a CFG with a loop at `loop`, whose header carries the invariant
`int.ge(x, 0)`, and a final `assert [post]: int.ge(x, 0)`.  `cutLoops` replaces the back edge
from `body` by a block asserting the invariant and assuming `false`, and the entry edge by a
pre-header that asserts the invariant, havocs `y` and assumes it, so the cut body `g'` is
acyclic.  The test runs the Core pass `cfgLoopElim` on the program and takes `g'` from its
output.

`cut_triple` proves the triple of `g'` from entries over `Core.Factory` where `x` is a
non-negative integer: no command of `g'` writes `x`, and each of its assertions is
`int.ge(x, 0)` up to source locations (`g'_ok`), so every assertion of every run holds.
`P_triple` carries it back to the body `g` with `Core.CFGLoopElim.triple_coreProgram`, from
`g`'s well-formedness (`g_wf`, each field of `WF.WFCFGProp` decided on the concrete body) and the
soundness of its computed dominators (`Imperative.CFG.DomSound`), which `P_triple` takes as a
hypothesis.

The steps that inspect the translated procedure, or the output of the pass on it, use
`native_decide`: `hproc`, `hbody`, `run_ok`, `g'_ok` and the fields of `g_wf`.  The procedure
comes from the translation, which is `partial`, so the kernel cannot reduce it.
-/

open Imperative
open StrataDDM (Program)

namespace Strata.HoareAfterCFGLoopElimTest

open Strata.HoareUtils (cstToAST testParams ge0 intOf)

/-- The program: a procedure `P` whose CFG body counts a local up to 3 in a loop with the
    invariant `int.ge(x, 0)`, and asserts it at the end. -/
private def pgm : Program :=
#strata
program Core;

procedure P(x : int)
spec {
  requires (int.ge(x, 0));
  ensures (int.ge(x, 0));
}
cfg entry {
  entry: {
    var y : int;
    y := 0;
    goto loop;
  }
  @[loopInvariant = (int.ge(x, 0))]
  loop: {
    branch (int.lt(y, 3)) goto body else goto done;
  }
  body: {
    y := int.add(y, 1);
    goto loop;
  }
  done: {
    check [post]: int.ge(x, 0);
    return;
  }
};
#end

/-- The Core program `pgm` translates to. -/
private def ast : Core.Program := cstToAST pgm

private abbrev π : String → Option Core.Procedure := ast.findProcByString?

/-- The position of `P` among the declarations of `ast`. -/
private def iP : Nat := ast.decls.findIdx fun d => match d with
  | .proc pr _ => pr.header.name.1 == "P"
  | _ => false

/-- The procedure at position `iP` of `ast`, `P`. -/
private def proc : Core.Procedure := match ast.decls[iP]? with
  | some (.proc pr _) => pr
  | _ => default

/-- The metadata of the declaration of `P`. -/
private def mdP : MetaData Core.Expression := match ast.decls[iP]? with
  | some (.proc _ md) => md
  | _ => default

/-- The CFG body of `P`. -/
private def g : Core.DetCFG := match proc.body with | .cfg c _ => c | _ => default

/-- The opacity flag of the CFG body of `P`. -/
private def opqP : Bool := match proc.body with | .cfg _ o => o | _ => false

/-- A run of the Core pass `cfgLoopElim` on `ast`. -/
private def run := Core.CFGLoopElim.cfgLoopElim ast Core.Transform.CoreTransformState.emp

/-- The program the run returns. -/
private def out : Core.Program := match run.1 with | .ok (_, p') => p' | .error _ => default

/-- The CFG body of the procedure at position `iP` of `out`, the cut body of `P`. -/
private def g' : Core.DetCFG := match out.decls[iP]? with
  | some (.proc pr _) => (match pr.body with | .cfg c _ => c | _ => default)
  | _ => default

/-- `P` is the procedure at position `iP` of `ast`. -/
private theorem hproc : ast.decls[iP]? = some (.proc proc mdP) := by
  have h : (match ast.decls[iP]? with | some (.proc _ _) => true | _ => false) = true := by
    native_decide
  unfold proc mdP
  revert h
  generalize ast.decls[iP]? = o
  rcases o with _ | d
  · simp
  · cases d <;> simp

/-- The body of `P` is the CFG `g`. -/
private theorem hbody : proc.body = .cfg g opqP := by
  have h : (match proc.body with | .cfg _ _ => true | _ => false) = true := by native_decide
  unfold g opqP
  revert h
  generalize proc.body = b
  cases b <;> simp

/-- The run of `cfgLoopElim` on `ast` succeeds with `out`. -/
private theorem run_ok : ∃ c σ', run = (.ok (c, out), σ') := by
  have h : (match run.1 with | .ok _ => true | .error _ => false) = true := by native_decide
  unfold out
  revert h
  generalize run = r
  rcases r with ⟨_ | ⟨c, p'⟩, σ'⟩
  · simp
  · exact fun _ => ⟨c, σ', rfl⟩

/-- The input `x`. -/
private def xId : Core.Expression.Ident := ⟨"x", ()⟩

/-- A command that neither writes nor declares `x`, is not a call, and asserts nothing but
    `int.ge(x, 0)` up to source locations. -/
private def okCmd (c : Core.Command) : Bool :=
  match c with
  | .cmd bc =>
    !(Core.Command.modifiedVars c).contains xId && !(Core.Command.definedVars c).contains xId &&
      match bc with
      | .assert _ e _ | .check _ e _ => decide (Core.eraseLocs e = ge0 xId)
      | _ => true
  | _ => false

/-- Every command of every block of the cut body `g'` is accepted by `okCmd`. -/
private theorem g'_ok : ∀ p ∈ g'.blocks, ∀ c ∈ p.2.cmds, okCmd c = true := by native_decide


/-! ## The invariant of the runs of the cut body -/

/-- The configuration runs the cut body `g'`, with only commands `okCmd` accepts left. -/
private def CfgOK : CFGConfig String Core.Command Core.Expression → Prop
  | .atBlock g₀ _ _ => g₀ = g'
  | .inBlock g₀ _ cs _ _ => g₀ = g' ∧ ∀ c ∈ cs, okCmd c = true
  | .terminal _ => True

/-- What holds of every configuration a run of `g'` reaches: the runtime factory is `F`, `x`
    holds the integer `k`, and the configuration runs `g'` (`CfgOK`). -/
private def Inv (F : Core.Expression.Factory) (k : Int)
    (c : CFGConfig String Core.Command Core.Expression) : Prop :=
  c.getEnv.factory = F ∧ c.getEnv.store xId = some (intOf F k) ∧ CfgOK c

/-- The assertions a command emits are its own condition, captured at the store it runs in. -/
private theorem cmd_asserts {f : Core.Expression.Factory} {σ σ' : SemanticStore Core.Expression}
    {bc : Imperative.Cmd Core.Expression} {ev : Trace Core.Expression}
    (h : Core.EvalCommandE π f σ (.cmd bc) σ' ev) :
    ∀ a, Event.assert a ∈ ev ∨ Event.check a ∈ ev →
      (bc = .assert a.label a.expr a.metadata ∨ bc = .check a.label a.expr a.metadata) ∧
        a.store = σ ∧ a.factory = f := by
  cases Imperative.evalCmdExtE_cmd_iff.mp h <;> simp

/-- `int.ge(x, 0)`, up to source locations, holds where `x` holds a non-negative integer. -/
private theorem ge0_holds {F : Core.Expression.Factory} (hF : F.factory = Core.Factory)
    {σ : SemanticStore Core.Expression} {k : Int} (hk : 0 ≤ k) (hx : σ xId = some (intOf F k))
    {a : EventArg Core.Expression} (ha : a.factory = F) (hs : a.store = σ)
    (he : Core.eraseLocs a.expr = ge0 xId) (w : (Core.Logic.DenoteBasedInterp Core.Factory).World) :
    (Core.Logic.DenoteBasedInterp Core.Factory).holds w a := by
  refine .inl ⟨ha ▸ hF, ?_⟩
  show Core.Expression.eval a.factory a.store a.expr = _
  rw [ha, hs, ← Core.Expression.eval_eraseLocs, he, HoareUtils.ge0_eval hF hx, decide_eq_true hk]
  rfl

/-- A step of `g'` keeps `Inv`, and every assertion it emits holds. -/
private theorem step_inv {F : Core.Expression.Factory} (hF : F.factory = Core.Factory) {k : Int}
    (hk : 0 ≤ k) {c c' : CFGConfig String Core.Command Core.Expression}
    {ev : Trace Core.Expression} (hinv : Inv F k c)
    (hstep : StepCFGE Core.Expression (Core.EvalCommandE π) c ev c') :
    Inv F k c' ∧ ∀ a, Event.assert a ∈ ev ∨ Event.check a ∈ ev → ∀ w,
      (Core.Logic.DenoteBasedInterp Core.Factory).holds w a := by
  obtain ⟨hf, hx, hok⟩ := hinv
  cases hstep with
  | fetch hl =>
    subst hok
    exact ⟨⟨hf, hx, rfl, fun c hc => g'_ok _ (List.mem_of_lookup_eq_some hl) c hc⟩,
      fun _ h => nomatch h⟩
  | @step_cmd _ _ cmd _ _ _ _ σ' _ hcmd =>
    obtain ⟨rfl, hcs⟩ := hok
    have hc := hcs cmd List.mem_cons_self
    obtain ⟨bc, rfl⟩ : ∃ bc, cmd = .cmd bc := by
      cases cmd with
      | cmd bc => exact ⟨bc, rfl⟩
      | _ => simp [okCmd] at hc
    simp only [okCmd, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hc
    obtain ⟨⟨hm, hd⟩, ha⟩ := hc
    have hx' : σ' xId = some (intOf F k) := (Core.evalCommandE_frame hcmd hm hd).trans hx
    refine ⟨⟨hf, hx', rfl, fun c hc => hcs c (List.mem_cons_of_mem _ hc)⟩, fun a hae w => ?_⟩
    obtain ⟨hbc, hs, hfa⟩ := cmd_asserts hcmd a hae
    rcases hbc with rfl | rfl <;>
      exact ge0_holds hF hk hx (hfa.trans hf) hs (by simpa using ha) w
  | goto_true _ => obtain ⟨rfl, -⟩ := hok; exact ⟨⟨hf, hx, rfl⟩, fun _ h => nomatch h⟩
  | goto_false _ => obtain ⟨rfl, -⟩ := hok; exact ⟨⟨hf, hx, rfl⟩, fun _ h => nomatch h⟩
  | nondet_true | nondet_false =>
    obtain ⟨rfl, -⟩ := hok; exact ⟨⟨hf, hx, rfl⟩, fun _ h => nomatch h⟩
  | finish => exact ⟨⟨hf, hx, trivial⟩, fun _ h => nomatch h⟩

/-- A run of `g'` keeps `Inv`, and every assertion it emits holds. -/
private theorem run_inv {F : Core.Expression.Factory} (hF : F.factory = Core.Factory) {k : Int}
    (hk : 0 ≤ k) {c c' : CFGConfig String Core.Command Core.Expression}
    {tr : Trace Core.Expression} (hinv : Inv F k c)
    (hrun : ReflTransTrace (StepCFGE Core.Expression (Core.EvalCommandE π)) c tr c') :
    Inv F k c' ∧ ∀ a, Event.assert a ∈ tr ∨ Event.check a ∈ tr → ∀ w,
      (Core.Logic.DenoteBasedInterp Core.Factory).holds w a := by
  induction hrun with
  | refl => exact ⟨hinv, fun _ h => by simp at h⟩
  | step _ _ _ _ _ hstep _ ih =>
    obtain ⟨h1, ha1⟩ := step_inv hF hk hinv hstep
    obtain ⟨h2, ha2⟩ := ih h1
    exact ⟨h2, fun a ha => by
      simp only [List.mem_append] at ha
      rcases ha with (ha | ha) | (ha | ha)
      · exact ha1 a (.inl ha)
      · exact ha2 a (.inl ha)
      · exact ha1 a (.inr ha)
      · exact ha2 a (.inr ha)⟩

/-- A trace whose assertions all hold in `w` has its assertions hold there, each after its
    assumptions. -/
private theorem holdsIn_of_asserts {I : ConditionInterp Core.Expression} {w : I.World} :
    ∀ {tr : Trace Core.Expression}, (∀ a, Event.assert a ∈ tr ∨ Event.check a ∈ tr →
      I.holds w a) → Trace.AssertionsHoldIn Core.Expression I w tr
  | [], _ => trivial
  | .assume _ :: rest, h => fun _ =>
    holdsIn_of_asserts (tr := rest) fun a ha =>
      h a (ha.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))
  | .assert _ :: rest, h => ⟨h _ (.inl List.mem_cons_self),
    holdsIn_of_asserts (tr := rest) fun a ha =>
      h a (ha.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))⟩
  | .check _ :: rest, h => ⟨h _ (.inr List.mem_cons_self),
    holdsIn_of_asserts (tr := rest) fun a ha =>
      h a (ha.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))⟩
  | .cover _ :: rest, h =>
    holdsIn_of_asserts (tr := rest) fun a ha =>
      h a (ha.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))

/-! ## The triple -/

/-- The environments over `Core.Factory` where `x` holds a non-negative integer: the entries
    the triple of the cut body admits, and the environments its completed runs end in. -/
private def Pre (ρ : Env Core.Expression) : Prop :=
  ρ.factory.factory = Core.Factory ∧ ∃ k, 0 ≤ k ∧ ρ.store xId = some (intOf ρ.factory k)

/-- Every assertion of every run of the cut body `g'` from an entry satisfying `Pre` is valid,
    and every completed run ends satisfying `Pre`. -/
private theorem cut_triple :
    Core.Logic.Hoare.TripleUnstructured π testParams Pre g' Pre Core.Factory := by
  intro ρ₀ ⟨hF, k, hk, hx⟩ _
  have hinv := fun {cfg tr} (hrun : ReflTransTrace (StepCFGE Core.Expression
      (Core.EvalCommandE π)) (.atBlock g' g'.entry ρ₀) tr cfg) =>
    run_inv hF hk (c := .atBlock g' g'.entry ρ₀) ⟨rfl, hx, rfl⟩ hrun
  refine ⟨fun cfg tr hrun => (Trace.AssertionsValid_iff_assertionsHoldIn _ tr).2 fun w =>
    holdsIn_of_asserts fun a h => (hinv hrun).2 a h w, fun ρ' tr hterm _ => ?_⟩
  obtain ⟨⟨hf', hx', -⟩, -⟩ := hinv (hterm.elim id fun ⟨_, h⟩ => h)
  exact ⟨(congrArg (·.factory) hf').trans hF, k, hk, hf' ▸ hx'⟩

/-- The body `g` satisfies the well-formedness the CFG type checker establishes, each field
    decided on the concrete body. -/
private theorem g_wf : Core.WF.WFCFGProp ast proc g where
  uniqueLabels := by native_decide
  entryExists := by native_decide
  targetsInRange := fun l b h =>
    (by native_decide : ∀ p ∈ g.blocks, ∀ t ∈ p.2.transfer.targets, t ∈ g.labels) (l, b) h
  blockInitsNodup := fun l b h =>
    (by native_decide : ∀ p ∈ g.blocks, (Core.WF.blockInitVars p.2).Nodup) (l, b) h
  domScoped := fun B Bblk h hr x hx hi => by
    obtain ⟨⟨D, Dblk⟩, hq, h1, h2⟩ := (by native_decide : ∀ p ∈ g.blocks,
      g.isReachable p.1 = true → ∀ x ∈ Core.WF.blockReadVars p.2 ++ Core.WF.blockSetTargets p.2,
        x ∈ Core.WF.cfgInitVars g → ∃ q ∈ g.blocks, x ∈ Core.WF.blockInitVars q.2 ∧
          CFG.Dom.dominates g.computeDominators q.1 p.1 = true) (B, Bblk) h hr x hx hi
    exact ⟨D, Dblk, hq, h1, h2⟩
  initsIncomparable := fun D1 D2 B1 B2 h1 h2 r1 r2 hne x hx1 hx2 =>
    (by native_decide : ∀ p ∈ g.blocks, ∀ q ∈ g.blocks, g.isReachable p.1 = true →
      g.isReachable q.1 = true → p.1 ≠ q.1 → ∀ x ∈ Core.WF.blockInitVars p.2,
        x ∈ Core.WF.blockInitVars q.2 →
          CFG.Dom.dominates g.computeDominators p.1 q.1 = false ∧
          CFG.Dom.dominates g.computeDominators q.1 p.1 = false)
      (D1, B1) h1 (D2, B2) h2 r1 r2 hne x hx1 hx2
  noLoopInits := fun l b h hr hne =>
    (by native_decide : ∀ p ∈ g.blocks, g.isReachable p.1 = true →
      Core.WF.blockInitVars p.2 ≠ [] →
        (CFG.cycleLabelsWith g.succMap g.labels).contains p.1 = false)
      (l, b) h hr hne

/-- **The assertions of the loop are valid, by its cut form.**  Given that the computed
    dominators of `P`'s body `g` are sound, every assertion of every run of `g` from an entry
    over `Core.Factory` where `x` is a non-negative integer is valid: the triple of the body `g'`
    that the run of `cfgLoopElim` on `ast` leaves in its place (`cut_triple`) carries back
    through `Core.CFGLoopElim.triple_coreProgram`. -/
private theorem P_triple (hdom : Imperative.CFG.DomSound g) :
    Core.Logic.Hoare.TripleUnstructured π testParams Pre g Pre Core.Factory := by
  obtain ⟨c, σ', hrun⟩ := run_ok
  obtain ⟨g'', hd, htriple⟩ := Core.CFGLoopElim.triple_coreProgram π testParams hrun hproc hbody
  obtain rfl : g' = g'' := by simp [g', hd]
  exact htriple g_wf hdom (fun _ h => h.1) cut_triple

/-- **`P` meets its contract**, given that the computed dominators of its body `g` are sound:
    from an entry satisfying `requires int.ge(x, 0)`, every assertion of every run of `g` is
    valid and every completed run ends satisfying `ensures int.ge(x, 0)`
    (`Core.Logic.Hoare.Procedure.contractTriple`), by `P_triple`. -/
theorem P_contract (hdom : Imperative.CFG.DomSound g) :
    Core.Logic.Hoare.Procedure.contractTriple ast testParams "P" := by
  have hfac : ast.factoryBeforeProcedure "P" = Core.Factory :=
    Core.Program.factoryBeforeProcedure_eq_core_of_noFunctions (by native_decide)
  refine ⟨proc, by native_decide, Core.Procedure.forall_instance_of_typeArgs_nil
    (by native_decide) ⟨by native_decide, ?_⟩⟩
  rw [hbody, hfac]
  rintro ρE ρ ⟨⟨hpre, -⟩, rfl⟩ hinit
  obtain ⟨k, hx, hk⟩ := HoareUtils.nonneg_of_pre hpre hinit.storeWellDefined
    (x := xId) (by native_decide) (by native_decide) (by native_decide)
  refine (P_triple hdom ρ ⟨hpre.2.1, k, hk, hx⟩ hinit).imp id fun h ρ' tr hrun hr => ?_
  obtain ⟨hf', k', hk', hx'⟩ := h ρ' tr hrun hr
  refine HoareUtils.post_ge0 (x := xId) (by native_decide) hf' (k := k') ?_ hk'
  simp [Imperative.projectStore, hx, hx']

end Strata.HoareAfterCFGLoopElimTest

