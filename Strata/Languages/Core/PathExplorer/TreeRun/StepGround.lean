/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.TreeRun.MergeNames
import all Strata.Languages.Core.PathExplorer.TreeRun.MergeNames
import all Strata.Languages.Core.PathExplorer.TreeRun.Names
import all Strata.Languages.Core.PathExplorer.TreeRun.Structured
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.SymExec
import all Strata.Languages.Core.SymExecProps
import all Strata.DL.Imperative.InterpreterConfig
import all Strata.DL.Imperative.Interpreter
import all Strata.DL.Imperative.Stmt
import all Strata.DL.Lambda.Denote.Assumptions

/-! # Steps keep a path's choices and grounded path condition

A step of a structured body (`structuredShape`) keeps the two per-path facts a merge needs
beyond `PathIn` (`ChoicesFrom`, `PcGround`): every symbol a path drew is of an index from the
start's counter on, and every condition of its path condition has ground annotations and
operators consistent with the factory (`structured_step_choicesFrom_pcGround`). A step draws its
symbols at the counter, which starts at the seed; the conditions it adds are a guard or an
assumed condition, evaluated on a store whose terms are ground and consistent (`EnvIn`), from a
text with ground annotations and consistent operators (`stmtOKA`), over the path's named values
(`Memo.rewrite`), whose symbols are free variables, or the negation of such a guard. A step runs
no call: `symStepCmd` stops a path at a call.

The proof is a triple over `ForkM` (`ForkM.Triple`) whose invariant is these two facts, the
counter from the start's on, and what the rewrite over the named values needs (`MemoSound`, and
each definition's symbol a free variable).
-/

namespace Core.SymExec

open Imperative Lambda

section StepGround

variable {c : ExploreCfg} {F : Lambda.Factory CoreLParams} {n0 : Nat}

/-! ## Terms -/

/-- An application has consistent operators exactly when its function and argument do. -/
private theorem ops_app {md} {f a : Expression.Expr} :
    OpsConsistent F (.app md f a : Expression.Expr) ↔ OpsConsistent F f ∧ OpsConsistent F a :=
  Iff.rfl

/-- An `if` has consistent operators exactly when its parts do. -/
private theorem ops_ite {md} {g t e : Expression.Expr} :
    OpsConsistent F (.ite md g t e : Expression.Expr) ↔
      OpsConsistent F g ∧ OpsConsistent F t ∧ OpsConsistent F e :=
  Iff.rfl

/-- An equality has consistent operators exactly when its sides do. -/
private theorem ops_eq {md} {x y : Expression.Expr} :
    OpsConsistent F (.eq md x y : Expression.Expr) ↔ OpsConsistent F x ∧ OpsConsistent F y :=
  Iff.rfl

/-- Replacing subterms by symbols of definitions (`Replaced`), each a free variable, keeps
    ground annotations and consistent operators. -/
private theorem Replaced.ground {defs : List Def}
    (hd : ∀ d ∈ defs, ∃ m x ty, d.sym = .read m x (some ty)) :
    ∀ {e e' : Expression.Expr}, Replaced defs e e' → e.AnnGround ∧ OpsConsistent F e →
      e'.AnnGround ∧ OpsConsistent F e'
  | _, _, .refl _, h => h
  | _, _, .sym _ ⟨_, _, hmem, _⟩, _ => by
    obtain ⟨m, y, s, hs⟩ := hd _ hmem
    simp only at hs
    rw [hs]
    exact ⟨trivial, by unfold OpsConsistent; trivial⟩
  | _, _, .app hf ha, h =>
    have h1 := Replaced.ground hd hf ⟨h.1.1, (ops_app.1 h.2).1⟩
    have h2 := Replaced.ground hd ha ⟨h.1.2, (ops_app.1 h.2).2⟩
    ⟨⟨h1.1, h2.1⟩, ops_app.2 ⟨h1.2, h2.2⟩⟩
  | _, _, .ite hc ht hf, h =>
    have h1 := Replaced.ground hd hc ⟨h.1.1, (ops_ite.1 h.2).1⟩
    have h2 := Replaced.ground hd ht ⟨h.1.2.1, (ops_ite.1 h.2).2.1⟩
    have h3 := Replaced.ground hd hf ⟨h.1.2.2, (ops_ite.1 h.2).2.2⟩
    ⟨⟨h1.1, h2.1, h3.1⟩, ops_ite.2 ⟨h1.2, h2.2, h3.2⟩⟩
  | _, _, .eq hx hy, h =>
    have h1 := Replaced.ground hd hx ⟨h.1.1, (ops_eq.1 h.2).1⟩
    have h2 := Replaced.ground hd hy ⟨h.1.2, (ops_eq.1 h.2).2⟩
    ⟨⟨h1.1, h2.1⟩, ops_eq.2 ⟨h1.2, h2.2⟩⟩

/-- `false` has ground annotations and is consistent with every factory. -/
private theorem false_ground (F : Lambda.Factory CoreLParams) :
    (Core.false : Expression.Expr).AnnGround ∧ OpsConsistent F Core.false :=
  ⟨trivial, OpsConsistent.const (by simp [LConst.ctorsIn])⟩

/-- The negation of a term with ground annotations and consistent operators has them. -/
private theorem negate_ground {g : Expression.Expr} (h : g.AnnGround ∧ OpsConsistent F g) :
    (negate g).AnnGround ∧ OpsConsistent F (negate g) :=
  ite_ground h (false_ground F) (true_ground F)

/-! ## The invariant -/

/-- The memo records only the path's definitions, each definition's symbol is a free variable,
    the drawn symbols are of indices from `n0` on, the counter is at least `n0`, and the path
    condition is `PcGround`. -/
private def GInv (pre : String) (F : Lambda.Factory CoreLParams) (n0 : Nat) (st : PathState) :
    Prop :=
  MemoSound st.memo st.defs ∧ (∀ d ∈ st.defs, ∃ m x ty, d.sym = .read m x (some ty)) ∧
    ChoicesFrom pre n0 st.choices ∧ n0 ≤ st.next ∧ PcGround F st.pc

/-- A triple over `ForkM` with `GInv` as the invariant and no relation. -/
private abbrev GroundKeep {α : Type} (c : ExploreCfg) (F : Lambda.Factory CoreLParams) (n0 : Nat)
    (P : PathState → Prop) (x : ForkM α) (Q : α → PathState → Prop) : Prop :=
  ForkM.Triple c (GInv c.pre F n0) (fun _ _ => True) P x Q

/-- `x` keeps `GInv`. -/
private abbrev GroundKeepT {α : Type} (c : ExploreCfg) (F : Lambda.Factory CoreLParams) (n0 : Nat)
    (x : ForkM α) : Prop :=
  GroundKeep c F n0 (fun _ => True) x (fun _ _ => True)

/-- Adding a condition with ground annotations and consistent operators, over the path's named
    values, in front of the path condition keeps `GInv`. -/
private theorem GInv.addPc {st : PathState} (hi : GInv c.pre F n0 st) (l : String)
    {e : Expression.Expr} (md : MetaData Expression)
    (he : e.AnnGround ∧ OpsConsistent F e) :
    GInv c.pre F n0 { st with pc := (l, st.memo.rewrite e, md) :: st.pc } := by
  refine ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, fun p hp => ?_⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact Replaced.ground hi.2.1 (Memo.rewrite_replaced hi.1 e) he
  · exact hi.2.2.2.2 p hp

/-! ## The effects -/

/-- `choose` keeps `GInv`. -/
private theorem gk_choose (name : String) (F' : Lambda.Factory CoreLParams)
    (σ : RStore Expression) (ty : Expression.Ty) :
    GroundKeepT c F n0
      (@InterpEffects.choose Expression (symLang c) ForkM (forkEffects c name) F' σ ty) :=
  ForkM.Triple.choose _ _ _ _ fun st _ hi mty _ => by
    refine ⟨⟨hi.1, hi.2.1, fun e ch hc hce => ?_, Nat.le_succ_of_le hi.2.2.2.1, hi.2.2.2.2⟩,
      trivial, trivial⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · cases hce
      exact ⟨st.next, mty, name, rfl, hi.2.2.2.1⟩
    · exact hi.2.2.1 e ch hc hce

/-- `evalCond` of a condition evaluated on a store whose terms are ground and consistent, under
    a factory meeting `ExplorerFactoryOK`, of an `exprOKA` condition, gives a term with ground
    annotations and consistent operators. -/
private theorem gk_evalCond (arg : REventArg Expression (Lambda.Factory CoreLParams))
    (harg : StoreValsGround F arg.store ∧ exprOKA c.pre F arg.expr = true ∧
      ExplorerFactoryOK F ∧ arg.factory = F) :
    GroundKeep c F n0 (fun _ => True) (evalCond arg)
      (fun v _ => v.AnnGround ∧ OpsConsistent F v) := by
  obtain ⟨hσ, he, hF, hfac⟩ := harg
  refine ForkM.Triple.evalCond _ fun _ _ _ v hv => ?_
  rw [hfac] at hv
  have hg := exprOKA_vals he
  exact symEval_vals hF hσ hg.1 hg.2 hv

/-- `assumeCond` of a condition with ground annotations and consistent operators keeps
    `GInv`. -/
private theorem gk_assumeCond (l : String) (v : Expression.Expr) (md : MetaData Expression)
    (hv : v.AnnGround ∧ OpsConsistent F v) :
    GroundKeep c F n0 (fun _ => True) (assumeCond l v md) (fun _ _ => True) :=
  ForkM.Triple.assumeCond _ _ _ (fun _ _ _ => trivial) fun _ _ hi =>
    ⟨hi.addPc l md hv, trivial, trivial⟩

/-- `record` keeps `GInv`. -/
private theorem gk_record (k : OblKind) (arg : REventArg Expression (Lambda.Factory CoreLParams))
    (v : Expression.Expr) : GroundKeep c F n0 (fun _ => True) (record k arg v) (fun _ _ => True) :=
  ForkM.Triple.record _ _ _ fun _ _ hi _ _ _ _ _ => ⟨hi, trivial, trivial⟩

/-- `emit` of an event whose condition is `exprOKA`, evaluated on a store whose terms are
    ground and consistent under a factory meeting `ExplorerFactoryOK`, keeps `GInv`. -/
private theorem gk_emit (name : String) (ev : @IEvent Expression (symLang c))
    (harg : StoreValsGround F (evArg ev).store ∧ exprOKA c.pre F (evArg ev).expr = true ∧
      ExplorerFactoryOK F ∧ (evArg ev).factory = F) :
    GroundKeepT c F n0
      (@InterpEffects.emit Expression (symLang c) ForkM (forkEffects c name) ev) := by
  cases ev with
  | assume arg =>
    exact (gk_evalCond arg harg).bindV fun v hv => gk_assumeCond _ v _ hv
  | assert arg | check arg => exact (gk_evalCond arg harg).bindV fun v _ => gk_record _ arg v
  | cover arg => exact (gk_evalCond arg harg).bindV fun v _ => gk_record _ arg v

/-- `branch` on a guard with ground annotations and consistent operators keeps `GInv`. -/
private theorem gk_branch (F' : Lambda.Factory CoreLParams) (σ : RStore Expression)
    (g : Expression.Expr) (hg : g.AnnGround ∧ OpsConsistent F g) :
    GroundKeep c F n0 (fun _ => True)
      (@InterpEffects.branch Expression (symLang c) ForkM (forkEffects c) _ F' σ g)
      (fun _ _ => True) :=
  ForkM.Triple.branch _ _ _ (fun _ _ _ _ => trivial) fun st _ hi l e _ he => by
    refine ⟨⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, fun p hp => ?_⟩, trivial, trivial⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · have hr := Replaced.ground hi.2.1 (Memo.rewrite_replaced hi.1 g) hg
      rcases he with rfl | rfl
      · exact hr
      · exact negate_ground hr
    · exact hi.2.2.2.2 p hp

/-- `nameValue` keeps `GInv`. -/
private theorem gk_nameValue (x : CoreIdent) (v : Expression.Expr) :
    GroundKeepT c F n0 (nameValue x v) :=
  ForkM.Triple.nameValue x v (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    fun st ty _ hi _ _ => by
      refine ⟨⟨(hi.1.mono fun d hd => List.mem_cons_of_mem _ hd).insert
        ⟨_, List.mem_cons_self⟩, fun d hd => ?_, hi.2.2.1, Nat.le_succ_of_le hi.2.2.2.1,
        hi.2.2.2.2⟩, trivial, trivial⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨_, _, _, rfl⟩
      · exact hi.2.1 d hd

/-! ## Commands and statements -/

/-- One base command, from an `EnvIn` environment, of a `cmdOKA` command, keeps `GInv`. -/
private theorem gk_stepBase {n : NameSet} (fuel : Nat) (env : @IEnv Expression (symLang c))
    (base : Imperative.Cmd Expression) (hb : cmdOKA c.pre F (.cmd base) = true)
    (hn : EnvIn c F n env) : GroundKeepT c F n0 (stepBase c fuel env base) := by
  letI := symLang c
  letI := forkEffects c (havocName base)
  have hstore :
      GroundKeepT c F n0 (stepBaseCmdStore (m := ForkM) fuel env.factory env.store base) := by
    refine ForkM.Triple.stepBaseCmdStore fuel env.factory env.store base
      (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => gk_choose _ _ _ _)
      (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => gk_choose _ _ _ _) ?_
    rintro k l e md rfl
    refine ⟨fun ev hev => gk_emit _ ev ?_, fun _ _ => trivial⟩
    cases k <;> simp only [cmdOKA] at hb <;>
      simp only [Cmd.rEmittedEvents, List.mem_cons, List.not_mem_nil, or_false] at hev <;>
      rcases hev with rfl | rfl <;> exact ⟨hn.2.2.2.2, hn.2.2.2.1 ▸ hb, hn.2.1, hn.2.2.2.1⟩
  unfold stepBase
  refine ForkM.Triple.bind hstore fun σ' => ?_
  dsimp only
  split
  · split
    · exact ForkM.Triple.bind (gk_nameValue _ _) fun _ => ForkM.Triple.pure _ fun _ _ => trivial
    · exact ForkM.Triple.pure _ fun _ _ => trivial
  · exact ForkM.Triple.pure _ fun _ _ => trivial

/-- A command step of `symStepCmd`, from an `EnvIn` environment, of a `cmdOKA` command, keeps
    `GInv`. -/
private theorem gk_symStepCmd {n : NameSet} (fuel : Nat) (env : @IEnv Expression (symLang c))
    (cmd : Command) (hc : cmdOKA c.pre F cmd = true) (hn : EnvIn c F n env) :
    GroundKeepT c F n0 (symStepCmd c fuel env cmd) := by
  letI := symLang c
  cases cmd with
  | call _ _ _ => exact ForkM.Triple.throw _
  | cmd base =>
    show GroundKeepT c F n0 (stepBase c fuel env base >>= fun store => pure _)
    exact ForkM.Triple.bind (gk_stepBase fuel env base hc hn) fun _ =>
      ForkM.Triple.pure _ fun _ _ => trivial

/-- Resolving a `guardOKA` guard on an `EnvIn` environment keeps `GInv`. -/
private theorem gk_resolveGuard {n : NameSet} (fuel : Nat) (env : @IEnv Expression (symLang c))
    (g : ExprOrNondet Expression) (hg : guardOKA c.pre F g = true) (hn : EnvIn c F n env) :
    GroundKeepT c F n0
      (@resolveGuard Expression ForkM _ _ (symLang c) _ (forkEffects c) _ _ fuel env g) := by
  cases g with
  | det e =>
    simp only [guardOKA] at hg
    unfold resolveGuard
    dsimp only [InterpMeter.evalE_unmetered]
    split
    · rename_i v hv
      split
      · exact ForkM.Triple.pure _ fun _ _ => trivial
      · exact ForkM.Triple.pure _ fun _ _ => trivial
      · exact gk_branch _ _ _ (symEval_ok hn hg hv).2
    · exact ForkM.Triple.throw _
  | nondet =>
    unfold resolveGuard
    dsimp only
    refine ForkM.Triple.bind (gk_choose _ _ _ _) fun v => ?_
    split
    · exact ForkM.Triple.pure _ fun _ _ => trivial
    · exact ForkM.Triple.pure _ fun _ _ => trivial
    · exact ForkM.Triple.throw _

/-- One `stepInterp` step from a `CfgIn` configuration keeps `GInv`. -/
private theorem gk_stepInterp {n : NameSet} (fuel : Nat) :
    ∀ k : StmtConfig c, CfgIn c F n k →
      GroundKeepT c F n0 (@stepInterp Expression Command ForkM _ _ _ (symLang c) _ _
        (forkEffects c) _ _ (symStepCmd c) fuel k) := by
  intro k
  induction k with
  | stmt stmt env =>
    intro hk
    cases stmt with
    | cmd cmd =>
      have ht := hk.1
      rw [Stmt.allSubstmts_cmd] at ht
      exact gk_symStepCmd fuel env cmd ht hk.2
    | block l body md => exact ForkM.Triple.pure _ fun _ _ => trivial
    | ite g t e md =>
      have ht := hk.1
      rw [Stmt.allSubstmts_ite, Bool.and_eq_true, Bool.and_eq_true] at ht
      exact ForkM.Triple.bind (gk_resolveGuard fuel env g ht.1 hk.2) fun _ =>
        ForkM.Triple.pure _ fun _ _ => trivial
    | loop g m i body md =>
      have ht := hk.1
      rw [Stmt.allSubstmts_loop, Bool.and_eq_true] at ht
      exact ForkM.Triple.bind (gk_resolveGuard fuel env g ht.1 hk.2) fun _ =>
        ForkM.Triple.pure _ fun _ _ => trivial
    | exit l md => exact ForkM.Triple.pure _ fun _ _ => trivial
  | stmts ss env =>
    intro _
    match ss with
    | [] => exact ForkM.Triple.pure _ fun _ _ => trivial
    | [s] => exact ForkM.Triple.pure _ fun _ _ => trivial
    | s :: s' :: rest => exact ForkM.Triple.pure _ fun _ _ => trivial
  | terminal => intro _; exact ForkM.Triple.pure _ fun _ _ => trivial
  | exiting => intro _; exact ForkM.Triple.pure _ fun _ _ => trivial
  | seq inner rest ih =>
    intro hk
    cases inner with
    | terminal env => exact ForkM.Triple.pure _ fun _ _ => trivial
    | exiting l env => exact ForkM.Triple.pure _ fun _ _ => trivial
    | _ =>
      exact ForkM.Triple.bind (ih hk.1) fun _ => ForkM.Triple.pure _ fun _ _ => trivial
  | seqs inner k ih =>
    intro hk
    cases inner with
    | terminal env => cases k <;> exact ForkM.Triple.pure _ fun _ _ => trivial
    | exiting l env => cases k <;> exact ForkM.Triple.pure _ fun _ _ => trivial
    | _ =>
      refine ForkM.Triple.bind (ih hk) fun i => ?_
      cases i <;> exact ForkM.Triple.pure _ fun _ _ => trivial
  | block label frame inner ih =>
    intro hk
    cases inner with
    | terminal env => exact ForkM.Triple.pure _ fun _ _ => trivial
    | exiting l env =>
      show GroundKeepT c F n0 (if label = some l then pure _ else pure _)
      split
      · exact ForkM.Triple.pure _ fun _ _ => trivial
      · exact ForkM.Triple.pure _ fun _ _ => trivial
    | _ =>
      exact ForkM.Triple.bind (ih hk.2) fun _ => ForkM.Triple.pure _ fun _ _ => trivial

end StepGround

/-- **A structured step keeps a path's choice symbols and grounded path condition.** From a
    `PathIn` path state whose drawn symbols are of indices from `n0` on (`ChoicesFrom`) and whose
    path condition is `PcGround`, at a configuration `CfgIn` the names it knows, every outcome of
    a step from the step input at a seed from `n0` on keeps `ChoicesFrom` and `PcGround`. -/
public theorem structured_step_choicesFrom_pcGround {scfg : ExploreCfg}
    {F : Lambda.Factory CoreLParams} {B : NameSet} {n0 : Nat} (fuel : Nat) (k : StmtConfig scfg)
    (st : PathState) (seed : Nat) (hs : PathIn scfg.pre B st)
    (hk : CfgIn scfg F (PathKnown B st) k) (hseed : n0 ≤ seed)
    (hf : ChoicesFrom scfg.pre n0 st.choices) (hg : PcGround F st.pc) :
    ∀ o ∈ (structuredShape scfg).step fuel k scfg (stepInput (structuredShape scfg) k st seed),
      ChoicesFrom scfg.pre n0 o.2.choices ∧ PcGround F o.2.pc := by
  intro o ho
  have h := gk_stepInterp (n0 := n0) fuel k hk (stepInput (structuredShape scfg) k st seed)
    trivial ⟨hs.memo, hs.defFv, hf, hseed, hg⟩ o ho
  exact ⟨h.1.2.2.1, h.1.2.2.2.2⟩

end Core.SymExec
