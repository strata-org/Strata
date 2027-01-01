/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.StatementCollectExprs

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid
import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeRun
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NondetGround

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.FactoryTransportFilter
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.PropOpsBase
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.FactoryTransport
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.PrefixesRecordedDef
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.CheckedTransport
public import Strata.Languages.Core.Analysis.WPPipelineSoundness
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.StateFnsLocalFacts
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.ProcedureWiseLift
public import Strata.Transform.LoopElimProps
public import Strata.Transform.LoopElimCoreProps
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElimBlockRelU
import Strata.DL.Imperative.Logic.TraceInterpProps
import Strata.DL.Imperative.Logic.TraceRelationsProps
import Strata.Util.ListUtilsProps
import Strata.Transform.CoreTransformProps
import Strata.DL.Imperative.StmtProps
import Strata.Languages.Core.CoreGenProps
import all Strata.Languages.Core.CoreGen
import all Strata.Languages.Core.MarkerLabels
import all Strata.Transform.CoreTransform
import all Strata.DL.Imperative.Procedure
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.Procedure
import all Strata.DL.Lambda.LExpr
import Strata.Languages.Core.ProgramProps
import Strata.Languages.Core.ExpressionsProps
import all Strata.Transform.WP.WPCoreProgram
import all Strata.Languages.Core.Factory
import Strata.DL.Lambda.FactoryProps
import all Strata.Transform.Passive.CoreProgram
import all Strata.Transform.ContextualRewrite
import all Strata.Transform.Passive.CoreTyped
import all Strata.Transform.Passive.Typed
import all Strata.Transform.Passive.WellTyped
import Strata.Languages.Core.StatementProps
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.Statement
import all Strata.DL.Lambda.LExprWF
import all Strata.Languages.Core.Expressions
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.Transform.LoopElim
import all Strata.DL.Imperative.Cmd
import all Strata.Transform.SeqTotalize

/-! # The loop-elimination phase in the wp soundness proof

The obligation of the loop-elimination phase (`LoopElimSound`) has two parts: the phase
carries the specification of every entry back from its output to its input, and it takes a state
and program the invariant of the totalized segment admits (`Inv moreFns .totalized`) to ones the
invariant of the loop-free segment admits (`Inv moreFns .loopFree`). This file proves the first
part and most facts of the second; `loopElimPhase_inv` combines them.

The first part (`loopElim_routesSpecs`) follows from the lifting of procedure-wise phases
(`procedureWiseLift_holds`). A run of the phase is a run of `Core.loopElim`
(`loopElimPhase_run_taken`); it keeps the state's factory (`loopElimPhase_factory`) and the
well-formedness of the generator (`loopElimPhase_genWF`), and changes only procedure bodies
(`loopElimPhase_eraseBody`), so the runtime factory and the axioms before each procedure are the
same in its input and output. It replaces each structured body by its loops eliminated
(`loopElimPhase_decl`). The mainline trace over-approximation of that rewrite
(`Core.LoopElim.overapproximatesTraces_over_of_blockRel`) then gives the contract reflection
of each procedure (`procedureContractReflected_of_blockRel`, `loopElimPhase_procedureWise`), at
every instance of a polymorphic procedure, since eliminating loops commutes with type
substitution (`Imperative.LoopElim.BlockRel.mapStmtsTys_subst`, `instantiateTypes_of_blockRel`).

For the second part, the phase keeps each fact of the invariant that reads no procedure body,
and establishes that no loop is left (`loopElimPhase_noLoops`). The encoding of a loop with a
deterministic guard writes Boolean negation, which the state's factory has since it keeps Core's
built-ins (`boolNotInFactory_of_startFactoryKept`). Eliminating loops keeps a call-free list well
typed (`wellTyped_of_blockRel`), so the bodies of the procedures without type parameters and of
the ground instances of polymorphic ones stay typed (`loopElimPhase_bodiesTyped`,
`loopElimPhase_polyBodiesTyped`); the bodies of the instances stay def-use well formed
(`loopElimPhase_bodiesDefUse`); and the declared operators and annotations are kept
(`loopElim_propOpsDeclared`, `loopElim_procAnnotsOver`).

Key theorems: `loopElim_routesSpecs`, `loopElimPhase_procedureWise`,
`procedureContractReflected_of_blockRel`, `instantiateTypes_of_blockRel`, `wellTyped_of_blockRel`,
`loopElimPhase_decl`, `loopElimPhase_factory`, `loopElimPhase_genWF`, `loopElimPhase_noLoops`,
`loopElimPhase_bodiesTyped`, `loopElimPhase_polyBodiesTyped`, `loopElimPhase_bodiesDefUse`,
`boolNotInFactory_of_startFactoryKept`, `KeepsGF.genLoopNumAvoiding`, `KeepsGF.runProgramTyped`,
`loopElimPhase_noCalls`, `loopElimPhase_noCFGBodies`, `fullyAnnotated_not`,
`loopElimPhase_typeAnnotated`, `initTypesMono_of_blockRel`, `instantiateTypes_abstract`,
`lemmaLabels_map_eraseBody`, `loopElimPhase_declsTyped`, `loopElimPhase_funcsTyped`,
`loopElimPhase_lemmaNamesNodup`, `loopElimPhase_lemmaNamesNotProcs`, `instantiateTypes_spec`,
`loopElimPhase_contractsTyped`, `loopElimPhase_opsDeclared`,
`Expression.Typed_not`, `funcs_eraseBody`, `loopElimPhase_funcOpsDeclared`,
`funcMeasureOpsDeclared_of_eraseBody`, `loopElimPhase_measureOpsDeclared`,
`programDatatypes_eq_of_eraseBody`, `loopElimPhase_funcNamesFresh`, `modifiedVars_of_blockRel`,
`loopElimPhase_framesOK`, `loopElimPhase_postScoped`, `loopElimPhase_distinctsTyped`,
`loopElimPhase_constrSortsKept`, `loopElimPhase_programFuncsWF`, `loopElimPhase_axiomsTyVarFree`,
`instantiateTypes_of_blockRel'`, `not_cases`, `rel₂_mem`.

Key definition: `BoolNotInFactory`. -/

public section

namespace Core.Specification.Analysis.WPPipeline.LoopElim

open Core Imperative Lambda

variable {lp : String}


/-- The Boolean negation operator, annotated with its ground type `bool → bool`. -/
private theorem boolNot_opExpr_eq : (Lambda.boolNotFunc (T := CoreLParams)).opExpr =
    .op default ⟨"Bool.Not", ()⟩ (some (LMonoTy.arrow .bool .bool)) := rfl






/-- A condition captured under a factory over `F` holds, read over `F`, when it evaluates to
    `true`. -/
private theorem denoteBasedInterp_trueStutterHolds (F : Lambda.Factory CoreLParams) :
    (Core.Logic.DenoteBasedInterp F).TrueStutterHolds (fun G => G.factory = F) :=
  fun _ hc he _ => .inl ⟨hc, he⟩

/-- A relation reflecting last assertions under `I` (`Trace.ReflectsLastAssertion`) reflects the
    validity of the last assertion of each prefix from `I` to `I`. -/
private theorem lastAssertReflected_of_reflectsLastAssertion
    {R : List (Event Expression) → List (Event Expression) → Prop}
    {I : ConditionInterp Expression} (h : Trace.ReflectsLastAssertion I R) :
    LastAssertReflected R I I := by
  intro t t' hr hv t₀ c ht w hw
  obtain ⟨pre', post, hpost, hA⟩ := h t₀ c t' (by rcases ht with rfl | rfl <;> simp [hr])
  exact (Trace.AssertionsValid_iff_occurrences I).1 hv pre' c post hpost w (hA w hw)

/-- The prefix relation of loop elimination over `F` reflects the validity of the last assertion
    of each prefix under the reading of conditions over `F`. -/
private theorem loopElim_lastAssertReflected (F : Lambda.Factory CoreLParams) :
    LastAssertReflected
      (Trace.HasExtraEvents
        (Trace.PreservesLastEvent (RComp Trace.MayDropEvents
          (Trace.InsertsTrueAssumes (fun G : Expression.Factory => G.factory = F))))
        (Trace.InsertsTrueAssumes (fun G : Expression.Factory => G.factory = F) []))
      (Core.Logic.DenoteBasedInterp F) (Core.Logic.DenoteBasedInterp F) :=
  lastAssertReflected_of_reflectsLastAssertion
    (Trace.PreservesLastEvent.reflectsLastAssertion fun h hw =>
      Trace.mayDropEvents_insertsTrueAssumes_assumptionsHold (denoteBasedInterp_trueStutterHolds F)
        h hw)

/-- The run relation of loop elimination over `F` keeps reachability under the reading of
    conditions over `F`. -/
private theorem loopElim_reachable (F : Lambda.Factory CoreLParams) {t t' : List (Event Expression)}
    (h : RComp Trace.MayDropEvents
      (Trace.InsertsTrueAssumes (fun G : Expression.Factory => G.factory = F)) t t')
    (hr : Trace.Reachable Expression (Core.Logic.DenoteBasedInterp F) t) :
    Trace.Reachable Expression (Core.Logic.DenoteBasedInterp F) t' :=
  have ⟨w, hw⟩ := hr
  ⟨w, Trace.mayDropEvents_insertsTrueAssumes_assumptionsHold (denoteBasedInterp_trueStutterHolds F)
    h hw⟩

/-! ## The run of the phase -/

/-- A run of `withClaimedPrefixes` is a run of its transformation from a state with the
    generator and the factory of the first, whose output has the declarations of the run's
    output. -/
private theorem withClaimedPrefixes_run_gf {pass : String} {pfxs : List String} {p : Program}
    {t : Bool → Transform.CoreTransformM (Bool × Program)}
    {recorded : Bool → Program → List String} {s s' : Transform.CoreTransformState}
    {changed : Bool} {out : Program}
    (h : (Transform.withClaimedPrefixes pass pfxs p t recorded).run s =
      (.ok (changed, out), s')) :
    ∃ free s₀ out₀, (t free).run s₀ = (.ok (changed, out₀), s') ∧
      s₀.genState = s.genState ∧ s₀.factory = s.factory ∧ out.decls = out₀.decls := by
  unfold Transform.withClaimedPrefixes at h
  simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, pure, ExceptT.pure,
      StateT.bind, ExceptT.bindCont, get, getThe,
      MonadStateOf.get, StateT.get, ExceptT.lift, liftM, monadLift,
      modify, modifyGet, MonadStateOf.modifyGet,
      MonadLift.monadLift, Functor.map, StateT.map] at h
  generalize Transform.claimedPrefixesCheck s.identPrefixesTrusted p pfxs = kf at h
  obtain ⟨known, free⟩ := kf
  refine ⟨free, ?_⟩
  cases free <;>
    simp only [↓reduceIte, Bool.false_eq_true, StateT.bind,
      StateT.map, StateT.modifyGet, ExceptT.bindCont, pure_bind] at h
  all_goals
    generalize hr : t _ _ = r at h
    obtain ⟨_ | ⟨c, o⟩, σ⟩ := r
    · cases h
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨_, o, hr, rfl, rfl, rfl⟩

/-- A run of the loop-elimination phase is a run of `Core.loopElim`, at some set of taken loop
    numbers, from a state with the generator and the factory of the first, whose output has the
    declarations of the phase's output. -/
theorem loopElimPhase_run_taken {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') :
    ∃ c p₀ taken s₀, Core.loopElim p taken (LoopElim.chosenPrefix p) s₀ = (.ok (c, p₀), s') ∧
      s₀.genState = s.genState ∧ s₀.factory = s.factory ∧ p'.decls = p₀.decls := by
  obtain ⟨c, h⟩ := h
  have hT : loopElimPipelinePhase.transform p = Transform.withClaimedPrefixes "loopElim"
      [] p (fun _ => do
        rejectMarkerLabels "loop elimination" loopElimAssumePrefix p
        Core.loopElim p {} (LoopElim.chosenPrefix p))
      (recorded := fun changed _ =>
        if changed then [LoopElim.chosenPrefix p, loopElimAssumePrefix] else []) := rfl
  rw [hT] at h
  obtain ⟨-, s₀, p₀, h₀, hg, hf, hd⟩ := withClaimedPrefixes_run_gf h
  refine ⟨c, p₀, {}, s₀, ?_, hg, hf, hd⟩
  revert h₀
  simp only [rejectMarkerLabels]
  split
  · nofun
  · simp [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, pure,
      ExceptT.pure, StateT.pure]

/-- A run of the loop-elimination phase changes only procedure bodies. -/
theorem loopElimPhase_eraseBody {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') :
    p.decls.map eraseBody = p'.decls.map eraseBody := by
  obtain ⟨c, p₀, _, _, h₀, -, -, hd⟩ := loopElimPhase_run_taken h
  rw [hd]
  refine (loopElim_blockRelU h₀).map_eq fun d d' hr => ?_
  cases d
  case proc proc md =>
    rcases hb : proc.body with ⟨ss, o⟩ | _ | _ <;> simp only [hb] at hr
    · obtain ⟨ss', -, rfl⟩ := hr
      rfl
    all_goals exact hr ▸ rfl
  all_goals exact hr ▸ rfl

/-! ## Runs that keep a property of the generator and the factory -/

variable {J : CoreGenState → Lambda.Factory CoreLParams → Prop}

/-- Drawing a name avoiding `taken` keeps a property of the generator that drawing a name
    keeps. -/
private theorem genAvoiding_go_keeps {K : CoreGenState → Prop} {pf : CoreIdent}
    (taken : Std.HashSet String) (hK : ∀ γ, K γ → K (CoreGenState.gen pf γ).2) :
    ∀ (fuel : Nat) (γ : CoreGenState), K γ →
      K (CoreGenState.genAvoiding.go taken pf fuel γ).2
  | 0, γ, h => hK γ h
  | fuel + 1, γ, h => by
    rw [CoreGenState.genAvoiding.go]
    simp only [bind, StateT.bind]
    split
    · exact genAvoiding_go_keeps taken hK fuel _ (hK γ h)
    · exact hK γ h

/-- Drawing a loop number apart from `taken` keeps a property that drawing a name keeps. -/
theorem KeepsGF.genLoopNumAvoiding (taken : Std.HashSet String)
    (hJ : ∀ γ F, J γ F → J (CoreGenState.gen ⟨"loop", ()⟩ γ).2 F) :
    KeepsGF J (Core.genLoopNumAvoiding taken) := fun σ _ _ h he => by
  obtain rfl := (congrArg Prod.snd he).symm
  exact genAvoiding_go_keeps (K := fun γ => J γ σ.factory) taken (fun γ => hJ γ _) _ _ h

/-- Eliminating one loop, its number apart from `taken`, keeps a property that drawing a name
    keeps. -/
private theorem KeepsGF.removeLoopTaken
    (hJ : ∀ γ F, J γ F → J (CoreGenState.gen ⟨"loop", ()⟩ γ).2 F)
    (taken : Std.HashSet String) (s : Statement) : KeepsGF J (Core.removeLoop lp taken s) := by
  unfold Core.removeLoop
  repeat (first
    | exact KeepsGF.pure _
    | exact KeepsGF.throw _
    | exact KeepsGF.genLoopNumAvoiding taken hJ
    | exact KeepsGF.incrementStat _ _
    | (refine KeepsGF.bind ?_ fun _ => ?_)
    | split)

/-- Rewriting a statement list by a step that keeps a property keeps it. -/
private theorem KeepsGF.runStmtsRecTyped
    {f : TypeSpec.TypeScopes → Statement → Transform.CoreTransformM (Option (List Statement))}
    (hf : ∀ vt s, KeepsGF J (f vt s)) (vt : TypeSpec.TypeScopes) (ss : List Statement) :
    KeepsGF J (Transform.runStmtsRecTyped f vt ss) := by
  induction vt, ss using Transform.runStmtsRecTyped.induct with
  | case1 vt =>
    rw [Transform.runStmtsRecTyped.eq_def]
    exact KeepsGF.pure _
  | case2 vt s ss' hsub htail =>
    rw [Transform.runStmtsRecTyped.eq_def]
    refine KeepsGF.bind (KeepsGF.bind (hf vt s) fun r => ?_) fun r => ?_
    · cases r
      · cases s
        all_goals simp only at hsub ⊢
        all_goals repeat (first
          | exact KeepsGF.pure _
          | (refine KeepsGF.bind hsub fun _ => ?_)
          | (refine KeepsGF.bind hsub.1 fun _ => ?_)
          | (refine KeepsGF.bind hsub.2 fun _ => ?_)
          | split)
      · exact KeepsGF.pure _
    · exact KeepsGF.bind (htail _) fun _ => KeepsGF.pure _

/-- Rewriting the commands of a graph by a step that keeps a property keeps it. -/
private theorem KeepsGF.runCFGCmdsTyped
    {f : TypeSpec.TypeScopes → Command → Transform.CoreTransformM (Option (List Command))}
    (hf : ∀ vt c, KeepsGF J (f vt c)) (vt : TypeSpec.TypeScopes) (g : DetCFG) :
    KeepsGF J (Transform.runCFGCmdsTyped f vt g) := by
  unfold Transform.runCFGCmdsTyped
  repeat (first
    | exact KeepsGF.pure _
    | (refine KeepsGF.forIn (fun _ _ => ?_) _ _)
    | (refine KeepsGF.bind (hf _ _) fun _ => ?_)
    | (refine KeepsGF.bind ?_ fun _ => ?_)
    | split)

/-- Rewriting the procedure bodies of a program by steps that keep a property keeps it. -/
theorem KeepsGF.runProgramTyped
    {f : TypeSpec.TypeScopes → Statement → Transform.CoreTransformM (Option (List Statement))}
    (hf : ∀ vt s, KeepsGF J (f vt s)) (p : Program) (tl : Option (List String))
    {cfgCmd :
      Option (TypeSpec.TypeScopes → Command → Transform.CoreTransformM (Option (List Command)))}
    (hc : ∀ h, cfgCmd = some h → ∀ vt c, KeepsGF J (h vt c))
    {cfgBody : Option (Procedure → DetCFG → Transform.CoreTransformM (Bool × DetCFG))}
    (hb : ∀ k, cfgBody = some k → ∀ q g, KeepsGF J (k q g)) :
    KeepsGF J (Transform.runProgramTyped f p tl cfgCmd cfgBody) := by
  unfold Transform.runProgramTyped
  repeat (first
    | exact KeepsGF.pure _
    | exact KeepsGF.throw _
    | exact KeepsGF.modify fun _ => ⟨rfl, rfl⟩
    | (refine KeepsGF.forIn (fun _ _ => ?_) _ _)
    | (refine KeepsGF.bind (KeepsGF.runStmtsRecTyped hf _ _) fun _ => ?_)
    | (refine KeepsGF.bind (KeepsGF.runCFGCmdsTyped (hc _ rfl) _ _) fun _ => ?_)
    | (refine KeepsGF.bind (hb _ rfl _ _) fun _ => ?_)
    | (refine KeepsGF.bind ?_ fun _ => ?_)
    | dsimp only
    | split)

/-- Loop elimination (`Core.loopElim`), at any set of taken loop numbers, keeps every property of
    the generator state and factory that drawing a loop name keeps. -/
private theorem KeepsGF.loopElimTaken (hJ : ∀ γ F, J γ F → J (CoreGenState.gen ⟨"loop", ()⟩ γ).2 F)
    (p : Program) (taken : Std.HashSet String) : KeepsGF J (Core.loopElim p taken lp) := by
  unfold Core.loopElim Transform.runProgramUntil Transform.runProgramUntilTyped
  dsimp only
  repeat (first
    | exact KeepsGF.pure _
    | exact KeepsGF.modify fun _ => ⟨rfl, rfl⟩
    | (refine KeepsGF.forIn (fun _ _ => ?_) _ _)
    | (refine KeepsGF.bind (KeepsGF.runProgramTyped
        (fun _ => KeepsGF.removeLoopTaken hJ taken) _ _ ?_ ?_) fun _ => ?_)
    | split
    | (refine KeepsGF.bind ?_ fun _ => ?_)
    | dsimp only
    | (intro _ h; cases h; exact fun _ _ => KeepsGF.pure _))
  all_goals first
    | exact KeepsGF.pure _
    | (split <;> split <;> exact KeepsGF.pure _)
    | (intro _ h; cases h; done)

/-- A run of the loop-elimination phase keeps the state's factory. -/
theorem loopElimPhase_factory {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') : s'.factory = s.factory :=
  have ⟨_, _, t, s₀, h₀, _, hf, _⟩ := loopElimPhase_run_taken h
  KeepsGF.loopElimTaken (J := fun _ F => F = s.factory) (fun _ _ h => h) p t s₀ _ s' hf h₀

/-- A run of the loop-elimination phase from a well-formed generator state ends in one. -/
theorem loopElimPhase_genWF {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hs : s.genState.WF) : s'.genState.WF :=
  have ⟨_, _, t, s₀, h₀, hg, _, _⟩ := loopElimPhase_run_taken h
  KeepsGF.loopElimTaken (J := fun γ _ => γ.WF)
    (fun γ _ h => (CoreGenState.WFMono γ _ _ _ rfl h).1) p t s₀ _ s' (hg ▸ hs) h₀

/-! ## Statement facts loop elimination keeps or establishes -/

/-- The conditions under which a property `Q` of each nested statement holds of a list with its
    loops eliminated, when the property `Q'` holds of each nested statement of the source: `Q'`
    gives `Q` at a command, `Q` holds of every conditional, block, `exit`, type declaration and
    base command, the statements the encoding of a loop is built of. -/
private structure EncodingKeeps (Q' Q : Statement → Bool) : Prop where
  cmd : ∀ c, Q' (.cmd c) = Bool.true → Q (.cmd c) = Bool.true
  ite : ∀ g t e md, Q (.ite g t e md) = Bool.true
  block : ∀ l b md, Q (.block l b md) = Bool.true
  exit : ∀ l md, Q (.exit l md) = Bool.true
  base : ∀ c : Imperative.Cmd Expression, Q (.cmd (.cmd c)) = Bool.true

/-- `Q` holds of every statement of a list of base commands. -/
private theorem allSubstmts_cmds {Q : Statement → Bool} (hQ : EncodingKeeps Q' Q)
    (cs : List (Imperative.Cmd Expression)) :
    Block.allSubstmts Q (cs.map fun c => .cmd (.cmd c)) = Bool.true := by
  induction cs with
  | nil => exact Block.allSubstmts_nil _
  | cons c cs ih =>
    rw [List.map_cons, Block.allSubstmts_cons, Stmt.allSubstmts_cmd, hQ.base, ih]
    rfl

mutual
/-- A property kept by the encoding of loops (`EncodingKeeps`) holds of a statement with its
    loops eliminated. -/
private theorem allSubstmts_of_stmtRel {Q' Q : Statement → Bool} (hQ : EncodingKeeps Q' Q)
    {s s' : Statement} : Imperative.LoopElim.StmtRel lp s s' →
    Stmt.allSubstmts Q' s = Bool.true → Stmt.allSubstmts Q s' = Bool.true
  | .cmd c, h => by
    rw [Stmt.allSubstmts_cmd] at h ⊢
    exact hQ.cmd c h
  | .exit l md, _ => by rw [Stmt.allSubstmts_exit]; exact hQ.exit l md
  | .block hb, h => by
    rw [Stmt.allSubstmts_block, Bool.and_eq_true] at h ⊢
    exact ⟨hQ.block _ _ _, allSubstmts_of_blockRel hQ hb h.2⟩
  | .ite ht he, h => by
    rw [Stmt.allSubstmts_ite, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
    exact ⟨hQ.ite _ _ _ _, allSubstmts_of_blockRel hQ ht h.2.1,
      allSubstmts_of_blockRel hQ he h.2.2⟩
  | @Imperative.LoopElim.StmtRel.loop _ _ _ _ _ g body body' md n hb _, h => by
    rw [Stmt.allSubstmts_loop, Bool.and_eq_true] at h
    have hb' := allSubstmts_of_blockRel hQ hb h.2
    have hh := allSubstmts_cmds hQ ((Block.carriedVars body).map fun x => .set x .nondet md)
    rw [List.map_map] at hh
    cases g <;>
      simp only [Stmt.loopPassive, LoopElim.havocBlock, HasHavoc.havoc, LoopElim.enterAssume,
        HasPassiveCmds.assume, List.cons_append, List.nil_append, LoopElim.exitAssume,
        Stmt.allSubstmts_ite, hQ.ite, Block.allSubstmts_cons, Stmt.allSubstmts_block, hQ.block,
        Bool.true_and, Stmt.allSubstmts_cmd, hQ.base, hb', Bool.and_self, Bool.and_true,
        Block.allSubstmts_nil]
    all_goals exact hh

/-- A property kept by the encoding of loops (`EncodingKeeps`) holds of a list with its loops
    eliminated. -/
private theorem allSubstmts_of_blockRel {Q' Q : Statement → Bool} (hQ : EncodingKeeps Q' Q)
    {ss ss' : List Statement} : Imperative.LoopElim.BlockRel lp ss ss' →
    Block.allSubstmts Q' ss = Bool.true → Block.allSubstmts Q ss' = Bool.true
  | .nil, _ => Block.allSubstmts_nil _
  | .cons hs hr, h => by
    rw [Block.allSubstmts_cons, Bool.and_eq_true] at h ⊢
    exact ⟨allSubstmts_of_stmtRel hQ hs h.1, allSubstmts_of_blockRel hQ hr h.2⟩
end

/-- What a declaration of the output of the loop-elimination phase is: a procedure of the input
    with a structured body `ss`, with in its place a body `ss'` that is `ss` with its loops
    eliminated, or a declaration of the input that is not such a procedure. -/
theorem loopElimPhase_decl {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') {d' : Decl} (hd' : d' ∈ p'.decls) :
    ∃ d ∈ p.decls, (∃ q md ss ss' o, d = .proc q md ∧ q.body = .structured ss o ∧
      Imperative.LoopElim.BlockRel (LoopElim.chosenPrefix p) ss ss' ∧
      d' = .proc { q with body := .structured ss' o } md) ∨
    ((∀ q md ss o, d = .proc q md → q.body ≠ .structured ss o) ∧ d' = d) := by
  obtain ⟨c, p₀, _, _, h₀, -, -, hd⟩ := loopElimPhase_run_taken h
  obtain ⟨d, hd, hr⟩ := (loopElim_blockRelU h₀).exists_of_mem_right (hd ▸ hd')
  refine ⟨d, hd, ?_⟩
  cases d
  case proc q md =>
    rcases hb : q.body with ⟨ss, o⟩ | _ | _ <;> simp only [hb] at hr
    · obtain ⟨ss', hrel, rfl⟩ := hr
      exact .inl ⟨q, md, ss, ss', o, rfl, hb, hrel, rfl⟩
    all_goals exact .inr ⟨fun _ _ _ _ he => by cases he; simp [hb], hr⟩
  all_goals exact .inr ⟨fun _ _ _ _ he => (by cases he), hr⟩

/-- A property of the statements of every declaration that loop elimination carries from each
    structured body to its loop-eliminated one, and from every other declaration to itself,
    holds of the output of the loop-elimination phase when the source one does of the input. -/
private theorem loopElimPhase_allStatements {f f' : Statements → Bool}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (hrel : ∀ ss ss', Imperative.LoopElim.BlockRel (LoopElim.chosenPrefix p) ss ss' →
      f ss = Bool.true → f' ss' = Bool.true)
    (hother : ∀ d : Decl, (∀ q md ss o, d = .proc q md → q.body ≠ .structured ss o) →
      d.allStatements f = Bool.true → d.allStatements f' = Bool.true)
    (h : loopElimPipelinePhase.Runs s p s' p') (hp : Program.allStatements f p = Bool.true) :
    Program.allStatements f' p' = Bool.true := by
  simp only [Program.allStatements, List.all_eq_true] at hp ⊢
  intro d' hd'
  obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, rfl⟩ | ⟨hn, rfl⟩⟩ := loopElimPhase_decl h hd'
  · have hq := hp _ hd
    simp only [Decl.allStatements, Body.allStatements, Body.statements, hb] at hq ⊢
    exact hrel ss ss' hr hq
  · exact hother _ hn (hp _ hd)

/-- The loop-elimination phase keeps the absence of calls. -/
theorem loopElimPhase_noCalls {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hp : ProgramFact.noCalls.holds p) :
    ProgramFact.noCalls.holds p' :=
  loopElimPhase_allStatements (f := Statements.noCalls)
    (fun _ _ hr => allSubstmts_of_blockRel
      ⟨fun _ h => h, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ hr)
    (fun _ _ h => h) h hp

/-- A list of commands has no loop. -/
private theorem noLoops_of_cmds : ∀ ss : List Statement, (∀ s ∈ ss, ∃ c, s = .cmd c) →
    Block.noLoops ss = Bool.true
  | [], _ => Block.allSubstmts_nil _
  | s :: ss, h => by
    obtain ⟨c, rfl⟩ := h s List.mem_cons_self
    rw [Block.noLoops, Block.allSubstmts_cons, Stmt.allSubstmts_cmd]
    exact noLoops_of_cmds ss fun s hs => h s (List.mem_cons_of_mem _ hs)

/-- The loop-elimination phase leaves no loop in a call-free program. -/
theorem loopElimPhase_noLoops {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hp : ProgramFact.noCalls.holds p) :
    ProgramFact.noLoops.holds p' := by
  refine loopElimPhase_allStatements (f := Statements.noCalls)
    (fun _ _ hr => allSubstmts_of_blockRel
      ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ hr)
    (fun d hn _ => ?_) h hp
  rcases d with _ | _ | _ | _ | ⟨q, md⟩ | _ | _
  case proc =>
    simp only [Decl.allStatements, Body.allStatements, Body.statements]
    rcases hb : q.body with ⟨ss, o⟩ | ⟨g, o⟩ | _
    · exact absurd hb (hn q md ss o rfl)
    · refine noLoops_of_cmds _ fun s hs => ?_
      obtain ⟨_, -, hs⟩ := List.mem_flatMap.1 hs
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hs
      exact ⟨c, rfl⟩
    · exact Block.allSubstmts_nil _
  all_goals exact Block.allSubstmts_nil _

/-- The loop-elimination phase keeps every body structured. -/
theorem loopElimPhase_noCFGBodies {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hp : ProgramFact.noCFGBodies.holds p) :
    ProgramFact.noCFGBodies.holds p' := by
  simp only [ProgramFact.holds, Program.allStructured, List.all_eq_true] at hp ⊢
  intro d' hd'
  obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, rfl⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl h hd'
  · rfl
  · exact hp _ hd

/-! ## Expressions after loop elimination -/

/-- Havocs have no expression. -/
private theorem blockExprs_havocs (M : List Expression.Ident) (md : MetaData Expression) :
    Core.Statements.collectExprs (M.map fun x => Stmt.cmd (.cmd (.set x .nondet md))) = [] := by
  induction M with
  | nil => rfl
  | cons x M ih => exact ih

mutual
/-- A property of expressions closed under negation and true of `true` holds of every
    expression of a statement with its loops eliminated when it does of the statement's. -/
private theorem exprs_of_stmtRel {P : Expression.Expr → Prop}
    (hnot : ∀ g, P g → P (HasBoolOps.not (P := Expression) g))
    (htt : P (HasBool.tt (P := Expression)))
    {s s' : Statement} : Imperative.LoopElim.StmtRel lp s s' →
    (∀ e ∈ Core.Statement.collectExprs s, P e) → ∀ e ∈ Core.Statement.collectExprs s', P e
  | .cmd _, h => h
  | .exit _ _, h => h
  | .block hb, h => by
    simp only [collect_exprs] at h ⊢
    exact exprs_of_blockRel hnot htt hb h
  | .ite (c := c) ht he, h => by
    simp only [collect_exprs, List.mem_append] at h ⊢
    rintro e ((he' | he') | he')
    · exact h e (.inl (.inl he'))
    · exact exprs_of_blockRel hnot htt ht (fun e he => h e (.inl (.inr he))) e he'
    · exact exprs_of_blockRel hnot htt he (fun e he => h e (.inr he)) e he'
  | @Imperative.LoopElim.StmtRel.loop _ _ _ _ _ g body body' md n hb _, h => by
    have hb' := exprs_of_blockRel hnot htt hb fun e he => h e (by
      simp only [collect_exprs, List.mem_append]; exact .inr he)
    have hg : ∀ e ∈ Imperative.ExprOrNondet.toList g, P e := fun e he => h e (by
      simp only [collect_exprs, List.mem_append]; exact .inl (.inl (.inl he)))
    cases g <;>
      simp only [Imperative.ExprOrNondet.toList, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq, false_implies,
        implies_true, Stmt.loopPassive, LoopElim.havocBlock, HasHavoc.havoc, LoopElim.enterAssume,
        HasPassiveCmds.assume, List.cons_append, List.nil_append, LoopElim.exitAssume,
            collect_exprs, List.append_nil, List.append_assoc, List.mem_append,
            forall_eq_or_imp] at hg ⊢
    · refine ⟨hg, ?_⟩
      rintro a (ha | rfl | ha | ha | rfl)
      · rw [blockExprs_havocs] at ha; cases ha
      · exact hg
      · exact hb' a ha
      · rw [blockExprs_havocs] at ha; cases ha
      · exact hnot _ hg
    · rintro a (ha | rfl | ha | ha | rfl)
      · rw [blockExprs_havocs] at ha; cases ha
      · exact htt
      · exact hb' a ha
      · rw [blockExprs_havocs] at ha; cases ha
      · exact htt

/-- A property of expressions closed under negation and true of `true` holds of every
    expression of a list with its loops eliminated when it does of the list's. -/
private theorem exprs_of_blockRel {P : Expression.Expr → Prop}
    (hnot : ∀ g, P g → P (HasBoolOps.not (P := Expression) g))
    (htt : P (HasBool.tt (P := Expression)))
    {ss ss' : List Statement} : Imperative.LoopElim.BlockRel lp ss ss' →
    (∀ e ∈ Core.Statements.collectExprs ss, P e) → ∀ e ∈ Core.Statements.collectExprs ss', P e
  | .nil, _ => fun _ h => nomatch h
  | .cons hs hr, h => by
    simp only [collect_exprs, List.mem_append] at h ⊢
    rintro e (he | he)
    · exact exprs_of_stmtRel hnot htt hs (fun e he => h e (.inl he)) e he
    · exact exprs_of_blockRel hnot htt hr (fun e he => h e (.inr he)) e he
end

/-- A property of expressions closed under negation and true of `true` holds of every
    expression of the output of the loop-elimination phase when it does of the input's. -/
private theorem loopElimPhase_allExprs {P : Expression.Expr → Bool}
    (hnot : ∀ g, P g = Bool.true → P (HasBoolOps.not (P := Expression) g) = Bool.true)
    (htt : P (HasBool.tt (P := Expression)) = Bool.true)
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hp : Program.allExprs P p = Bool.true) :
    Program.allExprs P p' = Bool.true := by
  simp only [Program.allExprs, List.all_eq_true, Bool.and_eq_true] at hp ⊢
  intro d' hd'
  obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, rfl⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl h hd'
  · obtain ⟨h₁, h₂⟩ := hp _ hd
    simp only [Decl.statements, Body.statements, Decl.ownExprs, hb] at h₁ h₂ ⊢
    rw [Statements.allExprs] at h₁ ⊢
    exact ⟨exprs_of_blockRel (P := fun e => P e = Bool.true) hnot htt hr h₁, h₂⟩
  · exact hp _ hd

/-- The negation of a fully annotated expression is fully annotated. -/
theorem fullyAnnotated_not (g : Expression.Expr) (hg : g.fullyAnnotated = Bool.true) :
    (HasBoolOps.not (P := Expression) g).fullyAnnotated = Bool.true := by
  cases g with
  | const m c =>
    cases c <;> simp [HasBoolOps.not, LExpr.fullyAnnotated, boolNot_opExpr_eq, LExpr.boolConst]
  | _ => simp [HasBoolOps.not, LExpr.fullyAnnotated, boolNot_opExpr_eq, hg]

/-- The loop-elimination phase keeps every expression fully annotated. -/
theorem loopElimPhase_typeAnnotated {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hp : ProgramFact.typeAnnotated.holds p) :
    ProgramFact.typeAnnotated.holds p' :=
  loopElimPhase_allExprs fullyAnnotated_not
    (by simp [HasBool.tt, Core.true, LExpr.boolConst, LExpr.fullyAnnotated]) h hp

/-! ## Instances of a procedure after loop elimination -/

mutual
/-- A statement declares only `init` types its output with its loops eliminated declares. -/
private theorem initTypes_of_stmtRel {s s' : Statement} (h : Imperative.LoopElim.StmtRel lp s s') :
    ∀ ty ∈ Stmt.initTypes s, ty ∈ Stmt.initTypes s' := by
  match h with
  | .cmd _ | .exit _ _ => exact fun _ h => h
  | .block hb => simpa [Stmt.initTypes] using initTypes_of_blockRel hb
  | .ite ht he =>
    intro ty hty
    simp only [Stmt.initTypes, List.mem_append] at hty ⊢
    exact hty.imp (initTypes_of_blockRel ht ty) (initTypes_of_blockRel he ty)
  | @Imperative.LoopElim.StmtRel.loop _ _ _ _ _ g body body' md n hb _ =>
    intro ty hty
    have hb := initTypes_of_blockRel hb
    have hh : Block.initTypes ((Block.carriedVars body).map fun n =>
        Stmt.cmd (P := Expression) (HasHavoc.havoc (P := Expression) (CmdT := Command) n md)) =
        [] := by
      generalize Block.carriedVars body = M
      induction M with
      | nil => rfl
      | cons _ _ ih => exact ih
    cases g <;>
      simp_all [Stmt.loopPassive, LoopElim.havocBlock, LoopElim.enterAssume,
        LoopElim.exitAssume, Stmt.initTypes, HasPassiveCmds.assume,
        HasInitTypesImp.initTypes, CmdExt.initTypes, Cmd.initTypes, Block.initTypes]

/-- A list declares only `init` types its output with its loops eliminated declares. -/
private theorem initTypes_of_blockRel {ss ss' : List Statement}
    (h : Imperative.LoopElim.BlockRel lp ss ss') :
    ∀ ty ∈ Block.initTypes ss, ty ∈ Block.initTypes ss' := by
  match h with
  | .nil => exact fun _ h => h
  | .cons hs hr =>
    intro ty hty
    simp only [Block.initTypes, List.mem_append] at hty ⊢
    exact hty.imp (initTypes_of_stmtRel hs ty) (initTypes_of_blockRel hr ty)
end

/-- Eliminating the loops of a procedure's body keeps whether its `init` types are monotypes. -/
theorem initTypesMono_of_blockRel {q : Core.Procedure} {ss ss' : List Statement} {o : Bool}
    (hb : q.body = .structured ss o) (hr : Imperative.LoopElim.BlockRel lp ss ss') :
    Core.Procedure.initTypesMono { q with body := .structured ss' o } = q.initTypesMono := by
  simp only [Procedure.initTypesMono, hb]
  exact Bool.eq_iff_iff.2 (by
    simp only [List.all_eq_true]
    exact ⟨fun h ty hty => h ty (initTypes_of_blockRel hr ty hty),
      fun h ty hty => h ty (Imperative.LoopElim.BlockRel.initTypes hr ty hty)⟩)

/-- An instance of a procedure whose body has its loops eliminated is the instance of the
    procedure with its body's loops eliminated: both bodies are the original ones with the
    instance's type substitution applied. -/
theorem instantiateTypes_of_blockRel {q : Core.Procedure} {ss ss' : List Statement} {o : Bool}
    (hb : q.body = .structured ss o) (hr : Imperative.LoopElim.BlockRel lp ss ss')
    {tys : List Expression.Ty} {qi : Core.Procedure} (hi : q.instantiateTypes tys = some qi) :
    ∃ S, qi.body = .structured (mapStmtsTys (LMonoTy.subst S) ss) o ∧
      Core.Procedure.instantiateTypes { q with body := .structured ss' o } tys =
        some { qi with body := .structured (mapStmtsTys (LMonoTy.subst S) ss') o } := by
  have hm := initTypesMono_of_blockRel hb hr
  unfold Core.Procedure.instantiateTypes at hi ⊢
  simp only [hm]
  repeat' split at hi
  all_goals first
    | (cases hi; done)
    | (cases hi
       refine ⟨Subst.empty, ?_, ?_⟩ <;> rw [Statements.mapStmtsTys_subst_empty]
       · exact hb
       · simp [*])
    | (obtain ⟨ms, hms, rfl⟩ := Option.map_eq_some_iff.1 hi
       refine ⟨Strata.Util.HMaps.ofScopes [q.header.typeArgs.zip ms],
         by simp [Procedure.mapTys, hb], ?_⟩
       simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq, *]
       rfl)

/-! ## Contracts carried back through loop elimination -/

/-- **Eliminating the loops of a call-free structured body carries the procedure's contract
    back** in models with standard maps (`ProcedureContractReflectedStd`), when the runtime
    factory and the axioms before the procedure are the same in `p` and in `p'` over `base`. -/
theorem procedureContractReflected_of_blockRel {base : Lambda.Factory CoreLParams}
    {p p' : Program} {q : Core.Procedure} {ss ss' : List Statement} {o : Bool}
    (hF : runtimeFactoryOf base (p'.declsBeforeProcedure q.header.name.name) =
      runtimeFactoryOf base (p.declsBeforeProcedure q.header.name.name))
    (hax : ∀ ρ, Core.Specification.AxiomsBeforeProcedureDecl q.header.name.name p ρ =
      Core.Specification.AxiomsBeforeProcedureDecl q.header.name.name p' ρ)
    (hb : q.body = .structured ss o) (hr : Imperative.LoopElim.BlockRel lp ss ss')
    (hnc : Statements.noCalls ss = Bool.true) :
    ProcedureContractReflectedStd base p p' q { q with body := .structured ss' o } := by
  intro tys qi hi
  obtain ⟨S, hqb, hi'⟩ := instantiateTypes_of_blockRel hb hr hi
  refine ⟨_, hi', id, ?_⟩
  rw [hqb, hF]
  have hext : ∀ params : Core.Logic.InitEnvWFParams, params.extendBlockLabels [] = params :=
    fun _ => rfl
  have hT : ∀ (params : Core.Logic.InitEnvWFParams) (x y : Statements)
      (ρ : Imperative.Env Expression),
      @ite _ (x = mapStmtsTys (LMonoTy.subst S) ss) (Classical.propDecidable _)
        (some (mapStmtsTys (LMonoTy.subst S) ss')) none = some y →
      Core.Logic.BlockInitEnvWF (Imperative.Logic.InitEnvWFParams.extendBlockLabels params []) x ρ →
      Imperative.LoopElim.BlockRel lp x y := fun _ x y _ h _ => by
    split at h
    · cases h; subst ‹x = _›; exact hr.mapStmtsTys_subst S
    · cases h
  exact ⟨_, _, _, _, (· = ·), rfl,
    fun params st st' hst h => (hext params ▸
      Core.LoopElim.overapproximatesTraces_over_of_blockRel _ params [] (hT params)
        (runtimeFactoryOf base (p.declsBeforeProcedure q.header.name.name))) st st' hst
      (h ▸ (noCalls_mapStmtsTys _ ss).trans hnc),
    loopElim_lastAssertReflected _,
    fun _ _ h hr => loopElim_reachable _ h hr,
    fun ρ hpre hax₀ hs => ⟨ρ, ⟨rfl, hpre.2.1⟩, hF ▸ hpre, hax ρ ▸ hax₀, hs⟩,
    fun _ _ _ _ ⟨h₀, _⟩ h => h₀ ▸ h ▸ rfl,
    fun _ _ h hp => h ▸ hF ▸ hp⟩

/-- An instance of an abstract procedure is abstract. -/
theorem instantiateTypes_abstract {q qi : Core.Procedure} {tys : List Expression.Ty}
    (hb : q.body = .abstract) (hi : q.instantiateTypes tys = some qi) : qi.body = .abstract := by
  unfold Core.Procedure.instantiateTypes at hi
  repeat' split at hi
  all_goals first
    | (cases hi; exact hb)
    | cases hi
    | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hi; simp [Procedure.mapTys, hb])

/-- An abstract procedure carries its contract back to itself. -/
private theorem procedureContractReflected_abstract {base : Lambda.Factory CoreLParams}
    {p p' : Program} {q : Core.Procedure} (hb : q.body = .abstract) :
    ProcedureContractReflectedStd base p p' q q := fun _ qi hi => by
  refine ⟨qi, hi, id, ?_⟩
  rw [instantiateTypes_abstract hb hi]
  trivial

/-- Related lists are related by the relation restricted to the members of the left list. -/
theorem rel₂_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Rel₂ R l l' → List.Rel₂ (fun a b => a ∈ l ∧ R a b) l l'
  | _, _, .nil => .nil
  | _, _, .cons hab h => .cons ⟨List.mem_cons_self, hab⟩
      ((rel₂_mem h).imp fun _ _ ⟨hm, hr⟩ => ⟨List.mem_cons_of_mem _ hm, hr⟩)

/-- **The loop-elimination phase rewrites each procedure on its own**, carrying its contract
    back (`ProcedureContractReflectedStd`, over the state's factory), on a call-free program with
    structured bodies. -/
theorem loopElimPhase_procedureWise {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hnc : ProgramFact.noCalls.holds p)
    (hcfg : ProgramFact.noCFGBodies.holds p) :
    ProcedureWise (ProcedureContractReflectedStd s.factory p p') p p' := by
  obtain ⟨c, p₀, _, _, h₀, -, -, hd⟩ := loopElimPhase_run_taken h
  have he := loopElimPhase_eraseBody h
  unfold ProcedureWise
  rw [hd]
  refine (rel₂_mem (loopElim_blockRelU h₀)).imp fun d d' ⟨hm, hr⟩ => ?_
  rcases d with _ | _ | _ | _ | ⟨q, md⟩ | _ | _
  case proc =>
    rcases hb : q.body with ⟨ss, o⟩ | ⟨g, o⟩ | _ <;> simp only [hb] at hr
    · obtain ⟨ss', hrel, rfl⟩ := hr
      have hq := List.all_eq_true.1 hnc _ hm
      simp only [Decl.allStatements, Body.allStatements, Body.statements, hb] at hq
      refine ⟨rfl, rfl, procedureContractReflected_of_blockRel ?_
        (axiomsBefore_eq_of_eraseBody he _) hb hrel hq⟩
      exact (runtimeFactoryOf_eq_of_eraseBody he _ _).symm
    · have hq := List.all_eq_true.1 hcfg _ hm
      simp [Decl.isStructuredOrNonProc, hb, Except.isOk, Except.toBool] at hq
    · subst hr
      exact ⟨rfl, rfl, procedureContractReflected_abstract hb⟩
  all_goals exact hr

/-- **The loop-elimination phase carries specifications back to the entry with each name**,
    from call-free programs with structured bodies and no `assert` (`Program.noAsserts`). -/
theorem loopElim_routesSpecs (moreFns : Lambda.Factory CoreLParams) :
    PhaseRoutesSpecsFrom (fun s p => Inv moreFns .totalized s p ∧ p.noAsserts)
      (fun _ _ => idRoute) (fun _ _ _ _ => True) loopElimPipelinePhase :=
  procedureWiseLift_holds id _ _ fun _ _ _ _ ⟨⟨_, _, _, _, _, hcfg, hnc, _⟩, hna⟩ h =>
    ⟨loopElimPhase_factory h, ProcedureWise.shift_id_of_std hnc (loopElimPhase_noCalls h hnc)
      hna (loopElimPhase_procedureWise h hnc hcfg)⟩

/-! ## The invariant after loop elimination -/

/-- Forgetting procedure bodies keeps the lemma names. -/
theorem lemmaLabels_map_eraseBody (ds : List Decl) :
    lemmaLabels (ds.map eraseBody) = lemmaLabels ds := by
  simp only [lemmaLabels, lemmaIds, List.filterMap_map]
  congr 2
  funext d
  cases d <;> rfl

/-- The loop-elimination phase keeps the formulas of every declaration. -/
theorem loopElimPhase_declsTyped {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p')
    (hp : ∀ d ∈ p.decls, declFormulasTyped d = Bool.true) :
    ∀ d ∈ p'.decls, declFormulasTyped d = Bool.true := fun d' hd' => by
  obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, rfl⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl h hd'
  · rfl
  · exact hp _ hd

/-- The loop-elimination phase keeps the functions of every declaration well typed. -/
theorem loopElimPhase_funcsTyped {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p')
    (hp : ∀ d ∈ p.decls, ∀ f ∈ d.funcs,
      (∀ b, f.body = some b → Lambda.LExpr.typeCheck [] b = some f.output) ∧
      (∀ ax ∈ f.axioms, Lambda.LExpr.typeCheck [] ax = some .bool) ∧
      (∀ pc ∈ f.preconditions, Lambda.LExpr.typeCheck [] pc.expr = some .bool)) :
    ∀ d ∈ p'.decls, ∀ f ∈ d.funcs,
      (∀ b, f.body = some b → Lambda.LExpr.typeCheck [] b = some f.output) ∧
      (∀ ax ∈ f.axioms, Lambda.LExpr.typeCheck [] ax = some .bool) ∧
      (∀ pc ∈ f.preconditions, Lambda.LExpr.typeCheck [] pc.expr = some .bool) :=
  fun d' hd' => by
  obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, rfl⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl h hd'
  · exact fun _ hf => nomatch hf
  · exact hp _ hd

/-- The loop-elimination phase keeps the lemma names distinct. -/
theorem loopElimPhase_lemmaNamesNodup {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hp : (lemmaLabels p.decls).Nodup) :
    (lemmaLabels p'.decls).Nodup := by
  rwa [← lemmaLabels_map_eraseBody, ← loopElimPhase_eraseBody h, lemmaLabels_map_eraseBody]

/-- The loop-elimination phase names no procedure as a lemma when its input does not. -/
theorem loopElimPhase_lemmaNamesNotProcs {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p')
    (hp : ∀ n ∈ lemmaLabels p.decls, ∀ q md, Decl.proc q md ∈ p.decls → q.header.name.name ≠ n) :
    ∀ n ∈ lemmaLabels p'.decls, ∀ q md, Decl.proc q md ∈ p'.decls → q.header.name.name ≠ n := by
  intro n hn q' md' hq'
  rw [← lemmaLabels_map_eraseBody, ← loopElimPhase_eraseBody h, lemmaLabels_map_eraseBody] at hn
  obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, he⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl h hq'
  · cases he
    exact hp n hn q _ hd
  · exact hp n hn q' md' hd

/-- Two procedures with one header, one contract and the same `initTypesMono` have instances at
    the same type arguments, with the same contracts. -/
theorem instantiateTypes_spec {q q' qi' : Core.Procedure} {tys : List Expression.Ty}
    (hh : q'.header = q.header) (hs : q'.spec = q.spec)
    (hm : q'.initTypesMono = q.initTypesMono) (hi : q'.instantiateTypes tys = some qi') :
    ∃ qi, q.instantiateTypes tys = some qi ∧ qi'.spec = qi.spec := by
  unfold Core.Procedure.instantiateTypes at hi ⊢
  rw [hh, hm] at hi
  repeat' split at hi
  all_goals first
    | (cases hi; done)
    | (cases hi; exact ⟨q, by simp [*], hs⟩)
    | (obtain ⟨ms, hms, rfl⟩ := Option.map_eq_some_iff.1 hi
       exact ⟨q.mapTys (LMonoTy.subst (Strata.Util.HMaps.ofScopes [q.header.typeArgs.zip ms])) [],
         by simp [*], by simp [Procedure.mapTys, hs]⟩)

/-- The loop-elimination phase keeps the contract clauses of every instance Boolean. -/
theorem loopElimPhase_contractsTyped {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p')
    (hp : ∀ q md, Decl.proc q md ∈ p.decls → ∀ tys qi, q.instantiateTypes tys = some qi →
      Core.Logic.Hoare.Procedure.contractChecksTyped qi) :
    ∀ q md, Decl.proc q md ∈ p'.decls → ∀ tys qi, q.instantiateTypes tys = some qi →
      Core.Logic.Hoare.Procedure.contractChecksTyped qi := by
  intro q' md' hq' tys qi' hi
  obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, he⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl h hq'
  · cases he
    obtain ⟨qi, hqi, hsp⟩ :=
      instantiateTypes_spec (q := q) (q' := { q with body := .structured ss' o }) rfl rfl
        (initTypesMono_of_blockRel hb hr) hi
    have hc := hp q _ hd tys qi hqi
    unfold Core.Logic.Hoare.Procedure.contractChecksTyped at hc ⊢
    rwa [hsp]
  · exact hp q' md' hd tys qi' hi

/-- The operators of a negation are those of the negated expression and `Bool.Not`. -/
private theorem getOps_not (g : Expression.Expr) :
    ∀ o ∈ Lambda.LExpr.getOps (HasBoolOps.not (P := Expression) g),
      o ∈ Lambda.LExpr.getOps g ∨ o.name = "Bool.Not" := by
  have happ : ∀ o, o ∈ Lambda.LExpr.getOps
      (LExpr.app coreLoc (Lambda.boolNotFunc (T := CoreLParams)).opExpr g) →
      o ∈ Lambda.LExpr.getOps g ∨ o.name = "Bool.Not" := fun o ho => by
    rw [boolNot_opExpr_eq] at ho
    simp only [LExpr.getOps, List.mem_append, List.mem_singleton] at ho
    rcases ho with rfl | ho
    · exact .inr rfl
    · exact .inl ho
  cases g with
  | const m c =>
    cases c <;> first | exact happ | (intro _ h; simp [HasBoolOps.not, LExpr.boolConst] at h)
  | _ => exact happ

/-- **The extra fact the loop-elimination phase needs**: the state's factory has Boolean
    negation, which the encoding of a loop with a deterministic guard writes. -/
@[expose] def BoolNotInFactory (s : Transform.CoreTransformState) : Prop :=
  (s.factory["Bool.Not"]?).isSome = Bool.true

/-- The loop-elimination phase keeps every operator of every procedure declared, when the
    state's factory has Boolean negation. -/
theorem loopElimPhase_opsDeclared {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hnot : BoolNotInFactory s)
    (hp : ∀ q md ss opq, Decl.proc q md ∈ p.decls → q.body = .structured ss opq →
      ∀ e ∈ Statements.allExprs ss ++ q.spec.preconditions.values.map (·.expr) ++
        q.spec.postconditions.values.map (·.expr), ∀ o ∈ Lambda.LExpr.getOps e,
        ((runtimeFactoryOf s.factory
          (p.declsBeforeProcedure q.header.name.name))[o.name]?).isSome) :
    ∀ q md ss opq, Decl.proc q md ∈ p'.decls → q.body = .structured ss opq →
      ∀ e ∈ Statements.allExprs ss ++ q.spec.preconditions.values.map (·.expr) ++
        q.spec.postconditions.values.map (·.expr), ∀ o ∈ Lambda.LExpr.getOps e,
        ((runtimeFactoryOf s'.factory
          (p'.declsBeforeProcedure q.header.name.name))[o.name]?).isSome := by
  intro q' md' body opq hq' hb'
  rw [loopElimPhase_factory h,
    ← runtimeFactoryOf_eq_of_eraseBody (loopElimPhase_eraseBody h)]
  obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, he⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl h hq'
  · cases he
    obtain ⟨rfl, rfl⟩ : ss' = body ∧ o = opq := by simpa using hb'
    have hq := hp q _ ss o hd hb
    simp only [List.mem_append] at hq ⊢
    rw [Statements.allExprs] at hq ⊢
    rintro e ((he | he) | he)
    · refine exprs_of_blockRel
        (P := fun e => ∀ o ∈ Lambda.LExpr.getOps e, ((runtimeFactoryOf s.factory
          (p.declsBeforeProcedure q.header.name.name))[o.name]?).isSome = Bool.true)
        (fun g hg o ho => (getOps_not g o ho).elim (hg o) fun hn => hn ▸
          runtimeFactoryOf_isSome.2 (.inl hnot))
        (fun _ h => by simp [HasBool.tt, Core.true, LExpr.boolConst] at h) hr
        (fun e he => hq e (.inl (.inl he))) e he
    · exact hq e (.inl (.inr he))
    · exact hq e (.inr he)
  · exact hp q' md' body opq hd hb'

/-! ## Typing after loop elimination -/

/-- The negation of a Boolean Core expression is a Boolean Core expression. -/
theorem Expression.Typed_not {g : Expression.Expr}
    (hg : Expression.Typed g HasBool.boolTy) :
    Expression.Typed (HasBoolOps.not (P := Expression) g) HasBool.boolTy := by
  obtain ⟨τ, hτ, hgr, hfv, hty⟩ := hg
  cases hτ
  have happ : Expression.Typed
      (LExpr.app coreLoc (Lambda.boolNotFunc (T := CoreLParams)).opExpr g) HasBool.boolTy := by
    rw [boolNot_opExpr_eq]
    refine ⟨.bool, rfl, hgr, fun x τ? h => hfv x τ? ?_, .app .op hty⟩
    simpa [LExpr.freeVars] using h
  cases g with
  | const m c =>
    cases c
    all_goals first
      | exact happ
      | exact ⟨.bool, rfl, hgr, fun _ _ h => by simp [HasBoolOps.not, LExpr.boolConst] at h,
          .const rfl⟩
  | _ => exact happ

/-- The conditions of a concatenation are typed (`Block.condsTyped`) exactly when those of both
    parts are. -/
private theorem condsTyped_append {Typ : Expression.Expr → Expression.Ty → Prop} :
    ∀ (a b : List Statement),
      Block.condsTyped Typ (a ++ b) ↔ Block.condsTyped Typ a ∧ Block.condsTyped Typ b
  | [], _ => by simp [Block.condsTyped]
  | s :: a, b => by simp [Block.condsTyped, condsTyped_append a b, and_assoc]

/-- Havocs impose no condition. -/
private theorem condsTyped_havocs {Typ : Expression.Expr → Expression.Ty → Prop}
    (M : List Expression.Ident) (md : MetaData Expression) :
    Block.condsTyped Typ (M.map fun x => Stmt.cmd (.cmd (.set x .nondet md))) := by
  induction M with
  | nil => trivial
  | cons x M ih => exact ⟨trivial, ih⟩

mutual
/-- Eliminating the loops of a statement keeps its conditions Boolean. -/
private theorem condsTyped_of_stmtRel {s s' : Statement} : Imperative.LoopElim.StmtRel lp s s' →
    Stmt.condsTyped Expression.Typed s → Stmt.condsTyped Expression.Typed s'
  | .cmd _, h => h
  | .exit _ _, h => h
  | .block hb, h => condsTyped_of_blockRel hb h
  | .ite ht he, h => ⟨condsTyped_of_blockRel ht h.1, condsTyped_of_blockRel he h.2⟩
  | @Imperative.LoopElim.StmtRel.loop _ _ _ _ _ g body body' md n hb _, ⟨hg, _, hbody⟩ => by
    have hb' := condsTyped_of_blockRel hb hbody
    have hh := condsTyped_havocs (Typ := Expression.Typed) (Block.carriedVars body) md
    cases g <;>
      simp only [Stmt.loopPassive, LoopElim.havocBlock, LoopElim.enterAssume,
        LoopElim.exitAssume, Stmt.condsTyped, Block.condsTyped, condsTyped_append,
        HasPassiveCmds.assume, HasHavoc.havoc, CmdExt.condsTyped] at hg ⊢
    · exact ⟨⟨⟨⟨⟨hh, trivial⟩, hg, trivial⟩, hb'⟩, ⟨hh, trivial⟩, Expression.Typed_not hg,
        trivial⟩, trivial⟩
    · exact ⟨⟨⟨⟨⟨hh, trivial⟩, Expression.Typed_tt, trivial⟩, hb'⟩, ⟨hh, trivial⟩,
        Expression.Typed_tt, trivial⟩, trivial⟩

/-- Eliminating the loops of a list keeps its conditions Boolean. -/
private theorem condsTyped_of_blockRel {ss ss' : List Statement} :
    Imperative.LoopElim.BlockRel lp ss ss' →
    Block.condsTyped Expression.Typed ss → Block.condsTyped Expression.Typed ss'
  | .nil, h => h
  | .cons hs hr, h => ⟨condsTyped_of_stmtRel hs h.1, condsTyped_of_blockRel hr h.2⟩
end

/-- A statement with its loops eliminated defines, in the enclosing scope, the variables the
    statement does. -/
private theorem typedDefinedVars_of_stmtRel {s s' : Statement}
    (h : Imperative.LoopElim.StmtRel lp s s') :
    Stmt.typedDefinedVars s' = Stmt.typedDefinedVars s := by
  cases h <;> rfl

/-- Havocs have no deterministic right-hand side. -/
private theorem rhsTyped_havocs {Typ : Expression.Expr → Expression.Ty → Prop}
    (M : List Expression.Ident) (md : MetaData Expression) :
    ∀ Γ, Block.rhsTyped Typ Γ (M.map fun x => Stmt.cmd (.cmd (.set x .nondet md))) := by
  induction M with
  | nil => exact fun _ => trivial
  | cons x M ih => exact fun Γ => ⟨trivial, ih _⟩

mutual
/-- Eliminating the loops of a statement keeps its right-hand sides typed. -/
private theorem rhsTyped_of_stmtRel {s s' : Statement} : Imperative.LoopElim.StmtRel lp s s' →
    ∀ Γ, Stmt.condsTyped Expression.Typed s → Stmt.rhsTyped Expression.Typed Γ s →
      Stmt.rhsTyped Expression.Typed Γ s'
  | .cmd _, _, _, h => h
  | .exit _ _, _, _, h => h
  | .block hb, Γ, hc, h => rhsTyped_of_blockRel hb Γ hc h
  | .ite ht he, Γ, hc, h =>
    ⟨h.1, rhsTyped_of_blockRel ht Γ hc.1 h.2.1, rhsTyped_of_blockRel he Γ hc.2 h.2.2⟩
  | @Imperative.LoopElim.StmtRel.loop _ _ _ _ _ g body body' md n hb _, Γ, ⟨hg, _, hcb⟩, h => by
    have hb' := rhsTyped_of_blockRel hb Γ hcb h
    have hh := rhsTyped_havocs (Typ := Expression.Typed) (Block.carriedVars body) md
    cases g <;>
      simp only [Stmt.loopPassive, LoopElim.havocBlock, LoopElim.enterAssume,
        LoopElim.exitAssume, Stmt.rhsTyped, Block.rhsTyped, HasPassiveCmds.assume,
        HasHavoc.havoc, CmdExt.rhsTyped, List.cons_append, List.nil_append,
        Stmt.typedDefinedVars] at hg ⊢
    all_goals exact ⟨hg, ⟨⟨hh Γ, trivial, hb'⟩, hh _, trivial, trivial⟩, trivial⟩

/-- Eliminating the loops of a list keeps its right-hand sides typed. -/
private theorem rhsTyped_of_blockRel {ss ss' : List Statement} :
    Imperative.LoopElim.BlockRel lp ss ss' →
    ∀ Γ, Block.condsTyped Expression.Typed ss → Block.rhsTyped Expression.Typed Γ ss →
      Block.rhsTyped Expression.Typed Γ ss'
  | .nil, _, _, h => h
  | .cons hs hr, Γ, hc, h => ⟨rhsTyped_of_stmtRel hs Γ hc.1 h.1,
      typedDefinedVars_of_stmtRel hs ▸ rhsTyped_of_blockRel hr _ hc.2 h.2⟩
end

open NondetElimPhase (GroundTy nondetGround_all_block)

/-- A statement extends the typing only at the variables it defines. -/
private theorem extend_typedDefinedVars {Γ : VarTyping Expression} {s : Statement}
    {x : Expression.Ident} (hx : x ∉ Stmt.definedVars s false) :
    Γ.extend (Stmt.typedDefinedVars s) x = Γ x := by
  rcases s with ((⟨y, ty, _, _⟩ | _ | _ | _ | _) | _) | _ | _ | _ | _ | _
  all_goals try rfl
  have hne : y ≠ x := fun h => hx (by simp [Stmt.definedVars, HasVarsImp.definedVars,
    CmdExt.definedVars, Cmd.definedVars, h])
  simp [VarTyping.extend, Stmt.typedDefinedVars, HasTypedVarsImp.typedDefinedVars,
    CmdExt.typedDefinedVars, Cmd.typedDefinedVars, hne]

mutual
/-- In a call-free statement whose every assignment writes a variable of a ground type, every
    variable it assigns and does not define has a ground type in the typing at its entry. -/
private theorem carried_ground :
    ∀ (s : Statement) (Γ : VarTyping Expression),
      Stmt.nondetGround GroundTy (fun _ => True) Γ s →
      Stmt.allSubstmts Statement.isNotCall s = Bool.true →
      ∀ x ∈ Stmt.modifiedVars s, x ∉ Stmt.definedVars s false → ∃ T, Γ x = some T ∧ GroundTy T
  | .cmd (.cmd (.set y rhs md)), Γ, hn, _, x, hx, _ => by
    simp only [Stmt.modifiedVars, HasVarsImp.modifiedVars, CmdExt.modifiedVars,
      Cmd.modifiedVars] at hx
    exact hn.2 x hx trivial
  | .cmd (.cmd (.init ..)), _, _, _, _, hx, _ | .cmd (.cmd (.assert ..)), _, _, _, _, hx, _
  | .cmd (.cmd (.check ..)), _, _, _, _, hx, _ | .cmd (.cmd (.assume ..)), _, _, _, _, hx, _
  | .cmd (.cmd (.cover ..)), _, _, _, _, hx, _ => by
    simp [Stmt.modifiedVars, HasVarsImp.modifiedVars, CmdExt.modifiedVars,
      Cmd.modifiedVars] at hx
  | .cmd (.call ..), _, _, hc, _, _, _ => by
    rw [Stmt.allSubstmts_cmd] at hc
    cases hc
  | .block _ bss _, Γ, hn, hc, x, hx, hd => by
    rw [Stmt.allSubstmts_block, Bool.and_eq_true] at hc
    exact carried_ground_block bss Γ hn hc.2 x hx hd
  | .ite _ tss ess _, Γ, hn, hc, x, hx, hd => by
    rw [Stmt.allSubstmts_ite, Bool.and_eq_true, Bool.and_eq_true] at hc
    simp only [Stmt.modifiedVars, Stmt.definedVars, List.mem_append, Bool.false_eq_true,
      ite_false, not_or] at hx hd
    rcases hx with hx | hx
    · exact carried_ground_block tss Γ hn.1 hc.2.1 x hx hd.1
    · exact carried_ground_block ess Γ hn.2 hc.2.2 x hx hd.2
  | .loop _ _ _ body _, Γ, hn, hc, x, hx, hd => by
    rw [Stmt.allSubstmts_loop, Bool.and_eq_true] at hc
    exact carried_ground_block body Γ hn hc.2 x hx hd
  | .exit _ _, _, _, _, _, hx, _ => by simp [Stmt.modifiedVars] at hx
  termination_by s => sizeOf s

/-- In a call-free list whose every assignment writes a variable of a ground type, every
    variable it assigns and does not define has a ground type in the typing at its entry. -/
private theorem carried_ground_block :
    ∀ (ss : List Statement) (Γ : VarTyping Expression),
      Block.nondetGround GroundTy (fun _ => True) Γ ss →
      Block.allSubstmts Statement.isNotCall ss = Bool.true →
      ∀ x ∈ Block.modifiedVars ss, x ∉ Block.definedVars ss false →
        ∃ T, Γ x = some T ∧ GroundTy T
  | [], _, _, _, _, hx, _ => by simp at hx
  | s :: rest, Γ, hn, hc, x, hx, hd => by
    rw [Block.allSubstmts_cons, Bool.and_eq_true] at hc
    simp only [Block.modifiedVars, Block.definedVars, List.mem_append, not_or] at hx hd
    rcases hx with hx | hx
    · exact carried_ground s Γ hn.1 hc.1 x hx hd.1
    · obtain ⟨T, hT, hg⟩ := carried_ground_block rest _ hn.2 hc.2 x hx hd.2
      exact ⟨T, (extend_typedDefinedVars hd.1).symm.trans hT, hg⟩
  termination_by ss => sizeOf ss
end

/-- Havocs of variables of ground types write variables of ground types. -/
private theorem nondetGround_havocs (md : MetaData Expression) :
    ∀ (M : List Expression.Ident) (Γ : VarTyping Expression),
      (∀ x ∈ M, ∃ T, Γ x = some T ∧ GroundTy T) →
      Block.nondetGround GroundTy (fun _ => True) Γ
        (M.map fun x => Stmt.cmd (.cmd (.set x .nondet md)))
  | [], _, _ => trivial
  | x :: M, Γ, h => ⟨⟨fun _ _ _ => trivial, fun y hy _ => by
      simp only [Expression.locVars_eq, List.mem_singleton] at hy
      exact hy ▸ h x List.mem_cons_self⟩,
      nondetGround_havocs md M Γ fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

mutual
/-- Eliminating the loops of a call-free statement whose every assignment writes a variable of a
    ground type keeps every assignment writing a variable of a ground type. -/
private theorem nondetGround_of_stmtRel {s s' : Statement} :
    Imperative.LoopElim.StmtRel lp s s' → ∀ Γ,
      Stmt.nondetGround GroundTy (fun _ => True) Γ s →
      Stmt.allSubstmts Statement.isNotCall s = Bool.true →
      Stmt.nondetGround GroundTy (fun _ => True) Γ s'
  | .cmd _, _, h, _ => h
  | .exit _ _, _, h, _ => h
  | .block hb, Γ, h, hc => by
    rw [Stmt.allSubstmts_block, Bool.and_eq_true] at hc
    exact nondetGround_of_blockRel hb Γ h hc.2
  | .ite ht he, Γ, h, hc => by
    rw [Stmt.allSubstmts_ite, Bool.and_eq_true, Bool.and_eq_true] at hc
    exact ⟨nondetGround_of_blockRel ht Γ h.1 hc.2.1, nondetGround_of_blockRel he Γ h.2 hc.2.2⟩
  | @Imperative.LoopElim.StmtRel.loop _ _ _ _ _ g body body' md n hb _, Γ, h, hc => by
    rw [Stmt.allSubstmts_loop, Bool.and_eq_true] at hc
    have hb' := nondetGround_of_blockRel hb Γ h hc.2
    have hh := nondetGround_havocs md (Block.carriedVars body) Γ fun x hx => by
      obtain ⟨hm, hd⟩ := List.mem_filter.1 hx
      exact carried_ground_block body Γ h hc.2 x hm (by simpa using hd)
    cases g <;>
      simp only [Stmt.loopPassive, LoopElim.havocBlock, LoopElim.enterAssume,
        LoopElim.exitAssume, Stmt.nondetGround, Block.nondetGround, HasPassiveCmds.assume,
        HasHavoc.havoc, CmdExt.nondetGround, List.cons_append, List.nil_append]
    all_goals exact ⟨⟨⟨hh, trivial, hb'⟩, hh, trivial, trivial⟩, trivial⟩

/-- Eliminating the loops of a call-free list whose every assignment writes a variable of a
    ground type keeps every assignment writing a variable of a ground type. -/
private theorem nondetGround_of_blockRel {ss ss' : List Statement} :
    Imperative.LoopElim.BlockRel lp ss ss' → ∀ Γ,
      Block.nondetGround GroundTy (fun _ => True) Γ ss →
      Block.allSubstmts Statement.isNotCall ss = Bool.true →
      Block.nondetGround GroundTy (fun _ => True) Γ ss'
  | .nil, _, h, _ => h
  | .cons hs hr, Γ, h, hc => by
    rw [Block.allSubstmts_cons, Bool.and_eq_true] at hc
    exact ⟨nondetGround_of_stmtRel hs Γ h.1 hc.1,
      typedDefinedVars_of_stmtRel hs ▸ nondetGround_of_blockRel hr _ h.2 hc.2⟩
end

/-- **Eliminating the loops of a call-free well-typed list keeps it well typed**
    (`Statements.WellTyped`, under the same typing of the names in scope at its entry). -/
theorem wellTyped_of_blockRel {Γ : VarTyping Expression} {ss ss' : List Statement}
    (hr : Imperative.LoopElim.BlockRel lp ss ss')
    (hnc : Block.allSubstmts Statement.isNotCall ss = Bool.true)
    (hw : Statements.WellTyped Γ ss) : Statements.WellTyped Γ ss' := by
  obtain ⟨⟨hrt, hc, hf⟩, N, hn⟩ := hw
  exact ⟨⟨rhsTyped_of_blockRel hr Γ hc hrt, condsTyped_of_blockRel hr hc,
      hr.fvarTypesWellAnnotated Core.not_getTypedFvars Core.true_getTypedFvars hf⟩,
    fun _ => True, nondetGround_of_blockRel hr Γ (nondetGround_all_block N ss Γ hrt hn) hnc⟩

/-- A list of commands is related to itself by loop elimination. -/
private theorem blockRel_cmds : ∀ cs : List Command,
    Imperative.LoopElim.BlockRel lp (cs.map Stmt.cmd) (cs.map Stmt.cmd)
  | [] => .nil
  | c :: cs => .cons (.cmd c) (blockRel_cmds cs)

/-- Loop elimination of two lists eliminates the loops of their concatenation. -/
private theorem blockRel_append {a a' b b' : List Statement} :
    Imperative.LoopElim.BlockRel lp a a' → Imperative.LoopElim.BlockRel lp b b' →
    Imperative.LoopElim.BlockRel lp (a ++ b) (a' ++ b')
  | .nil, hb => hb
  | .cons hs ha, hb => .cons hs (blockRel_append ha hb)

/-- The statements of a list of commands that are all base commands contain no call. -/
private theorem noCalls_cmds : ∀ cs : List Command, (∀ c ∈ cs, ∃ c₀, c = .cmd c₀) →
    Block.allSubstmts Statement.isNotCall (cs.map Stmt.cmd) = Bool.true
  | [], _ => Block.allSubstmts_nil _
  | c :: cs, h => by
    obtain ⟨c₀, rfl⟩ := h c List.mem_cons_self
    rw [List.map_cons, Block.allSubstmts_cons, Stmt.allSubstmts_cmd,
      noCalls_cmds cs fun c hc => h c (List.mem_cons_of_mem _ hc)]
    rfl

/-- The assumptions of a contract's clauses are base commands. -/
private theorem assumes_cmd (l : ListMap String (Procedure.Check)) :
    ∀ c ∈ (Check.assumes l : List Command), ∃ c₀, c = .cmd c₀ := by
  intro c hc
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc
  exact ⟨_, rfl⟩

/-- The assertions of a contract's clauses are base commands. -/
private theorem asserts_cmd (l : ListMap String (Procedure.Check)) :
    ∀ c ∈ (Check.asserts l : List Command), ∃ c₀, c = .cmd c₀ := by
  intro c hc
  obtain ⟨⟨_, ch⟩, -, rfl⟩ := List.mem_map.1 hc
  dsimp only
  split <;> exact ⟨_, rfl⟩

/-- Eliminating the loops of a call-free body keeps its contract-wrapped form well typed. -/
private theorem contractWrapped_wellTyped_of_blockRel {Γ : VarTyping Expression}
    {q : Core.Procedure}
    {ss ss' : List Statement} (hr : Imperative.LoopElim.BlockRel lp ss ss')
    (hnc : Statements.noCalls ss = Bool.true)
    (hw : Statements.WellTyped Γ (q.contractWrapped ss)) :
    Statements.WellTyped Γ (q.contractWrapped ss') := by
  unfold Imperative.Procedure.contractWrapped at hw ⊢
  refine wellTyped_of_blockRel (blockRel_append (blockRel_append (blockRel_cmds _) hr)
    (blockRel_cmds _)) ?_ hw
  rw [Block.allSubstmts_append, Block.allSubstmts_append, noCalls_cmds _ (assumes_cmd _),
    noCalls_cmds _ (asserts_cmd _)]
  simpa [Statements.noCalls] using hnc

/-- Loop elimination leaves the body of an obligation unit unchanged. -/
private theorem blockRel_eq_of_obligationUnit {q : Core.Procedure} {ss ss' : List Statement}
    {o : Bool} (hb : q.body = .structured ss o) (hr : Imperative.LoopElim.BlockRel lp ss ss')
    (hu : WP.isObligationUnit q = Bool.true) : ss' = ss := by
  unfold WP.isObligationUnit at hu
  rw [hb] at hu
  split at hu
  all_goals first
    | (rename_i heq; cases heq; rcases hr with _ | ⟨⟨⟩, ⟨⟩⟩; rfl)
    | cases hu

/-- A body whose loops eliminated give the body of an obligation unit is that body. -/
private theorem blockRel_eq_of_obligationUnit' {q : Core.Procedure} {ss ss' : List Statement}
    {o : Bool} (hr : Imperative.LoopElim.BlockRel lp ss ss')
    (hu : WP.isObligationUnit { q with body := .structured ss' o } = Bool.true) : ss = ss' := by
  unfold WP.isObligationUnit at hu
  split at hu
  all_goals first
    | (rename_i heq; cases heq; rcases hr with _ | ⟨⟨⟩, ⟨⟩⟩; rfl)
    | cases hu

/-- The loop-elimination phase keeps the contract-wrapped bodies of the procedures without type
    parameters of a call-free program typed for the WP phase (`MonoBodiesTyped`). -/
theorem loopElimPhase_bodiesTyped {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hnc : ProgramFact.noCalls.holds p)
    (hw : MonoBodiesTyped p) : MonoBodiesTyped p' := by
  intro q' md' body opq hq' hta hb'
  obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, he⟩ | ⟨hn, rfl⟩⟩ := loopElimPhase_decl h hq'
  · cases he
    obtain ⟨rfl, rfl⟩ : ss' = body ∧ o = opq := by simpa using hb'
    have hq := List.all_eq_true.1 hnc _ hd
    simp only [Decl.allStatements, Body.allStatements, Body.statements, hb] at hq
    have hw := hw q _ ss o hd hta hb
    have hqq : ({ q with body := .structured ss o } : Core.Procedure) = q := by
      cases q; cases hb; rfl
    by_cases hu : WP.isObligationUnit q = Bool.true
    · obtain rfl := blockRel_eq_of_obligationUnit hb hr hu
      rwa [hqq]
    · have hu' : WP.isObligationUnit { q with body := .structured ss' o } = Bool.false := by
        refine Bool.eq_false_iff.2 fun h' => hu ?_
        obtain rfl := blockRel_eq_of_obligationUnit' hr h'
        exact hqq ▸ h'
      simp only [hu, hu', Bool.false_eq_true, ite_false] at hw ⊢
      exact contractWrapped_wellTyped_of_blockRel (q := { q with body := .structured ss' o }) hr hq
        hw
  · exact hw q' md' body opq hd hta hb'


open Core.SeqTotalize (totalizeFactory_getElem? totLF) in
/-- A state keeping the start factory, totalized or not, has Boolean negation in its
    factory. -/
theorem boolNotInFactory_of_startFactoryKept {moreFns : Lambda.Factory CoreLParams}
    {s : Transform.CoreTransformState} {t : Bool} (h : StartFactoryKept moreFns t Bool.false s) :
    BoolNotInFactory s := by
  obtain ⟨F₀, hF₀, hk⟩ := h
  have hb : F₀["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func := by
    rw [Lambda.FactoryG.getElem?_addFactory hF₀, coreFactory_boolNot]
    rfl
  have hm : (Lambda.boolNotFunc (T := CoreLParams)).func.name.name ∈ Core.Factory :=
    Lambda.FactoryG.getElem?_some_implies_mem coreFactory_boolNot
  cases t
  · simp [BoolNotInFactory, hk _ _ hb (.inl rfl)]
  · simp [BoolNotInFactory, hk _ (Lambda.boolNotFunc (T := CoreLParams)).func
      (by simp only [ite_true]; rw [totalizeFactory_getElem?, hb]; simp [totLF, hm]) (.inl rfl)]

/-- Forgetting a procedure body keeps the functions a declaration declares. -/
theorem funcs_eraseBody (d : Decl) : (eraseBody d).funcs = d.funcs := by
  cases d <;> rfl

/-- The loop-elimination phase keeps the operators of every function declared. -/
theorem loopElimPhase_funcOpsDeclared {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p')
    (hp : ∀ i d, p.decls[i]? = some d → ∀ f ∈ d.funcs,
      ∀ e ∈ f.body.toList ++ f.axioms ++ f.preconditions.map (·.expr),
      ∀ o ∈ Lambda.LExpr.getOps e,
        ((runtimeFactoryOf s.factory (p.decls.take (i + 1)))[o.name]?).isSome) :
    ∀ i d, p'.decls[i]? = some d → ∀ f ∈ d.funcs,
      ∀ e ∈ f.body.toList ++ f.axioms ++ f.preconditions.map (·.expr),
      ∀ o ∈ Lambda.LExpr.getOps e,
        ((runtimeFactoryOf s'.factory (p'.decls.take (i + 1)))[o.name]?).isSome := by
  intro i d hd f hf
  have he := loopElimPhase_eraseBody h
  obtain ⟨d₀, hd₀, hed⟩ := Option.map_eq_some_iff.1
    (by rw [← List.getElem?_map, he, List.getElem?_map, hd]; rfl : (p.decls[i]?).map eraseBody = _)
  have hft : runtimeFactoryOf s'.factory (p'.decls.take (i + 1)) =
      runtimeFactoryOf s.factory (p.decls.take (i + 1)) := by
    rw [loopElimPhase_factory h, ← runtimeFactoryOf_map_eraseBody _ (p'.decls.take _),
      ← runtimeFactoryOf_map_eraseBody _ (p.decls.take _), List.map_take, List.map_take, he]
  rw [hft]
  exact hp i d₀ hd₀ f (by rw [← funcs_eraseBody d₀, hed, funcs_eraseBody]; exact hf)

/-- **Two programs equal up to procedure bodies, over the same factory, have the operators of
    their function measures declared alike** (`FuncMeasureOpsDeclared`). -/
theorem funcMeasureOpsDeclared_of_eraseBody {s s' : Transform.CoreTransformState}
    {p p' : Program} (he : p.decls.map eraseBody = p'.decls.map eraseBody)
    (hF : s'.factory = s.factory) (hp : FuncMeasureOpsDeclared s p) :
    FuncMeasureOpsDeclared s' p' := by
  intro i d hd f hf
  obtain ⟨d₀, hd₀, hed⟩ := Option.map_eq_some_iff.1
    (by rw [← List.getElem?_map, he, List.getElem?_map, hd]; rfl : (p.decls[i]?).map eraseBody = _)
  have hft : runtimeFactoryOf s'.factory (p'.decls.take (i + 1)) =
      runtimeFactoryOf s.factory (p.decls.take (i + 1)) := by
    rw [hF, ← runtimeFactoryOf_map_eraseBody _ (p'.decls.take _),
      ← runtimeFactoryOf_map_eraseBody _ (p.decls.take _), List.map_take, List.map_take, he]
  rw [hft]
  exact hp i d₀ hd₀ f (by rw [← funcs_eraseBody d₀, hed, funcs_eraseBody]; exact hf)

/-- **The loop-elimination phase keeps the operators of every function measure declared** up to
    its declaration (`FuncMeasureOpsDeclared`): it keeps the declarations other than procedure
    bodies and the state's factory. -/
theorem loopElimPhase_measureOpsDeclared {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hp : FuncMeasureOpsDeclared s p) :
    FuncMeasureOpsDeclared s' p' :=
  funcMeasureOpsDeclared_of_eraseBody (loopElimPhase_eraseBody h) (loopElimPhase_factory h) hp

/-- Forgetting procedure bodies keeps the datatypes a program declares. -/
theorem programDatatypes_eq_of_eraseBody {p p' : Program}
    (h : p.decls.map eraseBody = p'.decls.map eraseBody) :
    programDatatypes p = programDatatypes p' := by
  have he : ∀ {α : Type} (f : Decl → Option α), (∀ d, f (eraseBody d) = f d) →
      p.decls.filterMap f = p'.decls.filterMap f := fun f hf => by
    have hm : ∀ l : List Decl, l.filterMap f = (l.map eraseBody).filterMap f := fun l => by
      simp only [List.filterMap_map, Function.comp_def, hf]
    rw [hm p.decls, hm p'.decls, h]
  unfold programDatatypes
  exact he _ fun d => by cases d <;> rfl

/-- The loop-elimination phase names no function like a function of the factory the WP phase
    builds when its input names none. -/
theorem loopElimPhase_funcNamesFresh {moreFns : Lambda.Factory CoreLParams}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p')
    (hp : ∀ fac, wpFactory moreFns p = .ok fac → ∀ d ∈ p.decls, ∀ f ∈ d.funcs,
      fac[f.name.name]? = none) :
    ∀ fac, wpFactory moreFns p' = .ok fac → ∀ d ∈ p'.decls, ∀ f ∈ d.funcs,
      fac[f.name.name]? = none := by
  intro fac hfac d hd f hf
  have he := loopElimPhase_eraseBody h
  have hw : wpFactory moreFns p' = wpFactory moreFns p := by
    simp only [wpFactory, programDatatypes_eq_of_eraseBody he]
  obtain ⟨d₀, hd₀, hed⟩ := List.mem_map.1 (he ▸ List.mem_map_of_mem (f := eraseBody) hd)
  exact hp fac (hw ▸ hfac) d₀ hd₀ f (by rw [← funcs_eraseBody d₀, hed, funcs_eraseBody]; exact hf)

/-- A list of havocs modifies the variables it havocs. -/
private theorem modifiedVars_havocs (M : List Expression.Ident) (md : MetaData Expression) :
    Block.modifiedVars (M.map fun x => Stmt.cmd (P := Expression)
      (HasHavoc.havoc (P := Expression) (CmdT := Command) x md)) = M := by
  induction M with
  | nil => rfl
  | cons x M ih => exact congrArg (x :: ·) ih

mutual
/-- A statement with its loops eliminated modifies only variables the statement modifies. -/
private theorem modifiedVars_of_stmtRel {s s' : Statement}
    (h : Imperative.LoopElim.StmtRel lp s s') :
    ∀ x ∈ Stmt.modifiedVars s', x ∈ Stmt.modifiedVars s := by
  match h with
  | .cmd _ | .exit _ _ => exact fun _ h => h
  | .block hb => simpa [Stmt.modifiedVars] using modifiedVars_of_blockRel hb
  | .ite ht he =>
    intro x hx
    simp only [Stmt.modifiedVars, List.mem_append] at hx ⊢
    exact hx.imp (modifiedVars_of_blockRel ht x) (modifiedVars_of_blockRel he x)
  | @Imperative.LoopElim.StmtRel.loop _ _ _ _ _ g body body' md n hb _ =>
    intro x hx
    have hb := modifiedVars_of_blockRel hb
    have hc : ∀ x ∈ Block.carriedVars body, x ∈ Block.modifiedVars body :=
      fun x hx => (List.mem_filter.1 hx).1
    cases g <;>
      simp only [Stmt.loopPassive, LoopElim.havocBlock, LoopElim.enterAssume,
        LoopElim.exitAssume, Stmt.modifiedVars, Block.modifiedVars,
        HasPassiveCmds.assume, HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars,
        List.append_nil, List.nil_append, List.cons_append, List.mem_append] at hx ⊢
    all_goals rcases hx with (hx | hx) | hx
    all_goals first
      | exact hb x hx
      | exact hc x ((modifiedVars_havocs (Block.carriedVars body) md) ▸ hx)

/-- A list with its loops eliminated modifies only variables the list modifies. -/
theorem modifiedVars_of_blockRel {ss ss' : List Statement}
    (h : Imperative.LoopElim.BlockRel lp ss ss') :
    ∀ x ∈ Block.modifiedVars ss', x ∈ Block.modifiedVars ss := by
  match h with
  | .nil => exact fun _ h => h
  | .cons hs hr =>
    intro x hx
    simp only [Block.modifiedVars, List.mem_append] at hx ⊢
    exact hx.imp (modifiedVars_of_stmtRel hs x) (modifiedVars_of_blockRel hr x)
end

/-- The loop-elimination phase keeps every procedure body modifying only the procedure's
    outputs and its own locals. -/
theorem loopElimPhase_framesOK {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p')
    (hp : ∀ q md, Decl.proc q md ∈ p.decls →
      ∀ v ∈ Imperative.HasVarsImp.modifiedVars (P := Expression) q.body,
        v ∈ q.header.outputs.keys ++
          Imperative.HasVarsImp.definedVars (P := Expression) q.body false) :
    ∀ q md, Decl.proc q md ∈ p'.decls →
      ∀ v ∈ Imperative.HasVarsImp.modifiedVars (P := Expression) q.body,
        v ∈ q.header.outputs.keys ++
          Imperative.HasVarsImp.definedVars (P := Expression) q.body false := by
  intro q' md' hq' v hv
  obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, he⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl h hq'
  · cases he
    have hs := hp q _ hd v (by
      rw [hb]
      exact modifiedVars_of_blockRel hr v hv)
    rw [hb] at hs
    simp only [List.mem_append] at hs ⊢
    exact hs.imp_right fun hd => (hr.mem_definedVars false v).2 hd
  · exact hp q' md' hd v hv

/-- The loop-elimination phase keeps every postcondition reading only the procedure's entry
    scope. -/
theorem loopElimPhase_postScoped {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p')
    (hp : ∀ q md, Decl.proc q md ∈ p.decls → ∀ lc ∈ q.spec.postconditions.toList,
      ∀ x ∈ HasFvars.getFvars (P := Expression) lc.2.expr, x ∈ q.entryScope) :
    ∀ q md, Decl.proc q md ∈ p'.decls → ∀ lc ∈ q.spec.postconditions.toList,
      ∀ x ∈ HasFvars.getFvars (P := Expression) lc.2.expr, x ∈ q.entryScope := by
  intro q' md' hq'
  obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, he⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl h hq'
  · cases he
    exact hp q _ hd
  · exact hp q' md' hd

/-- The loop-elimination phase keeps every `distinct` declaration typed. -/
theorem loopElimPhase_distinctsTyped {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p')
    (hp : ∀ n es md, Decl.distinct n es md ∈ p.decls → ∃ τ : Lambda.LMonoTy, τ.IsGround ∧
      ∀ e ∈ es, Lambda.LExpr.freeVars e = [] ∧ Lambda.LExpr.typeCheck [] e = some τ) :
    ∀ n es md, Decl.distinct n es md ∈ p'.decls → ∃ τ : Lambda.LMonoTy, τ.IsGround ∧
      ∀ e ∈ es, Lambda.LExpr.freeVars e = [] ∧ Lambda.LExpr.typeCheck [] e = some τ := by
  intro n es md hd'
  obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, he⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl h hd'
  · cases he
  · exact hp n es md hd

/-- The loop-elimination phase keeps the constructors of the runtime factory before each
    procedure those of the state's factory. -/
theorem loopElimPhase_constrSortsKept {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p')
    (hp : ∀ n, ConstrSortsKept s.factory (runtimeFactoryOf s.factory (p.declsBeforeProcedure n))) :
    ∀ n, ConstrSortsKept s'.factory
      (runtimeFactoryOf s'.factory (p'.declsBeforeProcedure n)) := fun n => by
  rw [runtimeFactoryOf_eq_of_eraseBody (loopElimPhase_eraseBody h).symm, loopElimPhase_factory h]
  exact hp n

/-- The loop-elimination phase keeps every program function well formed over the factory of
    the program's declarations. -/
theorem loopElimPhase_programFuncsWF {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hp : ProgramFuncsWF s p) :
    ProgramFuncsWF s' p' := by
  intro d hd f hf
  have he := loopElimPhase_eraseBody h
  have hfac : runtimeFactoryOf s'.factory p'.decls = runtimeFactoryOf s.factory p.decls := by
    rw [loopElimPhase_factory h, ← runtimeFactoryOf_map_eraseBody _ p'.decls, ← he,
      runtimeFactoryOf_map_eraseBody]
  obtain ⟨d₀, hd₀, hed⟩ := List.mem_map.1 (he ▸ List.mem_map_of_mem (f := eraseBody) hd)
  rw [hfac]
  exact hp d₀ hd₀ f (by rw [← funcs_eraseBody d₀, hed, funcs_eraseBody]; exact hf)





/-- The loop-elimination phase keeps the axioms and `distinct` declarations before every
    procedure free of type variables. -/
theorem loopElimPhase_axiomsTyVarFree {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p')
    (hp : ∀ n, ∀ d ∈ p.declsBeforeProcedure n, ∀ e ∈ assumedExprs d,
      Lambda.annotTyVars e = []) :
    ∀ n, ∀ d ∈ p'.declsBeforeProcedure n, ∀ e ∈ assumedExprs d,
      Lambda.annotTyVars e = [] := by
  intro n d hd
  have hb := (declsBeforeProcedure_map_eraseBody p n).trans
    (loopElimPhase_eraseBody h ▸ (declsBeforeProcedure_map_eraseBody p' n).symm)
  obtain ⟨d₀, hd₀, hed⟩ := List.mem_map.1 (hb ▸ List.mem_map_of_mem (f := eraseBody) hd)
  have ha : ∀ d, assumedExprs (eraseBody d) = assumedExprs d := fun d => by cases d <;> rfl
  rw [← ha d, ← hed, ha]
  exact hp n d₀ hd₀

/-- An instance of a procedure whose body has its loops eliminated is an instance of the
    procedure, with the instance's body the procedure's under the instance's type substitution,
    its loops eliminated. -/
theorem instantiateTypes_of_blockRel' {q : Core.Procedure} {ss ss' : List Statement} {o : Bool}
    (hb : q.body = .structured ss o) (hr : Imperative.LoopElim.BlockRel lp ss ss')
    {tys : List Expression.Ty} {qi' : Core.Procedure}
    (hi : Core.Procedure.instantiateTypes { q with body := .structured ss' o } tys = some qi') :
    ∃ S qi, q.instantiateTypes tys = some qi ∧
      qi.body = .structured (mapStmtsTys (LMonoTy.subst S) ss) o ∧
      qi' = { qi with body := .structured (mapStmtsTys (LMonoTy.subst S) ss') o } := by
  obtain ⟨qi, hqi, -⟩ := instantiateTypes_spec (q := q) (q' := { q with body := .structured ss' o })
    rfl rfl (initTypesMono_of_blockRel hb hr) hi
  obtain ⟨S, hqb, hi'⟩ := instantiateTypes_of_blockRel hb hr hqi
  exact ⟨S, qi, hqi, hqb, Option.some.inj (hi.symm.trans hi')⟩

/-- Eliminating the loops of a body keeps its contract-wrapped form def-use well formed, over
    declared operators that include Boolean negation. -/
private theorem contractWrapped_defUse_of_blockRel {q : Core.Procedure} {ss ss' : List Statement}
    {D df : Expression.Ident → Bool} (hr : Imperative.LoopElim.BlockRel lp ss ss')
    (hnot : df ⟨"Bool.Not", ()⟩ = Bool.true)
    (hw : Block.defUseWellFormed D df (q.contractWrapped ss) = Bool.true) :
    Block.defUseWellFormed D df (q.contractWrapped ss') = Bool.true :=
  (blockRel_append (blockRel_append (blockRel_cmds _) hr) (blockRel_cmds _)).defUseWellFormed
    Core.not_getFvars
    (fun g o ho => (Core.not_getOps g o ho).imp_right fun (he : o = ⟨"Bool.Not", ()⟩) => he ▸ hnot)
    (by simp [HasBool.tt, Core.true, HasFvars.getFvars, LExpr.boolConst])
    (by simp [HasBool.tt, Core.true, HasOps.getOps, LExpr.boolConst]) hw

/-- The loop-elimination phase keeps the contract-wrapped body of every instance of every
    procedure def-use well formed, when the state's factory has Boolean negation. -/
theorem loopElimPhase_bodiesDefUse {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hnot : BoolNotInFactory s)
    (hp : ∀ q md, Decl.proc q md ∈ p.decls → ∀ tys qi body opq,
      q.instantiateTypes tys = some qi → qi.body = .structured body opq →
      ∃ D, Block.defUseWellFormed D (fun o : Expression.Ident =>
        ((runtimeFactoryOf s.factory (p.declsBeforeProcedure q.header.name.name))[o.name]?).isSome)
        (qi.contractWrapped body) = Bool.true) :
    ∀ q md, Decl.proc q md ∈ p'.decls → ∀ tys qi body opq,
      q.instantiateTypes tys = some qi → qi.body = .structured body opq →
      ∃ D, Block.defUseWellFormed D (fun o : Expression.Ident =>
        ((runtimeFactoryOf s'.factory
          (p'.declsBeforeProcedure q.header.name.name))[o.name]?).isSome)
        (qi.contractWrapped body) = Bool.true := by
  intro q' md' hq' tys qi' body opq hi hb'
  rw [loopElimPhase_factory h, ← runtimeFactoryOf_eq_of_eraseBody (loopElimPhase_eraseBody h)]
  obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, he⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl h hq'
  · cases he
    obtain ⟨S, qi, hqi, hqb, rfl⟩ := instantiateTypes_of_blockRel' hb hr hi
    obtain ⟨rfl, rfl⟩ : mapStmtsTys (LMonoTy.subst S) ss' = body ∧ o = opq := by simpa using hb'
    obtain ⟨D, hD⟩ := hp q _ hd tys qi _ o hqi hqb
    exact ⟨D, contractWrapped_defUse_of_blockRel (q := qi) (hr.mapStmtsTys_subst S)
      (runtimeFactoryOf_isSome.2 (.inl hnot)) hD⟩
  · exact hp q' md' hd tys qi' body opq hi hb'

/-- The loop-elimination phase keeps the contract-wrapped bodies of the ground instances of the
    polymorphic procedures of a call-free program well typed (`PolyBodiesTyped`). -/
theorem loopElimPhase_polyBodiesTyped {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hnc : ProgramFact.noCalls.holds p)
    (hp : PolyBodiesTyped p) : PolyBodiesTyped p' := by
  intro q' md' hq' hta tys qi' hi hg body opq hb'
  obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, he⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl h hq'
  · cases he
    obtain ⟨S, qi, hqi, hqb, rfl⟩ := instantiateTypes_of_blockRel' hb hr hi
    obtain ⟨rfl, rfl⟩ : mapStmtsTys (LMonoTy.subst S) ss' = body ∧ o = opq := by simpa using hb'
    have hq := List.all_eq_true.1 hnc _ hd
    simp only [Decl.allStatements, Body.allStatements, Body.statements, hb] at hq
    exact contractWrapped_wellTyped_of_blockRel (q := qi) (hr.mapStmtsTys_subst S)
      ((noCalls_mapStmtsTys _ ss).trans hq) (hp q _ hd hta tys qi hqi hg _ o hqb)
  · exact hp q' md' hd hta tys qi' hi hg body opq hb'

/-- Core's Boolean negation is the literal of the negated value on a Boolean literal, and the
    application of `Bool.Not` at `bool → bool` otherwise. -/
theorem not_cases (g : Expression.Expr) :
    (∃ m b, g = .const m (.boolConst b) ∧
      HasBoolOps.not (P := Expression) g = .const m (.boolConst (!b))) ∨
    HasBoolOps.not (P := Expression) g =
      .app coreLoc (.op default ⟨"Bool.Not", ()⟩ (some (LMonoTy.arrow .bool .bool))) g := by
  cases g with
  | const m c =>
    cases c <;> first | exact .inl ⟨_, _, rfl, rfl⟩ | exact .inr rfl
  | _ => exact .inr rfl

/-- **A negation keeps the selected operators annotated over the type variables `A`**
    (`OpsOver`): it is a literal, or an application of `Bool.Not`, whose
    annotation `bool → bool` is ground. -/
private theorem opsOver_not' {N A : String → Prop} {g : Expression.Expr} (h : OpsOver N A g) :
    OpsOver N A (HasBoolOps.not (P := Expression) g) := by
  rcases not_cases g with ⟨m, b, rfl, he⟩ | he <;> rw [he]
  · intro x hx
    simp [opNodes] at hx
  · intro x hx
    simp only [opNodes, List.mem_append, List.mem_singleton] at hx
    rcases hx with rfl | hx
    · intro _ t ht a ha
      cases ht
      exact absurd ha List.not_mem_nil
    · exact h x hx

/-- **`loopElim` keeps the selected operators annotated over the type parameters of their
    declaration** (`ProgOpsOver`): it rewrites each structured body into one whose new
    expressions are the body's, their negations and `true` (`exprs_of_blockRel`), and keeps
    every other declaration (`loopElimPhase_decl`). -/
private theorem loopElim_opsOverAll {N : String → Prop} {s s' : Transform.CoreTransformState}
    {p p' : Program} (hr : loopElimPipelinePhase.Runs s p s' p') (h : ProgOpsOver N p) :
    ProgOpsOver N p' := by
  have hk : ∀ d' ∈ p'.decls, (∀ q md, d' ≠ .proc q md) → d' ∈ p.decls := fun d' hd' hnp => by
    obtain ⟨d, hdm, ⟨q, md, ss, ss', o, rfl, -, -, rfl⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl hr hd'
    · exact (hnp _ _ rfl).elim
    · exact hdm
  have hf : ∀ d ∈ p'.decls, ∀ f ∈ d.funcs, d ∈ p.decls := fun d hd f hf =>
    hk d hd (by rintro q md rfl; simp [Decl.funcs] at hf)
  refine ⟨fun q' md' hq' => ?_, fun d hd f hf' => h.funcs d (hf d hd f hf') f hf',
    fun a md ha => h.axioms a md (hk _ ha nofun),
    fun n es md hd => h.distinct n es md (hk _ hd nofun),
    fun d hd f hf' => h.names d (hf d hd f hf') f hf'⟩
  obtain ⟨d, hdm, ⟨q, md, ss, ss', o, rfl, hb, hrel, he⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl hr hq'
  · cases he
    obtain ⟨hc, hbd⟩ := h.procs q _ hdm
    refine ⟨hc, fun ss₁ o₁ hb₁ => ?_⟩
    cases hb₁
    exact exprs_of_blockRel (fun _ hg => opsOver_not' hg) (fun _ h => absurd h List.not_mem_nil)
      hrel (hbd ss o hb)
  · exact h.procs q' md' hdm

/-- The negation of an expression annotated over `A` is annotated over `A`. -/
private theorem tyVarsIn_not' {A : String → Prop} {g : Expression.Expr} (h : TyVarsIn A g) :
    TyVarsIn A (HasBoolOps.not (P := Expression) g) := by
  intro a ha
  rcases not_cases g with ⟨m, b, rfl, he⟩ | he <;> rw [he] at ha
  · simp [annotTyVars] at ha
  · simp only [annotTyVars, exprAnnotTys, List.flatMap_append, List.mem_append] at ha
    rcases ha with ha | ha
    · simp [LMonoTy.arrow, LMonoTy.bool, LMonoTy.freeVars, LMonoTys.freeVars] at ha
    · exact h a ha

/-- Havocs declare no type. -/
private theorem havocs_declTys' {p : LTy → Prop} {md : MetaData Expression} :
    ∀ M : List Expression.Ident,
      Statements.AllDeclTys p (M.map fun x => Stmt.cmd (HasHavoc.havoc x md))
  | [] => trivial
  | _ :: M => ⟨trivial, havocs_declTys' M⟩

mutual
/-- Eliminating the loops of a statement keeps the types it declares at. -/
private theorem stmtRel_declTys' {p : LTy → Prop} : ∀ {s s' : Statement},
    Imperative.LoopElim.StmtRel lp s s' → Statement.AllDeclTys p s → Statement.AllDeclTys p s'
  | _, _, .cmd _, h => h
  | _, _, .exit _ _, h => h
  | _, _, .block hr, h => blockRel_declTys' hr h
  | _, _, .ite ht he, h => ⟨blockRel_declTys' ht h.1, blockRel_declTys' he h.2⟩
  | _, _, .loop (g := g) _ hr _, h => by
    have hb := blockRel_declTys' hr h
    cases g <;>
      exact ⟨⟨⟨havocs_declTys' _, trivial, hb⟩, havocs_declTys' _, trivial, trivial⟩, trivial⟩

/-- Eliminating the loops of a statement list keeps every type it declares at satisfying `p`. -/
private theorem blockRel_declTys' {p : LTy → Prop} : ∀ {ss ss' : Statements},
    Imperative.LoopElim.BlockRel lp ss ss' → Statements.AllDeclTys p ss →
      Statements.AllDeclTys p ss'
  | _, _, .nil, _ => trivial
  | _, _, .cons hs hr, h => ⟨stmtRel_declTys' hs h.1, blockRel_declTys' hr h.2⟩
end

/-- **`loopElim` keeps every annotation and declared type of a procedure over its type parameters**
    (`ProgProcAnnotsOver`): it keeps every procedure header; a rewritten
    body's new expressions are the body's, their negations, whose operator is annotated at a
    ground type, and `true`; and it declares no type the body does not. -/
theorem loopElim_procAnnotsOver {s s' : Transform.CoreTransformState} {p p' : Program}
    (hr : loopElimPipelinePhase.Runs s p s' p') (h : ProgProcAnnotsOver p) :
    ProgProcAnnotsOver p' := by
  intro q' md' hq'
  obtain ⟨d, hdm, ⟨q, md, ss, ss', o, rfl, hb, hrel, he⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl hr hq'
  · cases he
    obtain ⟨hc, hbd, hpar, hdecl⟩ := h q _ hdm
    refine ⟨hc, fun ss₁ o₁ hb₁ => ?_, hpar, fun ss₁ o₁ hb₁ => ?_⟩
    · cases hb₁
      exact exprs_of_blockRel (fun _ hg => tyVarsIn_not' hg)
        (fun _ h => by simp [annotTyVars, HasBool.tt, Core.true, LExpr.boolConst] at h) hrel
        (hbd ss o hb)
    · cases hb₁
      exact blockRel_declTys' hrel (hdecl ss o hb)
  · exact h q' md' hdm

/-- **Loop elimination keeps the operators of every axiom, lemma and `distinct` declaration
    declared before it** (`PropOpsDeclared`): each stays a function of the runtime factory over the
    state's factory of the declarations before it. -/
theorem _root_.Core.Specification.Analysis.WPPipeline.loopElim_propOpsDeclared
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : Core.loopElimPipelinePhase.Runs s p s' p') (hp : PropOpsDeclared s p) :
    PropOpsDeclared s' p' :=
  PropOpsDeclared.of_eraseBody (LoopElim.loopElimPhase_eraseBody h)
    (fun _ hn => LoopElim.loopElimPhase_factory h ▸ hn) hp

end Core.Specification.Analysis.WPPipeline.LoopElim

end -- public section
