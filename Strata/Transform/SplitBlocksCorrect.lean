/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.SplitBlocksProps
public import Strata.Languages.Core.Analysis.DeductiveVerificationProps
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.FactorySwap
import all Strata.Transform.SplitBlocks
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import Strata.DL.Lambda.LExprCtorsInProps
import Strata.Util.ListUtilsProps
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Imperative.CmdSemantics

/-! # Correctness of splitting procedure blocks and recursive function blocks

Under Core semantics every run is over a model of the factory visible before its procedure, and
a model of a factory is a model of the same factory with other recursion marks and termination
measures. So neither split changes which assertions hold on every run.

Key definitions:
- `Lambda.FactoryAlike` — factories whose functions under every name are alike.
- `Core.SplitBlocks.ProgramsAlike` — programs with the same procedures, alike factories and the
  same axioms before every procedure, and declarations grouped into runs that stand for each
  other.

Key theorems:
- `Core.SplitBlocks.ProgramsAlike.deductiveVerification`,
  `Core.SplitBlocks.ProgramsAlike.verdictCorrect_valid` — results that are deductive
  verification of one program are deductive verification of a program standing for it, and
  assertions valid on every run carry over.
- `Core.SplitBlocks.procedureAssertsValidOnTraces_congr` — procedure correctness depends on a
  program only through its procedures, the factory before the procedure and its axioms.
- `Core.SplitBlocks.splitProcBlocks_findProcByString?`,
  `Core.SplitBlocks.splitProcBlocks_factoryBeforeProcedure`,
  `Core.SplitBlocks.splitProcBlocks_axiomsBefore` — splitting procedure blocks keeps the
  procedures, the factory before every procedure and the axioms it assumes.
- `Core.SplitBlocks.splitProcBlocks_correct` — splitting procedure blocks preserves procedure
  correctness and deductive verification in both directions.
- `Core.SplitBlocks.splitFuncBlocks_correct` — splitting recursive function blocks preserves
  deductive verification and the assertions valid on every run, in both directions. -/

public section

/-! ## Factories with other recursion marks and measures -/

namespace Lambda

variable {T : LExprParams} [DecidableEq T.IDMeta]

/-- **`G` has the functions of `F` up to recursion marks and measures**: every name finds
    functions alike (`LFuncG.Alike`) in both, or nothing in both. -/
abbrev FactoryAlike (F G : Factory T) : Prop :=
  ∀ n : String, Option.Rel LFuncG.Alike F[n]? G[n]?

omit [DecidableEq T.IDMeta] in
/-- An option related to `some b` is `some a` for an `a` related to `b`. -/
private theorem optionRel_some_right {α β : Type _} {r : α → β → Prop} {o : Option α} {b : β}
    (h : Option.Rel r o (some b)) : ∃ a, o = some a ∧ r a b := by
  cases h
  exact ⟨_, rfl, ‹_›⟩

omit [DecidableEq T.IDMeta] in
/-- Options related by `r` are related by the converse of `r` the other way round. -/
private theorem optionRel_symm {α : Type _} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a)
    {o o' : Option α} (h : Option.Rel r o o') : Option.Rel r o' o := by
  cases h with
  | some h => exact .some (hr _ _ h)
  | none => exact .none

omit [DecidableEq T.IDMeta] in
/-- Every optional function is related to itself by `LFuncG.Alike`. -/
private theorem LFuncG.Alike.optionRel_refl (o : Option (LFunc T)) : Option.Rel LFuncG.Alike o o := by
  cases o with
  | some f => exact .some (.refl f)
  | none => exact .none

omit [DecidableEq T.IDMeta] in
/-- Every factory is alike to itself. -/
private theorem FactoryAlike.refl (F : Factory T) : FactoryAlike F F :=
  fun n => LFuncG.Alike.optionRel_refl F[n]?

omit [DecidableEq T.IDMeta] in
/-- **Adding functions keeps factories alike**, when each name finds functions alike in both
    lists of added functions, or nothing in both. -/
private theorem FactoryAlike.foldl_pushIfNew {F G : Factory T} (h : FactoryAlike F G)
    {L L' : List (LFunc T)}
    (hL : ∀ n : String, Option.Rel LFuncG.Alike (L.find? (·.name.name == n))
      (L'.find? (·.name.name == n))) :
    FactoryAlike (L.foldl FactoryG.pushIfNew F) (L'.foldl FactoryG.pushIfNew G) := by
  intro n
  rw [FactoryG.getElem?_foldl_pushIfNew, FactoryG.getElem?_foldl_pushIfNew]
  have hn := h n
  revert hn
  generalize F[n]? = a
  generalize G[n]? = b
  intro hn
  cases hn with
  | some hr => exact .some hr
  | none => exact hL n

omit [DecidableEq T.IDMeta] in
/-- Alike factories are alike the other way round. -/
private theorem FactoryAlike.symm {F G : Factory T} (h : FactoryAlike F G) : FactoryAlike G F :=
  fun n => optionRel_symm (fun _ _ => LFuncG.Alike.symm) (h n)

omit [DecidableEq T.IDMeta] in
/-- A function the second of two alike factories finds is alike to one the first finds. -/
private theorem FactoryAlike.getElem?_right {F G : Factory T} (h : FactoryAlike F G) {n : String}
    {g : LFunc T} (hg : G[n]? = some g) : ∃ f, F[n]? = some f ∧ f.Alike g := by
  have hr := h n
  rw [hg] at hr
  exact optionRel_some_right hr

omit [DecidableEq T.IDMeta] in
/-- Alike factories hold the same names. -/
private theorem FactoryAlike.mem_iff {F G : Factory T} (h : FactoryAlike F G) {n : String} :
    n ∈ G ↔ n ∈ F := by
  rw [FactoryG.mem_iff_getElem?_isSome, FactoryG.mem_iff_getElem?_isSome]
  have hr := h n
  revert hr
  generalize F[n]? = a
  generalize G[n]? = b
  intro hr
  cases hr <;> rfl

omit [DecidableEq T.IDMeta] in
/-- A function of the second of two alike factories is alike to one of the first. -/
private theorem FactoryAlike.mem_right {F G : Factory T} (h : FactoryAlike F G) {g : LFunc T}
    (hg : g ∈ G.toArray) : ∃ f ∈ F.toArray, f.Alike g := by
  obtain ⟨f, hf, hr⟩ := h.getElem?_right (FactoryG.getElem?_eq_some_iff'.2 ⟨hg, rfl⟩)
  exact ⟨f, (FactoryG.getElem?_eq_some_iff'.1 hf).1, hr⟩

omit [DecidableEq T.IDMeta] in
/-- A ground constructor of the second of two alike factories is one of the first. -/
private theorem FactoryAlike.isGroundConstr {F G : Factory T} (h : FactoryAlike F G)
    (n : String) (as : List LSort) (s : LSort) (hG : G.isGroundConstr n as s = true) :
    F.isGroundConstr n as s = true := by
  simp only [FactoryG.isGroundConstr] at hG ⊢
  cases hg : G[n]? with
  | none => simp [hg] at hG
  | some g =>
    obtain ⟨f, hf, _, _, rfl⟩ := h.getElem?_right hg
    simpa [hf, hg] using hG

omit [DecidableEq T.IDMeta] in
/-- Alike factories have the same datatype sorts. -/
private theorem FactoryAlike.isDatatypeSort_iff {F G : Factory T} (h : FactoryAlike F G)
    (s : LSort) : G.IsDatatypeSort s ↔ F.IsDatatypeSort s := by
  constructor
  · rintro ⟨g, hg, hc, vt, hs⟩
    obtain ⟨f, hf, _, _, rfl⟩ := h.mem_right hg
    exact ⟨f, hf, hc, vt, hs⟩
  · rintro ⟨f, hf, hc, vt, hs⟩
    obtain ⟨_, hg, _, _, rfl⟩ := h.symm.mem_right hf
    exact ⟨_, hg, hc, vt, hs⟩

/-- **A model of `F` is a model of a factory alike to it** (`FactoryAlike`), with the same
    interpretations of type constructors and operators. -/
@[expose] noncomputable def Interp.alike {F G : Factory T} (h : FactoryAlike F G)
    (I : Interp F) : Interp G where
  tcInterp := I.tcInterp
  opInterp := I.opInterp
  allInhabited := I.allInhabited
  interpConsistent := by
    refine ⟨fun n hn b hb => ?_, fun n hn ce hc => ?_⟩
    · obtain ⟨f, hf, _, _, he⟩ := h.getElem?_right (FactoryG.getElem?_of_mem hn)
      rw [he] at hb ⊢
      exact (I.defHolds hf).1 b hb
    · obtain ⟨f, hf, _, _, he⟩ := h.getElem?_right (FactoryG.getElem?_of_mem hn)
      rw [he] at hc ⊢
      exact LFuncG.InterpConsistentEval.mono (F := F)
        (fun _ he => LExpr.ctorsIn_mono (h.isGroundConstr) he) ((I.defHolds hf).2.1 ce hc)
  axiomsSatisfied := by
    intro n hn ax hax
    obtain ⟨f, hf, _, _, he⟩ := h.getElem?_right (FactoryG.getElem?_of_mem hn)
    rw [he] at hax
    exact (I.defHolds hf).2.2 ax hax
  constrConsistent := by
    have hC := I.constrConsistent
    refine ⟨fun g1 g2 h1 h2 c1 c2 hne => ?_, fun g hg hc => ?_, fun P hP s v hs => ?_⟩
    · obtain ⟨f1, hf1, _, _, rfl⟩ := h.mem_right h1
      obtain ⟨f2, hf2, _, _, rfl⟩ := h.mem_right h2
      exact hC.constr_disjoint f1 f2 hf1 hf2 c1 c2 hne
    · obtain ⟨f, hf, _, _, rfl⟩ := h.mem_right hg
      exact hC.constr_injective f hf hc
    · refine hC.constr_induction (fun s v => G.IsDatatypeSort s → P s v)
        (fun f hf hc vt args ha _ => ?_) s v ((h.isDatatypeSort_iff s).1 hs) hs
      obtain ⟨_, hg, _, _, rfl⟩ := h.symm.mem_right hf
      exact hP _ hg hc vt args (ha.imp fun _ _ hx hG => hx ((h.isDatatypeSort_iff _).1 hG) hG)

/-- **A runtime factory carried to a factory alike to its own** (`Interp.alike`), with the same
    sorts of residual type variables. -/
@[expose] noncomputable def ModeledFactory.alike (M : ModeledFactory T) {G : Factory T}
    (h : FactoryAlike M.factory G) : ModeledFactory T :=
  ⟨G, M.model.alike h, M.tyVarVal⟩

/-- The runtime factory `M` carried to `G` when `G` is alike to `M`'s factory
    (`ModeledFactory.alike`), and `M` itself otherwise. -/
@[expose] noncomputable def ModeledFactory.alikeTo (G : Factory T) (M : ModeledFactory T) :
    ModeledFactory T :=
  open Classical in
  if h : FactoryAlike M.factory G then M.alike h else M

/-- `ModeledFactory.alikeTo` carries a runtime factory whose factory is alike to `G`. -/
private theorem ModeledFactory.alikeTo_of_alike {G : Factory T} {M : ModeledFactory T}
    (h : FactoryAlike M.factory G) : M.alikeTo G = M.alike h := by
  unfold ModeledFactory.alikeTo
  exact dite_eq_left h

end Lambda

/-! ## Runs over a factory alike to the entry's -/

namespace Core

open Lambda Imperative Strata.Logic

/-- **Carrying runtime factories to a factory alike to theirs keeps what Core's semantics reads
    of them**: evaluation, values, typed values and the Boolean values. -/
private theorem factoryMapPreservesSemantics_alikeTo (G : Lambda.Factory CoreLParams) :
    FactoryMapPreservesSemantics (P := Expression) (ModeledFactory.alikeTo G) where
  eval f := by
    unfold ModeledFactory.alikeTo
    split <;> rfl
  value f := by
    unfold ModeledFactory.alikeTo
    split <;> rfl
  valueOfTy f := by
    unfold ModeledFactory.alikeTo
    split <;> rfl
  ttVal f := by
    unfold ModeledFactory.alikeTo
    split <;> rfl
  ffVal f := by
    unfold ModeledFactory.alikeTo
    split <;> rfl

/-- A runtime factory carried to a factory `G` alike to its own is over `G`. -/
private theorem alikeTo_factory {G : Lambda.Factory CoreLParams} {M : Expression.Factory}
    (h : FactoryAlike M.factory G) : (M.alikeTo G).factory = G := by
  rw [ModeledFactory.alikeTo_of_alike h]
  rfl

/-- The factory laws carry to a runtime factory carried to an alike factory: it evaluates as
    the original does. -/
private theorem wellFormedSemanticEval_alike {M : Expression.Factory}
    {G : Lambda.Factory CoreLParams} (h : FactoryAlike M.factory G)
    (hw : WellFormedSemanticEval (P := Expression) M) :
    WellFormedSemanticEval (P := Expression) (M.alike h) :=
  ⟨⟨hw.var, ⟨hw.val.1, hw.val.2, hw.val.3⟩, hw.exprCongr, hw.rename⟩, hw.bool, ⟨hw.int.1⟩,
    hw.mono⟩

/-- The block condition carries to a runtime factory carried to an alike factory. -/
private theorem blockInitEnvWF_alike {params : Logic.InitEnvWFParams} {ss : Statements}
    {σ : CoreStore} {M : Expression.Factory} {G : Lambda.Factory CoreLParams}
    (h : FactoryAlike M.factory G) (hwf : Logic.BlockInitEnvWF params ss ⟨σ, M⟩) :
    Logic.BlockInitEnvWF params ss ⟨σ, M.alike h⟩ :=
  { hwf with
    toWellFormedSemanticEval := wellFormedSemanticEval_alike h hwf.toWellFormedSemanticEval
    runtimeFactoryDeclared := fun f hf => hwf.runtimeFactoryDeclared f (h.mem_iff.1 hf) }

/-- The CFG condition carries to a runtime factory carried to an alike factory. -/
private theorem cfgInitEnvWF_alike {params : Logic.InitEnvWFParams} {cfg : DetCFG}
    {σ : CoreStore} {M : Expression.Factory} {G : Lambda.Factory CoreLParams}
    (h : FactoryAlike M.factory G) (hwf : Logic.CFGInitEnvWF params cfg ⟨σ, M⟩) :
    Logic.CFGInitEnvWF params cfg ⟨σ, M.alike h⟩ :=
  { hwf with
    toWellFormedSemanticEval := wellFormedSemanticEval_alike h hwf.toWellFormedSemanticEval
    runtimeFactoryDeclared := fun f hf => hwf.runtimeFactoryDeclared f (h.mem_iff.1 hf) }

/-- **A procedure's entry condition carries to a runtime factory carried to an alike
    factory.** -/
private theorem procEnvWF_alikeTo {params : Logic.InitEnvWFParams} {proc : Procedure} {σ : CoreStore}
    {M : Expression.Factory} {G : Lambda.Factory CoreLParams} (h : FactoryAlike M.factory G)
    (hwf : Specification.ProcEnvWF params proc ⟨σ, M⟩) :
    Specification.ProcEnvWF params proc ⟨σ, M.alikeTo G⟩ := by
  rw [ModeledFactory.alikeTo_of_alike h]
  exact { hwf with
    toWellFormedSemanticEval := wellFormedSemanticEval_alike h hwf.toWellFormedSemanticEval
    structuredBodyWF := fun ss opq hb => blockInitEnvWF_alike h (hwf.structuredBodyWF ss opq hb)
    cfgBodyWF := fun cfg opq hb => cfgInitEnvWF_alike h (hwf.cfgBodyWF cfg opq hb) }

variable {φ : Expression.Factory → Expression.Factory}

/-- A condition holds when evaluated as its image under a factory map that preserves the
    semantics does. -/
private theorem evalInterp_holds_mapFactory (hφ : FactoryMapPreservesSemantics (P := Expression) φ)
    (w : Unit) (c : EventArg Expression) :
    BigStep.evalInterp.holds w (c.mapFactory φ) ↔ BigStep.evalInterp.holds w c := by
  have he : Lambda.LExpr.denoteEval (φ c.factory) c.store c.expr =
      Lambda.LExpr.denoteEval c.factory c.store c.expr :=
    congrFun (congrFun (hφ.eval c.factory) c.store) c.expr
  simp only [BigStep.evalInterp, EventArg.mapFactory, hφ.ttVal, he]

/-- Assertion validity from accumulated assumptions is that of the trace with its factories
    mapped by a factory map that preserves the semantics. -/
private theorem assertionsValidFromP_map (hφ : FactoryMapPreservesSemantics (P := Expression) φ)
    (keep : EventArg Expression → Prop) (hk : ∀ c, keep (c.mapFactory φ) ↔ keep c) :
    ∀ (t acc : Trace Expression),
      Trace.AssertionsValidFromP Expression BigStep.evalInterp keep
          (acc.map (Event.mapFactory φ)) (t.map (Event.mapFactory φ)) ↔
        Trace.AssertionsValidFromP Expression BigStep.evalInterp keep acc t
  | [], _ => Iff.rfl
  | .assume c :: rest, acc => by
    have ih := assertionsValidFromP_map hφ keep hk rest (acc ++ [.assume c])
    simpa only [List.map_cons, Trace.AssertionsValidFromP, List.map_append, List.map_nil,
      Event.mapFactory] using ih
  | .assert c :: rest, acc | .check c :: rest, acc => by
    simp only [List.map_cons, Trace.AssertionsValidFromP, Event.mapFactory]
    refine and_congr (imp_congr (hk c) (forall_congr' fun w => imp_congr ?_
      (evalInterp_holds_mapFactory hφ w c))) (assertionsValidFromP_map hφ keep hk rest acc)
    exact (Trace.AssumptionsHold.mapFactory_iff fun e _ =>
      (evalInterp_holds_mapFactory hφ w e.condition).symm).symm
  | .cover c :: rest, acc => by
    simpa only [List.map_cons, Trace.AssertionsValidFromP, Event.mapFactory] using
      assertionsValidFromP_map hφ keep hk rest acc

/-- **A trace reflects the validity of its image under a factory map that preserves the
    semantics**: an assertion valid on the image is valid on the trace. -/
private theorem validityReflected_map (hφ : FactoryMapPreservesSemantics (P := Expression) φ)
    (t : Trace Expression) :
    Strata.Analysis.ValidityReflected BigStep.evalInterp t (t.map (Event.mapFactory φ)) :=
  fun _ ha => (assertionsValidFromP_map hφ _ (fun _ => Iff.rfl) t []).1 ha

/-- **The runs of a statement over a runtime factory are overapproximated by those over its
    image** under a factory map that preserves the semantics, for validity. -/
private theorem core_runsOverapproximate_mapFactory (hφ : FactoryMapPreservesSemantics (P := Expression) φ)
    (π : String → Option Procedure) (s : Statement) (ρ : Imperative.Env Expression) :
    (Logic.EventLang.core π).RunsOverapproximate
      (Strata.Analysis.ValidityReflected BigStep.evalInterp) (Logic.EventLang.core π)
      (.stmt s ρ) (.stmt s (ρ.mapFactory φ)) := by
  intro n trace c hr
  have hs := StepStmtStarE.mapFactory hφ (fun _ _ _ _ _ h => EvalCmdExtE.mapFactory hφ h)
    (EventLang.traceStar_iff_reachesWithin.2 ⟨n, hr⟩)
  obtain ⟨m, hm⟩ :=
    (EventLang.traceStar_iff_reachesWithin (EL := Logic.EventLang.core π)).1 hs
  exact ⟨m, _, _, hm, validityReflected_map hφ trace⟩

/-- **The runs of a CFG over a runtime factory are overapproximated by those over its image**,
    as `core_runsOverapproximate_mapFactory`. -/
private theorem coreCFG_runsOverapproximate_mapFactory
    (hφ : FactoryMapPreservesSemantics (P := Expression) φ) (π : String → Option Procedure)
    (g : DetCFG) (ρ : Imperative.Env Expression) :
    (Logic.EventLang.coreCFG π).RunsOverapproximate
      (Strata.Analysis.ValidityReflected BigStep.evalInterp) (Logic.EventLang.coreCFG π)
      (.atBlock g g.entry ρ) (.atBlock g g.entry (ρ.mapFactory φ)) := by
  intro n trace c hr
  have hs := StepCFGStarE.mapFactory hφ (fun _ _ _ _ _ h => EvalCmdExtE.mapFactory hφ h)
    (EventLang.traceStar_iff_reachesWithin.2 ⟨n, hr⟩)
  obtain ⟨m, hm⟩ :=
    (EventLang.traceStar_iff_reachesWithin (EL := Logic.EventLang.coreCFG π)).1 hs
  exact ⟨m, _, _, hm, validityReflected_map hφ trace⟩

end Core

/-! ## Programs whose declarations stand for each other -/

namespace Core.SplitBlocks

open Lambda Imperative Strata.Logic Specification Specification.Analysis

/-- A declaration raises no event in a run over declarations: it is neither an axiom, nor a
    `distinct` declaration, nor a lemma. -/
@[expose] def silent : Decl → Bool
  | .ax .. | .distinct .. | .lemma .. => false
  | _ => true

/-- **Adding a declaration's functions keeps factories alike.** -/
private theorem factoryAlike_addToRuntimeFactory {F G : Lambda.Factory CoreLParams}
    (h : FactoryAlike F G) (d : Decl) :
    FactoryAlike (Decl.addToRuntimeFactory F d) (Decl.addToRuntimeFactory G d) := by
  have hsame := fun L => h.foldl_pushIfNew (L := L) (L' := L) fun _ =>
    LFuncG.Alike.optionRel_refl _
  unfold Decl.addToRuntimeFactory Decl.addFunctionsToFactory
  split
  · split
    · rw [FactoryG.append, FactoryG.append, ← Array.foldl_toList, ← Array.foldl_toList]
      exact hsame _
    · exact h
  · split
    · exact hsame [_]
    next fs _ _ =>
      have hm := hsame (fs.map (·.toLFunc))
      rwa [List.foldl_map, List.foldl_map] at hm
    · exact h

/-- **Adding the functions of the same declarations keeps factories alike.** -/
private theorem factoryAlike_runtimeFactoryOf {F G : Lambda.Factory CoreLParams} (h : FactoryAlike F G) :
    ∀ ds, FactoryAlike (runtimeFactoryOf F ds) (runtimeFactoryOf G ds)
  | [] => h
  | d :: ds => factoryAlike_runtimeFactoryOf (factoryAlike_addToRuntimeFactory h d) ds

/-- **Two runs of declarations that stand for each other**: the same declarations, or
    declarations that raise no event in a run over declarations (`silent`), with a procedure
    among the first exactly when there is one among the second, and whose functions extend
    alike factories to alike factories. -/
@[expose] def GroupAlike (a b : List Decl) : Prop :=
  a = b ∨ ((∀ d ∈ a, silent d) ∧ (∀ d ∈ b, silent d) ∧
    ((∃ d ∈ a, d.kind = .proc) ↔ (∃ d ∈ b, d.kind = .proc)) ∧
    ∀ F G, FactoryAlike F G → FactoryAlike (runtimeFactoryOf F a) (runtimeFactoryOf G b))

/-- Runs of declarations that stand for each other do so the other way round. -/
private theorem GroupAlike.symm {a b : List Decl} (h : GroupAlike a b) : GroupAlike b a := by
  rcases h with rfl | ⟨ha, hb, hp, hf⟩
  · exact .inl rfl
  · exact .inr ⟨hb, ha, hp.symm, fun F G hFG => (hf G F hFG.symm).symm⟩

/-- **Programs that stand for each other**: the same procedures under every name, alike factories
    and the same axioms before every procedure, and declarations that group into runs standing
    for each other one by one (`GroupAlike`). -/
structure ProgramsAlike (p p' : Program) : Prop where
  /-- Every name finds the same procedure. -/
  findProc : p'.findProcByString? = p.findProcByString?
  /-- The factories before every procedure are alike. -/
  before : ∀ n, FactoryAlike (p.factoryBeforeProcedure n) (p'.factoryBeforeProcedure n)
  /-- Every procedure assumes the same axioms. -/
  axioms : ∀ n, AxiomsBeforeProcedureDecl n p' = AxiomsBeforeProcedureDecl n p
  /-- The declarations group into runs that stand for each other one by one. -/
  groups : ∃ dss dss', p.decls = dss.flatten ∧ p'.decls = dss'.flatten ∧
    List.Rel₂ GroupAlike dss dss'

/-- Programs that stand for each other do so the other way round. -/
private theorem ProgramsAlike.symm {p p' : Program} (h : ProgramsAlike p p') : ProgramsAlike p' p := by
  obtain ⟨dss, dss', hd, hd', hg⟩ := h.groups
  exact ⟨h.findProc.symm, fun n => (h.before n).symm, fun n => (h.axioms n).symm,
    dss', dss, hd', hd, hg.flip.imp fun _ _ hab => hab.symm⟩

/-- The declarations of runs that stand for each other extend alike factories to alike
    factories. -/
private theorem groups_runtimeFactoryOf {dss dss' : List (List Decl)}
    (h : List.Rel₂ GroupAlike dss dss') :
    ∀ {F G : Lambda.Factory CoreLParams}, FactoryAlike F G →
      FactoryAlike (runtimeFactoryOf F dss.flatten) (runtimeFactoryOf G dss'.flatten) := by
  induction h with
  | nil => exact id
  | cons hab _ ih =>
    intro F G hFG
    simp only [List.flatten_cons, runtimeFactoryOf, List.foldl_append]
    refine ih ?_
    rcases hab with rfl | ⟨_, _, _, hf⟩
    · exact factoryAlike_runtimeFactoryOf hFG _
    · exact hf F G hFG

/-- A declaration that raises no event assumes nothing. -/
private theorem declAssumes_of_silent {d : Decl} (h : silent d) (ρ : Imperative.Env Expression) :
    declAssumes ρ d = [] := by
  cases d <;> simp_all [silent, declAssumes]

/-- A declaration that raises no event is no lemma. -/
private theorem silent_lemma {l : Lemma} {md : Imperative.MetaData Expression} :
    silent (.lemma l md) = false := rfl

/-- The lemmas of runs that stand for each other are the same. -/
private theorem groups_lemmaIds {dss dss' : List (List Decl)}
    (h : List.Rel₂ GroupAlike dss dss') : lemmaIds dss'.flatten = lemmaIds dss.flatten := by
  have hnil : ∀ a : List Decl, (∀ d ∈ a, silent d) → lemmaIds a = [] := fun a ha =>
    List.filterMap_eq_nil_iff.2 fun d hd => by
      cases d <;> first | rfl | exact absurd (ha _ hd) (by simp [silent])
  induction h with
  | nil => rfl
  | cons hab _ ih =>
    simp only [List.flatten_cons, lemmaIds, List.filterMap_append] at ih ⊢
    rw [ih]
    rcases hab with rfl | ⟨ha, hb, _⟩
    · rfl
    · exact congrArg (· ++ _) ((hnil _ hb).trans (hnil _ ha).symm)

/-- Runs that stand for each other declare a procedure on both sides or on neither. -/
private theorem groups_noProcedures {dss dss' : List (List Decl)}
    (h : List.Rel₂ GroupAlike dss dss') :
    (∀ d ∈ dss'.flatten, d.kind ≠ .proc) ↔ ∀ d ∈ dss.flatten, d.kind ≠ .proc := by
  induction h with
  | nil => exact Iff.rfl
  | cons hab _ ih =>
    simp only [List.flatten_cons, List.forall_mem_append]
    refine and_congr ?_ ih
    rcases hab with rfl | ⟨_, _, hp, _⟩
    · exact Iff.rfl
    · simpa only [not_exists, not_and] using (not_congr hp).symm

/-- **Results cover the lemmas of a program exactly when they cover those of a program that
    stands for it.** -/
private theorem ProgramsAlike.resultsCover_iff {p p' : Program} (h : ProgramsAlike p p')
    (results : VCResults) : ResultsCover p' results ↔ ResultsCover p results := by
  obtain ⟨dss, dss', hd, hd', hg⟩ := h.groups
  simp only [ResultsCover, NoProcedures, lemmaLabels, hd, hd', groups_lemmaIds hg,
    groups_noProcedures hg]

variable {φ : Expression.Factory → Expression.Factory}

/-- The conditions a declaration assumes under the image of a runtime factory are the images of
    those it assumes under the factory. -/
private theorem declAssumes_mapFactory (ρ : Imperative.Env Expression) (d : Decl) :
    declAssumes (ρ.mapFactory φ) d = (declAssumes ρ d).map (EventArg.mapFactory φ) := by
  cases d <;> simp only [declAssumes, List.map_map, List.map_cons, List.map_nil] <;> rfl

/-- The facts of declarations hold under the image of a runtime factory, under a factory map
    that preserves the semantics, exactly when they hold under the factory. -/
private theorem declsFactsHold_mapFactory (hφ : FactoryMapPreservesSemantics (P := Expression) φ)
    (ρ : Imperative.Env Expression) (ds : List Decl) :
    DeclsFactsHold ds (ρ.mapFactory φ) ↔ DeclsFactsHold ds ρ := by
  simp only [DeclsFactsHold, declAssumes_mapFactory, List.forall_mem_map,
    evalInterp_holds_mapFactory hφ]

/-- The facts of two lists of declarations hold when those of each do. -/
private theorem declsFactsHold_append {ds ds' : List Decl} {ρ : Imperative.Env Expression} :
    DeclsFactsHold (ds ++ ds') ρ ↔ DeclsFactsHold ds ρ ∧ DeclsFactsHold ds' ρ := by
  simp only [DeclsFactsHold, List.forall_mem_append]

/-- **Runs of declarations that stand for each other reflect each other** under a runtime
    factory and its image under a factory map that preserves the semantics: each lemma of the
    first is one of the second, after declarations whose facts are the same. -/
private theorem groups_declsReflect (hφ : FactoryMapPreservesSemantics (P := Expression) φ)
    (ρ : Imperative.Env Expression) {dss dss' : List (List Decl)}
    (h : List.Rel₂ GroupAlike dss dss') :
    DeclsReflect ρ dss.flatten (ρ.mapFactory φ) dss'.flatten := by
  have heval : ∀ σ e, Expression.eval (φ ρ.factory) σ e = Expression.eval ρ.factory σ e :=
    fun σ e => congrFun (congrFun (hφ.eval _) σ) e
  induction h with
  | nil =>
    intro i l md hi
    simp at hi
  | @cons a b _ _ hab _ ih =>
    intro i l md hi hs hf
    simp only [List.flatten_cons] at hi hf ⊢
    rcases Nat.lt_or_ge i a.length with hia | hia
    · rw [List.getElem?_append_left hia] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hia)] at hf
      rcases hab with rfl | ⟨ha, -⟩
      · refine ⟨i, l, by rw [List.getElem?_append_left hia]; exact hi, rfl, ?_, ?_,
          (evalInterp_holds_mapFactory hφ () (lemmaEvent l md ρ)).1⟩
        · show (Expression.eval (φ ρ.factory) ρ.store l.e).isSome
          rw [heval]
          exact hs
        · rw [List.take_append_of_le_length (Nat.le_of_lt hia)]
          exact (declsFactsHold_mapFactory hφ ρ _).2 hf
      · exact absurd (ha _ (List.mem_of_getElem? hi)) (by simp [silent])
    · rw [List.getElem?_append_right hia] at hi
      rw [List.take_append, List.take_of_length_le hia, declsFactsHold_append] at hf
      obtain ⟨j, l', hj, hname, hs', hf', himp⟩ := ih (i - a.length) l md hi hs hf.2
      refine ⟨b.length + j, l', ?_, hname, hs', ?_, himp⟩
      · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact hj
      · rw [List.take_length_add_append, declsFactsHold_append]
        refine ⟨?_, hf'⟩
        rcases hab with rfl | ⟨-, hb, -⟩
        · exact (declsFactsHold_mapFactory hφ ρ _).2 hf.1
        · intro d hd c hc
          rw [declAssumes_of_silent (hb d hd)] at hc
          cases hc

/-- **Every entry of a program has an entry of a program standing for it whose runs
    overapproximate its own**, for validity: an entry of the same procedure, from its entry
    environment with the runtime factory carried to the other program's factory before the
    procedure (`ModeledFactory.alikeTo`), or the declarations entry, with the runtime factory
    carried likewise. -/
private theorem ProgramsAlike.entriesOverapproximate {p p' : Program} (h : ProgramsAlike p p')
    (base : Lambda.Factory CoreLParams) :
    ∀ w, IsCoreEntryAt base p w →
      ∃ w', w.Corresponds w' ∧ IsCoreEntryAt base p' w' ∧
        (coreEventLangWithDecls (coreStartWithDecls p w).1).RunsOverapproximate
          (Strata.Analysis.ValidityReflected BigStep.evalInterp)
          (coreEventLangWithDecls (coreStartWithDecls p' w').1)
            (coreStartWithDecls p w).2 (coreStartWithDecls p' w').2 := by
  intro w hw
  cases w with
  | proc w =>
    obtain ⟨n, ⟨hdr, spec, body⟩, ⟨σ, M⟩⟩ := w
    obtain ⟨hfind, params, hwf, hax, hfac⟩ := hw
    have hA : FactoryAlike M.factory (p'.factoryBeforeProcedure n) := hfac ▸ h.before n
    have hφ := factoryMapPreservesSemantics_alikeTo (p'.factoryBeforeProcedure n)
    refine ⟨.proc ⟨n, ⟨hdr, spec, body⟩, ⟨σ, M.alikeTo (p'.factoryBeforeProcedure n)⟩⟩, rfl,
      ⟨by rw [h.findProc]; exact hfind, params, procEnvWF_alikeTo hA hwf, ?_,
        alikeTo_factory hA⟩, ?_⟩
    · rw [h.axioms n]
      exact AxiomsBeforeProcedureDecl.mapFactory hφ hax
    · cases body <;>
        simp only [coreStartWithDecls, coreStart, coreEventLangWithDecls, coreEventLang] <;>
        rw [h.findProc]
      · exact core_runsOverapproximate_mapFactory hφ _ _ _
      · exact coreCFG_runsOverapproximate_mapFactory hφ _ _ _
      · exact core_runsOverapproximate_mapFactory hφ _ _ _
  | decls ρ =>
    obtain ⟨hfac, hst⟩ := hw
    obtain ⟨dss, dss', hd, hd', hg⟩ := h.groups
    have hA : FactoryAlike ρ.factory.factory (runtimeFactoryOf base p'.decls) := by
      rw [hfac, hd, hd']
      exact groups_runtimeFactoryOf hg (FactoryAlike.refl base)
    have hr := (groups_declsReflect (factoryMapPreservesSemantics_alikeTo
      (runtimeFactoryOf base p'.decls)) ρ hg).runsOverapproximate
    rw [← hd, ← hd'] at hr
    exact ⟨.decls (ρ.mapFactory (ModeledFactory.alikeTo (runtimeFactoryOf base p'.decls))),
      trivial, ⟨alikeTo_factory hA, hst⟩, hr⟩

/-- **Every entry of a program, for some entry points, has an entry of a program standing for it,
    for the same entry points, whose runs overapproximate its own**, for validity. -/
private theorem ProgramsAlike.entries {p p' : Program} (h : ProgramsAlike p p')
    (base : Lambda.Factory CoreLParams) (entryPoints : List String) :
    ∀ e, (coreEntriesFrom base).entries (⟨entryPoints, p⟩ : CoreVerifierInput) e →
      ∃ e', (coreEntriesFrom base).entries (⟨entryPoints, p'⟩ : CoreVerifierInput) e' ∧
        (coreEventLangWithDecls (coreStartWithDecls p e).1).RunsOverapproximate
          (Strata.Analysis.ValidityReflected BigStep.evalInterp)
          (coreEventLangWithDecls (coreStartWithDecls p' e').1)
            (coreStartWithDecls p e).2 (coreStartWithDecls p' e').2 := by
  intro w hw
  have hw' : IsCoreEntryAt base p w := by
    cases w with
    | proc => exact hw.2
    | decls => exact hw
  obtain ⟨w', hcorr, hw'', hov⟩ := h.entriesOverapproximate base w hw'
  refine ⟨w', ?_, hov⟩
  cases w with
  | proc v =>
    cases w' with
    | proc v' =>
      have hn : v'.procName = v.procName := hcorr
      exact ⟨hn ▸ hw.1, hw''⟩
    | decls => exact hcorr.elim
  | decls =>
    cases w' with
    | proc => exact hcorr.elim
    | decls => exact hw''

/-- Keeping the `valid` verdicts of a report read from results gives the same report. -/
private theorem vcResultsVerdict_keepValid {E : Type _} {E' : Type _} (results : VCResults)
    (a : Imperative.AssertId Expression) :
    (vcResultsVerdict (Entry := E) results a).keepValid =
      vcResultsVerdict (Entry := E') results a := by
  unfold vcResultsVerdict
  split <;> rfl

/-- **Deductive verification carries back between programs that stand for each other**: results
    that are deductive verification of one program are deductive verification of a program it
    stands for. -/
theorem ProgramsAlike.deductiveVerification {p p' : Program} (h : ProgramsAlike p p')
    (base : Lambda.Factory CoreLParams) (entryPoints : List String) (results : VCResults)
    (hdv : DeductiveVerificationOnCoreWith base ⟨entryPoints, p'⟩ results) :
    DeductiveVerificationOnCoreWith base ⟨entryPoints, p⟩ results := by
  have hv := Strata.Analysis.DeductiveVerification.of_runsOverapproximate
    (E₁ := coreEntriesFrom base) (E₂ := coreEntriesFrom base)
    (p₁ := (⟨entryPoints, p⟩ : CoreVerifierInput)) (p₂ := (⟨entryPoints, p'⟩ : CoreVerifierInput))
    (h.entries base entryPoints) (fun _ _ h => h) hdv.2
  simp only [vcResultsVerdict_keepValid] at hv
  exact ⟨(h.resultsCover_iff results).1 hdv.1, hv⟩

/-- **An assertion valid on every run of a program is valid on every run of a program standing
    for it**, from every entry. -/
theorem ProgramsAlike.verdictCorrect_valid {p p' : Program} (h : ProgramsAlike p p')
    (base : Lambda.Factory CoreLParams) (entryPoints : List String)
    (a : Imperative.AssertId Expression)
    (hv : Strata.Analysis.VerdictCorrect BigStep.evalInterp (coreEntriesFrom base)
      (⟨entryPoints, p⟩ : CoreVerifierInput) a .valid) :
    Strata.Analysis.VerdictCorrect BigStep.evalInterp (coreEntriesFrom base)
      (⟨entryPoints, p'⟩ : CoreVerifierInput) a .valid := by
  intro e he n trace ⟨c, hr⟩
  obtain ⟨e₁, he₁, hov⟩ := h.symm.entries base entryPoints e he
  obtain ⟨m, trace', c', hr', hrefl⟩ := hov n trace c hr
  exact hrefl a (hv e₁ he₁ m trace' ⟨c', hr'⟩)

/-! ## Splitting recursive function blocks -/

/-- In a list whose members have distinct names, the member a name finds is the member with
    that name. -/
private theorem find?_eq_some_iff_of_nodup {n : String} :
    ∀ {l : List (LFunc CoreLParams)}, (l.map (·.name.name)).Nodup → ∀ a,
      l.find? (·.name.name == n) = some a ↔ a ∈ l ∧ a.name.name = n
  | [], _, _ => by simp
  | b :: t, hl, a => by
    rw [List.map_cons, List.nodup_cons] at hl
    by_cases hb : b.name.name = n
    · rw [List.find?_cons_of_pos (by simpa using hb)]
      constructor
      · rintro ⟨⟩
        exact ⟨List.mem_cons_self, hb⟩
      · rintro ⟨ha, hn⟩
        rcases List.mem_cons.1 ha with rfl | ha
        · rfl
        · exact (hl.1 (by rw [hb, ← hn]; exact List.mem_map_of_mem ha)).elim
    · rw [List.find?_cons_of_neg (by simpa using hb), find?_eq_some_iff_of_nodup hl.2]
      exact ⟨fun ⟨h1, h2⟩ => ⟨List.mem_cons_of_mem _ h1, h2⟩, fun ⟨h1, h2⟩ =>
        ⟨(List.mem_cons.1 h1).resolve_left (by rintro rfl; exact hb h2), h2⟩⟩

/-- A permutation of a list whose members have distinct names finds the same member under every
    name. -/
private theorem find?_perm_of_nodup {l l' : List (LFunc CoreLParams)}
    (hnd : (l.map (·.name.name)).Nodup) (hp : l.Perm l') (n : String) :
    l.find? (·.name.name == n) = l'.find? (·.name.name == n) :=
  Option.ext fun a => (find?_eq_some_iff_of_nodup hnd a).trans ((and_congr_left' hp.mem_iff).trans
    (find?_eq_some_iff_of_nodup ((hp.map _).nodup_iff.1 hnd) a).symm)

/-- Lists of functions alike one by one find functions alike under every name, or nothing in
    both. -/
private theorem find?_rel₂_alike {M L : List (LFunc CoreLParams)} (h : List.Rel₂ LFuncG.Alike M L)
    (n : String) :
    Option.Rel LFuncG.Alike (M.find? (·.name.name == n)) (L.find? (·.name.name == n)) := by
  induction h with
  | nil => exact .none
  | @cons f g _ _ hfg _ ih =>
    rw [List.find?_cons, List.find?_cons, hfg.name]
    cases f.name.name == n
    · exact ih
    · exact .some hfg

/-- Functions and recursive function blocks add their functions in order. -/
private theorem runtimeFactoryOf_funcs {ds : List Decl}
    (h : ∀ d ∈ ds, d.kind = .func ∨ d.kind = .recFuncBlock) (G : Lambda.Factory CoreLParams) :
    runtimeFactoryOf G ds =
      (ds.flatMap fun d => d.funcs.map (·.toLFunc)).foldl FactoryG.pushIfNew G := by
  induction ds generalizing G with
  | nil => rfl
  | cons d ds ih =>
    have hd : Decl.addToRuntimeFactory G d =
        (d.funcs.map (·.toLFunc)).foldl FactoryG.pushIfNew G := by
      rcases h d List.mem_cons_self with hk | hk <;> cases d <;> first | (cases hk; done) | skip
      · rfl
      · exact List.foldl_map.symm
    show runtimeFactoryOf (Decl.addToRuntimeFactory G d) ds = _
    rw [hd, ih fun d hd => h d (List.mem_cons_of_mem _ hd), List.flatMap_cons, List.foldl_append]

/-- A declaration and its split stand for each other. -/
private theorem groupAlike_splitFuncDecl (d : Decl) : GroupAlike [d] (splitFuncDecl d) := by
  rcases splitFuncDecl_eq d with hd | ⟨fs, md, rfl⟩
  · exact .inl hd.symm
  show GroupAlike _ (splitFuncBlock fs md)
  rcases splitFuncBlock_cases fs md with he | ⟨hk, hnd, M, hp, hr⟩
  · exact .inl he.symm
  have hsil : ∀ d ∈ splitFuncBlock fs md, silent d := fun d hd => by
    rcases hk d hd with h | h <;> cases d <;> first | (cases h; done) | rfl
  refine .inr ⟨fun d hd => by rw [List.mem_singleton.1 hd]; rfl, hsil,
    ⟨fun ⟨d, hd, hp⟩ => ?_, fun ⟨d, hd, hp⟩ => ?_⟩, fun F G hFG => ?_⟩
  · rw [List.mem_singleton.1 hd] at hp
    cases hp
  · rcases hk d hd with h | h <;> rw [h] at hp <;> cases hp
  · rw [runtimeFactoryOf_funcs hk G]
    have hF : runtimeFactoryOf F [.recFuncBlock fs md] =
        (fs.map (·.toLFunc)).foldl FactoryG.pushIfNew F := by
      simp only [runtimeFactoryOf, List.foldl_cons, List.foldl_nil, Decl.addToRuntimeFactory,
        Decl.addFunctionsToFactory, List.foldl_map]
    have hnd' : ((fs.map (·.toLFunc)).map (·.name.name)).Nodup := by
      rw [List.map_map]
      exact hnd
    rw [hF]
    exact hFG.foldl_pushIfNew fun n => by
      rw [find?_perm_of_nodup hnd' hp n]
      exact find?_rel₂_alike hr n

/-- A fold that leaves its value unchanged at every declaration other than an axiom or a
    `distinct` declaration folds the axioms and `distinct` declarations alone. -/
private theorem foldr_filter_isAx {β : Type _} (F : Decl → β → β)
    (hF : ∀ d acc, isAx d = false → F d acc = acc) (init : β) :
    ∀ l : List Decl, l.foldr F init = (l.filter isAx).foldr F init
  | [] => rfl
  | d :: l => by
    rw [List.foldr_cons, List.filter_cons, foldr_filter_isAx F hF init l]
    cases hd : isAx d
    · exact hF d _ hd
    · rfl

/-- The axioms a procedure assumes are read off the axioms and `distinct` declarations before
    it. -/
private theorem axiomsBefore_eq_of_filter {p p' : Program} {n : String}
    (h : (p'.declsBeforeProcedure n).filter isAx = (p.declsBeforeProcedure n).filter isAx) :
    AxiomsBeforeProcedureDecl n p' = AxiomsBeforeProcedureDecl n p := by
  funext ρ
  unfold AxiomsBeforeProcedureDecl
  rw [foldr_filter_isAx _ (fun d _ hd => by cases d <;> first | rfl | cases hd), h,
    ← foldr_filter_isAx _ (fun d _ hd => by cases d <;> first | rfl | cases hd)]

/-- A list of declarations is the list of its declarations, each alone. -/
private theorem flatten_map_singleton (ds : List Decl) : (ds.map ([·])).flatten = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => exact congrArg (d :: ·) ih

/-- **A program and its recursive function blocks split stand for each other.** -/
private theorem programsAlike_splitFuncBlocks (p : Program) : ProgramsAlike p p.splitFuncBlocks := by
  have hg : ∀ ds : List Decl, List.Rel₂ GroupAlike (ds.map ([·])) (ds.map splitFuncDecl) := by
    intro ds
    induction ds with
    | nil => exact .nil
    | cons d ds ih => exact .cons (groupAlike_splitFuncDecl d) ih
  refine ⟨?_, fun n => ?_, fun n => axiomsBefore_eq_of_filter ?_, p.decls.map ([·]),
    p.decls.map splitFuncDecl, (flatten_map_singleton _).symm, rfl, hg _⟩
  · funext n
    simp only [Program.findProcByString?, Program.find?_eq_go]
    exact congrArg (·.bind Decl.getProc?) (find?_go_splitFuncBlocksIn _ p.decls)
  · have hr := groups_runtimeFactoryOf (hg (p.declsBeforeProcedure n))
      (FactoryAlike.refl Core.Factory)
    rw [flatten_map_singleton, ← List.flatMap_def] at hr
    rw [factoryBeforeProcedure_eq_runtimeFactoryOf, factoryBeforeProcedure_eq_runtimeFactoryOf,
      declsBeforeProcedure_splitFuncBlocks]
    exact hr
  · rw [declsBeforeProcedure_splitFuncBlocks, filter_isAx_flatMap_splitFuncDecl]

/-- **Splitting recursive function blocks is correct.** Results are deductive verification of
    the split program exactly when they are deductive verification of the program; and an
    assertion is valid on every run of the program, from every entry, exactly when it is valid
    on every run of the split program. -/
theorem splitFuncBlocks_correct (p : Program) (base : Lambda.Factory CoreLParams)
    (entryPoints : List String) :
    (∀ results, DeductiveVerificationOnCoreWith base ⟨entryPoints, p.splitFuncBlocks⟩ results ↔
      DeductiveVerificationOnCoreWith base ⟨entryPoints, p⟩ results) ∧
    ∀ a, Strata.Analysis.VerdictCorrect BigStep.evalInterp (coreEntriesFrom base)
        (⟨entryPoints, p⟩ : CoreVerifierInput) a .valid ↔
      Strata.Analysis.VerdictCorrect BigStep.evalInterp (coreEntriesFrom base)
        (⟨entryPoints, p.splitFuncBlocks⟩ : CoreVerifierInput) a .valid :=
  have h := programsAlike_splitFuncBlocks p
  ⟨fun r => ⟨h.deductiveVerification base entryPoints r,
      h.symm.deductiveVerification base entryPoints r⟩,
    fun a => ⟨h.verdictCorrect_valid base entryPoints a,
      h.symm.verdictCorrect_valid base entryPoints a⟩⟩

/-! ## Splitting procedure blocks -/

/-- Procedures add no function to a runtime factory. -/
private theorem runtimeFactoryOf_filter_isProc (F : Lambda.Factory CoreLParams) :
    ∀ ds : List Decl, runtimeFactoryOf F (ds.filter (!·.isProc)) = runtimeFactoryOf F ds
  | [] => rfl
  | d :: ds => by
    cases d
    case proc => exact runtimeFactoryOf_filter_isProc F ds
    all_goals exact runtimeFactoryOf_filter_isProc _ ds

/-- The axioms and `distinct` declarations among the declarations other than procedures are
    all the axioms and `distinct` declarations. -/
private theorem filter_isAx_filter_isProc (l : List Decl) :
    (l.filter (!·.isProc)).filter isAx = l.filter isAx := by
  rw [List.filter_filter]
  exact congrArg (List.filter · l) (funext fun d => by cases d <;> rfl)

/-- **Splitting procedure blocks keeps every procedure**: every name finds the same procedure. -/
theorem splitProcBlocks_findProcByString? (p : Program) :
    p.splitProcBlocks.findProcByString? = p.findProcByString? := by
  funext n
  simp only [Program.findProcByString?, Program.find?_eq_go]
  exact (ProcShuffle.splitProcBlocksIn p.decls).findProc _

/-- **Splitting procedure blocks keeps the factory visible before every procedure**, over every
    base factory. -/
theorem splitProcBlocks_factoryBeforeProcedure (p : Program) (n : String)
    (base : Lambda.Factory CoreLParams) :
    p.splitProcBlocks.factoryBeforeProcedure n base = p.factoryBeforeProcedure n base := by
  rw [factoryBeforeProcedure_eq_runtimeFactoryOf _ _ base,
    factoryBeforeProcedure_eq_runtimeFactoryOf _ _ base, declsBeforeProcedure_eq,
    declsBeforeProcedure_eq, ← runtimeFactoryOf_filter_isProc,
    ← runtimeFactoryOf_filter_isProc base (p.decls.takeWhile _)]
  exact congrArg _ ((ProcShuffle.splitProcBlocksIn p.decls).declsBefore n)

/-- **Splitting procedure blocks keeps the axioms every procedure assumes.** -/
theorem splitProcBlocks_axiomsBefore (p : Program) (n : String) :
    AxiomsBeforeProcedureDecl n p.splitProcBlocks = AxiomsBeforeProcedureDecl n p := by
  refine axiomsBefore_eq_of_filter ?_
  rw [declsBeforeProcedure_eq, declsBeforeProcedure_eq, ← filter_isAx_filter_isProc,
    ← filter_isAx_filter_isProc (p.decls.takeWhile _)]
  exact congrArg _ ((ProcShuffle.splitProcBlocksIn p.decls).declsBefore n)

/-- Two procedures, each alone, stand for each other. -/
private theorem groupAlike_procs {d d' : Decl} (h : d.kind = .proc) (h' : d'.kind = .proc) :
    GroupAlike [d] [d'] := by
  cases d <;> cases h
  cases d' <;> cases h'
  refine .inr ⟨fun _ hx => ?_, fun _ hx => ?_, ⟨fun _ => ⟨_, List.mem_singleton_self _, rfl⟩,
    fun _ => ⟨_, List.mem_singleton_self _, rfl⟩⟩, fun _ _ hFG => hFG⟩
  · rw [List.mem_singleton.1 hx]
    rfl
  · rw [List.mem_singleton.1 hx]
    rfl

/-- **A program and its procedure blocks split stand for each other.** -/
private theorem programsAlike_splitProcBlocks (p : Program) : ProgramsAlike p p.splitProcBlocks := by
  have hg : ∀ {l l' : List Decl},
      List.Rel₂ (fun d d' => d = d' ∨ (d.kind = .proc ∧ d'.kind = .proc)) l l' →
      List.Rel₂ GroupAlike (l.map ([·])) (l'.map ([·])) := by
    intro l l' h
    induction h with
    | nil => exact .nil
    | cons hd _ ih =>
      refine .cons ?_ ih
      rcases hd with rfl | ⟨hk, hk'⟩
      · exact .inl rfl
      · exact groupAlike_procs hk hk'
  refine ⟨splitProcBlocks_findProcByString? p, fun n => ?_, splitProcBlocks_axiomsBefore p, _, _,
    (flatten_map_singleton _).symm, (flatten_map_singleton _).symm,
    hg (ProcShuffle.splitProcBlocksIn p.decls).rel₂⟩
  rw [splitProcBlocks_factoryBeforeProcedure]
  exact FactoryAlike.refl _

/-- **Procedure correctness depends on a program only through its procedures, the factory
    visible before the procedure and the axioms it assumes**: programs that agree on these
    have the same correct procedures, for every interpretation of conditions. -/
theorem procedureAssertsValidOnTraces_congr {p p' : Program} {n : String}
    (hf : p'.findProcByString? = p.findProcByString?)
    (hfac : p'.factoryBeforeProcedure n = p.factoryBeforeProcedure n)
    (hax : AxiomsBeforeProcedureDecl n p' = AxiomsBeforeProcedureDecl n p)
    (I : Imperative.ConditionInterp Expression) (params : Logic.InitEnvWFParams) :
    ProcedureAssertsValidOnTraces I params n p' ↔ ProcedureAssertsValidOnTraces I params n p := by
  have hE : ProcEntryEnv params n p' = ProcEntryEnv params n p := by
    funext proc ρ
    rw [ProcEntryEnv, ProcEntryEnv, hfac, hax]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    simp only [AssertValidOnTracesInProcedure, AssertSpecInProcedure] at h₂
    rw [hf, hE] at h₂ h₃
    exact ⟨hf ▸ h₁, h₂, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨hf ▸ h₁, ?_, ?_⟩
    · simp only [AssertValidOnTracesInProcedure, AssertSpecInProcedure]
      rw [hf, hE]
      exact h₂
    · rw [hf, hE]
      exact h₃

/-- **Splitting procedure blocks is exact.** A procedure of the split program is correct on
    event traces exactly when it is correct in the program, for every interpretation of
    conditions; and results are deductive verification of the split program exactly when they
    are deductive verification of the program. -/
theorem splitProcBlocks_correct (p : Program) (base : Lambda.Factory CoreLParams)
    (entryPoints : List String) :
    (∀ (I : Imperative.ConditionInterp Expression) params n,
      ProcedureAssertsValidOnTraces I params n p.splitProcBlocks ↔
        ProcedureAssertsValidOnTraces I params n p) ∧
    ∀ results,
      DeductiveVerificationOnCoreWith base ⟨entryPoints, p.splitProcBlocks⟩ results ↔
        DeductiveVerificationOnCoreWith base ⟨entryPoints, p⟩ results :=
  ⟨fun I params n => procedureAssertsValidOnTraces_congr (splitProcBlocks_findProcByString? p)
      (splitProcBlocks_factoryBeforeProcedure p n _) (splitProcBlocks_axiomsBefore p n) I params,
    fun results =>
      ⟨(programsAlike_splitProcBlocks p).deductiveVerification base entryPoints results,
      (programsAlike_splitProcBlocks p).symm.deductiveVerification base entryPoints results⟩⟩

end Core.SplitBlocks

end -- public section
