/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.RoutedSpecsCompose
import Strata.Languages.Core.Analysis.WPPipelineSoundness.AssertNoCFGBodies
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NoAssertsKept
import Strata.Languages.Core.FactoryProps
import Strata.Languages.Core.PipelinePhaseUnitsProps
import all Strata.Languages.Core.ProgramProps
import all Strata.Languages.Core.PipelinePhase
import all Strata.Languages.Core.Verifier
import all Strata.Transform.CoreTransform
import all Strata.Transform.Simplify
import all Strata.Transform.CoreTypeCheck
import all Strata.Transform.DesugarAsserts
import Strata.Transform.DesugarAssertsCorrect
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.Procedure
import all Strata.DL.Imperative.Procedure
import all Strata.Languages.Core.Statement
import all Strata.Languages.Core.NameSets
import Strata.Languages.Core.NameSetsProps
import Strata.Languages.Core.Typing.Soundness.ProgramAnnotRel
import Strata.Languages.Core.ProcedureScopeProps
import Strata.Languages.Core.Analysis.WPPipelineSoundness.FilterProcedures
import Strata.Util.ExceptProps
import all Strata.Languages.Core.ProgramType
import all Strata.Transform.CoreTypeCheckBody

/-! # Soundness of the default `--vcgen wp` pipeline from its per-phase obligations

The top-level statement `WPPipelineSoundnessObligation` follows from the per-phase obligations,
the obligations of call elimination (`CallElimModularSound`, `CallElimInvariantSound`),
that of the lemmas the procedure filters keep (`KeepFilteredRecordingObligation`), that no
phase changes whether the state trusts the record of the claimed name prefixes
(`TrustFlagKeptObligation`) and those of obligation extraction
(`ObligationExtractionRuntimeSound`, `ExtractedObligationsWellTypedObligation`), which read the
verification conditions of `stringsToSmt`'s input; `StringsToSmtObligationsSound` transfers the
absence of counterexamples from those of its output, which the solver reads.

The verifier's runs (`PhasesRunRecording`) set the trust flag before each phase. The invariant
reads the flag only through `Base.prefixesCovered`, and through no other component, so it holds
of the state with the flag the run sets (`Inv.setTrust`, `Inv.next`).

The phases from `termCheck` to `seqTotalize`, and those after the second procedure filter but
`stringsToSmt`, are composed by `routedSpecsCompose_holds`, each with the pre- and
postcondition of its obligation; the type check, `eraseAscriptions`, `assertNoCFGBodies`, call
elimination and the procedure filters, whose obligations have other shapes, are composed around
them by hand, and `StringsToSmtObligationsSound` moves the premise on the verification
conditions across `stringsToSmt`.

## Key theorems

- `PhasesRunRecording.append_inv`: a run of an appended list of phases is a run of each part.
- `Inv.setTrust`, `Inv.next`: the invariant holds of the state with the trust flag the run
  sets.
- `typeCheckPhase_calleesDeclaredBefore_input`: the written program of a type-checking run
  declares every procedure after its callees or in one procedure block with them
  (`CalleesDeclaredBefore`).
- `typeCheckPhase_calleesDeclaredBefore`: type checking keeps `CalleesDeclaredBefore`.
- `calleesDeclaredBefore_eraseAnnots`: a program meets `CalleesDeclaredBefore` exactly when its
  erasure does.
- `wpVCGenInput_noAsserts`: no `assert` reaches the VC generator (`noAssertOnlyCheckAssume`).
- `wpPipelineSoundness_of_obligations`: `WPPipelineSoundnessObligation` from the obligations.
-/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Imperative

/-! ## Runs of phases -/

/-- A run of an empty list of phases leaves the state and the program as they are. -/
private theorem PhasesRunRecording.nil_inv
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : PhasesRunRecording [] s p s' p') : s = s' ∧ p = p' := by
  cases h
  exact ⟨rfl, rfl⟩

/-- A run of `phase :: rest` is a run of `phase` followed by a run of `rest` from the state the
    phase ended in, with the trust flag the run sets. -/
private theorem PhasesRunRecording.cons_inv
    {phase : PipelinePhase} {rest : List PipelinePhase}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : PhasesRunRecording (phase :: rest) s p s' p') :
    ∃ s₁ p₁, phase.Runs s p s₁ p₁ ∧ PhasesRunRecording rest
      { s₁ with identPrefixesTrusted := phase.nextIdentPrefixesTrusted s p₁ } p₁ s' p' := by
  cases h
  exact ⟨_, _, ‹_›, ‹_›⟩

/-- **A run of an appended list of phases is a run of each part**: a run of `l₁ ++ l₂` is a run
    of `l₁` to some state and program, followed by a run of `l₂` from them. -/
theorem PhasesRunRecording.append_inv
    {l₁ l₂ : List PipelinePhase} {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : PhasesRunRecording (l₁ ++ l₂) s p s' p') :
    ∃ s₁ p₁, PhasesRunRecording l₁ s p s₁ p₁ ∧ PhasesRunRecording l₂ s₁ p₁ s' p' := by
  induction l₁ generalizing s p with
  | nil => exact ⟨s, p, .nil, h⟩
  | cons phase rest ih =>
    obtain ⟨s₁, p₁, hph, hrest⟩ := h.cons_inv
    exact (ih hrest).elim fun s₂ ⟨p₂, h₁, h₂⟩ => ⟨s₂, p₂, .cons hph h₁, h₂⟩

/-- **Runs of two lists of phases, the second from where the first ends, are a run of the
    appended list.** -/
private theorem PhasesRunRecording.append
    {l₁ l₂ : List PipelinePhase} {s s₁ s' : Transform.CoreTransformState} {p p₁ p' : Program}
    (h₁ : PhasesRunRecording l₁ s p s₁ p₁) (h₂ : PhasesRunRecording l₂ s₁ p₁ s' p') :
    PhasesRunRecording (l₁ ++ l₂) s p s' p' := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h (ih h₂)

/-- A procedure that `findProcByString?` returns is declared in the program under the name it
    was looked up by. -/
private theorem findProcByString?_mem {p : Program} {n : String} {q : Procedure}
    (h : p.findProcByString? n = some q) :
    ∃ md, Decl.proc q md ∈ p.decls ∧ q.header.name.name = n := by
  obtain ⟨md, hm, hn⟩ := Program.Procedure.find?_mem_decls p ⟨n, ()⟩ q
    (by rw [Program.Procedure.find?_eq_bind]; exact h)
  exact ⟨md, hm, by rw [hn]⟩

/-! ## The invariant under the trust flag the run sets -/

/-- One step of the datatype loop of Simplify's program factory: a datatype block adds the
    functions generated for it. -/
private def dtStep (F : Lambda.Factory CoreLParams) :
    Decl → Except Strata.Message (Lambda.Factory CoreLParams)
  | .type (.data d) _ => (Lambda.genBlockFactory (T := CoreLParams) d).bind F.addFactory
  | _ => .ok F

/-- The functions a list of declarations declares, as Simplify's program factory reads them. -/
private def declaredFns (ds : List Decl) : List (Lambda.LFunc CoreLParams) :=
  ds.flatMap fun
    | .func func _ => [func.toLFunc]
    | .recFuncBlock funcs _ => funcs.map (·.toLFunc)
    | _ => []

/-- What Simplify's program factory does after the datatype loop: the declared functions replace
    the factory's functions of their names, and are added when new. -/
private def pfLast (ds : List Decl) (F : Lambda.Factory CoreLParams) :
    Lambda.Factory CoreLParams :=
  (declaredFns ds).foldl Lambda.FactoryG.pushIfNew
    (Lambda.FactoryG.ofArray (F.toArray.map fun fn =>
      ((declaredFns ds).find? (·.name.name == fn.name.name)).getD fn))

/-- A loop over declarations whose body runs one `dtStep` leaves the state and returns the
    `dtStep` fold. -/
private theorem forIn_dtStep {body : Decl → Lambda.Factory CoreLParams →
      Transform.CoreTransformM (ForInStep (Lambda.Factory CoreLParams))}
    (hb : ∀ d F, (body d F).run = fun t => ((dtStep F d).map ForInStep.yield, t)) :
    ∀ (ds : List Decl) (F : Lambda.Factory CoreLParams),
      forIn ds F body = ExceptT.mk fun t => (ds.foldlM dtStep F, t)
  | [], _ => rfl
  | d :: ds, F => by
    apply ExceptT.ext
    rw [List.forIn_cons, ExceptT.run_bind, hb]
    funext t
    simp only [bind, StateT.bind, List.foldlM_cons]
    rcases dtStep F d with e | G
    · rfl
    · exact congrFun (congrArg ExceptT.run (forIn_dtStep hb ds G)) t

/-- **Simplify's program factory reads only the state's factory and leaves the state.** -/
theorem programFactory_run_eq (p : Program) :
    ∃ G : Lambda.Factory CoreLParams →
        Except Strata.Message (Lambda.Factory CoreLParams),
      ∀ t : Transform.CoreTransformState,
        (Core.Simplify.programFactory p).run t = (G t.factory, t) := by
  unfold Core.Simplify.programFactory
  conv =>
    pattern (forIn _ _ _)
    rw [forIn_dtStep fun d F => by
        funext t
        split
        · rename_i blk _
          simp only [dtStep]
          rcases Lambda.genBlockFactory (T := CoreLParams) blk with e | G
          · rfl
          · rcases h2 : F.addFactory G with e | H <;>
              simp [ExceptT.run, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure,
                StateT.bind, StateT.pure, pure, h2, throw, throwThe, MonadExceptOf.throw,
                Transform.liftDiag, Except.bind, Except.map]
        · rename_i hd
          cases d <;> try rfl
          rename_i ty _
          cases ty <;> first | rfl | exact (hd _ _ rfl).elim]
  refine ⟨fun F => (p.decls.foldlM dtStep F).map (pfLast p.decls), fun t => ?_⟩
  simp only [Transform.getFactory, get, getThe, MonadStateOf.get, liftM,
    monadLift, MonadLift.monadLift, ExceptT.lift, bind, pure, Functor.map,
    ExceptT.pure, ExceptT.mk, ExceptT.run, ExceptT.bind, ExceptT.bindCont, StateT.map, StateT.get,
    StateT.pure, StateT.bind, Except.map]
  rcases List.foldlM dtStep t.factory p.decls with e | G <;> rfl

/-- **Simplify's readiness does not read the trust flag or the current program.** -/
private theorem SimplifyReady.setTrust {s : Transform.CoreTransformState} {p : Program}
    (b : Bool) (c : Option Program) (h : SimplifyReady s p) :
    SimplifyReady { s with identPrefixesTrusted := b, currentProgram := c } p := by
  intro F s₁ hr
  obtain ⟨G, hG⟩ := programFactory_run_eq p
  rw [hG] at hr
  have hf : G s.factory = .ok F := congrArg Prod.fst hr
  exact h F s (by rw [hG, hf])

/-- **The invariant holds of the state with another trust flag and current program**, when a
    trusted record covers the program's internal names: it reads the flag only through
    `Base.prefixesCovered`, and the current program nowhere. -/
theorem Inv.setTrust {m : Lambda.Factory CoreLParams} {k : Segment}
    {s : Transform.CoreTransformState} {p : Program} (b : Bool) (c : Option Program)
    (hb : b = Bool.true → p.identPrefixesCovered = Bool.true) (h : Inv m k s p) :
    Inv m k { s with identPrefixesTrusted := b, currentProgram := c } p := by
  have hB : Base m s p → Base m { s with identPrefixesTrusted := b, currentProgram := c } p :=
    fun hB => { hB with prefixesCovered := hb, stateFnsLocal := { hB.stateFnsLocal with } }
  have hBM : BaseModels m s p →
      BaseModels m { s with identPrefixesTrusted := b, currentProgram := c } p :=
    fun hB' => { hB hB'.toBase with modelsExpand := hB'.modelsExpand }
  have hBL : BaseModelsLifted m s p →
      BaseModelsLifted m { s with identPrefixesTrusted := b, currentProgram := c } p :=
    fun hB' => { hB' with prefixesCovered := hb, stateFnsLocal := { hB'.stateFnsLocal with } }
  cases k
  case typed =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hT⟩ := h
    exact ⟨hB h1, h2, h3, h4, h5, { h6 with }, { h7 with }, h8, h9, h10, { h11 with }, h12, hT⟩
  case structured =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hT⟩ := h
    exact ⟨hB h1, h2, h3, h4, h5, h6, h7, h8, { h9 with }, { h10 with }, { h11 with }, hT⟩
  case callFree =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hT⟩ := h
    exact ⟨hB h1, h2, h3, h4, h5, h6, h7, h8, h9, { h10 with }, { h11 with }, { h12 with }, h13, hT⟩
  case totalized =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hT⟩ := h
    exact ⟨hBM h1, h2, h3, h4, h5, h6, h7, h8, { h9 with }, { h10 with }, h11, hT⟩
  case loopFree =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hT⟩ := h
    exact ⟨hBM h1, h2, h3, h4, h5, h6, h7, h8, h9, { h10 with }, { h11 with }, h12, hT⟩
  case monomorphic =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hT⟩ := h
    exact ⟨hBM h1, h2, h3, h4, h5, h6.setTrust b c, h7, h8, h9, h10, { h11 with }, h12, hT⟩
  case specialized =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hT⟩ := h
    exact ⟨hBM h1, h2, h3, h4, h5, h6.setTrust b c, h7, h8, h9, h10, { h11 with }, h12, hT⟩
  case lifted | final => exact ⟨hBL h.1, h.2⟩
  all_goals exact ⟨hBM h.1, h.2⟩

/-- The invariant of every segment includes the facts every segment keeps but the order of the
    functions' operators. -/
private theorem Inv.base {m : Lambda.Factory CoreLParams} {k : Segment}
    {s : Transform.CoreTransformState} {p : Program} (h : Inv m k s p) : BaseNoOrder m s p := by
  cases k <;> first | exact h.1.toBaseNoOrder | exact h.1.toBase.toBaseNoOrder

/-- **The invariant holds of the state the next phase starts from**: after a run of a phase of
    the default order, which keeps the trust flag (`TrustFlagKeptObligation`), to a state and
    program the invariant admits, it admits them with the trust flag the verifier's run sets. -/
theorem Inv.next (hK : TrustFlagKeptObligation) {o : VerifyOptions} {φ : PipelinePhase}
    (hφ : φ ∈ wpPhaseListWith o Lambda.FactoryG.default) {k : Segment}
    {s s₁ : Transform.CoreTransformState} {p p₁ : Program} (hr : φ.Runs s p s₁ p₁)
    (hi : Inv Lambda.FactoryG.default k s₁ p₁) :
    Inv Lambda.FactoryG.default k
      { s₁ with identPrefixesTrusted := φ.nextIdentPrefixesTrusted s p₁ } p₁ := by
  refine hi.setTrust _ s₁.currentProgram fun hb => ?_
  simp only [PipelinePhase.nextIdentPrefixesTrusted, Bool.and_eq_true, Bool.or_eq_true] at hb
  exact hb.2.elim (fun h => hi.base.prefixesCovered ((hK o φ hφ _ _ _ _ hr).trans h)) id

/-! ## Carrying specifications back one phase -/

/-- **A phase obligation carries the specification of each entry back to the entry with its
    name**: from what `pre` admits, a run of `phase` from `p` to `p'` gives the specification
    of the entry named `n` of `p` from that of `p'`, for the same kept assertions. -/
private theorem PhaseSound.back {pre post : Transform.CoreTransformState → Program → Prop}
    {phase : PipelinePhase}
    (h : PhaseSound pre post (fun _ _ => idRoute) (fun _ _ _ _ => True) phase)
    {s s' : Transform.CoreTransformState} {p p' : Program} (hpre : pre s p)
    (hrun : phase.Runs s p s' p') {keep : AssertId Expression → Prop} {n : EntryName}
    (hs : EntrySpecHolds keep s'.factory p' n) : EntrySpecHolds keep s.factory p n :=
  (h.1 s p s' p' hpre hrun).id_back hs

/-- **A phase obligation holds from less**: from a precondition that gives its own. -/
private theorem PhaseSound.of_pre
    {pre pre' post : Transform.CoreTransformState → Program → Prop}
    {route : Program → Program → EntryName → EntryRoute}
    {keep : Program → Program → EntryName → AssertId Expression → Prop} {phase : PipelinePhase}
    (hp : ∀ s p, pre' s p → pre s p) (h : PhaseSound pre post route keep phase) :
    PhaseSound pre' post route keep phase :=
  ⟨fun s p s' p' h' => h.1 s p s' p' (hp s p h'), fun s p s' p' h' => h.2 s p s' p' (hp s p h')⟩

/-- **A procedure filter carries the contract of a procedure it names back**: when the filter
    keeps the procedure named `n` if the input has one, the specification of `.proc n` in the
    output gives it in the input. -/
private theorem filter_back_proc {pre post : Transform.CoreTransformState → Program → Prop}
    {phase : PipelinePhase} (h : PhaseSound pre post filterRoute filterKeep phase)
    {s s' : Transform.CoreTransformState} {p p' : Program} (hpre : pre s p)
    (hrun : phase.Runs s p s' p') {n : String}
    (hkeep : (p.findProcByString? n).isSome → (p'.findProcByString? n).isSome)
    {keep : AssertId Expression → Prop}
    (hs : EntrySpecHolds keep s'.factory p' (.proc n)) :
    EntrySpecHolds keep s.factory p (.proc n) := by
  intro q hq
  have hr : filterRoute p p' (.proc n) = .covered [.proc n] := by
    simp only [filterRoute, hkeep (by simp [hq]), ite_true]
  exact h.1 s p s' p' hpre hrun (.proc n) _ hr (fun _ => keep)
    (fun _ ht => List.mem_singleton.1 ht ▸ hs) q hq

/-- **A procedure filter carries the specification of the declarations back**, for the
    assertions the filter keeps (`filterKeep`). -/
private theorem filter_back_decls {pre post : Transform.CoreTransformState → Program → Prop}
    {phase : PipelinePhase} (h : PhaseSound pre post filterRoute filterKeep phase)
    {s s' : Transform.CoreTransformState} {p p' : Program} (hpre : pre s p)
    (hrun : phase.Runs s p s' p') {keep : AssertId Expression → Prop}
    (hs : EntrySpecHolds keep s'.factory p' .decls) :
    EntrySpecHolds (fun a => filterKeep p p' .decls a ∧ keep a) s.factory p .decls :=
  (h.1 s p s' p' hpre hrun .decls [.decls] rfl (fun _ => keep)
    fun _ ht => List.mem_singleton.1 ht ▸ hs).of_keep_imp fun _ ⟨hk, ha⟩ =>
      ⟨hk, fun _ _ => ha⟩

/-! ## The segments of the pipeline -/

/-- The invariant over Core's built-ins and the default extra functions. -/
private abbrev wpI : Segment → Transform.CoreTransformState → Program → Prop :=
  Inv Lambda.FactoryG.default

/-- The standard models of the output of every run of the phases `l` from `t` and `q` expand. -/
private abbrev OutputsExpand (l : List PipelinePhase) (t : Transform.CoreTransformState)
    (q : Program) : Prop :=
  ∀ t₂ q₂, PhasesRunRecording l t q t₂ q₂ → ProcModelsExpand t₂.factory q₂

/-- The copies of polymorphic functions the output of every run of the phases `l` from `t` and
    `q` names are placed before the declarations naming them. -/
private abbrev OutputsPlaceCopies (l : List PipelinePhase) (t : Transform.CoreTransformState)
    (q : Program) : Prop :=
  ∀ t₂ q₂, PhasesRunRecording l t q t₂ q₂ → MonoCopiesPlacedBeforeAt t₂ q₂

/-- The phases after the second procedure filter (`wpTailPhases`) but the last, `stringsToSmt`,
    with the pre- and
    postconditions of their obligations; the preconditions up to `monomorphizeFunctions` carry
    that the standard models of its output expand and that the copies its input names are placed
    before the declarations naming them, and those up to the WP phase that the program has no
    `assert` (`Program.noAsserts`). -/
private def wpTailSpecs (o : VerifyOptions) : List PhaseSpec :=
  [{ phase := insertLoopInvariantAssertsPipelinePhase,
     pre := fun t q => (wpI .totalized t q ∧ OutputsExpand [insertLoopInvariantAssertsPipelinePhase,
       loopElimPipelinePhase, genOpaqueTypeParamsPipelinePhase,
       monomorphizeFunctionsPipelinePhase] t q ∧ OutputsPlaceCopies
       [insertLoopInvariantAssertsPipelinePhase, loopElimPipelinePhase,
         genOpaqueTypeParamsPipelinePhase] t q) ∧ q.noAsserts,
     post := wpI .totalized },
   { phase := loopElimPipelinePhase,
     pre := fun t q => (wpI .totalized t q ∧ OutputsExpand [loopElimPipelinePhase,
       genOpaqueTypeParamsPipelinePhase, monomorphizeFunctionsPipelinePhase] t q ∧
       OutputsPlaceCopies [loopElimPipelinePhase, genOpaqueTypeParamsPipelinePhase] t q) ∧
       q.noAsserts,
     post := wpI .loopFree },
   { phase := genOpaqueTypeParamsPipelinePhase,
     pre := fun t q => (wpI .loopFree t q ∧ OutputsExpand [genOpaqueTypeParamsPipelinePhase,
       monomorphizeFunctionsPipelinePhase] t q ∧
       OutputsPlaceCopies [genOpaqueTypeParamsPipelinePhase] t q) ∧ q.noAsserts,
     post := wpI .monomorphic },
   { phase := monomorphizeFunctionsPipelinePhase,
     pre := fun t q => (wpI .monomorphic t q ∧
       OutputsExpand [monomorphizeFunctionsPipelinePhase] t q ∧ OutputsPlaceCopies [] t q) ∧
       q.noAsserts,
     post := wpI .specialized },
   { phase := simplifyPhase, pre := fun t q => wpI .specialized t q ∧ q.noAsserts,
     post := wpI .specialized },
   { phase := NondetElim.nondetElimPipelinePhase,
     pre := fun t q => wpI .specialized t q ∧ q.noAsserts, post := wpI .simplified },
   { phase := declObligationsPipelinePhase o Lambda.FactoryG.default,
     pre := fun t q => wpI .simplified t q ∧ q.noAsserts,
     post := wpI .lemmaFree, route := declObligationsRoute },
   -- No `assert` reaches the VC generator.
   { phase := wpPipelinePhase Lambda.FactoryG.default,
     pre := fun t q => wpI .lemmaFree t q ∧ q.noAsserts, post := wpI .contractFree },
   { phase := ssaPipelinePhase Lambda.FactoryG.default, pre := wpI .contractFree,
     post := wpI .passive },
   { phase := wpRewriteLoopPipelinePhase Lambda.FactoryG.default, pre := wpI .passive,
     post := wpI .passive },
   { phase := betaReducePipelinePhase, pre := wpI .passive, post := wpI .passive },
   { phase := contextualRewritePhase, pre := wpI .passive, post := wpI .passive },
   { phase := lambdaLiftPipelinePhase Lambda.FactoryG.default, pre := wpI .passive,
     post := wpI .lifted },
   { phase := separateVarNamesPipelinePhase, pre := wpI .lifted, post := wpI .final }]

/-- The phases after call elimination and before the second filter with the pre- and
    postconditions of their obligations; the preconditions before `seqTotalize` carry that the
    standard models of the output of `precondElim` expand. -/
private def callFreeSpecs (o : VerifyOptions) : List PhaseSpec :=
  [{ phase := termCheckPipelinePhase,
     pre := fun t q => (wpI .callFree t q ∧ ∀ t₂ q₂, PhasesRunRecording [termCheckPipelinePhase,
       precondElimPipelinePhase o.effectiveContractWF] t q t₂ q₂ →
       ProcModelsExpand t₂.factory q₂) ∧ q.noAsserts,
     post := wpI .callFree },
   { phase := precondElimPipelinePhase o.effectiveContractWF,
     pre := fun t q => (wpI .callFree t q ∧ ∀ t₂ q₂, PhasesRunRecording
       [precondElimPipelinePhase o.effectiveContractWF] t q t₂ q₂ →
       ProcModelsExpand t₂.factory q₂) ∧ q.noAsserts,
     post := wpI .callFree },
   { phase := seqTotalizePipelinePhase,
     pre := fun t q => (wpI .callFree t q ∧ ProcModelsExpand t.factory q) ∧ q.noAsserts,
     post := wpI .totalized }]

/-- **A run of phases that keep a program without `assert` keeps it** (`Program.noAsserts`),
    given that the phases of `wpNoAssertPhases` keep it (`NoAssertsKeptObligation`). -/
private theorem PhasesRunRecording.noAsserts (hNA : NoAssertsKeptObligation) {o : VerifyOptions} :
    ∀ {l : List PipelinePhase} {s s' : Transform.CoreTransformState} {p p' : Program},
      (∀ φ ∈ l, φ ∈ wpNoAssertPhases o) → PhasesRunRecording l s p s' p' → p.noAsserts →
        p'.noAsserts
  | _, _, _, _, _, _, .nil, h => h
  | _, _, _, _, _, hl, .cons hr rest, h =>
    PhasesRunRecording.noAsserts hNA (fun φ hφ => hl φ (List.mem_cons_of_mem _ hφ)) rest
      (hNA o _ (hl _ List.mem_cons_self) _ _ _ _ h hr)

/-- **No `assert` reaches the VC generator**: a run of `desugarAsserts` followed by the phases
    from `eraseAscriptions` to `declObligations` (`wpNoAssertPhases`), as the default
    `--vcgen wp` order runs them, ends in a program with the fact `noAssertOnlyCheckAssume`, the
    one the WP phase requires (`Program.noAsserts`): the desugaring leaves no `assert`
    (`desugarAssertsPhase_noAsserts`), and those phases keep the fact (`noAssertsKept`). -/
theorem wpVCGenInput_noAsserts {o : VerifyOptions}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : PhasesRunRecording (desugarAssertsPipelinePhase :: wpNoAssertPhases o) s p s' p') :
    ProgramFact.noAssertOnlyCheckAssume.holds p' := by
  cases h with
  | cons hr rest =>
    exact PhasesRunRecording.noAsserts noAssertsKept (fun _ h => h) rest
      (desugarAssertsPhase_noAsserts hr)

/-- **The phases after the second procedure filter carry every specification back from the
    verification conditions**: from what `Inv .totalized` admits, a run of `wpTailPhases` to
    `q` whose verification conditions other than covers have no counterexample over the runtime factory of
    all of `q`'s declarations, and where the standard models of every output of
    `monomorphizeFunctions` expand and the copies every input of it names are placed before the
    declarations naming them, gives the specification of every entry of its input. -/
private theorem wpTailPhases_back {o : VerifyOptions} (hK : TrustFlagKeptObligation)
    (hIL : InsertLoopInvariantAssertsSound) (hLE : LoopElimSound)
    (hGO : GenOpaqueTypeParamsSound) (hMF : MonomorphizeFunctionsSound)
    (hSi : SimplifySound) (hND : NondetElimSound)
    (hDO : DeclObligationsSound o) (hWP : WPSound)
    (hSSA : SSASound) (hWL : WPLoopSound)
    (hBR : BetaReduceSound) (hCR : ContextualRewriteSound)
    (hLL : LambdaLiftSound) (hSV : SeparateVarNamesSound) (hSS : StringsToSmtObligationsSound)
    (hEx : ObligationExtractionRuntimeSound) (hWT : ExtractedObligationsWellTypedObligation)
    {s s' : Transform.CoreTransformState} {p q : Program}
    (hNA : NoAssertsKeptObligation)
    (hi : Inv Lambda.FactoryG.default .totalized s p) (hna : p.noAsserts)
    (hMO : OutputsExpand [insertLoopInvariantAssertsPipelinePhase, loopElimPipelinePhase,
      genOpaqueTypeParamsPipelinePhase, monomorphizeFunctionsPipelinePhase] s p)
    (hMP : OutputsPlaceCopies [insertLoopInvariantAssertsPipelinePhase, loopElimPipelinePhase,
      genOpaqueTypeParamsPipelinePhase] s p)
    (h : PhasesRunRecording (wpTailPhases o Lambda.FactoryG.default) s p s' q)
    {obs : ProofObligations Expression} (hobs : obligationsOf q s'.factory = .ok obs)
    (hval : ∀ ob ∈ obs, ob.property ≠ .cover →
      ObligationNoCexOver (runtimeFactoryOf s'.factory q.decls) ob)
    (n : EntryName) : EntrySpecHolds (fun _ => True) s.factory p n := by
  have hm : ∀ φ ∈ wpTailPhases o Lambda.FactoryG.default,
      φ ∈ wpPhaseListWith o Lambda.FactoryG.default := fun φ h => by
    simp only [wpPhaseListWith, wpLinkedPhases, List.mem_cons, List.mem_append]
    exact .inr (.inr (.inr (.inr h)))
  obtain ⟨s₁, p₁, hb, hl⟩ := PhasesRunRecording.append_inv
    (l₁ := (wpTailSpecs o).map PhaseSpec.phase) (l₂ := [stringsToSmtPipelinePhase]) h
  obtain ⟨s₂, p₂, hss, hl⟩ := hl.cons_inv
  obtain ⟨rfl, rfl⟩ := hl.nil_inv
  obtain ⟨R, K, hr⟩ := PhasesRunRecording.routed (specs := wpTailSpecs o) hb
  obtain ⟨hfin, hRS⟩ := routedSpecsCompose_holds (wpI .final) (wpTailSpecs o)
    (by
      simp only [wpTailSpecs, List.forall_mem_cons]
      exact ⟨hIL.of_pre fun _ _ h => h.1.1, hLE.of_pre fun _ _ h => ⟨h.1.1, h.2⟩,
        hGO.1.of_pre fun _ _ h => h.1.1,
        ⟨fun _ _ _ _ h => hMF.1 _ _ _ _ ⟨h.1.1, h.1.2.2 _ _ .nil⟩,
          fun _ _ _ _ h hr => hMF.2 _ _ _ _ ⟨h.1.1, h.1.2.2 _ _ .nil⟩ hr (by
            have hx := h.1.2.1 _ _ (PhasesRunRecording.cons hr .nil); exact hx)⟩,
        hSi.of_pre fun _ _ => And.left, hND.of_pre fun _ _ => And.left,
        hDO.of_pre fun _ _ => And.left, hWP.of_pre fun _ _ => And.left,
        hSSA, hWL, hBR, hCR, hLL, hSV, nofun⟩)
    (by
      simp only [wpTailSpecs, PhaseSpecsLinked, PhaseSpec.entry, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | exact fun _ _ _ _ hp hr hi => ⟨⟨Inv.next hK (hm _ (by simp [wpTailPhases])) hr hi,
            fun _ _ h => hp.1.2.1 _ _ (.cons hr h), fun _ _ h => hp.1.2.2 _ _ (.cons hr h)⟩,
            hNA o _ (by simp [wpNoAssertPhases]) _ _ _ _ hp.2 hr⟩
        | exact fun _ _ _ _ hp hr hi => ⟨Inv.next hK (hm _ (by simp [wpTailPhases])) hr hi,
            hNA o _ (by simp [wpNoAssertPhases]) _ _ _ _ hp.2 hr⟩
        | exact fun _ _ _ _ _ hr hi => Inv.next hK (hm _ (by simp [wpTailPhases])) hr hi)
    _ _ _ _ _ _ ⟨⟨hi, hMO, hMP⟩, hna⟩ hr
  obtain ⟨ts, hts, hK⟩ := hr.total
    (by
      simp only [wpTailSpecs, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;>
        intro _ _ n <;> cases n <;> exact ⟨_, rfl⟩)
    (by simp [wpTailSpecs]) n
  obtain ⟨obs₁, hobs₁, hval₁⟩ := hSS _ _ _ _ obs hfin hss hobs hval
  exact (hRS n ts hts (fun _ _ => True) fun t _ =>
    hEx _ _ obs₁ hfin hobs₁ (fun ob h hc => ⟨hWT _ _ _ hfin hobs₁ ob h hc, hval₁ ob h hc⟩)
      t).of_keep_imp
    fun a _ => ⟨hK a, fun _ _ => trivial⟩

/-- **The phases after call elimination and before the second filter keep the invariant and
    carry every specification back**: a run of `termCheck`, `precondElim` and `seqTotalize` from
    what `Inv .callFree` admits, where the standard models of every output of `termCheck` and
    `precondElim` expand, ends in what `Inv .totalized` admits, and the specification of each
    entry of its output gives that of its input. -/
private theorem callFreeSegment {o : VerifyOptions} (hK : TrustFlagKeptObligation)
    (hNA : NoAssertsKeptObligation)
    (hTm : TermCheckSound) (hPE : PrecondElimSound o) (hST : SeqTotalizeSound)
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (hi : Inv Lambda.FactoryG.default .callFree s p) (hna : p.noAsserts)
    (hME : ∀ s₂ p₂, PhasesRunRecording [termCheckPipelinePhase,
      precondElimPipelinePhase o.effectiveContractWF] s p s₂ p₂ → ProcModelsExpand s₂.factory p₂)
    (h : PhasesRunRecording [termCheckPipelinePhase,
      precondElimPipelinePhase o.effectiveContractWF, seqTotalizePipelinePhase] s p s' p') :
    Inv Lambda.FactoryG.default .totalized s' p' ∧ p'.noAsserts ∧
      ∀ keep n, EntrySpecHolds keep s'.factory p' n → EntrySpecHolds keep s.factory p n := by
  have hna' := PhasesRunRecording.noAsserts hNA (o := o) (by simp [wpNoAssertPhases]) h hna
  obtain ⟨R, K, hr⟩ := PhasesRunRecording.routed (specs := callFreeSpecs o) h
  obtain ⟨rfl, rfl⟩ := hr.eq_id (by simp [callFreeSpecs])
  have hm : ∀ φ ∈ wpCallSegment o, φ ∈ wpPhaseListWith o Lambda.FactoryG.default := fun _ h => by
    simp only [wpPhaseListWith, wpLinkedPhases, List.mem_cons, List.mem_append]
    exact .inr (.inr (.inr (.inl (.inl (.inr h)))))
  obtain ⟨hexit, hRS⟩ := routedSpecsCompose_holds (wpI .totalized) (callFreeSpecs o)
    (by
      simp only [callFreeSpecs, List.forall_mem_cons]
      exact ⟨hTm.of_pre fun _ _ h => h.1.1, hPE.of_pre fun _ _ h => h.1.1, hST, nofun⟩)
    ⟨fun _ _ _ _ ⟨⟨_, hME⟩, hn⟩ hr hi =>
        ⟨⟨Inv.next (k := .callFree) hK (hm _ (by simp [wpCallSegment])) hr hi,
          fun _ _ h => hME _ _ (.cons hr h)⟩,
          hNA o _ (by simp [wpNoAssertPhases]) _ _ _ _ hn hr⟩,
      fun _ _ _ _ ⟨⟨_, hME⟩, hn⟩ hr hi =>
        ⟨⟨Inv.next (k := .callFree) hK (hm _ (by simp [wpCallSegment])) hr hi,
          hME _ _ (.cons hr .nil)⟩, hNA o _ (by simp [wpNoAssertPhases]) _ _ _ _ hn hr⟩,
      fun _ _ _ _ _ hr hi =>
        Inv.next (k := .totalized) hK (hm _ (by simp [wpCallSegment])) hr hi, trivial⟩
    _ _ _ _ _ _ ⟨⟨hi, hME⟩, hna⟩ hr
  exact ⟨hexit, hna', fun _ _ hs => hRS.id_back hs⟩

/-- **`eraseAscriptions` keeps every CFG body**: it rewrites expressions only, so its input has no
    CFG body when its output has none. -/
private theorem eraseAscriptions_noCFGBodies {s s' : Transform.CoreTransformState}
    {p p' : Program} (h : eraseAscriptionsPipelinePhase.Runs s p s' p')
    (hn : ProgramFact.noCFGBodies.holds p') : ProgramFact.noCFGBodies.holds p := by
  obtain ⟨_, h⟩ := h
  simp only [eraseAscriptionsPipelinePhase, modelPreservingPipelinePhase] at h
  split at h
  · cases h
    exact hn
  · cases h
    simp only [ProgramFact.holds, Program.allStructured, Program.eraseAscriptions,
      Program.mapExprs, List.all_map, List.all_eq_true, Function.comp_apply] at hn ⊢
    intro d hd
    cases d with
    | proc q md =>
      have hd' := hn _ hd
      revert hd'
      cases hq : q.body <;>
        simp_all [Decl.mapExprs, Procedure.mapAllExprs, Procedure.mapExprs,
          Decl.isStructuredOrNonProc, Imperative.Body.isCfg, Imperative.Body.getCfg, Except.isOk,
          Except.toBool]
    | _ => rfl

/-- **`desugarAsserts` keeps every CFG body**: it rewrites the commands of a body only, so its
    input has no CFG body when its output has none. -/
private theorem desugarAsserts_noCFGBodies {s s' : Transform.CoreTransformState}
    {p p' : Program} (h : desugarAssertsPipelinePhase.Runs s p s' p')
    (hn : ProgramFact.noCFGBodies.holds p') : ProgramFact.noCFGBodies.holds p := by
  obtain ⟨_, h⟩ := h
  simp only [desugarAssertsPipelinePhase, desugarAssertsTransform] at h
  split at h
  · cases h
    exact hn
  · cases h
    simp only [ProgramFact.holds, Program.allStructured, Program.desugarAsserts, List.all_map,
      List.all_eq_true, Function.comp_apply] at hn ⊢
    intro d hd
    cases d with
    | proc q md =>
      have hd' := hn _ hd
      revert hd'
      cases hq : q.body <;>
        simp_all [Body.desugarAsserts, Decl.isStructuredOrNonProc, Imperative.Body.isCfg,
          Imperative.Body.getCfg, Except.isOk, Except.toBool]
    | _ => rfl

/-! ## The top-level theorem -/

/-! ## Callees declared before their callers

`CalleesDeclaredBefore` is defined with the pipeline's soundness statements, which the phase
property files sit below, so the facts about it are stated here. -/

/-- **A program declares every procedure after its callees or in one procedure block with them
    exactly when its erasure does**: erasing annotations keeps each declaration's kind, position
    and metadata, each procedure's name and the procedures it calls. -/
theorem calleesDeclaredBefore_eraseAnnots (p : Program) :
    CalleesDeclaredBefore p.eraseAnnots ↔ CalleesDeclaredBefore p := by
  have key : ∀ (i : Nat) (q : Procedure) md, p.eraseAnnots.decls[i]? = some (Decl.proc q md) ↔
      ∃ q₀ : Procedure, p.decls[i]? = some (Decl.proc q₀ md) ∧ q = q₀.eraseAnnots := by
    intro i q md
    simp only [Program.eraseAnnots, List.getElem?_map]
    cases p.decls[i]? with
    | none => simp
    | some d => cases d <;> simp [Decl.eraseAnnots] <;> grind
  have hs : ∀ i j, ProcBlockSpans p.eraseAnnots i j ↔ ProcBlockSpans p i j := by
    have ht : ∀ k : Nat, p.eraseAnnots.decls[k]?.bind Decl.procBlockTag? =
        p.decls[k]?.bind Decl.procBlockTag? := fun k => by
      simp only [Program.eraseAnnots, List.getElem?_map]
      cases p.decls[k]? with
      | none => rfl
      | some d => cases d <;> rfl
    simp only [ProcBlockSpans, ht, implies_true]
  constructor
  · intro h i q md hq n hn hne j q' md' hq' hqn
    exact (h i q.eraseAnnots md ((key ..).2 ⟨q, hq, rfl⟩) n
      (by rwa [Procedure.calledProcedureNames_eraseAnnots]) hne j q'.eraseAnnots md'
      ((key ..).2 ⟨q', hq', rfl⟩) hqn).imp id (hs i j).1
  · intro h i q md hq n hn hne j q' md' hq' hqn
    obtain ⟨q₀, hq₀, rfl⟩ := (key ..).1 hq
    obtain ⟨q₁, hq₁, rfl⟩ := (key ..).1 hq'
    exact (h i q₀ md hq₀ n (by rwa [Procedure.calledProcedureNames_eraseAnnots] at hn) hne j q₁
      md' hq₁ hqn).imp id (hs i j).2

/-- **Type checking keeps every procedure declared after each procedure it calls, or in one
    procedure block with it** (`CalleesDeclaredBefore`): the program `Core.typeCheck`
    returns erases to the written one (`typeCheck_eraseAnnots`). -/
theorem typeCheckPhase_calleesDeclaredBefore {options : VerifyOptions}
    {factory : Option (Lambda.Factory CoreLParams)} {moreFns : Lambda.Factory CoreLParams}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : (typeCheckPipelinePhase options factory moreFns).Runs s p s' p')
    (hc : CalleesDeclaredBefore p) : CalleesDeclaredBefore p' := by
  obtain ⟨_, h⟩ := h
  simp only [typeCheckPipelinePhase, modelPreservingPipelinePhase] at h
  split at h
  · cases h
    have hd := (calleesDeclaredBefore_eraseAnnots _).1
      ((typeCheck_eraseAnnots _ _ _ _ _ ‹_›) ▸ (calleesDeclaredBefore_eraseAnnots p).2 hc)
    simpa [CalleesDeclaredBefore, ProcBlockSpans, Program.withCollectedIdentPrefixes,
      Program.addIdentPrefixes_decls] using hd
  · cases h

/-- **A program the program checker accepts passed the procedure-scope check.** -/
private theorem typeCheckIn_scope {S : Std.HashSet String} {C : Expression.TyContext}
    {Env : Expression.TyEnv} {p : Program} {r : Program × Expression.TyEnv}
    (h : Program.typeCheckIn S C Env p = .ok r) : Program.checkProcedureScope p = .ok () := by
  unfold Program.typeCheckIn at h
  obtain ⟨⟨⟩, hc, -⟩ := (Except.bind_is_ok _ _ _).1 h
  exact hc

/-- **The written program of a successful type-checking run declares every procedure after its
    callees or in one procedure block with them** (`CalleesDeclaredBefore`), when the checked
    program's procedure names are distinct: type checking starts with the procedure-scope check
    (`checkProcedureScope_calleesDeclaredBefore`). -/
theorem typeCheckPhase_calleesDeclaredBefore_input {options : VerifyOptions}
    {factory : Option (Lambda.Factory CoreLParams)} {moreFns : Lambda.Factory CoreLParams}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : (typeCheckPipelinePhase options factory moreFns).Runs s p s' p')
    (hu : p'.ProcNamesUnique) : CalleesDeclaredBefore p := by
  obtain ⟨_, h⟩ := h
  simp only [typeCheckPipelinePhase, modelPreservingPipelinePhase] at h
  split at h
  · cases h
    rename_i p₁ htc
    have he := congrArg Program.decls (typeCheck_eraseAnnots _ _ _ _ _ htc)
    have hn : ∀ n d, Decl.isProcNamed n d.eraseAnnots = Decl.isProcNamed n d := fun n d => by
      cases d <;> rfl
    have hu₀ : p.ProcNamesUnique := fun n => by
      have hl := congrArg (fun l => (List.filter (Decl.isProcNamed n) l).length) he
      simp only [Program.eraseAnnots, List.filter_map, List.length_map, Function.comp_def, hn] at hl
      rw [← hl]
      simpa [Program.withCollectedIdentPrefixes, Program.addIdentPrefixes_decls] using hu n
    refine checkProcedureScope_calleesDeclaredBefore ?_ hu₀
    unfold Core.typeCheck at htc
    simp only [bind, Except.bind] at htc
    repeat' (split at htc <;> try (first | (cases htc; done) | contradiction))
    all_goals exact typeCheckIn_scope ‹_›
  · cases h

/-- **The default `--vcgen wp` pipeline is sound, from its obligations**
    (`WPPipelineSoundnessObligation`): when type checking, every phase of the default order and
    the procedure filters meet their obligations, call elimination is modularly sound and
    establishes the call-free invariant (`CallElimInvariantSound`), the lemmas the top-level
    statement claims about survive both filters (`KeepFilteredRecordingObligation`), no phase
    changes the trust flag (`TrustFlagKeptObligation`) and obligation extraction is sound over
    the runtime factory (`ObligationExtractionRuntimeSound`) and the verification conditions it
    reads type-check (`ExtractedObligationsWellTypedObligation`), the type-checked program
    meets its specification whenever no verification condition of the pipeline's last program
    has a counterexample, when Core's built-ins are ready for Simplify (`BuiltinFactoryReadyObligation`).
    Type checking's obligation reads the absence of CFG bodies: without a procedure filter from
    `assertNoCFGBodies`, which checks the type-checked program, and with one from the top-level
    statement's premise about the written program. Call elimination reads its input's
    procedures declared after their callees or in one procedure block with them: the written
    program meets it (`typeCheckPhase_calleesDeclaredBefore_input`), type checking keeps it
    (`typeCheckPhase_calleesDeclaredBefore`) and the phases before `callElim` keep it
    (`CalleesDeclaredBeforeKeptObligation`). Monomorphization reads the copies its input names
    placed before the declarations naming them (`MonoCopiesPlacedObligation`). The phases from
    `termCheck` to the WP phase read programs without `assert`: `desugarAsserts` leaves none
    (`desugarAssertsPhase_noAsserts`), and the phases after it keep that (`noAssertsKept`). -/
theorem wpPipelineSoundness_of_obligations
    (hTC : ∀ o, TypeCheckSound o) (hD : DesugarAssertsTypedSound)
    (hE : EraseAscriptionsSound)
    (hF1 : ∀ ps, FilterProceduresFirstSound ps) (hA : AssertNoCFGBodiesSound)
    (hCE : CallElimModularSound) (hTm : TermCheckSound)
    (hPE : ∀ o, PrecondElimSound o) (hST : SeqTotalizeSound)
    (hF2 : ∀ ps, FilterProceduresSecondSound ps)
    (hIL : InsertLoopInvariantAssertsSound) (hLE : LoopElimSound)
    (hGO : GenOpaqueTypeParamsSound) (hMF : MonomorphizeFunctionsSound)
    (hSi : SimplifySound) (hND : NondetElimSound)
    (hDO : ∀ o, DeclObligationsSound o)
    (hWP : WPSound) (hSSA : SSASound)
    (hWL : WPLoopSound) (hBR : BetaReduceSound)
    (hCR : ContextualRewriteSound) (hLL : LambdaLiftSound)
    (hSV : SeparateVarNamesSound) (hSS : StringsToSmtObligationsSound)
    (hEx : ObligationExtractionRuntimeSound) (hWT : ExtractedObligationsWellTypedObligation)
    (hCEinv : CallElimInvariantSound)
    (hKeep : KeepFilteredRecordingObligation)
    (hK : TrustFlagKeptObligation) (hBF : BuiltinFactoryReadyObligation)
    (hCK : CalleesDeclaredBeforeKeptObligation) (hMC : MonoCopiesPlacedObligation) :
    WPPipelineSoundnessObligation := by
  intro o ho p hng hmcf hncW s₁ p₁ s' q htc hrun hME hMO obs hobs hval hfree hrest eps heps
  have hNA := noAssertsKept
  have hMP := hMC o ho p hng hmcf hncW s₁ p₁ htc
  have htrust := callerFunctionsTrusted_default hBF
  have hF₀ := addFactory_default
  replace htc := PhasesRunRecording.of_rel₂ (coreTypeCheckPhases_alike ho _) htc
  replace hrun := PhasesRunRecording.of_rel₂ (coreLinkedPhases_alike ho _) hrun
  have htcR := htc
  obtain ⟨F₁, hF₁, -, -⟩ := id htrust
  obtain rfl : Core.Factory = F₁ := Except.ok.inj (hF₀.symm.trans hF₁)
  obtain ⟨s₀, p₀, rtc, htc⟩ := htc.cons_inv
  obtain ⟨rfl, rfl⟩ := htc.nil_inv
  rw [wpLinkedPhases] at hrun
  obtain ⟨sD, pD, rd, hrun⟩ := hrun.cons_inv
  have rdR := rd
  have hnaD := desugarAssertsPhase_noAsserts rd
  obtain ⟨sE, pE, re, hrun⟩ := hrun.cons_inv
  have reR := re
  obtain ⟨s₆, p₆, hrun, hT⟩ := hrun.append_inv
  obtain ⟨s₅, p₅, hrun, hf₂⟩ := hrun.append_inv
  obtain ⟨s₂, p₂, hf₁, hM⟩ := hrun.append_inv
  have hMR := hM
  have hf₁R := hf₁
  have hf₂R := hf₂
  have hna₂ : p₂.noAsserts := PhasesRunRecording.noAsserts hNA (o := o)
    (fun _ h => List.mem_cons_of_mem _ (by simp [h])) hf₁
    (hNA o _ (by simp [wpNoAssertPhases]) _ _ _ _ hnaD re)
  obtain ⟨sc, pc, ra, hM₁⟩ := hM.cons_inv
  have hnc : o.proceduresToVerify = none → ProgramFact.noCFGBodies.holds p₀ := fun hp => by
    simp only [procedureFilterPhases, hp] at hf₁
    obtain ⟨-, rfl⟩ := hf₁.nil_inv
    exact desugarAsserts_noCFGBodies rd (eraseAscriptions_noCFGBodies re (assertPhase_runs ra).2.2)
  obtain ⟨i₀, hfac⟩ := hTC o p _ _ hng hmcf rtc hnc hncW
  have hn₀ : ProgramFact.noCFGBodies.holds p₀ := by
    cases hp : o.proceduresToVerify with
    | none => exact hnc hp
    | some _ => exact typeCheckPhase_noCFGBodies rtc (hncW (by simp [hp]))
  have i₁ := i₀.setTrust Bool.false (some p₀) nofun
  have hmD : desugarAssertsPipelinePhase ∈ wpPhaseListWith o Lambda.FactoryG.default := by
    simp [wpPhaseListWith, wpLinkedPhases]
  have iD := Inv.next hK hmD rd (hD.1.2 _ _ _ _ ⟨i₁, hn₀⟩ rd).1
  have hnD := (hD.1.2 _ _ _ _ ⟨i₁, hn₀⟩ rd).2
  obtain ⟨hdFree, hdSpec⟩ := hD.2 _ _ _ _ ⟨i₁, hn₀⟩ rd
  have hmE : eraseAscriptionsPipelinePhase ∈ wpPhaseListWith o Lambda.FactoryG.default := by
    simp [wpPhaseListWith, wpLinkedPhases]
  have iE := Inv.next hK hmE re (hE.1.2 _ _ _ _ ⟨iD, hnD⟩ re).1
  obtain ⟨heFree, heSpec⟩ := hE.2 _ _ _ _ ⟨iD, hnD⟩ re
  obtain ⟨rfl, rfl, -⟩ := assertPhase_runs ra
  obtain ⟨s₃, p₃, rce, hM₂⟩ := hM₁.cons_inv
  have hna₃ : p₃.noAsserts := hNA o _ (by simp [wpNoAssertPhases]) _ _ _ _ hna₂ rce
  have hMEc : ∀ s₄ p₄, PhasesRunRecording [termCheckPipelinePhase,
      precondElimPipelinePhase o.effectiveContractWF] _ p₃ s₄ p₄ →
      ProcModelsExpand s₄.factory p₄ :=
    fun _ _ h => hME _ _ (.cons rd (.cons re (hf₁R.append (.cons ra (.cons rce h)))))
  have hCDc : CalleesDeclaredBefore pc :=
    hCK o _ _ _ _ i₁ (typeCheckPhase_calleesDeclaredBefore rtc
      (typeCheckPhase_calleesDeclaredBefore_input rtc (Base.procNames i₀.1)))
      (.cons rd (.cons re (hf₁R.append (.cons ra .nil))))
  have hMOc : OutputsExpand [insertLoopInvariantAssertsPipelinePhase, loopElimPipelinePhase,
      genOpaqueTypeParamsPipelinePhase, monomorphizeFunctionsPipelinePhase] s₆ p₆ :=
    fun _ _ h => hMO _ _ (.cons rd (.cons re (((hf₁R.append hMR).append hf₂R).append h)))
  have hMPc : OutputsPlaceCopies [insertLoopInvariantAssertsPipelinePhase, loopElimPipelinePhase,
      genOpaqueTypeParamsPipelinePhase] s₆ p₆ :=
    fun _ _ h => hMP _ _ (.cons rd (.cons re (((hf₁R.append hMR).append hf₂R).append h)))
  rw [← hfac] at hfree hrest ⊢
  have hmA : ProgramFact.assertPhase .noCFGBodies ∈ wpPhaseListWith o Lambda.FactoryG.default := by
    simp [wpPhaseListWith, wpLinkedPhases, wpCallSegment]
  have hmC : callElimPipelinePhase ∈ wpPhaseListWith o Lambda.FactoryG.default := by
    simp [wpPhaseListWith, wpLinkedPhases, wpCallSegment]
  cases hp : o.proceduresToVerify with
  | none =>
    simp only [procedureFilterPhases, hp] at hf₁ hf₂
    obtain ⟨rfl, rfl⟩ := hf₁.nil_inv
    obtain ⟨rfl, rfl⟩ := hf₂.nil_inv
    have i₂ := Inv.next hK hmA ra (hA.2 _ _ _ _ iE ra)
    have i₃ := Inv.next hK hmC rce (hCEinv _ _ _ _ i₂ hCDc rce)
    obtain ⟨i₅, hna₅, hback⟩ := callFreeSegment hK hNA hTm (hPE o) hST i₃ hna₃ hMEc hM₂
    have hp₃ : ∀ keep n, EntrySpecHolds keep s₃.factory p₃ n := fun _ n =>
      hback _ n ((wpTailPhases_back hK hIL hLE hGO hMF hSi hND (hDO o) hWP
        hSSA hWL hBR hCR hLL hSV hSS hEx hWT hNA i₅ hna₅ hMOc hMPc hT hobs hval n).of_keep_imp
        fun _ _ => trivial)
    have hce := hCE _ _ _ _ i₂ hCDc rce (heFree (hdFree hfree))
    refine ⟨fun n hn => hD.1.back ⟨i₁, hn₀⟩ rd <| hE.1.back ⟨iD, hnD⟩ re <| hA.back iE ra <|
      hce.1 (eps ++ (pE.decls.filterMap Decl.getProc?).map (·.header.name.name))
      (fun n _ => hp₃ _ _) (fun m hm q hq => ?_) n (List.mem_append_left _ hn),
      hD.1.back ⟨i₁, hn₀⟩ rd (hE.1.back ⟨iD, hnD⟩ re (hA.back iE ra (hce.2 _ (hp₃ _ _))))⟩
    obtain ⟨md, hmem, rfl⟩ := findProcByString?_mem hq
    exact (hm (List.mem_append_right _ (List.mem_map.2 ⟨q, List.mem_filterMap.2
      ⟨_, hmem, rfl⟩, rfl⟩))).elim
  | some ps =>
    simp only [procedureFilterPhases, hp] at hf₁ hf₂ hf₁R hf₂R
    have hmF1 : filterProceduresPipelinePhase ps ∈ wpPhaseListWith o Lambda.FactoryG.default := by
      simp [wpPhaseListWith, wpLinkedPhases, procedureFilterPhases, hp]
    have hmF2 : filterProceduresPipelinePhase ps (keepUnlistedLemmas := false) ∈
        wpPhaseListWith o Lambda.FactoryG.default := by
      simp [wpPhaseListWith, wpLinkedPhases, procedureFilterPhases, hp]
    obtain ⟨sd, pd, rf₁, hf₁⟩ := hf₁.cons_inv
    obtain ⟨rfl, rfl⟩ := hf₁.nil_inv
    obtain ⟨se, pe, rf₂, hf₂⟩ := hf₂.cons_inv
    obtain ⟨rfl, rfl⟩ := hf₂.nil_inv
    have iB := Inv.next hK hmF1 rf₁ ((hF1 ps).1.2 _ _ _ _ iE rf₁)
    have i₂ := Inv.next hK hmA ra (hA.2 _ _ _ _ iB ra)
    have i₃ := Inv.next hK hmC rce (hCEinv _ _ _ _ i₂ hCDc rce)
    obtain ⟨i₅, hna₅, hback⟩ := callFreeSegment hK hNA hTm (hPE o) hST i₃ hna₃ hMEc hM₂
    have i₆ := Inv.next hK hmF2 rf₂ ((hF2 ps).1.2 _ _ _ _ i₅ rf₂)
    have hna₆ := hNA o _ (by simp [wpNoAssertPhases, procedureFilterPhases, hp]) _ _ _ _ hna₅ rf₂
    obtain ⟨hfwdFree, hfwdSpec⟩ := (hF1 ps).2.2 _ _ _ _ iE rf₁
    have hce := hCE _ _ _ _ i₂ hCDc rce (hfwdFree (heFree (hdFree hfree)))
    have hall := wpTailPhases_back hK hIL hLE hGO hMF hSi hND (hDO o) hWP
      hSSA hWL hBR hCR hLL hSV hSS hEx hWT hNA i₆ hna₆ hMOc hMPc hT hobs hval
    have hproc : ∀ n ∈ ps, EntrySpecHolds (fun _ => True) s₃.factory p₃ (.proc n) := fun n hn =>
      hback _ _ (filter_back_proc (hF2 ps).1 i₅ rf₂ ((hF2 ps).2 _ _ _ _ rf₂ n hn) (hall _))
    refine ⟨fun n hn => hD.1.back ⟨i₁, hn₀⟩ rd <| hE.1.back ⟨iD, hnD⟩ re <|
      filter_back_proc (hF1 ps).1 iE rf₁
      ((hF1 ps).2.1 _ _ _ _ rf₁ n (heps ps hp n hn)) <| hA.back iB ra <|
        hce.1 ps hproc (fun m hm => hfwdSpec _ (heSpec _ (hdSpec _ (hrest ps hp m hm)))) n
          (heps ps hp n hn), ?_⟩
    have hd := hD.1.back ⟨i₁, hn₀⟩ rd <| hE.1.back ⟨iD, hnD⟩ re <|
      filter_back_decls (hF1 ps).1 iE rf₁ <| hA.back iB ra <|
      hce.2 _ <| hback _ _ <| filter_back_decls (hF2 ps).1 i₅ rf₂
        ((hall .decls).of_keep_imp (keep := claimedAssertions o p₀ .decls) fun _ _ => trivial)
    refine hd.of_keep_imp fun a ha => ?_
    exact (hKeep o ps hp Core.Factory p _ _ _ _ _ _ _ _ _ _ htcR (.cons rdR (.cons reR .nil))
      hf₁R hMR hf₂R a ha).imp_right (⟨·, ha⟩)

end Core.Specification.Analysis.WPPipeline

end -- public section
