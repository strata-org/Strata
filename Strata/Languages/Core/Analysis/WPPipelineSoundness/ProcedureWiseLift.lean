/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.RoutedSpecsCompose
public import Strata.Transform.DeadDefElimProps
public import Strata.DL.Imperative.BigStep.Adequacy
public import Strata.Languages.Core.Logic.LangDefProps
public import Strata.DL.Imperative.Logic.TraceInterpProps
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.Procedure
import Strata.Languages.Core.ProcedureProps
import Strata.Languages.Core.ProgramFactProps
import Strata.DL.Imperative.StmtSemanticsProps

/-! # Phases that rewrite each procedure on its own carry specifications back

A phase whose runs keep the factory and rewrite each procedure on its own by a rewrite whose
contract triple at a shifted gate gives the source's (`ProcedureContractReflectedShift`) carries
specifications back along `idRoute` (`procedureWiseLift_holds`). The declarations entry raises no
event for a procedure, and procedures add nothing to the runtime factory, so its runs and its
factory are the same in both programs.

A rewrite carrying its contract back through a per-body trace overapproximation
(`ProcedureContractReflectedStd`) between call-free programs meets that premise at the identity
shift (`ProcedureWise.shift_id_of_std`): a call-free run does not read the procedure map, so the
per-body result over the input's procedures is one over the output's, and every assertion of a
run is the last event of one of its prefixes. The per-body result, about the body itself, then
gives the contract, about the body wrapped in its procedure block, since the block's runs are the
body's with the final store projected through the entry store.

## Key theorems

- `procedureWiseLift_holds`: the lift.
- `ProcedureWise.shift_id_of_std`: the bridge from `ProcedureContractReflectedStd` to the lift's
  premise, through `triple_wrap_of_overapprox` (the contract triple of a call-free body carries
  back through a per-body trace overapproximation).
- Lemmas about a body wrapped in its procedure block, which the phase proofs reuse:
  `blockInitEnvWF_wrap` (the block's entry condition), `wrap_prefixE` and `wrap_doneE` (its finite
  and finished runs), `callFree_wrap` (it stays call-free), and `instantiateTypes_noCalls`
  (instantiating a call-free procedure keeps it call-free).

## Key definitions

- `ProcedureContractReflectedShift`: the rewrite of a procedure carries its contract triple back
  from a shifted gate, in models with standard maps.
- `ProcedureContractReflectedStd`: the rewrite of a procedure carries its contract back through
  a per-body trace overapproximation, in models with standard maps.
-/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Imperative Imperative.BigStep Core.Logic

open Classical in
/-- **The rewrite of procedure `q` of `p` into `q'` of `p'`, over the factory `base`, carries its
    contract back through a per-body trace overapproximation, in models with standard maps**
    (`StandardModel`, the models the specifications are read in). Write `F` and `F'` for `base`
    extended with the declarations before the procedure in `p` and in `p'`. For every instance
    of `q` at type arguments `tys` there is the instance
    of `q'` at `tys`, whose well-typed contract clauses make `q`'s well typed, and, for a
    structured body `ss`:
    - `q'` has a structured body `ss'`, and the per-body result holds: sending `ss` to `ss'`
      overapproximates traces at every gate (`OverapproximatesTraces2UptoWhen`, both sides in the
      event language of the procedures of `p`), with the prefix relation `Rtrace`, the run
      relation `Rfull`, the entry relation `Rin` and the exit relation `Rout`, for the body `ss`;
    - `Rtrace` reflects the validity of the last assertion of a prefix (`LastAssertReflected`,
      over `DenoteBasedInterp F` and `DenoteBasedInterp F'`): this gives the assertion half of the
      contract, every completed run being a prefix too;
    - `Rfull` keeps reachability: with `Rout`, this gives the postcondition half;
    - every entry with a standard model (`StandardModel`) meeting `q`'s precondition and the axioms
      before it is `Rin`-related to one with a standard model meeting `q'`'s precondition and the
      axioms before it in `p'`;
    - `Rout` survives the exit of the procedure block, which projects each final store through
      its entry store, and carries `q'`'s postcondition back to `q`'s.
    A CFG body is not admitted; an abstract body asks nothing, as `contractTripleOverStd` does. The
    per-body result is about the body `ss` itself, the form of the mainline per-body theorems. -/
@[expose] def ProcedureContractReflectedStd (base : Lambda.Factory CoreLParams)
    (p p' : Program) (q q' : Procedure) : Prop :=
  ∀ tys qi, q.instantiateTypes tys = some qi → ∃ qi', q'.instantiateTypes tys = some qi' ∧
    (Core.Logic.Hoare.Procedure.contractChecksTyped qi' →
      Core.Logic.Hoare.Procedure.contractChecksTyped qi) ∧
    match qi.body with
    | .structured ss opq =>
      ∃ (ss' : Statements) (Rtrace Rfull : List (Event Expression) → List (Event Expression) → Prop)
        (Rin Rout : Imperative.Env Expression → Imperative.Env Expression → Prop),
        qi'.body = .structured ss' opq ∧
        (∀ params, Imperative.Specification.Transform.OverapproximatesTraces2UptoWhen Rtrace Rfull
          Rin Rout (Core.Logic.EventLang.coreBlock p.findProcByString?)
          (Core.Logic.EventLang.coreBlock p.findProcByString?)
          (fun x => if x = ss then some ss' else none) (· = ss) params params) ∧
        LastAssertReflected Rtrace
          (Core.Logic.DenoteBasedInterp
            (runtimeFactoryOf base (p.declsBeforeProcedure q.header.name.name)))
          (Core.Logic.DenoteBasedInterp
            (runtimeFactoryOf base (p'.declsBeforeProcedure q.header.name.name))) ∧
        (∀ t t', Rfull t t' →
          Trace.Reachable Expression (Core.Logic.DenoteBasedInterp
            (runtimeFactoryOf base (p.declsBeforeProcedure q.header.name.name))) t →
          Trace.Reachable Expression (Core.Logic.DenoteBasedInterp
            (runtimeFactoryOf base (p'.declsBeforeProcedure q.header.name.name))) t') ∧
        (∀ ρ, Core.Logic.Hoare.Procedure.contractPreUnscoped
            (runtimeFactoryOf base (p.declsBeforeProcedure q.header.name.name)) qi ρ →
          Core.Specification.AxiomsBeforeProcedureDecl q.header.name.name p ρ → StandardModel ρ →
          ∃ ρ', Rin ρ ρ' ∧
            Core.Logic.Hoare.Procedure.contractPreUnscoped
              (runtimeFactoryOf base (p'.declsBeforeProcedure q.header.name.name)) qi' ρ' ∧
            Core.Specification.AxiomsBeforeProcedureDecl q.header.name.name p' ρ' ∧
            StandardModel ρ') ∧
        (∀ ρ₀ ρ₀' ρ ρ', Rin ρ₀ ρ₀' → Rout ρ ρ' →
          Rout { ρ with store := Imperative.projectStore ρ₀.store ρ.store }
            { ρ' with store := Imperative.projectStore ρ₀'.store ρ'.store }) ∧
        (∀ ρ ρ', Rout ρ ρ' →
          Core.Logic.Hoare.Procedure.contractPost
            (runtimeFactoryOf base (p'.declsBeforeProcedure q.header.name.name)) qi' ρ' →
          Core.Logic.Hoare.Procedure.contractPost
            (runtimeFactoryOf base (p.declsBeforeProcedure q.header.name.name)) qi ρ)
    | .cfg _ _ => False
    | .abstract => True

open Classical in
/-- **The contract triple of a rewritten body carries back.** For call-free bodies `ss` and `ss'`
    such that sending `ss` to `ss'` overapproximates traces (in the event language of `π`, with
    the prefix relation `Rtrace`, the run relation `Rfull`, the entry relation `Rin` and the exit
    relation `Rout`), where `Rtrace` reflects the last assertion of a prefix from `I'` to `I`,
    `Rfull` keeps reachability, every entry meeting `Pre` has an `Rin`-related one meeting `Pre'`,
    `Rout` survives the exit of a block, and `Rout` carries `Post'` back to `Post`: a triple
    `{Pre'} [block ss'] {Post'}` over `π'` and `I'` gives `{Pre} [block ss] {Post}` over `π` and
    `I`. The source body has no `assert` (`Imperative.Block.noAsserts`), so a run of it is cut
    at each of its assertions (`star_prefix_noAsserts`). -/
theorem triple_wrap_of_overapprox {π π' : String → Option Procedure} {params : InitEnvWFParams}
    {I I' : Imperative.ConditionInterp Expression} {ss ss' : Statements}
    {Rtrace Rfull : List (Imperative.Event Expression) → List (Imperative.Event Expression) → Prop}
    {Rin Rout : Imperative.Env Expression → Imperative.Env Expression → Prop}
    {bodyPre : Statements → Prop} {Pre Pre' Post Post' : Imperative.Env Expression → Prop}
    (hnc : Statements.noCalls ss = Bool.true) (hnc' : Statements.noCalls ss' = Bool.true)
    (hna : Imperative.Block.noAsserts ss = Bool.true)
    (hov : Imperative.Specification.Transform.OverapproximatesTraces2UptoWhen Rtrace Rfull Rin
      Rout (EventLang.coreBlock π) (EventLang.coreBlock π)
      (fun x => if x = ss then some ss' else none) bodyPre params params)
    (hbp : bodyPre ss) (hlast : LastAssertReflected Rtrace I I')
    (hreach : ∀ t t', Rfull t t' → Trace.Reachable Expression I t →
      Trace.Reachable Expression I' t')
    (hin : ∀ ρ, Pre ρ → ∃ ρ', Rin ρ ρ' ∧ Pre' ρ')
    (hproj : ∀ ρ₀ ρ₀' ρ ρ', Rin ρ₀ ρ₀' → Rout ρ ρ' →
      Rout { ρ with store := projectStore ρ₀.store ρ.store }
        { ρ' with store := projectStore ρ₀'.store ρ'.store })
    (hpost : ∀ ρ ρ', Rout ρ ρ' → Post' ρ' → Post ρ)
    (h : Strata.Logic.Hoare.TripleWith (EventLang.coreBlock π') I' params Pre'
      [.block "" ss' #[]] Post') :
    Strata.Logic.Hoare.TripleWith (EventLang.coreBlock π) I params Pre
      [.block "" ss #[]] Post := by
  intro ρ₀ hpre hinit
  obtain ⟨ρ₀', hRin, hpre'⟩ := hin ρ₀ hpre
  obtain ⟨hpf, hterm, hexit, hgate'⟩ :=
    hov ss ss' (ite_eq_left_iff.mpr fun h => absurd rfl h) hbp ρ₀ ρ₀' hRin
    (blockInitEnvWF_of_block (blockInitEnvWF_singleton hinit))
  obtain ⟨hval', hpost'⟩ := h ρ₀' hpre' (blockInitEnvWF_wrap hgate')
  refine ⟨fun cfg trace hrun => ?_, fun ρ' trace hrun hr => ?_⟩
  · rw [Trace.AssertionsValid_iff_occurrences]
    intro t₀ c post htr w hw
    obtain ⟨ev, hev, rfl⟩ : ∃ ev, (ev = .assert c ∨ ev = .check c) ∧ trace = t₀ ++ ev :: post := by
      rcases htr with h | h
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr rfl, h⟩
    obtain ⟨_, hs⟩ := singleton_prefixE (Core.Logic.star_evalE hrun (callFree_wrap hnc))
    obtain ⟨_, hb⟩ := stmt_block_prefixE hs
    obtain ⟨_, hp⟩ := star_prefix_noAsserts hb
      (by simpa [Config.allCmds, Imperative.Block.noAsserts] using hna) rfl
    obtain ⟨_, t', ht', hR⟩ := hpf _ _ (Core.Logic.star_core π hp)
    obtain ⟨_, hw'⟩ := wrap_prefixE (l := "") (md := #[]) (Core.Logic.star_evalE ht' hnc')
    exact hlast _ _ hR (hval' _ _ (Core.Logic.star_core π' hw')) t₀ c
      (by rcases hev with rfl | rfl <;> simp) w hw
  · have hE := hrun.imp (Core.Logic.star_evalE · (callFree_wrap hnc))
      (Exists.imp fun _ h => Core.Logic.star_evalE h (callFree_wrap hnc))
    obtain ⟨ρi, hi, rfl⟩ := stmt_block_reaches_doneE (singletonRun_to_stmtRunE _ hE)
    obtain ⟨ρ'', t', hfin, hro, hrf⟩ : ∃ ρ'' t',
        (StepStmtStarE Expression EvalE (.stmts ss' ρ₀') t' (.terminal ρ'') ∨
          ∃ lbl, StepStmtStarE Expression EvalE (.stmts ss' ρ₀') t' (.exiting lbl ρ'')) ∧
        Rout ρi ρ'' ∧ Rfull trace t' := by
      rcases hi with hi | ⟨lbl, hi⟩
      · obtain ⟨ρ'', t', h'', hro, hrf⟩ := hterm ρi trace (Core.Logic.star_core π hi)
        exact ⟨ρ'', t', .inl (Core.Logic.star_evalE h'' hnc'), hro, hrf⟩
      · obtain ⟨ρ'', t', h'', hro, hrf⟩ := hexit lbl ρi trace (Core.Logic.star_core π hi)
        exact ⟨ρ'', t', .inr ⟨lbl, Core.Logic.star_evalE h'' hnc'⟩, hro, hrf⟩
    have hT := (wrap_doneE (l := "") (md := #[]) hfin).imp (Core.Logic.star_core π')
      (Exists.imp fun _ h => Core.Logic.star_core π' h)
    exact hpost _ _ (hproj _ _ _ _ hRin hro) (hpost' _ t' hT (hreach _ _ hrf hr))

/-- The shape of a pair of declarations `ProcedureWise` relates: two procedures with the same
    name and metadata related by `C`, or one declaration other than a procedure, kept. -/
private theorem procedureWise_decl {C : Procedure → Procedure → Prop} {d d' : Decl}
    (h : match d, d' with
      | .proc q md, .proc q' md' => md' = md ∧ q'.header.name = q.header.name ∧ C q q'
      | d, d' => d' = d) :
    (∃ q md q', d = .proc q md ∧ d' = .proc q' md ∧ q'.header.name = q.header.name ∧ C q q') ∨
      (d' = d ∧ d.kind ≠ .proc) := by
  cases d <;> cases d'
  case proc.proc =>
    obtain ⟨rfl, h₁, h₂⟩ := h
    exact .inl ⟨_, _, _, rfl, rfl, h₁, h₂⟩
  all_goals simp_all [Decl.kind]

/-- **A procedure found by name in `p` has its rewrite found by name in `p'`**, when `p'` is `p`
    with each procedure rewritten on its own by `C`; both are declarations of their programs, and
    the found procedure has the name searched for. -/
private theorem ProcedureWise.findProcByString? {C : Procedure → Procedure → Prop} {p p' : Program}
    (h : ProcedureWise C p p') {n : String} {q : Procedure}
    (hq : p.findProcByString? n = some q) :
    ∃ q', p'.findProcByString? n = some q' ∧ C q q' ∧ q.header.name.name = n ∧
      (∃ md, Decl.proc q md ∈ p.decls) ∧ ∃ md, Decl.proc q' md ∈ p'.decls := by
  unfold Program.findProcByString? Program.find? at *
  unfold ProcedureWise at h
  generalize p.decls = ds at *
  generalize p'.decls = ds' at *
  induction h with
  | nil => simp [Program.find?.go] at hq
  | cons hab _ ih =>
    rcases procedureWise_decl hab with ⟨q₀, md, q₁, rfl, rfl, hn, hC⟩ | ⟨rfl, hk⟩
    · by_cases hx : q₀.header.name = ⟨n, ()⟩
      · simp only [Program.find?.go, Decl.kind, BEq.rfl, Decl.name, hx, Bool.and_self, ↓reduceIte,
          Option.bind_some, Decl.getProc?, Option.some.injEq, hn, List.mem_cons, Decl.proc.injEq,
          exists_eq_left', true_and, exists_or_eq_left, and_true] at hq ⊢
        subst hq
        exact ⟨hC, by rw [hx], md, .inl ⟨rfl, rfl⟩⟩
      · simp only [Program.find?.go, Decl.kind, BEq.rfl, Decl.name, Bool.true_and, beq_iff_eq, hx,
          ↓reduceIte, hn, List.mem_cons, Decl.proc.injEq] at hq ⊢
        obtain ⟨q', h₁, h₂, h₃, ⟨m, hm⟩, m', hm'⟩ := ih hq
        exact ⟨q', h₁, h₂, h₃, ⟨m, .inr hm⟩, m', .inr hm'⟩
    · simp only [Program.find?.go, Bool.and_eq_true, beq_iff_eq, hk, false_and, ↓reduceIte,
        List.mem_cons] at hq ⊢
      obtain ⟨q', h₁, h₂, h₃, ⟨m, hm⟩, m', hm'⟩ := ih hq
      exact ⟨q', h₁, h₂, h₃, ⟨m, .inr hm⟩, m', .inr hm'⟩

/-- A program with each procedure rewritten on its own extends a factory with the same
    functions. -/
private theorem ProcedureWise.runtimeFactoryOf {C : Procedure → Procedure → Prop} {p p' : Program}
    (h : ProcedureWise C p p') (base : Lambda.Factory CoreLParams) :
    runtimeFactoryOf base p.decls = runtimeFactoryOf base p'.decls := by
  unfold ProcedureWise at h
  unfold Specification.Analysis.runtimeFactoryOf
  generalize p.decls = ds at *
  generalize p'.decls = ds' at *
  induction h generalizing base with
  | nil => rfl
  | cons hab _ ih =>
    rcases procedureWise_decl hab with ⟨_, _, _, rfl, rfl, -⟩ | ⟨rfl, -⟩ <;> exact ih _

/-- A run of the declarations entry of a program raises the same events on the program with each
    procedure rewritten on its own. -/
private theorem ProcedureWise.raisesAt {C : Procedure → Procedure → Prop} {p p' : Program}
    (h : ProcedureWise C p p') {ρ₀ : Imperative.Env Expression} {k : Nat}
    {t : List (Imperative.Event Expression)} (hr : RaisesAt p (.decls ρ₀) k t) :
    RaisesAt p' (.decls ρ₀) k t := by
  obtain ⟨cfg, hc⟩ := hr
  suffices hs : ∀ k ds ds' t cfg, List.Rel₂ (fun d d' => match d, d' with
      | .proc q md, .proc q' md' => md' = md ∧ q'.header.name = q.header.name ∧ C q q'
      | d, d' => d' = d) ds ds' →
      ReflTransTraceN DeclsStep k (.run ρ₀ ds) t cfg →
      ∃ cfg', ReflTransTraceN DeclsStep k (.run ρ₀ ds') t cfg' from hs k _ _ t cfg h hc
  intro k
  induction k with
  | zero => exact fun _ _ _ _ _ hc => ⟨_, rfl, hc.2⟩
  | succ k ih =>
    intro ds ds' t cfg h hc
    rcases hc with ⟨rfl, rfl⟩ | ⟨e, y, rest, hs, hrest, rfl⟩
    · exact ⟨_, .inl ⟨rfl, rfl⟩⟩
    cases hs with
    | decl =>
      cases h with
      | cons hab h =>
        obtain ⟨cfg', hc'⟩ := ih _ _ _ _ h hrest
        refine ⟨cfg', .inr ⟨_, _, _, .decl, hc', ?_⟩⟩
        rcases procedureWise_decl hab with ⟨_, _, _, rfl, rfl, -⟩ | ⟨rfl, -⟩
        · simp [declEvents, declAssumes]
        · rfl
    | done =>
      cases h
      exact ⟨cfg, .inr ⟨_, _, _, .done, hrest, rfl⟩⟩

open Classical in
/-- **The rewrite of procedure `q` of `p` into `q'` of `p'`, over the factory `base`, carries its
    contract back from the gate `shift params` to the gate `params`, in models with standard
    maps.** Write `F` and `F'` for `base` extended with the declarations before the procedure in
    `p` and in `p'`. For every instance of `q` at type arguments `tys` there is the instance of
    `q'` at `tys`, whose well-typed contract clauses make `q`'s well typed, and, for a structured
    body `ss`, `q'` has a structured body `ss'` such that, at every gate `params`, the contract
    triple of `ss'` (over the procedures of `p'`, `F'` and the axioms before the procedure in
    `p'`) at the gate `shift params` gives the contract triple of `ss` (over the procedures of
    `p`, `F` and the axioms before the procedure in `p`) at `params`. A CFG body is not admitted;
    an abstract body asks nothing, as `contractTripleOverStd` does. -/
@[expose] def ProcedureContractReflectedShift (shift : InitEnvWFParams → InitEnvWFParams)
    (base : Lambda.Factory CoreLParams) (p p' : Program) (q q' : Procedure) : Prop :=
  ∀ tys qi, q.instantiateTypes tys = some qi → ∃ qi', q'.instantiateTypes tys = some qi' ∧
    (Core.Logic.Hoare.Procedure.contractChecksTyped qi' →
      Core.Logic.Hoare.Procedure.contractChecksTyped qi) ∧
    match qi.body with
    | .structured ss opq =>
      ∃ ss' : Statements, qi'.body = .structured ss' opq ∧ ∀ params,
        Core.Logic.Hoare.Triple p'.findProcByString? (shift params)
          (fun ρ => Core.Logic.Hoare.Procedure.contractPreUnscoped
              (runtimeFactoryOf base (p'.declsBeforeProcedure q.header.name.name)) qi' ρ ∧
            Core.Specification.AxiomsBeforeProcedureDecl q.header.name.name p' ρ ∧ StandardModel ρ)
          [Imperative.Stmt.block "" ss' #[]]
          (Core.Logic.Hoare.Procedure.contractPost
            (runtimeFactoryOf base (p'.declsBeforeProcedure q.header.name.name)) qi')
          (factory := runtimeFactoryOf base (p'.declsBeforeProcedure q.header.name.name)) →
        Core.Logic.Hoare.Triple p.findProcByString? params
          (fun ρ => Core.Logic.Hoare.Procedure.contractPreUnscoped
              (runtimeFactoryOf base (p.declsBeforeProcedure q.header.name.name)) qi ρ ∧
            Core.Specification.AxiomsBeforeProcedureDecl q.header.name.name p ρ ∧ StandardModel ρ)
          [Imperative.Stmt.block "" ss #[]]
          (Core.Logic.Hoare.Procedure.contractPost
            (runtimeFactoryOf base (p.declsBeforeProcedure q.header.name.name)) qi)
          (factory := runtimeFactoryOf base (p.declsBeforeProcedure q.header.name.name))
    | .cfg _ _ => False
    | .abstract => True

open Classical in
/-- **A per-body trace overapproximation carries the contract triple back at the same gate**: for
    procedures whose bodies are call-free, the source body also free of `assert`,
    `ProcedureContractReflectedStd` gives `ProcedureContractReflectedShift` with the identity
    shift. -/
private theorem ProcedureContractReflectedStd.shift_id {base : Lambda.Factory CoreLParams}
    {p p' : Program} {q q' : Procedure}
    (hq : ∀ ss opq, q.body = .structured ss opq → Statements.noCalls ss = Bool.true)
    (hq' : ∀ ss opq, q'.body = .structured ss opq → Statements.noCalls ss = Bool.true)
    (hqa : ∀ ss opq, q.body = .structured ss opq → Imperative.Block.noAsserts ss = Bool.true)
    (h : ProcedureContractReflectedStd base p p' q q') :
    ProcedureContractReflectedShift id base p p' q q' := by
  intro tys qi hi
  obtain ⟨qi', hi', htyped, hbody⟩ := h tys qi hi
  refine ⟨qi', hi', htyped, ?_⟩
  split
  · rename_i ss opq hb
    rw [hb] at hbody
    obtain ⟨ss', Rtrace, Rfull, Rin, Rout, hb', hov, hlast, hreach, hin, hproj, hpost⟩ := hbody
    exact ⟨ss', hb', fun params htr => triple_wrap_of_overapprox
      (instantiateTypes_noCalls hq hi hb) (instantiateTypes_noCalls hq' hi' hb')
      (instantiateTypes_noAsserts hqa hi hb) (hov params) rfl
      hlast hreach (fun ρ ⟨h₁, h₂, h₃⟩ => hin ρ h₁ h₂ h₃) hproj hpost htr⟩
  · rename_i hb
    rw [hb] at hbody
    exact hbody.elim
  · trivial

/-- Related lists are related by the relation restricted to the members of both lists. -/
private theorem rel₂_mem₂ {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Rel₂ R l l' →
      List.Rel₂ (fun a b => a ∈ l ∧ b ∈ l' ∧ R a b) l l'
  | _, _, .nil => .nil
  | _, _, .cons hab h => .cons ⟨List.mem_cons_self, List.mem_cons_self, hab⟩
      ((rel₂_mem₂ h).imp fun _ _ ⟨hm, hm', hr⟩ =>
        ⟨List.mem_cons_of_mem _ hm, List.mem_cons_of_mem _ hm', hr⟩)

/-- **The bridge from per-body trace overapproximations to the lift**: between call-free
    programs, from one without `assert` (`Program.noAsserts`), rewriting each procedure on its
    own by rewrites meeting
    `ProcedureContractReflectedStd` is rewriting it by rewrites meeting
    `ProcedureContractReflectedShift` with the identity shift. -/
theorem ProcedureWise.shift_id_of_std {base : Lambda.Factory CoreLParams} {p p' : Program}
    (hnc : ProgramFact.noCalls.holds p) (hnc' : ProgramFact.noCalls.holds p')
    (hna : p.noAsserts)
    (h : ProcedureWise (ProcedureContractReflectedStd base p p') p p') :
    ProcedureWise (ProcedureContractReflectedShift id base p p') p p' := by
  refine (rel₂_mem₂ h).imp fun d d' ⟨hm, hm', hr⟩ => ?_
  cases d <;> cases d' <;> try exact hr
  obtain ⟨h₁, h₂, hC⟩ := hr
  exact ⟨h₁, h₂, hC.shift_id (fun _ _ => ProgramFact.noCalls_of_program hnc hm)
    (fun _ _ => ProgramFact.noCalls_of_program hnc' hm')
    (fun _ _ => Program.allStatements_of_proc hna hm)⟩

/-- **A phase that rewrites each procedure on its own carries specifications back to the entry
    with each name**: when every run from what `pre` admits keeps the state's factory and
    rewrites each procedure on its own (`ProcedureWise`) by a rewrite whose contract triple at the
    gate `shift params` gives the source's at every gate `params`
    (`ProcedureContractReflectedShift`, over the state's factory), the phase carries
    specifications back along `idRoute`, keeping every lemma. A rewrite carrying the contract
    back through a per-body trace overapproximation (`ProcedureContractReflectedStd`) between
    call-free programs meets the premise at the identity shift (`ProcedureWise.shift_id_of_std`). -/
theorem procedureWiseLift_holds (shift : InitEnvWFParams → InitEnvWFParams)
    (pre : Transform.CoreTransformState → Program → Prop) (phase : PipelinePhase)
    (hph : ∀ s p s' p', pre s p → phase.Runs s p s' p' → s'.factory = s.factory ∧
      ProcedureWise (ProcedureContractReflectedShift shift s.factory p p') p p') :
    PhaseRoutesSpecsFrom pre (fun _ _ => idRoute) (fun _ _ _ _ => True) phase := by
  intro s p s' p' hpre hrun n targets hr keep' ht
  obtain ⟨hF, hPW⟩ := hph s p s' p' hpre hrun
  cases hr
  have hn := List.mem_singleton_self n
  have hT : EntrySpecHolds (keep' n) s.factory p' n := hF ▸ ht n hn
  cases n with
  | decls =>
    intro a ρ₀ hρ hs ha k t hr
    exact hT a ρ₀ ⟨hPW.runtimeFactoryOf s.factory ▸ hρ.1, hρ.2⟩ hs (ha.2 _ hn) k t
      (hPW.raisesAt hr)
  | proc n =>
    intro q hq params
    obtain ⟨q', hq', hC, rfl, -⟩ := hPW.findProcByString? hq
    obtain ⟨_, hf', hT'⟩ := hT q' hq' (shift params)
    cases hq'.symm.trans hf'
    refine ⟨q, hq, fun tys qi hi => ?_⟩
    obtain ⟨qi', hi', htyped, hbody⟩ := hC tys qi hi
    obtain ⟨hty', htr'⟩ := hT' tys qi' hi'
    refine ⟨htyped hty', ?_⟩
    split
    · rename_i hb
      rw [hb] at hbody
      obtain ⟨ss', hb', hcarry⟩ := hbody
      rw [hb'] at htr'
      exact hcarry params htr'
    · rename_i hb
      rw [hb] at hbody
      exact hbody.elim
    · trivial

end Core.Specification.Analysis.WPPipeline

end -- public section
