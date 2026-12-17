/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.BodyRewrite
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.BodyRewrite
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.FactoryTransportFilter
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElim
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElim
import Strata.Util.ListUtilsProps
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.Procedure
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Procedure

/-! # Rewrites of structured procedure bodies keep the facts of `Base`

A phase that rewrites every structured procedure body by a relation `R` on statement lists, and
keeps every other declaration, relates the declarations of its input and output by
`Core.Decl.BodyRel R`, position by position. Each declaration of the output is then one of the
input or a procedure with the same header and contract and a related body (`bodyRewrite_decl`),
and facts over all declarations, procedures, functions, expressions and statements carry over
(`forall_decl_of_eraseBody`, `forall_proc_of_eraseBody`, `bodyRewrite_allExprs`,
`bodyRewrite_allStatements`). With the state's factory kept, such a rewrite keeps every fact of
`Base` but the two that read bodies and the coverage of the internal names by the record of the
claimed prefixes, which a phase gives by its own rewrite (`bodyRewrite_wpBaseT`), and it keeps
`ProcModelsExpand` (`bodyRewrite_modelsExpand`).

Key theorems: `bodyRewrite_decl`, `bodyRewrite_wpBaseT`, `bodyRewrite_modelsExpand`,
`bodyRewrite_allExprs`, `allExprs_eq_blockExprs`, `bodyRewrite_noCFGBodies`. -/

public section

namespace Core.Specification.Analysis.WPPipeline.BodyRewrite

open Core Imperative Lambda _root_.Core.Specification.Analysis.WPPipeline.LoopElim

variable {R : Statements → Statements → Prop} {p p' : Program}

/-- **What a declaration of the output of a body rewrite is**: a procedure of the input with a
    structured body `ss`, with in its place a body `ss'` with `R ss ss'`, or a declaration of the
    input that is not such a procedure. -/
theorem bodyRewrite_decl (h : List.Rel₂ (Core.Decl.BodyRel R) p.decls p'.decls)
    {d' : Decl} (hd' : d' ∈ p'.decls) :
    ∃ d ∈ p.decls, (∃ q md ss ss' o, d = .proc q md ∧ q.body = .structured ss o ∧ R ss ss' ∧
      d' = .proc { q with body := .structured ss' o } md) ∨
    ((∀ q md ss o, d = .proc q md → q.body ≠ .structured ss o) ∧ d' = d) := by
  obtain ⟨d, hd, hr⟩ := h.exists_of_mem_right hd'
  refine ⟨d, hd, ?_⟩
  cases d
  case proc q md =>
    rcases hb : q.body with ⟨ss, o⟩ | _ | _ <;> simp only [Core.Decl.BodyRel, hb] at hr
    · obtain ⟨ss', hrel, rfl⟩ := hr
      exact .inl ⟨q, md, ss, ss', o, rfl, hb, hrel, rfl⟩
    all_goals exact .inr ⟨fun _ _ _ _ he => by cases he; simp [hb], hr⟩
  all_goals exact .inr ⟨fun _ _ _ _ he => (by cases he), hr⟩





/-- The declarations before a procedure in the output of a body rewrite are, with procedure
    bodies forgotten, those before it in the input. -/
private theorem bodyRewrite_declsBefore (h : List.Rel₂ (Core.Decl.BodyRel R) p.decls p'.decls)
    (n : String) :
    (p.declsBeforeProcedure n).map eraseBody = (p'.declsBeforeProcedure n).map eraseBody :=
  (declsBeforeProcedure_map_eraseBody p n).trans
    (bodyRewrite_eraseBody h ▸ (declsBeforeProcedure_map_eraseBody p' n).symm)

/-- A property of the statements of every declaration that a body rewrite carries from each
    structured body to its rewrite, and from every other declaration to itself, holds of the
    output when the source one does of the input. -/
theorem bodyRewrite_allStatements (h : List.Rel₂ (Core.Decl.BodyRel R) p.decls p'.decls)
    {f f' : Statements → Bool}
    (hrel : ∀ ss ss', R ss ss' → f ss = Bool.true → f' ss' = Bool.true)
    (hother : ∀ d : Decl, (∀ q md ss o, d = .proc q md → q.body ≠ .structured ss o) →
      d.allStatements f = Bool.true → d.allStatements f' = Bool.true)
    (hp : Program.allStatements f p = Bool.true) : Program.allStatements f' p' = Bool.true := by
  simp only [Program.allStatements, List.all_eq_true] at hp ⊢
  intro d' hd'
  obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, rfl⟩ | ⟨hn, rfl⟩⟩ := bodyRewrite_decl h hd'
  · have hq := hp _ hd
    simp only [Decl.allStatements, Body.allStatements, Body.statements, hb] at hq ⊢
    exact hrel ss ss' hr hq
  · exact hother _ hn (hp _ hd)

/-- A body rewrite keeps every body structured. -/
theorem bodyRewrite_noCFGBodies (h : List.Rel₂ (Core.Decl.BodyRel R) p.decls p'.decls)
    (hp : ProgramFact.noCFGBodies.holds p) : ProgramFact.noCFGBodies.holds p' := by
  simp only [ProgramFact.holds, Program.allStructured, List.all_eq_true] at hp ⊢
  intro d' hd'
  obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, rfl⟩ | ⟨-, rfl⟩⟩ := bodyRewrite_decl h hd'
  · rfl
  · exact hp _ hd

/-! ## The expressions of a statement list -/


/-- The expressions of a statement list are those `Core.Statements.collectExprs` lists. -/
theorem allExprs_eq_blockExprs (ss : Statements) :
    Statements.allExprs ss = Core.Statements.collectExprs ss := (rfl)

/-- A body rewrite keeps every expression satisfying `P`, when each rewritten body's expressions
    do whenever the source body's do. -/
theorem bodyRewrite_allExprs (h : List.Rel₂ (Core.Decl.BodyRel R) p.decls p'.decls)
    {P : Expression.Expr → Bool}
    (hR : ∀ ss ss', R ss ss' → (∀ e ∈ Core.Statements.collectExprs ss, P e = Bool.true) →
      ∀ e ∈ Core.Statements.collectExprs ss', P e = Bool.true)
    (hp : Program.allExprs P p = Bool.true) : Program.allExprs P p' = Bool.true := by
  simp only [Program.allExprs, List.all_eq_true, Bool.and_eq_true] at hp ⊢
  intro d' hd'
  obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, rfl⟩ | ⟨-, rfl⟩⟩ := bodyRewrite_decl h hd'
  · obtain ⟨h₁, h₂⟩ := hp _ hd
    simp only [Decl.statements, Body.statements, Decl.ownExprs, hb] at h₁ h₂ ⊢
    rw [allExprs_eq_blockExprs] at h₁ ⊢
    exact ⟨hR ss ss' hr h₁, h₂⟩
  · exact hp _ hd

/-- **A body rewrite keeps the facts every segment keeps** (`Base`) but the two that read the
    bodies, the frames (`hframes`) and the def-use well-formedness of the instances
    (`hdefUse`), when it keeps the state's factory, leaves a well-formed generator, and gives
    each instance of a rewritten procedure the contract of an instance of the source procedure
    (`hspec`), and every internal name of its output starts with a recorded prefix (`hrec`). -/
theorem bodyRewrite_wpBaseT {moreFns : Lambda.Factory CoreLParams}
    {s s' : Transform.CoreTransformState}
    (h : List.Rel₂ (Core.Decl.BodyRel R) p.decls p'.decls) (hF : s'.factory = s.factory)
    (hrec : PrefixesRecorded p') (hb : Base moreFns s p) (hgen : s'.genState.WF)
    (hspec : ∀ q md ss ss' o tys qi', Decl.proc q md ∈ p.decls → q.body = .structured ss o →
      R ss ss' → Core.Procedure.instantiateTypes { q with body := .structured ss' o } tys =
        some qi' → ∃ qi, q.instantiateTypes tys = some qi ∧ qi'.spec = qi.spec)
    (hframes : ∀ q md, Decl.proc q md ∈ p'.decls →
      ∀ v ∈ Imperative.HasVarsImp.modifiedVars (P := Expression) q.body,
        v ∈ q.header.outputs.keys ++
          Imperative.HasVarsImp.definedVars (P := Expression) q.body false)
    (hdefUse : ∀ q md, Decl.proc q md ∈ p'.decls → ∀ tys qi body opq,
      q.instantiateTypes tys = some qi → qi.body = .structured body opq →
      ∃ D, Block.defUseWellFormed D (fun o : Expression.Ident =>
        ((runtimeFactoryOf s'.factory
          (p'.declsBeforeProcedure q.header.name.name))[o.name]?).isSome)
        (qi.contractWrapped body) = Bool.true) :
    Base moreFns s' p' := by
  have he := bodyRewrite_eraseBody h
  have hfx : ∀ {Q : Function → Prop}, (∀ d ∈ p.decls, ∀ f ∈ d.funcs, Q f) →
      ∀ d ∈ p'.decls, ∀ f ∈ d.funcs, Q f := fun hq d hd f hf =>
    (funcs_of_eraseBody he hd).elim fun d₀ ⟨hd₀, hfd⟩ => hq d₀ hd₀ f (hfd ▸ hf)
  have hty : ∀ {block md}, Decl.type (.data block) md ∈ p'.decls →
      Decl.type (.data block) md ∈ p.decls := fun hd => nonProc_of_eraseBody he hd nofun
  have hlem : lemmaLabels p'.decls = lemmaLabels p.decls := by
    rw [← lemmaLabels_map_eraseBody, ← he, lemmaLabels_map_eraseBody]
  exact
  { declsTyped := fun d' hd' => by
      obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb', hr, rfl⟩ | ⟨-, rfl⟩⟩ := bodyRewrite_decl h hd'
      · rfl
      · exact hb.declsTyped _ hd
    contractsTyped := fun q' md' hq' tys qi' hi => by
      obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb', hr, he'⟩ | ⟨-, rfl⟩⟩ := bodyRewrite_decl h hq'
      · cases he'
        obtain ⟨qi, hqi, hsp⟩ := hspec q _ ss ss' o tys qi' hd hb' hr hi
        have hc := hb.contractsTyped q _ hd tys qi hqi
        unfold Core.Logic.Hoare.Procedure.contractChecksTyped at hc ⊢
        rwa [hsp]
      · exact hb.contractsTyped q' md' hd tys qi' hi
    funcsTyped := hfx hb.funcsTyped
    lemmaNamesNodup := hlem ▸ hb.lemmaNamesNodup
    lemmaNamesNotProcs := fun n hn q' md hq' => (proc_of_eraseBody he hq').elim
      fun q ⟨hq, hh, _⟩ => hh ▸ hb.lemmaNamesNotProcs n (hlem ▸ hn) q md hq
    funcOpsDeclared := fun i d hd f hf => by
      obtain ⟨d₀, hd₀, hed⟩ : ∃ d₀, p.decls[i]? = some d₀ ∧ eraseBody d₀ = eraseBody d :=
        Option.map_eq_some_iff.1 (by rw [← List.getElem?_map, he, List.getElem?_map, hd]; rfl)
      rw [hF, ← runtimeFactoryOf_map_eraseBody _ (p'.decls.take _), List.map_take, ← he,
        ← List.map_take, runtimeFactoryOf_map_eraseBody]
      exact hb.funcOpsDeclared i d₀ hd₀ f
        (by rw [← funcs_eraseBody d₀, hed, funcs_eraseBody]; exact hf)
    funcPrecondsScoped := hfx hb.funcPrecondsScoped
    stateFuncPrecondsScoped := hF ▸ hb.stateFuncPrecondsScoped
    stateFvarsAnnotatedOnce := hF ▸ hb.stateFvarsAnnotatedOnce
    stateConstrsShaped := hF ▸ hb.stateConstrsShaped
    funcNamesFresh := fun fac hfac => hfx (hb.funcNamesFresh fac (by
      simpa only [wpFactory, programDatatypes_eq_of_eraseBody he] using hfac))
    framesOK := hframes
    factorySound := hF ▸ hb.factorySound
    postScoped := forall_proc_of_eraseBody he (Q := fun q => ∀ lc ∈ q.spec.postconditions.toList,
      ∀ x ∈ HasFvars.getFvars (P := Expression) lc.2.expr, x ∈ q.entryScope)
      (fun _ _ hq => hq) hb.postScoped
    distinctsTyped := fun n es md hd' =>
      hb.distinctsTyped n es md (nonProc_of_eraseBody he hd' nofun)
    constrSortsKept := fun n => by
      rw [bodyRewrite_runtimeFactory h, hF]
      exact hb.constrSortsKept n
    callerTrusted := hb.callerTrusted
    funcNamesNotInState := hF ▸ hfx hb.funcNamesNotInState
    funcNamesNotDatatype :=
      ((flatMap_of_eraseBody he dtFns fun d => by cases d <;> rfl) ▸ hfx hb.funcNamesNotDatatype :)
    stateOpsClosed := hF ▸ hb.stateOpsClosed
    procNamesNodup := by
      rw [filterMap_of_eraseBody he _ fun d => by cases d <;> rfl]
      exact hb.procNamesNodup
    oldNamesFresh := forall_proc_of_eraseBody he (fun _ _ hq => hq) hb.oldNamesFresh
    genWF := hgen
    contractsDeclTyped := forall_proc_of_eraseBody he (fun _ _ hq => hq) hb.contractsDeclTyped
    stateFuncPrecondsTyped := hF ▸ hb.stateFuncPrecondsTyped
    funcPrecondsAnnotated := hfx hb.funcPrecondsAnnotated
    bodiesDefUse := hdefUse
    axiomsTyVarFree := fun n d' hd' => by
      obtain ⟨d₀, hd₀, hed⟩ := List.mem_map.1
        ((bodyRewrite_declsBefore h n).symm ▸ List.mem_map_of_mem (f := eraseBody) hd')
      have ha : ∀ d, assumedExprs (eraseBody d) = assumedExprs d := fun d => by cases d <;> rfl
      rw [← ha d', ← hed, ha]
      exact hb.axiomsTyVarFree n d₀ hd₀
    blockTypeArgsNodup := fun block md hd' => hb.blockTypeArgsNodup block md (hty hd')
    datatypesApartKnown := fun block md hd' => hb.datatypesApartKnown block md (hty hd')
    funcNamesNodup := by
      rw [flatMap_of_eraseBody he Decl.funcs funcs_eraseBody]
      exact hb.funcNamesNodup
    prefixesCovered := fun _ => hrec.covered
    prefixesRecorded := hrec
    stateFnsLocal := hb.stateFnsLocal.of_factory_eq hF
    lemmaOpsAnnotated := lemmaOpsAnnotated_of_eraseBody he hF hb.lemmaOpsAnnotated
    funcsFvarsOnce := hfx hb.funcsFvarsOnce
    funcFormalsNodup := hfx hb.funcFormalsNodup
    blockFieldsScoped := fun block md hd' => hb.blockFieldsScoped block md (hty hd') }

/-- **A body rewrite keeps the expanding standard models** (`ProcModelsExpand`), when it keeps
    the state's factory: it keeps every declaration with its procedure body forgotten, and so the
    positions of the procedures and the runtime factory of every prefix of the declarations. -/
theorem bodyRewrite_modelsExpand {s s' : Transform.CoreTransformState}
    (h : List.Rel₂ (Core.Decl.BodyRel R) p.decls p'.decls) (hF : s'.factory = s.factory)
    (hm : ProcModelsExpand s.factory p) : ProcModelsExpand s'.factory p' := by
  rw [hF]
  exact LoopElim.ProcModelsExpand.of_aligned
    (LoopElim.procsAligned_of_eraseBody (bodyRewrite_eraseBody h)) hm

end Core.Specification.Analysis.WPPipeline.BodyRewrite

end -- public section
