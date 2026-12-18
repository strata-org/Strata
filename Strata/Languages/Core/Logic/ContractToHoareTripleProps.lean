/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Logic.ContractToHoareTriple
import all Strata.Languages.Core.Logic.ContractToHoareTriple
import Strata.Languages.Core.ProcedureProps
import Strata.Languages.Core.Logic.LangDefProps
import Strata.Languages.Core.ProgramProps
public import Strata.Languages.Core.DeclFormulas
import Strata.DL.Imperative.StmtCFGCallSemanticsProps
import Strata.DL.Imperative.Logic.TraceInterpProps
import Strata.Languages.Core.Logic.TraceInterpUsingDenoteProps

/-! # Discharging a procedure's contract

Ways to establish a `Procedure.contractTriple`, and the bridges that make a concrete
procedure's contract decidable. The definitions being established live in
`Strata.Languages.Core.Logic.ContractToHoareTriple`.

## Key results

- `axiomsBeforeProcedureDecl_of_noAxioms`: a procedure preceded by no axiom or
  `distinct` declaration has no axiom assumption at its entry.
- `AxiomsBeforeProcedureDecl.callee`: at a call, the axioms of a callee declared no
  later than the caller follow from the caller's entry, when they read no variable
  (`AxiomsBeforeProcedureDecl.of_declaredBefore`, `AxiomsBeforeProcedureDecl.of_closed`).
- `AxiomsBeforeProcedureDecl.eval_of_mem`, `AxiomsBeforeProcedureDecl.pairwise_of_mem`:
  at an entry satisfying `AxiomsBeforeProcedureDecl`, each axiom declared before the
  procedure evaluates to `true`, and the expressions of each `distinct` declared
  before it evaluate pairwise differently; `AxiomsBeforeProcedureDecl.of_mem` is the converse:
  an entry where each of them holds satisfies `AxiomsBeforeProcedureDecl`.
- `AxiomsBeforeProcedureDecl.mapFactory`: the axioms still hold when the entry's runtime
  factory is replaced by its image under a map that preserves the semantics.
- `AxiomsBeforeProcedureDecl.of_alike`: programs whose declarations differ only in procedure
  bodies assume the same axioms at entry to a procedure.
- `Procedure.contractTriple_of_bodyRel` — a contract carried back from a program whose
  structured procedure bodies are related to those of the original;
  `Procedure.contractTriple_of_bodyRel_entryScope` — the same where the body triples need be
  carried back only from entries binding nothing outside the procedure's entry scope.
- `Procedure.contractTriple_extend` — a contract holds at gate parameters with more prefixes
  reserved.
- `Procedure.contractTriple_of` — supplies the procedure and body, discharging the
  name lookup and the `.structured` obligation once.
- `Procedure.contractTriple_of_core` and `Procedure.contractTriple_of_core_typed` —
  retain the concrete Core entry facts needed by evaluator-sensitive body proofs.
- `Procedure.contractTriple_of_core_typed_axioms`: also retains the axioms and
  `distinct` declarations visible to the procedure.
- `Procedure.contractTriple_nil` and
  `Procedure.contractTriple_nil_of_ensuresAmongRequires` — an empty body meets a
  contract whose non-`free` `ensures` clauses are all among its `requires`.
- `Procedure.contractTripleOverWhen_mono` — the contract from more entry environments gives
  the contract from fewer.
- `Procedure.contractTripleOver_coreFactory` — over a base factory, the contract from every
  entry environment gives `Procedure.contractTriple` over that base.
- `Procedure.contractTriple_singleton_cmd` — a one-command body, reduced to a single
  obligation about that command's `EvalCommandE` step.
- `Procedure.contractTripleTotal_of_core_typed` — supplies the procedure and body of a
  total-correctness contract, discharging the name lookup and the `.structured` obligation.
- `Procedure.contractTriple_of_contractTripleTotal` — a total-correctness contract gives the
  partial-correctness one.
- `Procedure.contractTripleTotal_iff` — a total-correctness contract is a partial-correctness
  contract and termination with valid assertions of the body
  (`Procedure.bodyTerminatesAndAssertsValid`), for either body kind.
- `Procedure.checkAsPredicate_of_exprEq` — transfers the reading of a captured check to
  another clause with the same expression.
- `Procedure.checkAsPredicate_restrictTo_iff` — a check over a factory extending `Fn` holds
  exactly when it holds over `Fn` at the restriction of the runtime factory to `Fn`.
- `assertionsValid_defaultAssertEvents` — turns non-`free` contract clauses that hold in
  every world into a valid assertion-event trace; `assertionsValid_preconditionEvents` and
  `assertionsValid_postconditionEvents` do the same for a call's precondition and postcondition
  events (`assertionsValid_assertThenAssumeEvents`).
- `Procedure.inputAsPredicate_int`, `Procedure.outputAsPredicate_int` — an `int` input or
  output holds an integer at a well-formed entry satisfying the input or output typing;
  `Procedure.outputAsPredicate_of_no_outputs` — a procedure without outputs has its output
  typing everywhere; `Procedure.valueOfTy_of_valueHasType` — a value whose sort is a formal's
  type has that type.
- `Procedure.oldInoutAsPredicate_of_callEntry` — the callee's entry frame of a call snapshots
  each in-out formal under its `old` name.
- `Procedure.entryScopeAsPredicate.of_isSome` — if `ρ` binds only the entry scope, and every
  name `ρ'` binds is bound by `ρ` or in the entry scope, then `ρ'` binds only the entry scope.
-/

public section

namespace Core.Specification

open Core Core.Logic Imperative Strata.Logic Imperative.Logic

/-! ## Axioms and distincts visible to a procedure -/

/-- If no axiom or `distinct` declaration precedes `entryProcName`, every environment
    satisfies `AxiomsBeforeProcedureDecl`. -/
theorem axiomsBeforeProcedureDecl_of_noAxioms {entryProcName : String} {p : Program}
    (h : (p.declsBeforeProcedure entryProcName).all fun d =>
      match d with
      | .ax _ _ | .distinct _ _ _ => false
      | _ => true)
    (ρ₀ : Imperative.Env Expression) :
    AxiomsBeforeProcedureDecl entryProcName p ρ₀ := by
  simp only [List.all_eq_true] at h
  unfold AxiomsBeforeProcedureDecl
  generalize p.declsBeforeProcedure entryProcName = decls at h
  induction decls with
  | nil => trivial
  | cons d ds ih =>
      rw [List.foldr_cons]
      have hd := h d List.mem_cons_self
      have hds := ih fun d hdmem => h d (List.mem_cons_of_mem _ hdmem)
      cases d <;> simp at hd
      all_goals exact hds

/-- Each axiom declared before `entryProcName` evaluates to `true` in an environment
    satisfying `AxiomsBeforeProcedureDecl`. -/
theorem AxiomsBeforeProcedureDecl.eval_of_mem {entryProcName : String} {p : Program}
    {ρ₀ : Imperative.Env Expression}
    (h : AxiomsBeforeProcedureDecl entryProcName p ρ₀)
    {a : Axiom} {md : Imperative.MetaData Expression}
    (ha : Decl.ax a md ∈ p.declsBeforeProcedure entryProcName) :
    Expression.eval ρ₀.factory ρ₀.store a.e = some (HasBool.ttVal ρ₀.factory) := by
  unfold AxiomsBeforeProcedureDecl at h
  generalize p.declsBeforeProcedure entryProcName = decls at h ha
  induction decls with
  | nil => cases ha
  | cons d ds ih =>
    rcases List.mem_cons.mp ha with rfl | hm
    · exact h.1
    · cases d <;> simp only [List.foldr_cons] at h <;> first | exact ih h.2 hm | exact ih h hm

/-- The expressions of each `distinct` declaration before `entryProcName` evaluate
    pairwise differently in an environment satisfying `AxiomsBeforeProcedureDecl`. -/
theorem AxiomsBeforeProcedureDecl.pairwise_of_mem {entryProcName : String} {p : Program}
    {ρ₀ : Imperative.Env Expression}
    (h : AxiomsBeforeProcedureDecl entryProcName p ρ₀)
    {name : Expression.Ident} {es : List Expression.Expr}
    {md : Imperative.MetaData Expression}
    (hd : Decl.distinct name es md ∈ p.declsBeforeProcedure entryProcName) :
    List.Pairwise (fun e₁ e₂ =>
      Expression.eval ρ₀.factory ρ₀.store e₁ ≠ Expression.eval ρ₀.factory ρ₀.store e₂) es := by
  unfold AxiomsBeforeProcedureDecl at h
  generalize p.declsBeforeProcedure entryProcName = decls at h hd
  induction decls with
  | nil => cases hd
  | cons d ds ih =>
    rcases List.mem_cons.mp hd with rfl | hm
    · exact h.1
    · cases d <;> simp only [List.foldr_cons] at h <;> first | exact ih h.2 hm | exact ih h hm

/-! ### Axioms at a call

A call needs the callee's axioms at the callee's entry store
(`Hoare.Procedure.call_of_contract`). The caller has its own axioms at its entry. When the
callee is declared no later than the caller, its axioms are among the caller's, and when
they read no variable they hold in every store over the same factory. A run keeps the
factory, so the caller's entry assumption gives the callee's at every call. -/

/-- **Closed axioms hold by the factory alone.** If every declaration formula of `p` reads
    no variable (`Analysis.Program.formulasTypedB`), the axioms and `distinct` declarations
    before `entryProcName` hold in an environment once they hold in one with the same
    factory. Only `.read` nodes read the store; constants and functions are `.op` nodes,
    which read the factory. -/
theorem AxiomsBeforeProcedureDecl.of_closed {entryProcName : String} {p : Program}
    {ρ ρ' : Imperative.Env Expression}
    (htyped : Analysis.Program.formulasTypedB p = Bool.true)
    (hfac : ρ.factory = ρ'.factory)
    (h : AxiomsBeforeProcedureDecl entryProcName p ρ) :
    AxiomsBeforeProcedureDecl entryProcName p ρ' := by
  obtain ⟨σ, f⟩ := ρ
  obtain ⟨σ', f'⟩ := ρ'
  obtain rfl : f = f' := hfac
  -- a closed expression evaluates alike in every store
  have heval : ∀ {e : Expression.Expr} (σ₁ σ₂ : CoreStore), e.freeVars.isEmpty = Bool.true →
      Expression.eval f σ₁ e = Expression.eval f σ₂ e := fun {e} _ _ he =>
    Lambda.LExpr.denoteEval_congr e fun _ _ hx => by
      rw [List.isEmpty_iff.mp he] at hx; cases hx
  have hclosed : ∀ d ∈ p.declsBeforeProcedure entryProcName,
      Analysis.declFormulasTyped d = Bool.true := fun d hd =>
    List.all_eq_true.mp htyped d ((List.takeWhile_prefix _).subset hd)
  unfold AxiomsBeforeProcedureDecl at h ⊢
  generalize p.declsBeforeProcedure entryProcName = decls at h hclosed
  induction decls with
  | nil => trivial
  | cons d ds ih =>
    have hd := Bool.and_eq_true _ _ |>.mp (hclosed d List.mem_cons_self)
    have hds := fun h' => ih h' fun d hdm => hclosed d (List.mem_cons_of_mem _ hdm)
    cases d with
    | ax a md =>
      simp only [List.foldr_cons] at h ⊢
      have ha : a.e.freeVars.isEmpty = Bool.true :=
        (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hd.1 a.e List.mem_cons_self)).1
      exact ⟨(heval σ' σ ha).trans h.1, hds h.2⟩
    | distinct name es md =>
      simp only [List.foldr_cons] at h ⊢
      have hes := List.all_eq_true.mp hd.2
      exact ⟨h.1.imp_of_mem fun {e₁ e₂} h₁ h₂ hne heq => hne <|
        (heval σ σ' (hes e₁ h₁)).trans <| heq.trans (heval σ' σ (hes e₂ h₂)), hds h.2⟩
    | _ => simpa only [List.foldr_cons] using hds (by simpa only [List.foldr_cons] using h)

/-- **A procedure declared no later sees no more axioms.** If the declarations before
    `callee` are at most as many as those before `caller`, an environment that satisfies
    the axioms before `caller` satisfies those before `callee`. -/
theorem AxiomsBeforeProcedureDecl.of_declaredBefore {caller callee : String} {p : Program}
    {ρ : Imperative.Env Expression}
    (hbefore : (p.declsBeforeProcedure callee).length ≤ (p.declsBeforeProcedure caller).length)
    (h : AxiomsBeforeProcedureDecl caller p ρ) :
    AxiomsBeforeProcedureDecl callee p ρ := by
  obtain ⟨rest, hrest⟩ : p.declsBeforeProcedure callee <+: p.declsBeforeProcedure caller :=
    List.prefix_of_prefix_length_le (List.takeWhile_prefix _) (List.takeWhile_prefix _) hbefore
  unfold AxiomsBeforeProcedureDecl at h ⊢
  rw [← hrest] at h
  generalize p.declsBeforeProcedure callee = decls at h
  induction decls with
  | nil => trivial
  | cons d ds ih =>
    cases d <;> simp only [List.cons_append, List.foldr_cons] at h ⊢ <;>
      first | exact ⟨h.1, ih h.2⟩ | exact ih h

/-- **The callee's axioms at a call, from the caller's entry.** Let `callee` be declared no
    later than `caller`, in a program whose declaration formulas read no variable
    (`Analysis.Program.formulasTypedB`). An
    environment that satisfies the axioms before `caller` gives, for every store over its
    factory, an environment that satisfies the axioms before `callee`. This is the premise
    `haxioms` of `Hoare.Procedure.call_of_contract`, since a run keeps the factory. -/
theorem AxiomsBeforeProcedureDecl.callee {caller callee : String} {p : Program}
    {ρ ρ' : Imperative.Env Expression}
    (hbefore : (p.declsBeforeProcedure callee).length ≤ (p.declsBeforeProcedure caller).length)
    (htyped : Analysis.Program.formulasTypedB p = Bool.true)
    (hfac : ρ.factory = ρ'.factory)
    (h : AxiomsBeforeProcedureDecl caller p ρ) :
    AxiomsBeforeProcedureDecl callee p ρ' :=
  (h.of_declaredBefore hbefore).of_closed htyped hfac

/-- The axioms and `distinct` declarations before a procedure hold at an entry whose runtime
    factory is replaced by its image under a map that preserves the semantics
    (`FactoryMapPreservesSemantics`) when they hold at the entry. -/
theorem AxiomsBeforeProcedureDecl.mapFactory {φ : Expression.Factory → Expression.Factory}
    (hφ : FactoryMapPreservesSemantics (P := Expression) φ) {n : String} {p : Program}
    {σ : CoreStore} {fac : Expression.Factory}
    (h : AxiomsBeforeProcedureDecl n p ⟨σ, fac⟩) :
    AxiomsBeforeProcedureDecl n p ⟨σ, φ fac⟩ := by
  have he : ∀ σ e, Lambda.LExpr.denoteEval (φ fac) σ e = Lambda.LExpr.denoteEval fac σ e :=
    fun σ e => congrFun (congrFun (hφ.eval fac) σ) e
  unfold AxiomsBeforeProcedureDecl at h ⊢
  simpa only [he, hφ.ttVal] using h

/-- Programs whose declarations are alike position by position (only procedure bodies differ)
    assume the same axioms and `distinct` declarations at entry to a procedure. -/
theorem AxiomsBeforeProcedureDecl.of_alike {p p' : Core.Program}
    (h : Decls.Alike p.decls p'.decls) (f : String) :
    AxiomsBeforeProcedureDecl f p' =
      AxiomsBeforeProcedureDecl f p := by
  funext ρ
  simp only [AxiomsBeforeProcedureDecl]
  have hr := Program.declsBeforeProcedure_rel₂_of_alike h.rel₂ f
  generalize p.declsBeforeProcedure f = ds at hr
  generalize p'.declsBeforeProcedure f = ds' at hr
  induction hr with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with rfl | ⟨proc, md, b, rfl, rfl, -⟩ <;> simp only [List.foldr_cons, ih]

/-! ## Axioms before a procedure -/

/-- **The axioms and `distinct` declarations of a list hold** when each does. -/
theorem AxiomsBeforeProcedureDecl.of_mem {f : String} {p : Program} {ρ : Imperative.Env Expression}
    (hax : ∀ a md, Decl.ax a md ∈ p.declsBeforeProcedure f →
      Expression.eval ρ.factory ρ.store a.e = some (HasBool.ttVal ρ.factory))
    (hdist : ∀ n es md, Decl.distinct n es md ∈ p.declsBeforeProcedure f →
      List.Pairwise (fun e₁ e₂ =>
        Expression.eval ρ.factory ρ.store e₁ ≠ Expression.eval ρ.factory ρ.store e₂) es) :
    Core.Specification.AxiomsBeforeProcedureDecl f p ρ := by
  unfold Core.Specification.AxiomsBeforeProcedureDecl
  generalize p.declsBeforeProcedure f = ds at hax hdist
  induction ds with
  | nil => trivial
  | cons d ds ih =>
    rw [List.foldr_cons]
    have ih' := ih (fun a md h => hax a md (List.mem_cons_of_mem _ h))
      (fun n es md h => hdist n es md (List.mem_cons_of_mem _ h))
    cases d with
    | ax a md => exact ⟨hax a md List.mem_cons_self, ih'⟩
    | distinct n es md => exact ⟨hdist n es md List.mem_cons_self, ih'⟩
    | _ => exact ih'

end Core.Specification

namespace Core.Logic

open Core Imperative Strata.Logic Imperative.Logic

namespace Hoare


/-- A snapshot of a procedure's non-`free` contract clauses as `assert` events is
assertion-valid whenever every such clause holds in every world. -/
theorem assertionsValid_defaultAssertEvents
    (conditionInterp : ConditionInterp Expression)
    (fac : Expression.Factory) (σ : CoreStore)
    (checks : ListMap CoreLabel Procedure.Check)
    (h : ∀ (label : CoreLabel) (check : Procedure.Check),
      (label, check) ∈ checks.toList → check.attr = Procedure.CheckAttr.Default →
      ∀ world, conditionInterp.holds world
        { factory := fac, store := σ, label := label, expr := check.expr,
          metadata := check.md }) :
    Trace.AssertionsValid Expression conditionInterp
      (defaultAssertEvents fac σ checks) :=
  Trace.AssertionsValidFrom.of_forall_assert_holds conditionInterp fun c hc => by
    rcases hc with hc | hc <;>
      simp only [defaultAssertEvents, Calls.defaultAssertEvents, List.mem_filterMap] at hc <;>
      obtain ⟨⟨label, check⟩, hmem, he⟩ := hc <;>
      split at he <;> cases he
    exact h label check hmem ‹_›

/-- The assert-then-assume events of contract clauses are assertion-valid whenever every
non-`free` clause, with its assertion's metadata, holds in every world. -/
theorem assertionsValid_assertThenAssumeEvents
    (conditionInterp : ConditionInterp Expression)
    (fac : Expression.Factory) (σ : CoreStore)
    (assertMd assumeMd : MetaData Expression → MetaData Expression)
    (checks : ListMap CoreLabel Procedure.Check)
    (h : ∀ (label : CoreLabel) (check : Procedure.Check),
      (label, check) ∈ checks.toList → check.attr = Procedure.CheckAttr.Default →
      ∀ world, conditionInterp.holds world
        { factory := fac, store := σ, label := label, expr := check.expr,
          metadata := assertMd check.md }) :
    Trace.AssertionsValid Expression conditionInterp
      (Calls.assertThenAssumeEvents fac σ assertMd assumeMd checks) :=
  Trace.AssertionsValidFrom.of_forall_assert_holds conditionInterp fun c hc => by
    rcases hc with hc | hc <;>
      obtain ⟨label, check, hmem, ⟨hattr, he⟩ | he⟩ := Calls.mem_assertThenAssumeEvents hc <;>
      cases he
    exact h label check hmem hattr

/-- A call's precondition events are assertion-valid whenever every non-`free` precondition,
with its site metadata at the call, holds in every world at the call's entry snapshot. -/
theorem assertionsValid_preconditionEvents
    (conditionInterp : ConditionInterp Expression)
    (fac : Expression.Factory) (σ : CoreStore) (callMd : MetaData Expression)
    (pre : ListMap CoreLabel Procedure.Check)
    (h : ∀ (label : CoreLabel) (check : Procedure.Check),
      (label, check) ∈ pre.toList → check.attr = Procedure.CheckAttr.Default →
      ∀ world, conditionInterp.holds world
        { factory := fac, store := σ, label := label, expr := check.expr,
          metadata := check.md.setCallSiteFileRange callMd }) :
    Trace.AssertionsValid Expression conditionInterp
      (Calls.preconditionEvents fac σ callMd pre) :=
  assertionsValid_assertThenAssumeEvents conditionInterp fac σ _ _ pre h

/-- A call's postcondition events are assertion-valid whenever every non-`free` postcondition
holds in every world at the callee's final snapshot. -/
theorem assertionsValid_postconditionEvents
    (conditionInterp : ConditionInterp Expression)
    (fac : Expression.Factory) (σ : CoreStore) (callMd : MetaData Expression)
    (post : ListMap CoreLabel Procedure.Check)
    (h : ∀ (label : CoreLabel) (check : Procedure.Check),
      (label, check) ∈ post.toList → check.attr = Procedure.CheckAttr.Default →
      ∀ world, conditionInterp.holds world
        { factory := fac, store := σ, label := label, expr := check.expr,
          metadata := check.md }) :
    Trace.AssertionsValid Expression conditionInterp
      (Calls.postconditionEvents fac σ callMd post) :=
  assertionsValid_assertThenAssumeEvents conditionInterp fac σ _ _ post h

/-- Transfer the reading of a captured check to another clause with the same
    expression, given that the environment's runtime factory is over `factory`. -/
theorem Procedure.checkAsPredicate_of_exprEq
    {factory : Lambda.Factory CoreLParams}
    {ρ : Imperative.Env Expression} {label' : CoreLabel} {check' : Procedure.Check}
    (label : CoreLabel) (check : Procedure.Check)
    (hfac : ρ.factory.factory = factory) (hexpr : check'.expr = check.expr)
    (h : Procedure.checkAsPredicate factory ρ label' check') :
    Procedure.checkAsPredicate factory ρ label check := by
  intro world
  rcases h world with ⟨hf, hd⟩ | ⟨hne, _⟩
  · exact Or.inl ⟨hf, hexpr ▸ hd⟩
  · exact absurd hfac hne

/-- **A check over `F` is read as its restriction to `Fn` is.**  For a factory `F` extending
    `Fn` and a runtime factory `fac` over `F`, a check holds over `Fn` at the restriction of
    `fac` to `Fn` (`Lambda.ModeledFactory.restrictTo`) exactly when it holds over `F` at
    `fac`. -/
theorem Procedure.checkAsPredicate_restrictTo_iff {F Fn : Lambda.Factory CoreLParams}
    (h : Fn.Extends F) {fac : Expression.Factory} (hfac : fac.factory = F) (σ : CoreStore)
    (label : CoreLabel) (check : Procedure.Check) :
    Procedure.checkAsPredicate Fn ⟨σ, fac.restrictTo Fn⟩ label check ↔
      Procedure.checkAsPredicate F ⟨σ, fac⟩ label check :=
  ⟨fun hc w => (denoteBasedInterp_holds_restrictTo_iff h hfac w ⟨fun _ => True⟩).2 (hc _),
   fun hc w => (denoteBasedInterp_holds_restrictTo_iff h hfac ⟨fun _ => True⟩ w).1 (hc _)⟩

/-- For a procedure without type parameters, build a `contractTriple` from the name lookup, body,
    and body judgement. The factory, old-inout, input- and output-typing, and axiom clauses of
    `contractTriple`'s precondition are discarded by weakening, so the body proof needs only the
    preconditions. -/
theorem Procedure.contractTriple_of (p : Core.Program) (params : InitEnvWFParams)
    (procName : String) (proc : Procedure) (bss : Statements)
    (hproc : p.findProcByString? procName = some proc)
    (hbody : proc.body = .structured bss opq)
    (hchecksTyped : Procedure.contractChecksTyped proc)
    (h : Triple p.findProcByString? params
        (Procedure.preAsPredicate (p.factoryBeforeProcedure procName) proc)
        [Imperative.Stmt.block "" bss #[]]
        (Procedure.contractPost (p.factoryBeforeProcedure procName) proc)
        (factory := p.factoryBeforeProcedure procName))
    (hmono : proc.header.typeArgs = [] := by first | rfl | decide) :
    Procedure.contractTriple p params procName :=
  ⟨proc, hproc, Procedure.forall_instance_of_typeArgs_nil hmono ⟨hchecksTyped, by
    rw [hbody]
    exact Strata.Logic.Hoare.consequence (EventLang.coreBlock p.findProcByString?) params
      h (fun _ hc => hc.1.1) (fun _ hpost => hpost)⟩⟩

/-- For a procedure without type parameters, build a `contractTriple` whose body proof may assume
    the concrete factory and old-inout relation but does not need runtime input- or output-value
    typing. The separate `hchecksTyped` argument discharges `contractTriple`'s static requirement
    that each contract clause type-check as `bool`. -/
theorem Procedure.contractTriple_of_core (p : Core.Program) (params : InitEnvWFParams)
    (procName : String) (proc : Procedure) (bss : Statements)
    (hproc : p.findProcByString? procName = some proc)
    (hbody : proc.body = .structured bss opq)
    (hchecksTyped : Procedure.contractChecksTyped proc)
    (h : Triple p.findProcByString? params
        (fun ρ => Procedure.preAsPredicate (p.factoryBeforeProcedure procName) proc ρ ∧
          ρ.factory.factory = p.factoryBeforeProcedure procName ∧
          Procedure.oldInoutAsPredicate proc ρ)
        [Imperative.Stmt.block "" bss #[]]
        (Procedure.contractPost (p.factoryBeforeProcedure procName) proc)
        (factory := p.factoryBeforeProcedure procName))
    (hmono : proc.header.typeArgs = [] := by first | rfl | decide) :
    Procedure.contractTriple p params procName :=
  ⟨proc, hproc, Procedure.forall_instance_of_typeArgs_nil hmono ⟨hchecksTyped, by
    rw [hbody]
    exact Strata.Logic.Hoare.consequence (EventLang.coreBlock p.findProcByString?) params
      h (fun _ hc => ⟨hc.1.1, hc.1.2.1, hc.1.2.2.1⟩) (fun _ hpost => hpost)⟩⟩

/-- For a procedure without type parameters, build a `contractTriple` while retaining every entry
    fact: the contract precondition, including values matching the types of the procedure's input,
    inout and output formals, and the axioms and `distinct` declarations visible to the
    procedure. -/
theorem Procedure.contractTriple_of_core_typed_axioms (p : Core.Program)
    (params : InitEnvWFParams) (procName : String) (proc : Procedure)
    (bss : Statements)
    (hproc : p.findProcByString? procName = some proc)
    (hbody : proc.body = .structured bss opq)
    (hchecksTyped : Procedure.contractChecksTyped proc)
    (h : Triple p.findProcByString? params
        (fun ρ => Procedure.contractPre (p.factoryBeforeProcedure procName) proc ρ ∧
          Core.Specification.AxiomsBeforeProcedureDecl procName p ρ)
        [Imperative.Stmt.block "" bss #[]]
        (Procedure.contractPost (p.factoryBeforeProcedure procName) proc)
        (factory := p.factoryBeforeProcedure procName))
    (hmono : proc.header.typeArgs = [] := by first | rfl | decide) :
    Procedure.contractTriple p params procName :=
  ⟨proc, hproc, Procedure.forall_instance_of_typeArgs_nil hmono
    ⟨hchecksTyped, by rw [hbody]; exact h⟩⟩

/-- For a procedure without type parameters, build a `contractTriple` while retaining every fact of
    the contract precondition, including values matching the types of the procedure's input, inout
    and output formals. The axioms visible to the procedure are discarded by weakening;
    `Procedure.contractTriple_of_core_typed_axioms` retains them. -/
theorem Procedure.contractTriple_of_core_typed (p : Core.Program)
    (params : InitEnvWFParams) (procName : String) (proc : Procedure)
    (bss : Statements)
    (hproc : p.findProcByString? procName = some proc)
    (hbody : proc.body = .structured bss opq)
    (hchecksTyped : Procedure.contractChecksTyped proc)
    (h : Triple p.findProcByString? params
        (Procedure.contractPre (p.factoryBeforeProcedure procName) proc)
        [Imperative.Stmt.block "" bss #[]]
        (Procedure.contractPost (p.factoryBeforeProcedure procName) proc)
        (factory := p.factoryBeforeProcedure procName))
    (hmono : proc.header.typeArgs = [] := by first | rfl | decide) :
    Procedure.contractTriple p params procName :=
  Procedure.contractTriple_of_core_typed_axioms p params procName proc bss hproc hbody
    hchecksTyped
    (Strata.Logic.Hoare.consequence (EventLang.coreBlock p.findProcByString?) params
      h (fun _ hc => hc.1) (fun _ hpost => hpost)) hmono

/-- For a procedure without type parameters, build a `contractTripleTotal` for a structured body
    from the name lookup, the body, and the body's total triple from entries satisfying the contract
    precondition. The axioms visible to the procedure are discarded by weakening. -/
theorem Procedure.contractTripleTotal_of_core_typed (p : Core.Program)
    (params : InitEnvWFParams) (procName : String) (proc : Procedure)
    (bss : Statements)
    (hproc : p.findProcByString? procName = some proc)
    (hbody : proc.body = .structured bss opq)
    (hchecksTyped : Procedure.contractChecksTyped proc)
    (h : HoareTotal.Triple p.findProcByString? params
        (Procedure.contractPre (p.factoryBeforeProcedure procName) proc)
        [Imperative.Stmt.block "" bss #[]]
        (Procedure.contractPost (p.factoryBeforeProcedure procName) proc)
        (factory := p.factoryBeforeProcedure procName))
    (hmono : proc.header.typeArgs = [] := by first | rfl | decide) :
    Procedure.contractTripleTotal p params procName :=
  ⟨proc, hproc, Procedure.forall_instance_of_typeArgs_nil hmono ⟨hchecksTyped, by
    rw [hbody]
    exact HoareTotal.consequence p.findProcByString? params
      h (fun _ hc => hc.1) (fun _ hpost => hpost)⟩⟩

/-- **A total-correctness contract gives the partial-correctness contract.**  Both read
    the same precondition and postcondition, and a total triple gives the partial one. -/
theorem Procedure.contractTriple_of_contractTripleTotal {p : Core.Program}
    {params : InitEnvWFParams} {procName : String}
    (h : Procedure.contractTripleTotal p params procName) :
    Procedure.contractTriple p params procName := by
  obtain ⟨proc₀, hproc, hinsts⟩ := h
  refine ⟨proc₀, hproc, fun tys proc hinst => ?_⟩
  obtain ⟨hchecksTyped, htriple⟩ := hinsts tys proc hinst
  refine ⟨hchecksTyped, ?_⟩
  cases hbody : proc.body with
  | structured bss =>
    rw [hbody] at htriple
    exact Strata.Logic.HoareTotal.TripleWith.to_partial htriple
  | cfg cfg =>
    rw [hbody] at htriple
    exact fun ρEntry => Strata.Logic.HoareTotal.TripleWith.to_partial (htriple ρEntry)
  | abstract => trivial

/-- **A total-correctness contract is a partial-correctness contract and termination.**
    For either body kind, `contractTripleTotal` holds exactly when `contractTriple` does and
    the body terminates with valid assertions from every admitted entry satisfying the
    precondition. -/
theorem Procedure.contractTripleTotal_iff (p : Core.Program) (params : InitEnvWFParams)
    (procName : String) :
    Procedure.contractTripleTotal p params procName ↔
      Procedure.contractTriple p params procName ∧
        Procedure.bodyTerminatesAndAssertsValid p params procName := by
  constructor
  · intro h
    refine ⟨Procedure.contractTriple_of_contractTripleTotal h, ?_⟩
    obtain ⟨proc₀, hproc, hinsts⟩ := h
    refine ⟨proc₀, hproc, fun tys proc hinst => ?_⟩
    obtain ⟨-, htriple⟩ := hinsts tys proc hinst
    cases hbody : proc.body with
    | structured bss =>
      rw [hbody] at htriple
      exact fun ρ hpre hinit => (htriple ρ hpre hinit).1
    | cfg cfg =>
      rw [hbody] at htriple
      exact fun ρ hpre hinit => (htriple ρ ρ ⟨hpre, rfl⟩ hinit).1
    | abstract => trivial
  · rintro ⟨⟨proc₀, hproc, hinsts⟩, proc₀', hproc', hterms⟩
    obtain rfl : proc₀' = proc₀ := Option.some.inj (hproc'.symm.trans hproc)
    refine ⟨proc₀', hproc, fun tys proc' hinst => ?_⟩
    obtain ⟨hchecksTyped, htriple⟩ := hinsts tys proc' hinst
    have hterm := hterms tys proc' hinst
    refine ⟨hchecksTyped, ?_⟩
    cases hbody : proc'.body with
    | structured bss =>
      rw [hbody] at htriple hterm
      exact fun ρ hpre hinit =>
        ⟨hterm ρ hpre hinit, (htriple ρ hpre hinit).2⟩
    | cfg cfg =>
      rw [hbody] at htriple hterm
      exact fun ρEntry ρ hpre hinit =>
        ⟨hterm ρ hpre.1 hinit, (htriple ρEntry ρ hpre hinit).2⟩
    | abstract => trivial

/-- A contract of a procedure without type parameters whose every non-`free` `ensures` is
    literally one of the `requires` is met by an empty body: nothing runs, so the precondition still
    holds at the end. -/
theorem Procedure.contractTriple_nil (p : Core.Program) (params : InitEnvWFParams)
    (procName : String) (proc : Procedure)
    (hproc : p.findProcByString? procName = some proc)
    (hbody : proc.body = .structured [] opq)
    (hchecksTyped : Procedure.contractChecksTyped proc)
    (himp : ∀ (label : CoreLabel) (check : Procedure.Check),
      (label, check) ∈ proc.spec.postconditions.toList →
      check.attr = Procedure.CheckAttr.Default →
      ∃ (label' : CoreLabel) (check' : Procedure.Check),
        (label', check') ∈ proc.spec.preconditions.toList ∧ check'.expr = check.expr)
    (hmono : proc.header.typeArgs = [] := by first | rfl | decide) :
    Procedure.contractTriple p params procName := by
  refine Procedure.contractTriple_of_core_typed p params procName proc [] hproc hbody
    hchecksTyped (hmono := hmono) ?_
  refine Strata.Logic.Hoare.consequence (EventLang.coreBlock p.findProcByString?) params
    (Core.Logic.Hoare.skip (factory := p.factoryBeforeProcedure procName)
      p.findProcByString? params "" #[]
      (Procedure.contractPre (p.factoryBeforeProcedure procName) proc))
    (fun _ hc => hc)
    (fun ρ hc label check hmem hattr => ?_)
  obtain ⟨label', check', hmem', hexpr⟩ := himp label check hmem hattr
  exact Procedure.checkAsPredicate_of_exprEq label check hc.2.1 hexpr
    (hc.1 label' check' hmem')


/-- An empty body of a procedure without type parameters meets a contract whose non-`free` `ensures`
    clauses are all among its `requires`, with the containment settled by the decidable
    `ensuresAmongRequires`. -/
theorem Procedure.contractTriple_nil_of_ensuresAmongRequires
    (p : Core.Program) (params : InitEnvWFParams) (procName : String) (proc : Procedure)
    (hproc : p.findProcByString? procName = some proc)
    (hbody : proc.body = .structured [] opq)
    (hchecksTyped : Procedure.contractChecksTyped proc)
    (h : Procedure.ensuresAmongRequires proc = Bool.true)
    (hmono : proc.header.typeArgs = [] := by first | rfl | decide) :
    Procedure.contractTriple p params procName := by
  refine Procedure.contractTriple_nil p params procName proc hproc hbody hchecksTyped
    (hmono := hmono)
    (fun label check hmem hattr => ?_)
  simp only [Procedure.ensuresAmongRequires, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h (label, check) hmem with hattr' | ⟨lc', hmem', hexpr⟩
  · exact absurd hattr hattr'
  · exact ⟨lc'.1, lc'.2, hmem', hexpr⟩


/-- A one-command body wrapped in its procedure block.  Mirrors the composition the
    structured `block`/`cmd` rules perform. -/
private theorem triple_block_singleton_cmd
    (π : String → Option Procedure) (factory : Lambda.Factory CoreLParams)
    (params : InitEnvWFParams) (c : Command)
    (Pre Post : Imperative.Env Expression → Prop)
    (hcmd : ∀ ρ₀ σ' emitted, Pre ρ₀ → InitEnvWF params (Stmt.cmd c) ρ₀ →
      EvalCommandE π ρ₀.factory ρ₀.store c σ' emitted →
      Trace.AssertionsValid Expression (DenoteBasedInterp factory) emitted ∧
        (Trace.Reachable Expression (DenoteBasedInterp factory) emitted →
          Post { ρ₀ with store := σ' }))
    (hpost_proj : Imperative.Logic.Hoare.PostWF [Imperative.Stmt.cmd c] Post) :
    Triple π params Pre [Imperative.Stmt.block "" [Stmt.cmd c] #[]] Post
      (factory := factory) :=
  Imperative.Logic.Hoare.singleton (EvalCommandE π)
    InitEnvWF BlockInitEnvWF params params
    (fun _ hb => blockInitEnvWF_singleton hb)
    (Imperative.Logic.Hoare.block (EvalCommandE π)
      InitEnvWF BlockInitEnvWF params params
      (fun he hn hnd => evalCommandE_preserves_none_of_not_def π he hn hnd)
      (fun _ hb => blockInitEnvWF_of_block hb)
      (fun _ hb => blockInitEnvWF_bodyDefsUndefined (blockInitEnvWF_of_block hb))
      (Imperative.Logic.Hoare.singleton (EvalCommandE π)
        InitEnvWF BlockInitEnvWF params params
        (fun _ hb => blockInitEnvWF_singleton hb)
        (Imperative.Logic.Hoare.cmd (EvalCommandE π)
          InitEnvWF params c Pre Post hcmd))
      hpost_proj)


/-- **A one-command body.** For a procedure without type parameters, the `cmd` rule reduces a
    contract over `[.cmd c]` to a single semantic obligation about `c`. -/
theorem Procedure.contractTriple_singleton_cmd (p : Core.Program)
    (params : InitEnvWFParams) (procName : String) (proc : Procedure)
    (hproc : p.findProcByString? procName = some proc) (c : Command)
    (hbody : proc.body = .structured [Stmt.cmd c] opq)
    (hchecksTyped : Procedure.contractChecksTyped proc)
    (hsem : ∀ ρ₀ σ' emitted,
      Procedure.contractPre (p.factoryBeforeProcedure procName) proc ρ₀ →
      InitEnvWF params (Stmt.cmd c) ρ₀ →
      EvalCommandE p.findProcByString? ρ₀.factory ρ₀.store c σ' emitted →
      Trace.AssertionsValid Expression
          (DenoteBasedInterp (p.factoryBeforeProcedure procName)) emitted ∧
        (Trace.Reachable Expression
            (DenoteBasedInterp (p.factoryBeforeProcedure procName)) emitted →
          Procedure.contractPost (p.factoryBeforeProcedure procName) proc
            { ρ₀ with store := σ' }))
    (hpost_proj : Imperative.Logic.Hoare.PostWF [Imperative.Stmt.cmd c]
        (Procedure.contractPost (p.factoryBeforeProcedure procName) proc))
    (hmono : proc.header.typeArgs = [] := by first | rfl | decide) :
    Procedure.contractTriple p params procName :=
  Procedure.contractTriple_of_core_typed p params procName proc _ hproc hbody hchecksTyped
    (hmono := hmono) (triple_block_singleton_cmd p.findProcByString? _ params c
      (Procedure.contractPre (p.factoryBeforeProcedure procName) proc)
      (Procedure.contractPost (p.factoryBeforeProcedure procName) proc)
      hsem hpost_proj)


/-- An input of type `int` holds an integer of the runtime factory at an entry with a
    well-formed store satisfying the procedure's input typing. -/
theorem Procedure.inputAsPredicate_int {proc : Procedure} {ρ : Imperative.Env Expression}
    (hwf : Imperative.WellFormedStore ρ.store ρ.factory)
    (hin : Procedure.inputAsPredicate proc ρ) (x : Expression.Ident)
    (hx : (x, Lambda.LMonoTy.int) ∈ proc.header.inputs.toList) :
    ∃ k, ρ.store x = some (Lambda.SemValue.ofInt ρ.factory.model.tcInterp k) := by
  obtain ⟨w, hw, hty⟩ := hin x _ hx
  obtain ⟨k, hk⟩ := Lambda.SemValue.exists_ofInt hty
  exact ⟨k, by rw [hw, hk, hwf x w hw]⟩

/-- A procedure without outputs has its output typing in every environment. -/
theorem Procedure.outputAsPredicate_of_no_outputs {proc : Procedure}
    (ρ : Imperative.Env Expression) (h : proc.header.outputs.toList = []) :
    Procedure.outputAsPredicate proc ρ := fun _ _ hmem => by
  rw [h] at hmem
  cases hmem

/-- An output of type `int` holds an integer of the runtime factory in an environment with a
    well-formed store satisfying the procedure's output typing. -/
theorem Procedure.outputAsPredicate_int {proc : Procedure} {ρ : Imperative.Env Expression}
    (hwf : Imperative.WellFormedStore ρ.store ρ.factory)
    (hout : Procedure.outputAsPredicate proc ρ) (x : Expression.Ident)
    (hx : (x, Lambda.LMonoTy.int) ∈ proc.header.outputs.toList) :
    ∃ k, ρ.store x = some (Lambda.SemValue.ofInt ρ.factory.model.tcInterp k) := by
  obtain ⟨w, hw, hty⟩ := hout x _ hx
  obtain ⟨k, hk⟩ := Lambda.SemValue.exists_ofInt hty
  exact ⟨k, by rw [hw, hk, hwf x w hw]⟩

/-- A value of the runtime factory whose sort is `ty` (`Procedure.valueHasType`) has the type
    `ty`. -/
theorem Procedure.valueOfTy_of_valueHasType {f : Expression.Factory} {v : Expression.Val}
    {ty : Lambda.LMonoTy} (hv : Imperative.HasVal.value f v)
    (h : Procedure.valueHasType ty v) :
    Imperative.HasVal.valueOfTy f v (.forAll [] ty) :=
  ⟨hv, by rw [← h]; rfl⟩

/-- A value of type `.forAll [] T` has a sort of monotype `T`. -/
theorem Procedure.valueHasType_of_valueOfTy {fac : Expression.Factory} {v : Expression.Val}
    {T : Lambda.LMonoTy} (h : HasVal.valueOfTy fac v (.forAll [] T)) :
    Procedure.valueHasType T v := by
  have hty := ty_eq_of_valueOfTy h
  simp only [Lambda.LTy.forAll.injEq, true_and] at hty
  exact hty.symm

/-- The callee's entry frame snapshots each in-out formal under its `old` name. -/
theorem Procedure.oldInoutAsPredicate_of_callEntry {fac : Expression.Factory}
    {σ σAO : CoreStore} {q : Procedure} {callArgs : List (CallArg Expression)}
    (hentry : CallEntry fac σ q callArgs σAO) (hold : q.header.oldNamesFresh) :
    Hoare.Procedure.oldInoutAsPredicate q ⟨σAO, fac⟩ := by
  obtain ⟨-, -, σIO, -, -, hAO, -, hsnap⟩ := callEntry_frame hentry hold
  intro g hg
  have hgi := ((Procedure.Header.mem_keys_getInoutParams q.header g).1 hg).1
  exact (hsnap g hg).trans (hAO g (List.mem_append_left _ hgi)).symm

/-- **A contract triple carried back through a change of procedure bodies, from the entries
    the contract admits.** Let the declarations of `p'` be those of `p` with each structured
    procedure body replaced by an `R`-related one (`Decl.BodyRel R`), and let every procedure
    `proc` of `p` named `f` have a structured body `ss` such that every `ss'` with `R ss ss'`
    declares variables only at monotypes when `ss` does, and a triple on `ss'` in `p'` gives the
    triple on `ss` in `p`, both with their types mapped by the same substitution and wrapped in
    the procedure block, for every precondition whose environments bind only names of the entry
    scope of `proc` (`Procedure.entryScopeAsPredicate`). Then the contract of `f` in `p'` gives
    the contract of `f` in `p`, at every instance of its type parameters, both read over the
    same base factory `base`: the precondition of a contract binds only the entry scope. -/
theorem Procedure.contractTriple_of_bodyRel_entryScope {R : Statements → Statements → Prop}
    {p p' : Core.Program} {params params' : InitEnvWFParams} {f : String}
    {base : Lambda.Factory CoreLParams}
    (hrel : List.Rel₂ (Decl.BodyRel R) p.decls p'.decls)
    (hR : ∀ proc, p.findProcByString? f = some proc → ∃ ss opq,
      proc.body = .structured ss opq ∧ ∀ ss', R ss ss' →
      ((Imperative.Block.initTypes ss).all Lambda.LTy.isMonoType = Bool.true →
        (Imperative.Block.initTypes ss').all Lambda.LTy.isMonoType = Bool.true) ∧
      ∀ (S : Lambda.Subst) {F : Lambda.Factory CoreLParams}
        {Pre Post : Imperative.Env Expression → Prop},
        (∀ ρ, Pre ρ → ρ.factory.factory = F) →
        (∀ ρ, Pre ρ → Procedure.entryScopeAsPredicate proc ρ) →
        Triple p'.findProcByString? params' Pre
          [Imperative.Stmt.block "" (mapStmtsTys (Lambda.LMonoTy.subst S) ss') #[]] Post F →
        Triple p.findProcByString? params Pre
          [Imperative.Stmt.block "" (mapStmtsTys (Lambda.LMonoTy.subst S) ss) #[]] Post F) :
    Procedure.contractTriple p' params' f base → Procedure.contractTriple p params f base := by
  rintro ⟨proc₀', hf', h'⟩
  have hal : Decls.Alike p.decls p'.decls := Decls.Alike.of_rel₂ (fun _ _ h => h.alike) hrel
  obtain ⟨proc, hf⟩ := Program.findProcByString?_of_alike hal hf'
  obtain ⟨ss, opq, hb, hR⟩ := hR proc hf
  obtain ⟨ss', hss, hf''⟩ := Program.findProcByString?_of_bodyRel hrel hf hb
  rw [hf''] at hf'
  cases hf'
  obtain ⟨hinit, htr⟩ := hR ss' hss
  refine ⟨proc, hf, fun tys inst hi => ?_⟩
  obtain ⟨S, hib, hi'⟩ := Procedure.instantiateTypes_withBody hi hb hinit
  obtain ⟨hct, hm⟩ := h' tys _ hi'
  refine ⟨hct, ?_⟩
  rw [hib]
  rw [Program.factoryBeforeProcedure_of_alike hal,
    Core.Specification.AxiomsBeforeProcedureDecl.of_alike hal] at hm
  exact htr S (fun _ h => h.1.2.1)
    (fun _ ⟨⟨_, _, _, _, _, hsc⟩, _⟩ x hx =>
      Procedure.entryScope_of_instantiateTypes hi ▸ hsc x hx) hm

/-- **A contract triple carried back through a change of procedure bodies.** Let the
    declarations of `p'` be those of `p` with each structured procedure body replaced by an
    `R`-related one (`Decl.BodyRel R`), and let every procedure of `p` named `f` have a
    structured body `ss` such that every `ss'` with `R ss ss'` declares variables only at
    monotypes when `ss` does, and a triple on `ss'` in `p'` gives the triple on `ss` in `p`, both
    with their types mapped by the same substitution and wrapped in the procedure block. Then the
    contract of `f` in `p'` gives the contract of `f` in `p`, at every instance of its type
    parameters, both read over the same base factory `base`. -/
theorem Procedure.contractTriple_of_bodyRel {R : Statements → Statements → Prop}
    {p p' : Core.Program} {params params' : InitEnvWFParams} {f : String}
    {base : Lambda.Factory CoreLParams}
    (hrel : List.Rel₂ (Decl.BodyRel R) p.decls p'.decls)
    (hR : ∀ proc, p.findProcByString? f = some proc → ∃ ss opq,
      proc.body = .structured ss opq ∧ ∀ ss', R ss ss' →
      ((Imperative.Block.initTypes ss).all Lambda.LTy.isMonoType = Bool.true →
        (Imperative.Block.initTypes ss').all Lambda.LTy.isMonoType = Bool.true) ∧
      ∀ (S : Lambda.Subst) {F : Lambda.Factory CoreLParams}
        {Pre Post : Imperative.Env Expression → Prop},
        (∀ ρ, Pre ρ → ρ.factory.factory = F) →
        Triple p'.findProcByString? params' Pre
          [Imperative.Stmt.block "" (mapStmtsTys (Lambda.LMonoTy.subst S) ss') #[]] Post F →
        Triple p.findProcByString? params Pre
          [Imperative.Stmt.block "" (mapStmtsTys (Lambda.LMonoTy.subst S) ss) #[]] Post F) :
    Procedure.contractTriple p' params' f base → Procedure.contractTriple p params f base :=
  Procedure.contractTriple_of_bodyRel_entryScope hrel fun proc hf =>
    (hR proc hf).imp fun _ ⟨opq, hb, h⟩ => ⟨opq, hb, fun ss' hss =>
      (h ss' hss).imp_right fun htr S _ _ _ hpin _ => htr S hpin⟩

/-- A contract triple at the gate parameters `params` gives the contract triple at `params` with
    more prefixes reserved: the gate with more prefixes reserved admits fewer entries. -/
theorem Procedure.contractTriple_extend {p : Core.Program} {params : InitEnvWFParams}
    {f : String} {base : Lambda.Factory CoreLParams} (R : List String)
    (h : Procedure.contractTriple p params f base) :
    Procedure.contractTriple p (params.extend R) f base := by
  obtain ⟨proc₀, hf, h⟩ := h
  refine ⟨proc₀, hf, fun tys proc hi => (h tys proc hi).imp_right fun hm => ?_⟩
  revert hm
  cases proc.body with
  | structured => exact fun hm ρ hpre hwf => hm ρ hpre hwf.of_extend
  | cfg => exact fun hm ρE ρ hpre hwf => hm ρE ρ hpre hwf.of_extend
  | abstract => exact id

/-! ### The names an entry binds -/

/-- If `ρ` binds only the entry scope of `proc`, and every name `ρ'` binds is bound by `ρ` or in
    the entry scope, then `ρ'` binds only the entry scope. -/
theorem Procedure.entryScopeAsPredicate.of_isSome {proc : Procedure}
    {ρ ρ' : Imperative.Env Expression} (h : Procedure.entryScopeAsPredicate proc ρ)
    (hρ : ∀ x, (ρ'.store x).isSome = Bool.true →
      (ρ.store x).isSome = Bool.true ∨ x ∈ proc.entryScope) :
    Procedure.entryScopeAsPredicate proc ρ' := fun x hx => (hρ x hx).elim (h x) id

/-- **A contract from more entry environments gives the contract from fewer**: the contract
    from the environments `E` admits gives it from those `E'` admits, when `E'` admits only
    environments `E` admits. -/
theorem Procedure.contractTripleOverWhen_mono {E E' : Imperative.Env Expression → Prop}
    (hE : ∀ ρ, E' ρ → E ρ) (base : Lambda.Factory CoreLParams) (p : Program)
    (params : InitEnvWFParams) (procName : String)
    (h : Procedure.contractTripleOverWhen E base p params procName) :
    Procedure.contractTripleOverWhen E' base p params procName := by
  obtain ⟨q, hq, h⟩ := h
  refine ⟨q, hq, fun tys proc hi => ⟨(h tys proc hi).1, ?_⟩⟩
  have hb := (h tys proc hi).2
  revert hb
  cases proc.body with
  | structured bss o =>
    exact fun hb => consequence _ params hb (fun ρ h => ⟨h.1, h.2.1, hE ρ h.2.2⟩) (fun _ h => h)
  | cfg cfg o =>
    exact fun hb ρE ρ₀ hpre hinit =>
      hb ρE ρ₀ ⟨⟨hpre.1.1, hpre.1.2.1, hE ρ₀ hpre.1.2.2⟩, hpre.2⟩ hinit
  | abstract => exact fun _ => trivial

/-- **A contract's entry condition is the one `Procedure.contractTripleOverWhen` reads, with the
    entry scope**: `Procedure.contractPre` is `Procedure.contractPreUnscoped` together with
    `Procedure.entryScopeAsPredicate`. -/
theorem Procedure.contractPre_iff_unscoped (factory : Lambda.Factory CoreLParams)
    (proc : Procedure) (ρ : Imperative.Env Expression) :
    Procedure.contractPre factory proc ρ ↔
      Procedure.contractPreUnscoped factory proc ρ ∧ Procedure.entryScopeAsPredicate proc ρ :=
  ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨⟨a, b, c, d, e⟩, f⟩, fun ⟨⟨a, b, c, d, e⟩, f⟩ => ⟨a, b, c, d, e, f⟩⟩

/-- **Over a base factory, the contract from every entry environment gives
    `Procedure.contractTriple` over that base**, whose entries meet `Procedure.contractPre`, that
    is `Procedure.contractPreUnscoped` and the entry scope (`Procedure.contractPre_iff_unscoped`). -/
theorem Procedure.contractTripleOver_coreFactory {base : Lambda.Factory CoreLParams} (p : Program)
    (params : InitEnvWFParams) (procName : String)
    (h : Procedure.contractTripleOver base p params procName) :
    Procedure.contractTriple p params procName base := by
  obtain ⟨q, hq, h⟩ := h
  refine ⟨q, hq, fun tys proc hi => ⟨(h tys proc hi).1, ?_⟩⟩
  have hb := (h tys proc hi).2
  revert hb
  cases proc.body with
  | structured bss o =>
    exact fun hb => consequence _ params hb
      (fun ρ h => ⟨((contractPre_iff_unscoped _ _ _).1 h.1).1, h.2, trivial⟩) (fun _ h => h)
  | cfg cfg o =>
    exact fun hb ρE ρ₀ hpre hinit =>
      hb ρE ρ₀ ⟨⟨((contractPre_iff_unscoped _ _ _).1 hpre.1.1).1, hpre.1.2, trivial⟩, hpre.2⟩ hinit
  | abstract => exact fun _ => trivial

end Hoare

end Core.Logic

end -- public section
