/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

module

public import Strata.Languages.Core
public import Strata.Languages.Core.StatementSemantics
public import Strata.Languages.Core.Logic.TraceInterpUsingDenote
public import Strata.Languages.Core.Logic.ContractToHoareTripleProps
public import Strata.Languages.Core.Logic.InterpreterHoareRelation
public import Strata.Languages.Core.ProgramProps
public import Strata.Languages.Core.ProcedureProps
public import Strata.Languages.Core.InstWellFormedSemanticsEval
public import Strata.Languages.Core.FactoryOpsEvalProps.IntEvalProps
public import Strata.DL.Imperative.CFGSemanticsProps
public import Strata.DL.Imperative.StmtSemanticsProps
public import Strata.DL.Imperative.StmtCFGCallSemanticsProps
public import Strata.DL.Lambda.FactoryProps
public import Strata.Util.ListUtilsProps
public import Strata.Util.RelationsProps
public import StrataDDM.Integration.Lean.HashCommands
public import Strata.Languages.Core.Typing.Soundness.Core
import Strata.Languages.Core.WFProps
import Strata.Languages.Core.IdentifiersProps
import all Strata.Languages.Core
import all Strata.Util.HMaps
import all Strata.DL.Lambda.LExprTypeEnv

/-! # Shared fixtures of the Core Hoare-logic tests

The tests under `Tests/Logic/` write Core programs in DDM syntax, translate them, and prove facts
about them in `Core.Logic.Hoare`. This file holds the fixtures they share; lemmas that are not
about these fixtures belong in the library's `*Props` files.

* Programs: `cstToAST` translates a program, normalizing its expression locations
  (`eraseProgLocs`), `typeCheckedAST` also type-checks it, and
  `procOf`/`bodyOf` read a procedure and its body; `fuel` is the concrete evaluator's fuel for
  the bodies `Core.runLits` runs.
* Running bodies: `contract_by_run` proves a contract by running the body, and
  `BodyTerminates`/`bodyTerminates_of_progresses` state and prove that a body terminates.
* Gates and models: the gate parameters `testParams`, the runtime factory of a model
  (`boolFactory`) and a world over any factory (`someValuation`).
* Spelled-out terms: the source-location metadata `loc` the translation attaches to a node, with
  which a test spells out a translated body as a closed Core term (so that facts about a pass's
  output on it are decided by the kernel), and `intMono`, `intLTy`, `v`.
* Store and contract facts: `Pinned`, `intOf`, the condition `ge0`, its value (`ge0_eval`) and
  the contract facts it gives (`nonneg_of_pre`, `post_ge0`), the postcondition `eqInt` and its
  contract fact `post_eqInt`, and the loop measure `intMeasure` read off an integer variable.
* Single-assignment bodies: `setBlockWF` gives the gate of a body `x := e`.
* Typing: `programWellTyped_of_typeCheck` gives the typing relation of a program `Core.typeCheck`
  accepts, over the scopes `defaultScopes_find?` shows empty.
* Well-formedness: `wfCall_of_find`, `wfProcedure_of_structured` and `wfProgram_of_procs`
  reduce `Core.WF.WFcallProp`, `Core.WF.WFProcedureProp` and `Core.WF.WFProgramProp` to checks
  a test decides.
* Empty bodies: `blockWF_nil`, `run_procBlock_nil` and `reachable_nil` run an empty body, and
  `oldInoutAsPredicate_of_no_inout`, `preAsPredicate_of_no_pre` discharge the parts of a
  contract precondition a procedure has no clause for.
* The `covered` tactic for the `exitsCoveredByBlocks` side condition of the sequencing rule.
-/

public section

open Imperative
open StrataDDM (Program)

namespace Strata.HoareUtils

/-! ## Programs -/

/-- Expression source locations are normalized to `Core.valueLoc` so the tests' exact
    structural comparisons hold; execution ignores locations, so this changes nothing the
    evaluator observes. -/
@[expose] def eraseProgLocs (pr : Core.Program) : Core.Program :=
  { pr with decls := pr.decls.map fun d => match d with
      | .proc proc md => .proc (Core.Procedure.mapExprs Core.eraseLocs proc) md
      | .ax a md => .ax { a with e := Core.eraseLocs a.e } md
      | .distinct name es md => .distinct name (es.map Core.eraseLocs) md
      | other => other }

/-- Translate a DDM concrete-syntax program to the Core AST, with expression source
    locations normalized to `Core.valueLoc`. -/
@[expose] def cstToAST (p : Program) : Core.Program :=
  eraseProgLocs (TransM.run Inhabited.default (translateProgram p)).fst

/-- The type-checked Core program of `p`, whose operators carry their instantiated types. -/
@[expose] def typeCheckedAST (p : Program) : Core.Program :=
  match Core.typeCheck { Core.VerifyOptions.default with verbose := .quiet } (cstToAST p) with
  | .ok p => p
  | .error _ => default

/-- Whether no procedure of `p` has a control-flow graph body. -/
def noCFGBodies (p : Core.Program) : Bool :=
  p.decls.all fun d => match d with
    | .proc q _ => match q.body with
      | .cfg _ _ => false
      | _ => true
    | _ => true

/-- A program with no control-flow graph bodies meets the dominator hypothesis of
    `Core.typeCheck_sound_output` (`Core.Program.CFGAnalysesCorrect.of_no_cfg`). -/
theorem cfgAnalysesCorrect_of_noCFGBodies {p : Core.Program} (h : noCFGBodies p = Bool.true) :
    p.CFGAnalysesCorrect := by
  refine Core.Program.CFGAnalysesCorrect.of_no_cfg fun proc md hmem c o hb => ?_
  have := List.all_eq_true.1 h _ hmem
  simp [hb] at this

/-- A program `Core.typeCheck` accepts type-checks to a well-typed program
    (`Core.typeCheck_sound_output`), over scopes that bind no variable (`defaultScopes_find?`),
    when it has no control-flow graph bodies (`noCFGBodies`). -/
theorem programWellTyped_of_typeCheck (opts : Core.VerifyOptions) (p : Core.Program)
    (hcfg : noCFGBodies p = Bool.true)
    (h : (_root_.Core.typeCheck opts p).toBool = Bool.true) :
    Core.TypeSpec.ProgramWellTyped Core.initTyContext
      (Lambda.TEnv.default (IDMeta := Unit)).context.types
      (match _root_.Core.typeCheck opts p with
        | .ok q => q
        | .error _ => default) := by
  split
  · rename_i q hq
    exact (_root_.Core.typeCheck_sound_output opts p q hq
      (cfgAnalysesCorrect_of_noCFGBodies hcfg)).1
  · rename_i e he
    rw [he] at h
    cases h

/-- The scopes `Core.typeCheck_sound_output` types programs in bind no variable. -/
theorem defaultScopes_find? (x : Core.Expression.Ident) :
    (Lambda.TEnv.default (IDMeta := Unit)).context.types.find? x = none := by
  simp only [Lambda.TEnv.default]
  rfl

/-- The procedure of `p` named `n`. -/
@[expose] def procOf (p : Core.Program) (n : String) : Core.Procedure :=
  (p.findProcByString? n).get!

/-- The body of the procedure of `p` named `n`. -/
@[expose] def bodyOf (p : Core.Program) (n : String) : Core.Statements :=
  match (procOf p n).body with
  | .structured ss _ => ss
  | .cfg _ _ | .abstract => []

/-- Fuel for the concrete evaluator, ample for the tests' bodies. -/
@[expose] def fuel : Nat := 200

/-! ## Gates and models -/

/-- Gate parameters: no reserved fresh-prefixes, and every name counts as declared. -/
@[expose] def testParams : Core.Logic.InitEnvWFParams := ⟨[], [], [], fun _ => true⟩

/-- The runtime factory of the model `model`, reading every residual type variable at
`bool`. -/
abbrev boolFactory {F : Lambda.Factory Core.CoreLParams} (model : Lambda.Interp F) :
    Core.Expression.Factory :=
  { factory := F, model := model, tyVarVal := fun _ => .bool }

/-- A world over any Core expression factory: off-factory conditions never hold. -/
@[expose] def someValuation (factory : Lambda.Factory Core.CoreLParams) :
    Core.Logic.DenoteValuation factory where
  offFactoryHolds := fun _ => False

/-! ## Running straight-line bodies

The `HoareUsing*` tests prove a body's contract and its termination by running it with
`Core.runLits`; `contract_by_run` and `bodyTerminates_of_progresses` package those proofs. -/

/-- The body of procedure `n` of `p` terminates from every environment over `Core.Factory`
    whose store binds every output to a value of its type and leaves undeclared the names the
    body declares. -/
abbrev BodyTerminates (p : Core.Program) (n : String) : Prop :=
  ∀ (π : String → Option Core.Procedure) (ρ : Env Core.Expression),
    ρ.factory.factory = Core.Factory →
    Core.LitDecls.Holds ρ.factory ρ.store (procOf p n).header.outputs →
    (∀ x ∈ Block.definedVars (bodyOf p n) true, ρ.store x = none) →
    (Core.Logic.EventLang.coreBlock π).Terminates (bodyOf p n) ρ

/-- A body that `Core.runLits` runs with every write at the type of its target terminates. -/
theorem bodyTerminates_of_progresses {p : Core.Program} {n : String}
    (h : Core.runLitsProgresses fuel [] (procOf p n).header.outputs (bodyOf p n) = true) :
    BodyTerminates p n :=
  fun π _ hF hout hlocals => Core.runLits_terminates π h hF hout hlocals

/-- `contract_by_run p n` proves `Procedure.contractTriple p testParams n` by running the body
    of procedure `n` with `Core.runLits`, deciding each premise of
    `Procedure.contractTriple_of_meetsContractOnLits` by `native_decide`. -/
macro "contract_by_run " p:term:max n:term:max : term =>
  `(Core.Logic.Hoare.Procedure.contractTriple_of_meetsContractOnLits (opq := false)
      (hmono := by native_decide) $p
      Strata.HoareUtils.testParams $n (Strata.HoareUtils.procOf $p $n)
      (Strata.HoareUtils.bodyOf $p $n) Strata.HoareUtils.fuel
      (by native_decide) (by native_decide) (by native_decide)
      (Core.Program.factoryBeforeProcedure_eq_core_of_noFunctions (by native_decide))
      (by native_decide))

/-! ## Spelled-out terms -/

/-- The metadata the translation attaches to a node spanning the bytes `a` to `b` of the test
    file. -/
@[expose] def loc (a b : Nat) : MetaData Core.Expression :=
  #[⟨.label "provenance", .provenance (.loc (.file "") ⟨⟨a⟩, ⟨b⟩⟩)⟩]

/-- The integer type, as variables are annotated with it. -/
abbrev intMono : Lambda.LMonoTy := .tcons "int" []

/-- The integer type, as a declaration gives it. -/
abbrev intLTy : Lambda.LTy := .forAll [] intMono

/-- An integer-annotated variable. -/
abbrev v (x : Core.Expression.Ident) : Core.Expression.Expr :=
  .fvar Core.valueLoc x (some intMono)

/-! ## Store and contract facts -/

/-- `int.ge(x, 0)`. -/
abbrev ge0 (x : Core.Expression.Ident) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc Core.intGeOp (v x)) (.intConst Core.valueLoc 0)

/-- The runtime factory's functions are those of `Core.Factory`. -/
abbrev Pinned (ρ : Env Core.Expression) : Prop := ρ.factory.factory = Core.Factory

/-- The integer `k` under the runtime factory `f`. -/
abbrev intOf (f : Core.Expression.Factory) (k : Int) : Core.Expression.Val :=
  Lambda.SemValue.ofInt f.model.tcInterp k

/-- With `x ↦ k` under a factory over `Core.Factory`, `int.ge(x, 0)` evaluates to `k ≥ 0`. -/
theorem ge0_eval {f : Core.Expression.Factory} (hf : f.factory = Core.Factory)
    {σ : Core.CoreStore} {x : Core.Expression.Ident} {k : Int}
    (hx : σ x = some (intOf f k)) :
    Core.Expression.eval f σ (ge0 x) =
      some (Lambda.SemValue.ofBool f.model.tcInterp (decide (k ≥ 0))) :=
  Core.eval_intGe (hf ▸ Core.coreFactory_intGe) (Core.eval_fvar_int f hx)
    (Core.eval_intConst f σ 0)

/-- **A non-negative integer input from the contract.**  For a procedure whose preconditions,
    of which there is one at least, are all `int.ge(x, 0)` for an input `x` of type `int`: an
    entry satisfying the contract's precondition, with a well-formed store, has `x` hold a
    non-negative integer of its runtime factory. -/
theorem nonneg_of_pre {proc : Core.Procedure} {ρ : Env Core.Expression}
    {x : Core.Expression.Ident}
    (h : Core.Logic.Hoare.Procedure.contractPre Core.Factory proc ρ)
    (hwf : WellFormedStore ρ.store ρ.factory)
    (hx : (x, Lambda.LMonoTy.int) ∈ proc.header.inputs.toList)
    (hpre : ∀ lc ∈ proc.spec.preconditions.toList, lc.2.expr = ge0 x)
    (hne : proc.spec.preconditions.toList ≠ []) :
    ∃ k, ρ.store x = some (intOf ρ.factory k) ∧ 0 ≤ k := by
  obtain ⟨hreq, hp, _, hin, -⟩ := h
  obtain ⟨k, hk⟩ := Core.Logic.Hoare.Procedure.inputAsPredicate_int hwf hin x hx
  obtain ⟨⟨l, c⟩, hmem⟩ := List.exists_mem_of_ne_nil _ hne
  rcases hreq l c hmem ⟨fun _ => False⟩ with ⟨_, he⟩ | ⟨hnf, _⟩
  · change Core.Expression.eval ρ.factory ρ.store c.expr = some (HasBool.ttVal ρ.factory) at he
    rw [hpre _ hmem, ge0_eval hp hk] at he
    exact ⟨k, hk, of_decide_eq_true (Lambda.SemValue.ofBool_injective (Option.some.inj he))⟩
  · exact absurd hp hnf

/-- **The contract's postcondition `int.ge(x, 0)`.**  For a procedure whose postconditions are
    all `int.ge(x, 0)`: an environment over `Core.Factory` where `x` holds a non-negative integer
    of its runtime factory satisfies the contract's postcondition. -/
theorem post_ge0 {proc : Core.Procedure} {ρ : Env Core.Expression} {x : Core.Expression.Ident}
    {k : Int} (hpost : ∀ lc ∈ proc.spec.postconditions.toList, lc.2.expr = ge0 x)
    (hp : Pinned ρ) (hx : ρ.store x = some (intOf ρ.factory k)) (hk : 0 ≤ k) :
    Core.Logic.Hoare.Procedure.contractPost Core.Factory proc ρ := by
  intro label check hmem _ _
  refine .inl ⟨hp, ?_⟩
  change Core.Expression.eval ρ.factory ρ.store check.expr = some (HasBool.ttVal ρ.factory)
  rw [hpost _ hmem, ge0_eval hp hx, decide_eq_true hk]
  rfl

/-- `x == k`. -/
abbrev eqInt (x : Core.Expression.Ident) (k : Int) : Core.Expression.Expr :=
  .eq Core.valueLoc (v x) (.intConst Core.valueLoc k)

/-- **The contract's postcondition `x == k`.**  For a procedure whose postconditions are all
    `x == k`: an environment over `Core.Factory` where `x` holds `k` satisfies the contract's
    postcondition. -/
theorem post_eqInt {proc : Core.Procedure} {ρ : Env Core.Expression} {x : Core.Expression.Ident}
    {k : Int} (hpost : ∀ lc ∈ proc.spec.postconditions.toList, lc.2.expr = eqInt x k)
    (hp : Pinned ρ) (hx : ρ.store x = some (intOf ρ.factory k)) :
    Core.Logic.Hoare.Procedure.contractPost Core.Factory proc ρ := by
  intro label check hmem _ _
  refine .inl ⟨hp, ?_⟩
  change Core.Expression.eval ρ.factory ρ.store check.expr = some (HasBool.ttVal ρ.factory)
  rw [hpost _ hmem]
  exact Core.eval_eq_true _ (Core.eval_fvar_int ρ.factory hx) (Core.eval_intConst _ _ k)

/-- **The contract's postcondition `a == b`.**  For a procedure whose postconditions are all
    `a == b` at the type `T`: an environment pinned to a factory over `F` where `a` and `b` hold
    the same value of the runtime factory satisfies the contract's postcondition. -/
theorem post_of_eq {F : Lambda.Factory Core.CoreLParams} {c : Core.Procedure}
    {a b : Core.Expression.Ident} {T : Lambda.LMonoTy}
    (hpost : ∀ lc ∈ c.spec.postconditions.toList, lc.2.expr =
      .eq Core.valueLoc (.fvar Core.valueLoc a (some T)) (.fvar Core.valueLoc b (some T)))
    {ρ : Env Core.Expression} (hpin : ρ.factory.factory = F) {v : Core.Expression.Val}
    (ha : ρ.store a = some v) (hb : ρ.store b = some v) (hv : HasVal.value ρ.factory v) :
    Core.Logic.Hoare.Procedure.contractPost F c ρ := by
  intro label check hmem _ _
  refine .inl ⟨hpin, ?_⟩
  change Core.Expression.eval ρ.factory ρ.store check.expr = some (HasBool.ttVal ρ.factory)
  rw [hpost _ hmem]
  exact Core.eval_eq_true _ (Core.eval_fvar _ ha hv) (Core.eval_fvar _ hb hv)

open Classical in
/-- A loop measure read off the integer `x` holds: `m n` where `x` holds `n`, and `0` where `x`
    holds no integer. -/
noncomputable def intMeasure (x : Core.Expression.Ident) (m : Int → Nat)
    (ρ : Env Core.Expression) : Nat :=
  if h : ∃ n : Int, ρ.store x = some (intOf ρ.factory n) then m h.choose else 0

/-- Where `x` holds the integer `n`, `intMeasure x m` is `m n`. -/
theorem intMeasure_eq {x : Core.Expression.Ident} {m : Int → Nat} {ρ : Env Core.Expression}
    {n : Int} (hx : ρ.store x = some (intOf ρ.factory n)) : intMeasure x m ρ = m n := by
  have h : ∃ n : Int, ρ.store x = some (intOf ρ.factory n) := ⟨n, hx⟩
  rw [intMeasure, dite_eq_left_of_eq_true (eq_true h),
    Lambda.SemValue.ofInt_injective (Option.some.inj (h.choose_spec.symm.trans hx))]

/-! ## Empty bodies and contracts without clauses

What the tests that refute a contract need of an empty body: it runs, from any
well-formed environment over `Core.Factory`, back to that environment with no event. -/

/-- The block condition is immediate for an empty body: every clause that mentions
    the statements is vacuous, a runtime factory over `Core.Factory` is well-formed, and
    the store holds only values. -/
theorem blockWF_nil (ρ : Imperative.Env Core.Expression)
    (hfac : ρ.factory.factory = Core.Factory)
    (hsv : Imperative.WellFormedStore ρ.store ρ.factory) :
    Core.Logic.BlockInitEnvWF testParams [Imperative.Stmt.block "" [] #[]] ρ :=
  Core.Logic.blockInitEnvWF_procBlock_nil (Core.coreFactory_WellFormedSemanticEval _ hfac)
    hsv rfl (fun _ _ => rfl) (fun _ _ => rfl)

/-- An empty body, wrapped as the procedure block a body actually runs in, returns to
    its own environment: entering and leaving the block projects the store through
    itself.  Stated over the *event* step relation, the run emits no events. -/
theorem run_procBlock_nil (π : String → Option Core.Procedure)
    (ρ : Imperative.Env Core.Expression) (l : String)
    (md : Imperative.MetaData Core.Expression) :
    Imperative.StepStmtStarE Core.Expression (Core.EvalCommandE π)
      (.stmts [Imperative.Stmt.block l [] md] ρ) [] (.terminal ρ) := by
  have heq : ({ ρ with store := Imperative.projectStore ρ.store ρ.store }
      : Imperative.Env Core.Expression) = ρ := by
    simp [Imperative.projectStore_self]
  refine .step _ [] _ [] _ .step_stmts_cons ?_
  refine .step _ [] _ [] _ (.step_seq_inner .step_block) ?_
  refine .step _ [] _ [] _ (.step_seq_inner (.step_block_body .step_stmts_nil)) ?_
  refine .step _ [] _ [] _ (.step_seq_inner .step_block_done) ?_
  refine .step _ [] _ [] _ .step_seq_done ?_
  rw [heq]
  exact .step _ [] _ [] _ .step_stmts_nil (.refl _)

/-- The empty trace is reachable. -/
theorem reachable_nil (F : Lambda.Factory Core.CoreLParams) :
    Trace.Reachable Core.Expression (Core.Logic.DenoteBasedInterp F) [] :=
  ⟨someValuation F, fun _ hc => absurd hc (by simp)⟩

/-- A procedure with no inout parameters satisfies `oldInoutAsPredicate` vacuously: its
    `getInoutParams` keys are empty, so there is no `old`/current pair to relate. -/
theorem oldInoutAsPredicate_of_no_inout (proc : Core.Procedure)
    (ρ : Imperative.Env Core.Expression)
    (h : ListMap.keys proc.header.getInoutParams = []) :
    Core.Logic.Hoare.Procedure.oldInoutAsPredicate proc ρ := by
  intro id hid; rw [h] at hid; simp at hid

/-- A procedure with no `requires` satisfies the semantic precondition vacuously. -/
theorem preAsPredicate_of_no_pre (factory : Lambda.Factory Core.CoreLParams)
    (proc : Core.Procedure) (ρ : Imperative.Env Core.Expression)
    (h : proc.spec.preconditions.toList = []) :
    Core.Logic.Hoare.Procedure.preAsPredicate factory proc ρ := by
  intro label check hmem; rw [h] at hmem; simp at hmem

/-! ## Single-assignment bodies -/

/-- The gate of `x := e` wrapped as a procedure body holds at an entry over `Core.Factory` with a
    well-formed store that binds `x` and the variables `e` reads, under a typing of the store that
    `e`'s annotations agree with. -/
theorem setBlockWF (x : Core.Expression.Ident) (e : Core.Expression.Expr)
    (md : MetaData Core.Expression) (ρ : Env Core.Expression)
    (hf : ρ.factory.factory = Core.Factory) (hsv : WellFormedStore ρ.store ρ.factory)
    (hreads : ∀ n ∈ HasVarsImp.readVars (P := Core.Expression)
        (CmdExt.cmd (Cmd.set x (.det e) md)), (ρ.store n).isSome = true)
    (hres : (ρ.store x).isSome = true)
    (hty : ∃ Γ, StoreHasTyping ρ.factory ρ.store Γ ∧
      Γ.annotates (HasTypedVarsImp.typedReadVars (P := Core.Expression)
        (CmdExt.cmd (Cmd.set x (.det e) md)))) :
    Core.Logic.BlockInitEnvWF testParams
      [Stmt.block "" [Stmt.cmd (CmdExt.cmd (Cmd.set x (.det e) md))] #[]] ρ := by
  refine Core.Logic.BlockInitEnvWF.of_defUseOk (Core.coreFactory_WellFormedSemanticEval _ hf)
    hsv (fun n hn => ?_) (fun n hn => ?_) (fun n _ p hp => ?_)
    (fun _ _ p hp => by simp [testParams] at hp) ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    (by
      simp [Block.InitTypesInhabited, Block.initTypes, Stmt.initTypes,
        HasInitTypesImp.initTypes, CmdExt.initTypes, Cmd.initTypes])
    (by obtain ⟨Γ, hσ, ha⟩ := hty; exact ⟨Γ, hσ, ⟨ha, trivial⟩, trivial⟩)
    (by simp [Block.measures, Stmt.measures])
  · simp [Block.definedVars, Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars,
      Cmd.definedVars] at hn
  · simp [Block.definedVars, Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars,
      Cmd.definedVars] at hn
  · simp [testParams] at hp
  · simp only [Block.defUseWellFormed, Stmt.defUseWellFormed, HasVarsImp.definedVars,
      CmdExt.definedVars, Cmd.definedVars, List.all_nil, Bool.and_true, testParams,
      Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro n hn; exact hreads n hn
    · intro n hn
      simp only [HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars,
        List.mem_singleton] at hn
      subst hn; exact hres
    · intro n _; trivial

/-! ## Well-formed programs -/

/-- A call of `n` is well formed when `n` names a procedure whose signature the arguments match
    and the call's result variables are distinct. -/
theorem wfCall_of_find {p : Core.Program} {n : String} {q : Core.Procedure}
    {args : List (CallArg Core.Expression)} (hq : p.findProcByString? n = some q)
    (hm : Core.WF.ArgsMatchSignature q args) (hlhs : (CallArg.getLhs args).Nodup) :
    Core.WF.WFcallProp p n args where
  defined := by
    rw [show Core.Program.Procedure.find? p n = some q from
      Core.Program.Procedure.find?_iff_findProcByString?.2 hq]
    rfl
  argsMatch := fun hf => by
    obtain rfl := Option.some.inj
      ((Core.Program.Procedure.find?_iff_findProcByString?.1 hf).symm.trans hq)
    exact hm
  lhsWF := hlhs
  wfargs := List.Forall_mem_iff.2 fun _ _ => ⟨⟩

/-- A procedure with a structured body is well formed when its statements are, its locals and
    its formals are distinct, no formal is an `old` name, its preconditions read only formals
    and no `old` name, its postconditions only formals and the `old` names of its in-out
    formals, its body exits to no label and writes only outputs and its locals. -/
theorem wfProcedure_of_structured {p : Core.Program} {d : Core.Procedure}
    {ss : Core.Statements} {opq : Bool} (hb : d.body = .structured ss opq)
    (hss : Core.WF.WFStatementsProp p ss)
    (hnd : (HasVarsImp.definedVars (P := Core.Expression) ss false).Nodup)
    (hin : (ListMap.keys d.header.inputs).Nodup) (hout : (ListMap.keys d.header.outputs).Nodup)
    (hio : ∀ id ∈ ListMap.keys d.header.inputs ++ ListMap.keys d.header.outputs,
      Core.CoreIdent.isOldIdent id = false)
    (hpre : ∀ lc ∈ d.spec.preconditions.toList,
      ∀ id ∈ HasFvars.getFvars (P := Core.Expression) lc.2.expr,
        ¬ Core.CoreIdent.isOldIdent id ∧
          id ∈ ListMap.keys d.header.inputs ++ ListMap.keys d.header.outputs)
    (hpost : ∀ lc ∈ d.spec.postconditions.toList,
      ∀ id ∈ HasFvars.getFvars (P := Core.Expression) lc.2.expr,
        (Core.CoreIdent.isOldIdent id → id ∈ ListMap.keys (d.header.getInoutParams.map
          (fun (x, ty) => (Core.CoreIdent.mkOld x.name, ty)))) ∧
        (id ∈ ListMap.keys d.header.inputs ++ ListMap.keys d.header.outputs ∨
          ∃ x ∈ ListMap.keys d.header.getInoutParams, id = Core.CoreIdent.mkOld x.name))
    (hexit : Block.exitsCoveredByBlocks [] ss)
    (hwrites : ∀ v ∈ Block.modifiedVars (P := Core.Expression) ss,
      v ∈ ListMap.keys d.header.outputs ∨ v ∈ Block.definedVars (P := Core.Expression) ss false) :
    Core.WF.WFProcedureProp p d where
  wfstmts := fun _ _ h => by rw [hb] at h; cases h; exact hss
  wfloclnd := fun _ _ h => by rw [hb] at h; cases h; exact hnd
  inputsNodup := hin
  outputsNodup := hout
  ioNotOld := fun id hid x heq => by
    have h := (Core.isOldIdent_iff_exists_mkOld id).2 ⟨x, heq⟩
    rw [hio id hid] at h
    cases h
  wfspec := ⟨List.Forall_mem_iff.2 fun lc h =>
      { noOldFvars := fun id hid => (hpre lc h id hid).1
        fvarsFormals := fun id hid => (hpre lc h id hid).2 },
    List.Forall_mem_iff.2 fun lc h =>
      { oldOnlyInout := fun id hid => (hpost lc h id hid).1
        fvarsFormalsOrOld := fun id hid => (hpost lc h id hid).2 }⟩
  bodyExitsCovered := fun _ _ h => by rw [hb] at h; cases h; exact hexit
  wfcfg := fun _ _ h => by rw [hb] at h; cases h
  writesAllowed := by rw [hb]; exact hwrites

/-- A program without blocks of recursive functions is well formed when its names are distinct
    and its procedures `qs` are well formed. -/
theorem wfProgram_of_procs {p : Core.Program} {qs : List Core.Procedure}
    (hn : p.getNames.Nodup) (hprocs : p.decls.filterMap Core.Decl.getProc? = qs)
    (hrec : p.decls.all (fun d => match d with
      | .recFuncBlock _ _ => false
      | _ => true) = true)
    (hq : ∀ q ∈ qs, Core.WF.WFProcedureProp p q) : Core.WF.WFProgramProp p :=
  Core.WF.WFProgramProp.of_procedures hn
    (fun d md hd => hq d (hprocs ▸ List.mem_filterMap.2 ⟨_, hd, rfl⟩))
    (fun fs md hd => by
      have h := List.all_eq_true.1 hrec _ hd
      simp at h)

/-! ## Tactics -/

/-- The statements before the next ones exit to no label. -/
macro "covered" : tactic =>
  `(tactic| simp [Block.exitsCoveredByBlocks, Stmt.exitsCoveredByBlocks])

end Strata.HoareUtils

end -- public section
