/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Typing.Spec.TypingSpec
public import Strata.Languages.Core.Typing.Spec.StatementTypeSpec
public import Strata.Languages.Core.CallWFProps
public import Strata.Languages.Core.InstExprTyping
import all Strata.DL.Lambda.LExprTypeSpec
import all Strata.DL.Lambda.LExprTypeEnv
import Strata.DL.Lambda.LExprTypeEnvProps
import Strata.DL.Lambda.TypeFactoryProps
import all Strata.DL.Lambda.TypeFactory
import Strata.Languages.Core.ProcedureProps
import Strata.Languages.Core.ProgramProps
import Strata.Languages.Core.IdentifiersProps
import all Strata.Languages.Core.Statement
import all Strata.Languages.Core.Procedure
import all Strata.Languages.Core.Program
import all Strata.DL.Imperative.Procedure
import all Strata.Languages.Core.Typing.Spec.CmdTypeSpec
import all Strata.Languages.Core.Typing.Spec.TypeSpecShared
import Strata.Languages.Core.StatementProps
import Strata.DL.Lambda.LTyProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.LExprWFProps
import Strata.DL.Imperative.BasicBlockProps
import all Strata.DL.Imperative.CFG
import Strata.DL.Lambda.Denote.LExprAnnotatedProps
import all Strata.DL.Lambda.Denote.LExprDenoteTySubst
import Strata.DL.Lambda.LTyUnifyProps
import all Strata.Languages.Core.Expressions
import all Strata.DL.Imperative.MetaData
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.CmdCallFormals
import all Strata.DL.Lambda.FactoryProps
import Strata.DL.Lambda.KnownTypesProps
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryWF
import Strata.Languages.Core.ExpressionsProps
import Strata.DL.Imperative.CmdSemanticsProps
import all Strata.DL.Imperative.Cmd
public import Strata.Languages.Core.StatementSemantics
import Strata.DL.Imperative.StmtCFGCallSemanticsProps
import all Strata.DL.Imperative.StmtCFGCallSemantics
import Strata.Util.ListUtilsProps
import Strata.Util.ListMapProps
import Strata.Languages.Core.FactoryProps

/-! ## Properties of the typechecker spec and of well-typedness

A well-typed program with structured bodies has well-formed calls:
`ProgramWellTyped.callsWellFormed`. The `withRigid` theorems, such as
`StatementsWellTyped.withRigid`, say well-typedness ignores the context's rigid type
variables.

Further key results:
* `TypeScopes.instVarTyping_of_find?`, `TypeScopes.instVarTyping_of_equiv`: the variable typing
  of scopes with a type substitution applied to every declared type, and its agreement with the
  scopes' declarations.
* The `scopeExtends` theorems (for base and extended commands, statements and statement lists)
  say well-typed code ends in scopes that keep every declaration it started with.
* `ProgramWellTyped.procWellTyped`: a procedure declared in a well-typed program is well typed.
  `ProgramWellTyped.procWellTyped_functions`: the functions of the context such a procedure is
  typed in are among those of the factory visible at its entry
  (`Program.factoryBeforeProcedure`) built from the functions of the program's context, as each
  declaration adds to the context only functions it adds to that factory
  (`DeclWellTyped.functions_mem`).
* `CFGWellTypedWith.block_typed`: every block of a typed graph has typed commands and guard.
* `ExprWellTyped.exprAnn`, `ExprWellTyped.freeVars_typed`: a typed expression annotates every
  free variable, with the type its scopes give it. `TransferWellTyped.targets`: every target of
  a typed transfer is in `R`, with scopes extending the target's.
* `CFGWellTypedWith.map`: a typed control-flow graph stays typed in a context and program that
  keep the typing of its commands and guards, the types the original context registers and its
  constructors.
* `DetCFG.jump_congr`, `CFGInitsOnce.transfer`: a graph's jumps depend only on its labels and
  branch targets, and where its locals are declared carries over to a graph with the same jumps
  and declared locals.
* `CmdExtsWellTyped.find?_eq`: a well-typed command list ends in scopes that give each variable
  the type of its declaration in the list (`cmdsInitTy`), and otherwise its type at the start.
* `CmdExtsWellTyped.cmdsInitTy_none`: a well-typed command list declares no variable already in
  scope at its start.
* `CmdExtWellTyped.vars`, `CmdExtsWellTyped.vars`, `CFGWellTypedWith.vars_in_scope`: a typed
  command, command list or graph reads and writes only variables in scope or declared by it, and
  declares only variables out of scope. `CFGWellTypedWith.readWritesDefined` and
  `CFGWellTypedWith.defsUndefined` give the corresponding fields of `CFGInitEnvWF`.
* The `allDeclTys_mono` theorems say well-typed code declares variables, and instantiates calls,
  only at monotypes; `StatementsWellTyped.initTypes_mono` says every variable it declares has a
  monotype, and `ProcWellTyped.initTypesMono` says the same for a well-typed procedure.
  `ProcWellTyped.declTysScoped` says the type variables of its local declarations and call type
  arguments are type parameters of the procedure.
* `procBodyScopes_find?_some`, `procBodyScopes_find?_none`: which names a procedure's body scope
  binds, and at which types; `procBodyScopes_find?_eq`: over global scopes that bind nothing,
  alike for every global scope; `procBodyScopes_of_procInputScopes`: over global scopes that bind
  nothing, the body scope declares what the precondition scope declares. `procBodyScopes_inst`:
  the body scope of an instance of a procedure is that of the procedure with the type arguments
  substituted.
* `AnnotsKnown.mono`, `AnnotsKnown.of_knownTypes_eq`, `AnnotsKnown.replaceUserProvidedType`:
  known annotations stay known in a context with more (or the same) registered types, and after
  rewriting the annotations by a map that keeps known instances known.
* `storeHasTyping_of_equiv`, `storeFresh_of_equiv`: stores conform to equivalent scopes alike.
  `storeHasTyping_procBodyScopes`, `storeFresh_procBodyScopes`: an entry store binding the
  formals at their types conforms to the scopes of the procedure's body, and a store
  binding only a procedure's entry scope is fresh for them, so the frame a call builds is
  (`callEntry_storeFresh`).
* `ScopesMono.of_storeHasTyping`, `ScopesMono.agree`, `StatementWellTyped.scopesMono`: scopes a
  store conforms to declare monotypes, agree with `TypeScopes.monoType?`, and stay so after a
  typed statement. `StatementWellTyped.block_body`, `.ite_branches`, `.loop_body`: the parts of
  a typed statement are typed.
* `ProcWellTyped.wf_withAbstractBody`: a well-typed procedure with its body dropped is well
  formed (`WF.WFProcedureProp`) over global scopes that bind no variable.
  `TypeScopes.storeFresh_instVarTyping`: instantiating the scopes does not change which
  variables are declared.
* `Expression.hasType_annotationTyping_of_hasTypeA`, `ExprWellTyped.hasType_annotationTyping`
  (and `_inst`): an expression typed at a ground type, by the annotated typing with one
  annotation per variable or by `ExprWellTyped`, has that type under its own annotations;
  `ScopesAnnotAgree.annotates`: such annotations agree with a typing that types each variable as
  the scopes do.
* `ExprWellTyped.hasType_inst`, `exprWellTyped_eval_progress_inst`, `eval_bool_progress_inst`,
  `exprWellTyped_varsDefined_inst`: a well-typed expression, with a type substitution applied,
  has a declarative type, evaluates, and has its free variables bound, in a store that
  conforms to the scopes with the substitution applied.
* `StatementsWellTyped.entry_wf`: a statement list typed from scopes `ts`, with its annotations
  mapped, is def-use well formed from the variables of `ts`, has annotations agreeing with the
  types of `ts`, defines only variables outside `ts`, and has loop measures typed as integers.

For passes that rewrite procedure bodies:
* `StatementsWellTyped.of_labels` types a list with more enclosing labels.
* `StatementsWellTyped.addFresh` types a list from scopes with one more variable it does not
  declare (`ScopesAddFresh`).
  `StatementsWellTyped.find?_of_not_defined`: a list keeps the declaration of a variable it does
  not declare, and a variable it writes is declared at a monotype.
* `ExprWellTyped.of_scopeExtends`, `ExprWellTyped.of_contextExtends`: typing in larger scopes and
  contexts; `ExprWellTyped.freeVars_eq_nil`: typed in scopes that bind nothing, an expression
  has no free variables; `ExprWellTyped.tt`, `.zero`, `.intFvar`, `.not` and `.lt` type the
  expressions passes
  build. -/

namespace Core

public section

open Lambda

/-- An expression of a ground type `τ` under the annotated typing (`LExpr.HasTypeA`), whose
    occurrences of a variable carry one annotation, has type `τ` under the typing its own
    annotations give its free variables (`Expression.HasType`). -/
theorem Expression.hasType_annotationTyping_of_hasTypeA {e : Expression.Expr} {τ : LMonoTy}
    (hA : LExpr.HasTypeA [] e τ) (hg : τ.IsGround)
    (hc : ∀ x a b, (x, some a) ∈ LExpr.freeVars e → (x, some b) ∈ LExpr.freeVars e → a = b) :
    Expression.HasType (Expression.annotationTyping e) e (.forAll [] τ) := by
  have hann := LExpr.HasTypeA.freeVars_annotated hA
  have hlook : ∀ x a, (x, some a) ∈ LExpr.freeVars e →
      Expression.annotationTyping e x = some (.forAll [] a) := by
    intro x a hx
    obtain ⟨w, hw, hmem⟩ := List.exists_lookup_of_mem hx
    obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.1 (hann _ _ hmem)
    simp only [Expression.annotationTyping, hw, Option.bind_some, Option.map_some,
      hc x a b hx hmem]
  refine ⟨τ, LTy.toMonoType?_forAll_nil τ, hg, ?_, ?_⟩
  · intro x hx
    rw [getVars_eq_freeVars_idents] at hx
    obtain ⟨⟨y, a?⟩, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 (hann _ _ hy)
    simp [hlook _ _ hy]
  · rw [LExpr.annotateFvars_eq_self e ?_]
    · exact hA
    intro x ty hx
    obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 (hann _ _ hx)
    exact ⟨a, rfl, by simp [hlook _ _ hx, LTy.toMonoType?]⟩

end -- public section

namespace TypeSpec

open Lambda LExpr Imperative
open Strata.Util (HMaps)

public section

/-! ### Variable typings of scopes -/

/-- Instantiating by the empty substitution leaves the variable typing unchanged. -/
theorem TypeScopes.instVarTyping_empty (ts : TypeScopes) :
    ts.instVarTyping Subst.empty = ts.find? := by
  funext x
  simp only [TypeScopes.instVarTyping]
  cases hx : ts.find? x with
  | none => rfl
  | some ty =>
    cases ty
    simp only [Option.map_some, mapLTyTys, Subst.empty, LMonoTy.subst_nil]

/-- A declared variable has its declared type with the substitution applied. -/
theorem TypeScopes.instVarTyping_of_find? {S : Subst} {ts : TypeScopes} {x : Expression.Ident}
    {ty : LTy} (h : ts.find? x = some ty) :
    ts.instVarTyping S x = some (mapLTyTys (LMonoTy.subst S) ty) := by
  simp only [TypeScopes.instVarTyping, h, Option.map_some]

/-- Equivalent scopes give the same instantiated variable typing. -/
theorem TypeScopes.instVarTyping_of_equiv {S : Subst} {ts ts' : TypeScopes}
    (h : HMaps.Equiv ts' ts) : ts'.instVarTyping S = ts.instVarTyping S := by
  funext x
  simp only [TypeScopes.instVarTyping, HMaps.Equiv.find? h x]

/-- Scopes equivalent to `ts` with `x` inserted at the monotype `mty` give the instantiated
    typing of `ts`, except that `x` has the type `mty` with the substitution applied. -/
theorem TypeScopes.instVarTyping_insert {S : Subst} {ts ts' : TypeScopes}
    {x : Expression.Ident} {mty : LMonoTy}
    (hequiv : HMaps.Equiv ts' (ts.insert x (.forAll [] mty))) :
    ts'.instVarTyping S = fun y =>
      if y = x then some (.forAll [] (LMonoTy.subst S mty)) else ts.instVarTyping S y := by
  funext y
  rw [TypeScopes.instVarTyping_of_equiv hequiv]
  by_cases hyx : y = x
  · subst hyx
    simp only [TypeScopes.instVarTyping, HMaps.find?_insert_self, Option.map_some, mapLTyTys,
      ite_true]
  · simp only [TypeScopes.instVarTyping, HMaps.find?_insert_ne ts y x _ hyx, hyx, ite_false]

/-- A store binds nothing outside the instantiated variable typing of scopes exactly when it
    binds nothing outside the scopes: instantiation does not change which variables are
    declared. -/
theorem TypeScopes.storeFresh_instVarTyping {σ : CoreStore} {S : Subst} {ts : TypeScopes} :
    StoreFresh σ (ts.instVarTyping S) ↔ StoreFresh σ ts.find? := by
  constructor
  · intro h x hx
    apply h x
    simp only [TypeScopes.instVarTyping, Option.map_eq_none_iff]
    exact hx
  · intro h x hx
    apply h x
    simp only [TypeScopes.instVarTyping, Option.map_eq_none_iff] at hx
    exact hx

/-- A store that conforms to scopes also conforms to equivalent scopes. -/
theorem storeHasTyping_of_equiv {F : Expression.Factory} {S : Subst} {σ : CoreStore}
    {ts ts' : TypeScopes}
    (hequiv : HMaps.Equiv ts' ts) (hs : StoreHasTyping F σ (ts.instVarTyping S)) :
    StoreHasTyping F σ (ts'.instVarTyping S) := by
  rw [TypeScopes.instVarTyping_of_equiv hequiv]
  exact hs

/-- A store that binds nothing outside some scopes binds nothing outside equivalent scopes. -/
theorem storeFresh_of_equiv {σ : CoreStore} {ts ts' : TypeScopes}
    (hequiv : HMaps.Equiv ts' ts) (hs : StoreFresh σ ts.find?) :
    StoreFresh σ ts'.find? := by
  intro x hx
  have hx' : ts'.find? x = none := hx
  have hfind : ts.find? x = none := by
    rw [← HMaps.Equiv.find? hequiv x]
    exact hx'
  exact hs x hfind

/-! ### Known annotations -/

/-- If the binder and operator annotations of `e` are known instances in `C`, they are known
    instances in any `C'` whose registered types extend those of `C`. -/
theorem AnnotsKnown.mono {C C' : LContext CoreLParams} {e : Expression.Expr}
    (hext : KnownTypesExtends C.knownTypes C'.knownTypes) (h : AnnotsKnown C e) :
    AnnotsKnown C' e :=
  ⟨fun t ht => knownInstance_mono t _ _ hext (h.binder t ht),
    fun o t ht => knownInstance_mono t _ _ hext (h.op o t ht)⟩

/-- Whether the annotations of `e` are known instances depends on a context only through its
    registered types. -/
theorem AnnotsKnown.of_knownTypes_eq {C C' : LContext CoreLParams} {e : Expression.Expr}
    (heq : C'.knownTypes = C.knownTypes) (h : AnnotsKnown C e) : AnnotsKnown C' e :=
  h.mono (heq ▸ KnownTypesExtends.refl _)

/-- If the binder and operator annotations of `e` are known instances in `C`, then after
    rewriting every user-provided type of `e` by `f` they are known instances in `C'`, when `f`
    maps every known instance in `C` to a known instance in `C'`. -/
theorem AnnotsKnown.replaceUserProvidedType {C C' : LContext CoreLParams}
    {e : Expression.Expr} {f : LMonoTy → LMonoTy}
    (hf : ∀ t, t.knownInstance C.knownTypes = true → (f t).knownInstance C'.knownTypes = true)
    (h : AnnotsKnown C e) : AnnotsKnown C' (LExpr.replaceUserProvidedType e f) := by
  refine ⟨fun t ht => ?_, fun o t ht => ?_⟩
  · rw [binderAnnotations_replaceUserProvidedType] at ht
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    exact hf t0 (h.binder t0 ht0)
  · rw [LExpr.opAnnots_replaceUserProvidedType] at ht
    obtain ⟨⟨o0, t0⟩, ht0, hpair⟩ := List.mem_map.mp ht
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact hf t0 (h.op o0 t0 ht0)

/-! ### Typing does not read the rigid type variables -/

/-- Expression typing does not read the rigid type variables of the context. -/
private theorem exprWellTyped_withRigid (C : LContext CoreLParams)
    (r : List TyIdentifier) :
    ExprWellTyped { C with rigidTypeVars := r } = ExprWellTyped C := by
  funext ts e mty
  exact propext
    ⟨fun h => ⟨h.1, h.2.1.of_knownTypes_eq (by rfl), h.2.2.fvarsDeclared, h.2.2.opsInstantiate,
      h.2.2.opsKnown, h.2.2.ctorsKnown⟩,
    fun h => ⟨h.1, h.2.1.of_knownTypes_eq (by rfl), h.2.2.fvarsDeclared, h.2.2.opsInstantiate,
      h.2.2.opsKnown, h.2.2.ctorsKnown⟩⟩

/-- Imperative command typing does not read the rigid type variables of the
    context. -/
private theorem CmdWellTyped.withRigid {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {c : Cmd Expression} (r : List TyIdentifier)
    (h : CmdWellTyped C ts c ts') :
    CmdWellTyped { C with rigidTypeVars := r } ts c ts' := by
  cases h <;> constructor <;>
    first
      | assumption
      | exact exprWellTyped_withRigid C r ▸ ‹ExprWellTyped C _ _ _›

/-- Extended command typing does not read the rigid type variables of the
    context. -/
private theorem CmdExtWellTyped.withRigid {C : LContext CoreLParams}
    {P : Program} {ts ts' : TypeScopes} {c : Command} (r : List TyIdentifier)
    (h : CmdExtWellTyped C P ts c ts') :
    CmdExtWellTyped { C with rigidTypeVars := r } P ts c ts' := by
  cases h with
  | cmd _ _ hc => exact .cmd _ _ _ (hc.withRigid r)
  | call _ _ _ _ _ _ _ hfind hwf hlhs hargs hlhsTy hinst hkind hequiv =>
    refine .call _ _ _ _ _ _ _ _ hfind hwf hlhs ?_ hlhsTy hinst hkind hequiv
    rw [exprWellTyped_withRigid]
    exact hargs

mutual

/-- Statement typing does not read the rigid type variables of the context:
    replacing them in the input context replaces them in the output
    context. -/
theorem StatementWellTyped.withRigid {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {s : Statement}
    (r : List TyIdentifier) (h : StatementWellTyped P C ts L s ts') :
    StatementWellTyped P { C with rigidTypeVars := r } ts L s
      ts' :=
  match h with
  | .cmd _ _ _ _ _ hc => .cmd _ _ _ _ _ (hc.withRigid r)
  | .block _ _ _ _ _ _ _ _ hl hb heq =>
      .block _ _ _ _ _ _ _ _ hl (StatementsWellTyped.withRigid r hb) heq
  | .ite_det _ _ _ _ _ _ _ _ _ _ hc ht he heq =>
      .ite_det _ _ _ _ _ _ _ _ _ _ (exprWellTyped_withRigid C r ▸ hc)
        (StatementsWellTyped.withRigid r ht)
        (StatementsWellTyped.withRigid r he) heq
  | .ite_nondet _ _ _ _ _ _ _ _ _ ht he heq =>
      .ite_nondet _ _ _ _ _ _ _ _ _ (StatementsWellTyped.withRigid r ht)
        (StatementsWellTyped.withRigid r he) heq
  | .loop _ _ _ _ _ _ _ _ _ _ hg hm hi hb heq =>
      .loop _ _ _ _ _ _ _ _ _ _
        (fun g hgd => exprWellTyped_withRigid C r ▸ hg g hgd)
        (fun m hmd => exprWellTyped_withRigid C r ▸ hm m hmd)
        (fun p hp => exprWellTyped_withRigid C r ▸ hi p hp)
        (StatementsWellTyped.withRigid r hb) heq
  | .exit _ _ _ _ _ _ hl heq => .exit _ _ _ _ _ _ hl heq

/-- Statement-list typing does not read the rigid type variables of the
    context: replacing them in the input context replaces them in the output
    context. -/
theorem StatementsWellTyped.withRigid {P : Program}
    {C : LContext CoreLParams} {ts ts' : TypeScopes} {L : List String}
    {ss : List Statement} (r : List TyIdentifier)
    (h : StatementsWellTyped P C ts L ss ts') :
    StatementsWellTyped P { C with rigidTypeVars := r } ts L ss
      ts' :=
  match h with
  | .nil _ _ _ _ heq => .nil _ _ _ _ heq
  | .cons _ _ _ _ _ _ _ hs ht =>
      .cons _ _ _ _ _ _ _ (StatementWellTyped.withRigid r hs)
        (StatementsWellTyped.withRigid r ht)

end

/-- A command list typed from `ts` to `ts'` is typed in any context and program that keep the
    typing of each of its commands. -/
private theorem CmdExtsWellTyped.map {P P' : Program} {C C' : LContext CoreLParams}
    {ts ts' : TypeScopes} {cs : List Command}
    (hcmd : ∀ c ∈ cs, ∀ ts ts', CmdExtWellTyped C P ts c ts' → CmdExtWellTyped C' P' ts c ts')
    (h : CmdExtsWellTyped C P ts cs ts') : CmdExtsWellTyped C' P' ts cs ts' := by
  induction h with
  | nil _ _ hEqv => exact .nil _ _ hEqv
  | cons _ _ _ c cs hc _ ih =>
    exact .cons _ _ _ _ _ (hcmd c List.mem_cons_self _ _ hc)
      (ih fun c' hc' => hcmd c' (List.mem_cons_of_mem _ hc'))

/-- A typed control-flow graph stays typed in any context and program that keep the typing of
    its blocks' commands and of boolean expressions, the types `C` registers and its datatype
    values' constructors. -/
theorem CFGWellTypedWith.map {P P' : Program} {C C' : LContext CoreLParams} {ts : TypeScopes}
    {g : DetCFG} {R : String → Prop} {Γ : String → TypeScopes}
    (hcmd : ∀ t b, g.blocks.lookup t = some b →
      ∀ c ∈ b.cmds, ∀ ts ts', CmdExtWellTyped C P ts c ts' → CmdExtWellTyped C' P' ts c ts')
    (hexpr : ∀ ts e, ExprWellTyped C ts e .bool → ExprWellTyped C' ts e .bool)
    (hkt : KnownTypesExtends C.knownTypes C'.knownTypes)
    (hctor : ∀ n as s, C.functions.isGroundConstr n as s = true →
      C'.functions.isGroundConstr n as s = true)
    (h : CFGWellTypedWith P C ts g R Γ) : CFGWellTypedWith P' C' ts g R Γ where
  entryReachable := h.entryReachable
  entryScope := h.entryScope
  scopesKeepBody := h.scopesKeepBody
  blocksTyped t b ht hb := by
    obtain ⟨ts', hcs, htr⟩ := h.blocksTyped t b ht hb
    refine ⟨ts', hcs.map (hcmd t b hb), ?_⟩
    cases hbt : b.transfer with
    | finish md => exact .finish md
    | condGoto p lt lf md =>
      rw [hbt] at htr
      cases htr with
      | condGoto _ _ _ _ hp hlt hlf hextT hextF =>
        exact .condGoto p lt lf md (hexpr _ _ hp) hlt hlf hextT hextF
    | nondetGoto lt lf md =>
      rw [hbt] at htr
      cases htr with
      | nondetGoto _ _ _ hlt hlf hextT hextF => exact .nondetGoto lt lf md hlt hlf hextT hextF
  labelsNodup := h.labelsNodup
  scopesBounded := h.scopesBounded
  othersTyped t b ht hb := by
    obtain ⟨ts', hcs, hg⟩ := h.othersTyped t b ht hb
    exact ⟨ts', hcs.map (hcmd t b hb), fun p lt lf md htr => hexpr _ _ (hg p lt lf md htr)⟩
  invariantsTyped t b hb e he :=
    ⟨fun ht => hexpr _ _ ((h.invariantsTyped t b hb e he).1 ht),
      fun ht => hexpr _ _ ((h.invariantsTyped t b hb e he).2 ht)⟩
  metadataKnown t b hb e he :=
    ⟨(h.metadataKnown t b hb e he).1.mono hkt,
      LExpr.ctorsIn_mono hctor (h.metadataKnown t b hb e he).2⟩
  blocksExist := h.blocksExist
  initsOnce := h.initsOnce
  scopesReachable := h.scopesReachable
  targetsExist := h.targetsExist
  scopesDominated := h.scopesDominated

/-- The jumps of a graph depend only on each block's label and branch targets. -/
theorem DetCFG.jump_congr {g g' : DetCFG}
    (hb : g'.blocks.map (fun lb => (lb.1, lb.2.transfer.targets)) =
      g.blocks.map (fun lb => (lb.1, lb.2.transfer.targets))) :
    Imperative.CFG.Jump g' = Imperative.CFG.Jump g := by
  have key : ∀ (h : DetCFG) u v, Imperative.CFG.Jump h u v ↔ ∃ ts,
      (h.blocks.map (fun lb => (lb.1, lb.2.transfer.targets))).lookup u = some ts ∧ v ∈ ts := by
    intro h u v
    rw [List.lookup_map_snd_map
      (fun _ (b : Imperative.BasicBlock String Command Expression) => b.transfer.targets)]
    unfold Imperative.CFG.Jump
    constructor
    · rintro ⟨b, hb, hv⟩
      exact ⟨_, by rw [hb]; rfl, hv⟩
    · rintro ⟨ts, h, hv⟩
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨b, hb, hv⟩
  funext u v
  apply propext
  rw [key g' u v, key g u v, hb]

/-- Mapping a graph's commands, guards and block metadata keeps its jumps. -/
theorem DetCFG.jump_mapCmdsGuards (g : DetCFG) (fc : Command → Command)
    (fe : Expression.Expr → Expression.Expr) :
    Imperative.CFG.Jump (DetCFG.mapCmdsGuards g fc fe) = Imperative.CFG.Jump g :=
  DetCFG.jump_congr (DetCFG.mapCmdsGuards_targets g fc fe)

/-- The successor map of a graph depends only on each block's label and branch targets. -/
theorem DetCFG.succMap_congr {g g' : DetCFG}
    (hb : g'.blocks.map (fun lb => (lb.1, lb.2.transfer.targets)) =
      g.blocks.map (fun lb => (lb.1, lb.2.transfer.targets))) :
    Imperative.CFG.succMap g' = Imperative.CFG.succMap g := by
  rw [Imperative.CFG.succMap, Imperative.CFG.succMap, Imperative.CFG.succMapWith_map_targets,
    Imperative.CFG.succMapWith_map_targets (bs := g.blocks), hb]

/-- Mapping a graph's commands, guards and block metadata keeps its successor map. -/
theorem DetCFG.succMap_mapCmdsGuards (g : DetCFG) (fc : Command → Command)
    (fe : Expression.Expr → Expression.Expr) :
    Imperative.CFG.succMap (DetCFG.mapCmdsGuards g fc fe) = Imperative.CFG.succMap g :=
  DetCFG.succMap_congr (DetCFG.mapCmdsGuards_targets g fc fe)

/-- `CFGInitsOnce` carries over to a graph with the same jumps whose blocks declare the locals the
    blocks with the same labels declare in the original. -/
theorem CFGInitsOnce.transfer {g g' : DetCFG} {R : String → Prop}
    (hj : Imperative.CFG.Jump g' = Imperative.CFG.Jump g)
    (hb : ∀ t b', g'.blocks.lookup t = some b' →
      ∃ b, g.blocks.lookup t = some b ∧ WF.blockInitVars b' = WF.blockInitVars b)
    (h : CFGInitsOnce g R) : CFGInitsOnce g' R := by
  intro t u bt' bu' x ht hu hbt' hbu' hxt hxu v hv
  obtain ⟨bt, hbt, heqt⟩ := hb t bt' hbt'
  obtain ⟨bu, hbu, hequ⟩ := hb u bu' hbu'
  rw [hj] at hv ⊢
  exact h t u bt bu x ht hu hbt hbu (heqt ▸ hxt) (hequ ▸ hxu) v hv

/-- Every branch target labels a block in a graph whose labels and branch targets are those of a
    graph where this holds. -/
theorem targetsExist_of_targets_eq {g g' : DetCFG}
    (hb : g'.blocks.map (fun lb => (lb.1, lb.2.transfer.targets)) =
      g.blocks.map (fun lb => (lb.1, lb.2.transfer.targets)))
    (h : ∀ lb ∈ g.blocks, ∀ t ∈ lb.2.transfer.targets, t ∈ g.blocks.map (·.1)) :
    ∀ lb ∈ g'.blocks, ∀ t ∈ lb.2.transfer.targets, t ∈ g'.blocks.map (·.1) := by
  intro lb hlb t ht
  have hmem : (lb.1, lb.2.transfer.targets) ∈
      g.blocks.map (fun lb => (lb.1, lb.2.transfer.targets)) :=
    hb ▸ List.mem_map_of_mem hlb
  obtain ⟨lb0, hlb0, heq⟩ := List.mem_map.1 hmem
  have hl : g'.blocks.map (·.1) = g.blocks.map (·.1) := by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hb
  rw [hl]
  have hts : lb0.2.transfer.targets = lb.2.transfer.targets := (Prod.ext_iff.1 heq).2
  exact h lb0 hlb0 t (hts ▸ ht)

/-- A local declared above a block stays so when the graph's commands, guards and metadata are
    mapped by functions that keep each command's declared variables. -/
theorem CFGDeclaredAbove.mapCmdsGuards {g : DetCFG} {fc : Command → Command}
    {fe : Expression.Expr → Expression.Expr}
    (hdv : ∀ c, Command.definedVars (fc c) = Command.definedVars c) {x : Expression.Ident}
    {t : String} (h : CFGDeclaredAbove g x t) :
    CFGDeclaredAbove (DetCFG.mapCmdsGuards g fc fe) x t := by
  obtain ⟨d, bd, hbd, hx, hne, hdom⟩ := h
  refine ⟨d, _, by rw [DetCFG.lookup_mapCmdsGuards, hbd]; rfl, ?_, hne, ?_⟩
  · simpa only [WF.blockInitVars, List.flatMap_map, Function.comp_def, hdv] using hx
  · rw [DetCFG.succMap_mapCmdsGuards]
    exact hdom

/-- Procedure body typing does not read the rigid type variables of the
    context. -/
theorem ProcBodyWellTyped.withRigid {P : Program} {C : LContext CoreLParams}
    {ts : TypeScopes} {body : Procedure.Body} (r : List TyIdentifier)
    (h : ProcBodyWellTyped P C ts body) :
    ProcBodyWellTyped P { C with rigidTypeVars := r } ts body :=
  match h with
  | .structured _ _ _ hss =>
    .structured _ _ _ (StatementsWellTyped.withRigid r hss)
  | .cfg c R Γ o hg =>
    .cfg c R Γ o (hg.map (fun _ _ _ _ _ _ _ hc => hc.withRigid r)
      (fun _ _ he => exprWellTyped_withRigid C r ▸ he) (KnownTypesExtends.refl _)
      (fun _ _ _ h => h))
  | .abstract => .abstract

/-! ### Well-typed programs have well-formed calls -/

mutual

/-- Every call in a well-typed statement is well-formed in `P`. -/
private theorem StatementWellTyped.callsWF {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {s : Statement}
    (h : StatementWellTyped P C ts L s ts') :
    ∀ c ∈ Statement.callSites s, WF.WFcallProp P c.procName c.args :=
  match h with
  | .cmd _ _ _ _ _ hc =>
    match hc with
    | .cmd _ _ _ _ => by simp [Statement.callSites, Command.callSites]
    | .call _ _ _ _ _ _ _ _ _ hwf _ _ _ _ _ _ => by
      intro c hc
      simp only [Statement.callSites, Command.callSites, List.mem_singleton] at hc
      subst hc
      exact hwf
  | .block _ _ _ _ _ _ _ _ _ hb _ => by
    simpa only [Statement.callSites] using StatementsWellTyped.callsWF hb
  | .ite_det _ _ _ _ _ _ _ _ _ _ _ ht he _ => by
    intro c hc
    simp only [Statement.callSites, List.mem_append] at hc
    exact hc.elim (StatementsWellTyped.callsWF ht c) (StatementsWellTyped.callsWF he c)
  | .ite_nondet _ _ _ _ _ _ _ _ _ ht he _ => by
    intro c hc
    simp only [Statement.callSites, List.mem_append] at hc
    exact hc.elim (StatementsWellTyped.callsWF ht c) (StatementsWellTyped.callsWF he c)
  | .loop _ _ _ _ _ _ _ _ _ _ _ _ _ hb _ => by
    simpa only [Statement.callSites] using StatementsWellTyped.callsWF hb
  | .exit _ _ _ _ _ _ _ _ => by simp [Statement.callSites]

/-- Every call in a well-typed statement list is well-formed in `P`. -/
private theorem StatementsWellTyped.callsWF {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {ss : List Statement}
    (h : StatementsWellTyped P C ts L ss ts') :
    ∀ c ∈ Statements.callSites ss, WF.WFcallProp P c.procName c.args :=
  match h with
  | .nil _ _ _ _ _ => by simp [Statements.callSites]
  | .cons _ _ _ _ _ _ _ hs hss => by
    intro c hc
    simp only [Statements.callSites, List.mem_append] at hc
    exact hc.elim (StatementWellTyped.callsWF hs c) (StatementsWellTyped.callsWF hss c)

end

/-- Every call in a well-typed declaration list is well-formed in `P`, given that every call of
    its CFG bodies is. -/
private theorem DeclsWellTyped.callsWF {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {ds : List Decl} (h : DeclsWellTyped P C ts ds C')
    (hcfg : ∀ q md (g : DetCFG) opq, Decl.proc q md ∈ ds → q.body = .cfg g opq →
      ∀ c ∈ q.callSites, WF.WFcallProp P c.procName c.args) :
    ∀ c ∈ ds.flatMap Decl.callSites, WF.WFcallProp P c.procName c.args := by
  induction h with
  | nil => simp
  | cons _ _ _ _ _ _ hd _ ih =>
    intro c hc
    simp only [List.flatMap_cons, List.mem_append] at hc
    refine hc.elim (fun hc => ?_)
      (ih (fun q md g o hmem => hcfg q md g o (List.mem_cons_of_mem _ hmem)) c)
    cases hd with
    | proc _ proc md hp =>
      simp only [Decl.callSites] at hc
      cases hbody : proc.body with
      | cfg g o => exact hcfg proc md g o (List.mem_cons_self ..) hbody c hc
      | abstract => simp [Procedure.callSites, hbody] at hc
      | structured _ =>
        simp only [Procedure.callSites] at hc
        rw [hbody] at hc
        have hbt := hp.bodyTyped
        rw [hbody] at hbt
        cases hbt with
        | structured _ _ _ hss => exact StatementsWellTyped.callsWF hss c hc
    | _ => simp [Decl.callSites] at hc

/-- A well-typed program has only well-formed calls, given that every call of its CFG bodies is
    well-formed. -/
theorem ProgramWellTyped.callsWellFormed {C : LContext CoreLParams} {ts : TypeScopes}
    {P : Program} (h : ProgramWellTyped C ts P)
    (hcfg : ∀ q md (g : DetCFG) opq, Decl.proc q md ∈ P.decls → q.body = .cfg g opq →
      ∀ c ∈ q.callSites, WF.WFcallProp P c.procName c.args) :
    P.callsWellFormed := by
  obtain ⟨-, _, hds⟩ := h
  exact DeclsWellTyped.callsWF hds hcfg

/-- A well-typed call is of a declared procedure with well-formed arguments, under a
    substitution `σ` of the procedure's type parameters: the call's result variables are
    declared, the types of its arguments and of its result variables are the procedure's
    formal types instantiated by `σ`, and its type arguments are the images of the type
    parameters under `σ`. -/
theorem CmdExtWellTyped.call_inv {C : LContext CoreLParams} {P : Program} {ts ts' : TypeScopes}
    {n : String} {tyArgs : Option (List Expression.Ty)} {callArgs : List (CallArg Expression)}
    {md : MetaData Expression}
    (h : CmdExtWellTyped C P ts (.call n tyArgs callArgs md) ts') :
    ∃ proc σ, Program.Procedure.find? P n = some proc ∧ WF.WFcallProp P n callArgs ∧
      (∀ v, v ∈ CallArg.getLhs callArgs → (ts.find? v).isSome) ∧
      (∀ i (hi : i < (CallArg.getInputExprs callArgs).length)
           (hj : i < proc.header.inputs.values.length),
        match (CallArg.getInputExprs callArgs)[i] with
        | .read _ x none => ts.find? x =
            some (.forAll [] (LMonoTy.subst (Strata.Util.HMaps.ofScopes [σ])
              (proc.header.inputs.values[i])))
        | e => ExprWellTyped C ts e
            (LMonoTy.subst (Strata.Util.HMaps.ofScopes [σ]) (proc.header.inputs.values[i]))) ∧
      (∀ i (hi : i < (CallArg.getLhs callArgs).length)
           (hj : i < proc.header.outputs.values.length),
        ts.find? ((CallArg.getLhs callArgs)[i]) =
          some (.forAll [] (LMonoTy.subst (Strata.Util.HMaps.ofScopes [σ])
            (proc.header.outputs.values[i])))) ∧
      tyArgs = some (proc.header.typeArgs.map
        (fun a => .forAll [] (LMonoTy.subst (Strata.Util.HMaps.ofScopes [σ]) (.ftvar a)))) := by
  cases h with
  | call _ _ _ proc _ σ _ hfind hwf hlhs hin hout htyArgs _ =>
    exact ⟨proc, σ, hfind, hwf, hlhs, hin, hout, htyArgs⟩

/-! ### Well-typed code keeps scope declarations and has well-typed procedures -/

/-- Equivalent scopes keep every declaration. -/
private theorem ScopeExtends.of_equiv {ts ts' : TypeScopes} (hequiv : HMaps.Equiv ts' ts) :
    ScopeExtends ts ts' := by
  intro x ty hx
  rw [HMaps.Equiv.find? hequiv x]
  exact hx

/-- Scopes equivalent to the scopes with a fresh variable inserted keep every declaration of the
    original scopes. -/
private theorem ScopeExtends.of_equiv_insert {ts ts' : TypeScopes} {x : Expression.Ident}
    {ty : LTy} (hfresh : ts.find? x = none) (hequiv : HMaps.Equiv ts' (ts.insert x ty)) :
    ScopeExtends ts ts' := by
  intro y yty hy
  rw [HMaps.Equiv.find? hequiv y]
  by_cases hyx : y = x
  · subst hyx
    rw [hfresh] at hy
    cases hy
  · rw [HMaps.find?_insert_ne ts y x ty hyx]
    exact hy

/-- A variable declared in scopes has the same instantiated type in any scopes that extend
    them. -/
theorem TypeScopes.instVarTyping_of_scopeExtends {S : Subst} {ts ts' : TypeScopes}
    (hext : ScopeExtends ts ts') {x : Expression.Ident} {ty : LTy}
    (hx : ts.instVarTyping S x = some ty) : ts'.instVarTyping S x = some ty := by
  simp only [TypeScopes.instVarTyping, Option.map_eq_some_iff] at hx ⊢
  obtain ⟨ty0, hty0, rfl⟩ := hx
  exact ⟨ty0, hext x ty0 hty0, rfl⟩

/-- A store that conforms to scopes also conforms to any scopes it extends. -/
theorem storeHasTyping_of_scopeExtends {F : Expression.Factory} {S : Subst}
    {σ : CoreStore} {ts ts' : TypeScopes} (hext : ScopeExtends ts ts')
    (hs : StoreHasTyping F σ (ts'.instVarTyping S)) :
    StoreHasTyping F σ (ts.instVarTyping S) := by
  intro x ty hx
  exact hs x ty (TypeScopes.instVarTyping_of_scopeExtends hext hx)

/-- A well-typed base command ends in scopes that keep every declaration it started with. -/
private theorem CmdWellTyped.scopeExtends {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {c : Cmd Expression} (h : CmdWellTyped C ts c ts') : ScopeExtends ts ts' := by
  cases h with
  | init_det =>
    rename_i hfresh _ _ _ _ hequiv
    exact ScopeExtends.of_equiv_insert hfresh hequiv
  | init_nondet =>
    rename_i hfresh _ _ hequiv
    exact ScopeExtends.of_equiv_insert hfresh hequiv
  | set_det => rename_i hequiv; exact ScopeExtends.of_equiv hequiv
  | set_nondet => rename_i hequiv; exact ScopeExtends.of_equiv hequiv
  | assert => rename_i hequiv; exact ScopeExtends.of_equiv hequiv
  | check => rename_i hequiv; exact ScopeExtends.of_equiv hequiv
  | assume => rename_i hequiv; exact ScopeExtends.of_equiv hequiv
  | cover => rename_i hequiv; exact ScopeExtends.of_equiv hequiv

/-- A well-typed extended command ends in scopes that keep every declaration it started
    with. -/
theorem CmdExtWellTyped.scopeExtends {C : LContext CoreLParams} {P : Program}
    {ts ts' : TypeScopes} {c : Command} (h : CmdExtWellTyped C P ts c ts') :
    ScopeExtends ts ts' := by
  cases h with
  | cmd => rename_i hcmd; exact CmdWellTyped.scopeExtends hcmd
  | call => rename_i hequiv; exact ScopeExtends.of_equiv hequiv

/-- A well-typed statement ends in scopes that keep every declaration it started with. -/
theorem StatementWellTyped.scopeExtends {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {s : Statement}
    (h : StatementWellTyped P C ts L s ts') : ScopeExtends ts ts' := by
  cases h with
  | cmd => rename_i hcmd; exact CmdExtWellTyped.scopeExtends hcmd
  | block => rename_i hequiv; exact ScopeExtends.of_equiv hequiv
  | ite_det => rename_i hequiv; exact ScopeExtends.of_equiv hequiv
  | ite_nondet => rename_i hequiv; exact ScopeExtends.of_equiv hequiv
  | loop => rename_i hequiv; exact ScopeExtends.of_equiv hequiv
  | exit => rename_i hequiv; exact ScopeExtends.of_equiv hequiv

/-- A well-typed statement list ends in scopes that keep every declaration it started with. -/
theorem StatementsWellTyped.scopeExtends {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {ss : List Statement}
    (h : StatementsWellTyped P C ts L ss ts') : ScopeExtends ts ts' := by
  induction ss generalizing C ts with
  | nil =>
    cases h with
    | nil => rename_i hequiv; exact ScopeExtends.of_equiv hequiv
  | cons s rest ih =>
    cases h with
    | cons =>
      rename_i hhead hrest
      exact fun x ty hx => ih hrest x ty (StatementWellTyped.scopeExtends hhead x ty hx)

/-- A procedure in a well-typed declaration list is well typed in the scopes of the list. -/
private theorem DeclsWellTyped.procWellTyped {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {ds : List Decl} {proc : Procedure} {md : MetaData Expression}
    (h : DeclsWellTyped P C ts ds C') (hmem : Decl.proc proc md ∈ ds) :
    ∃ C0, ProcWellTyped P C0 ts proc := by
  induction h with
  | nil => exact absurd hmem List.not_mem_nil
  | cons _ _ _ _ d _ hd _ ih =>
    rcases List.mem_cons.mp hmem with hhead | htail
    · subst hhead
      cases hd with
      | proc _ _ _ hproc => exact ⟨_, hproc⟩
    · exact ih htail

/-- A procedure declared in a well-typed program is well typed in the scopes of the program,
    in the context the program has built up before the declaration. -/
theorem ProgramWellTyped.procWellTyped {C0 : LContext CoreLParams} {ts0 : TypeScopes}
    {P : Program} {proc : Procedure} {md : MetaData Expression}
    (h : ProgramWellTyped C0 ts0 P) (hmem : Decl.proc proc md ∈ P.decls) :
    ∃ C, ProcWellTyped P C ts0 proc := by
  obtain ⟨_, _, hds⟩ := h
  exact DeclsWellTyped.procWellTyped hds hmem

/-- A procedure found by name in a well-typed program is well typed. -/
theorem ProgramWellTyped.procWellTyped_of_find? {C0 : LContext CoreLParams} {ts0 : TypeScopes}
    {P : Program} {n : String} {proc : Procedure}
    (h : ProgramWellTyped C0 ts0 P) (hfind : Program.Procedure.find? P n = some proc) :
    ∃ C, ProcWellTyped P C ts0 proc := by
  obtain ⟨_, hmem, -⟩ := Program.Procedure.find?_mem_decls P n proc hfind
  exact h.procWellTyped hmem

/-! ### The functions of a procedure's typing context -/

/-- A name of a factory, or of a list of functions, is a name of the factory after pushing
    the list. -/
private theorem mem_foldl_pushIfNew_of {F : Lambda.Factory CoreLParams}
    {L : List (LFunc CoreLParams)} {nm : String} (h : nm ∈ F ∨ nm ∈ L.map (·.name.name)) :
    nm ∈ L.foldl Lambda.FactoryG.pushIfNew F := by
  rw [Lambda.FactoryG.mem_iff_getElem?_isSome, Lambda.FactoryG.getElem?_foldl_pushIfNew]
  rcases h with h | h
  · rw [Lambda.FactoryG.mem_iff_getElem?_isSome] at h
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 h
    rw [hg]; rfl
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
    obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1
      ((List.find?_isSome (p := fun f => f.name.name == g.name.name)).2
        ⟨g, hg, beq_self_eq_true _⟩)
    rw [hg']
    cases F[g.name.name]? <;> rfl

/-- **A declaration adds to the typing context only functions it adds to the runtime
    factory** (`Decl.addToRuntimeFactory`): when every function of the context `C` a
    declaration is typed in is a function of `F`, every function of the context it ends in is
    one of `d.addToRuntimeFactory F`. -/
theorem DeclWellTyped.functions_mem {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {d : Decl} (h : DeclWellTyped P C ts d C') {F : Lambda.Factory CoreLParams}
    (hF : ∀ nm ∈ C.functions, nm ∈ F) : ∀ nm ∈ C'.functions, nm ∈ d.addToRuntimeFactory F := by
  intro nm hnm
  cases h with
  | type_con _ _ _ _ hadd =>
    rw [addKnownTypeWithError_functions_eq _ _ _ _ hadd] at hnm
    exact hF nm hnm
  | type_syn => exact hF nm hnm
  | type_data _ _ _ _ hadd =>
    obtain ⟨fgen, hfgen, hlist⟩ := LContext.addMutualBlock_functions_toList hadd
    simp only [Decl.addToRuntimeFactory, hfgen, Lambda.FactoryG.append, ← Array.foldl_toList]
    refine mem_foldl_pushIfNew_of ?_
    rw [Lambda.FactoryG.mem_iff_mem_names] at hnm
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.1 hnm
    rw [Array.mem_def, hlist] at hg
    rcases List.mem_append.1 hg with hg | hg
    · exact .inl (hF _ ((Lambda.FactoryG.mem_iff_mem_names _ _).2
        (Array.mem_map.2 ⟨g, Array.mem_def.2 hg, rfl⟩)))
    · exact .inr (List.mem_map.2 ⟨g, hg, rfl⟩)
  | ax | lemma | distinct | proc => exact hF nm hnm
  | func _ _ f _ _ _ _ hext =>
    show nm ∈ [f.toLFunc].foldl Lambda.FactoryG.pushIfNew F
    exact mem_foldl_pushIfNew_of ((hext.no_other nm hnm).imp_left (hF nm))
  | recFuncBlock _ _ _ funcs _ _ _ _ _ _ _ hfull _ hext _ _ =>
    subst hfull
    simp only [Decl.addToRuntimeFactory, Decl.addFunctionsToFactory]
    rw [← List.foldl_map (f := LFuncDefined.toLFunc) (g := Lambda.FactoryG.pushIfNew)]
    exact mem_foldl_pushIfNew_of ((hext.no_other nm hnm).imp_left (hF nm))

/-- The first procedure named `n` of a well-typed declaration list is typed in a context whose
    functions are functions of the factory the declarations before it build from `F`, when
    those of the list's context are. -/
private theorem DeclsWellTyped.procWellTyped_functions {P : Program}
    {C C' : LContext CoreLParams} {ts : TypeScopes} {ds : List Decl} {n : String}
    {proc : Procedure} (h : DeclsWellTyped P C ts ds C') {F : Lambda.Factory CoreLParams}
    (hF : ∀ nm ∈ C.functions, nm ∈ F)
    (hfind : (Program.find?.go DeclKind.proc ⟨n, ()⟩ ds).bind Decl.getProc? = some proc) :
    ∃ C1, ProcWellTyped P C1 ts proc ∧ ∀ nm ∈ C1.functions,
      nm ∈ (ds.takeWhile fun d => match d with
        | .proc q _ => q.header.name.name != n
        | _ => true).foldl Decl.addToRuntimeFactory F := by
  induction h generalizing F with
  | nil => simp [Program.find?_go_nil] at hfind
  | cons _ _ _ _ d _ hd _ ih =>
    rw [Program.find?_go_cons] at hfind
    split at hfind
    · rename_i hc
      cases d with
      | proc q md =>
        simp only [Option.bind_some, Decl.getProc?, Option.some.injEq] at hfind
        subst hfind
        simp only [Decl.kind, Decl.name, beq_self_eq_true, Bool.true_and, beq_iff_eq] at hc
        cases hd with
        | proc _ _ _ hp =>
          exact ⟨_, hp, by simpa [List.takeWhile_cons, hc] using hF⟩
      | _ => simp [Decl.kind] at hc
    · rename_i hc
      obtain ⟨C1, hp, hC1⟩ := ih (hd.functions_mem hF) hfind
      refine ⟨C1, hp, ?_⟩
      rw [List.takeWhile_cons_of_pos, List.foldl_cons]
      · exact hC1
      · cases d with
        | proc q md =>
          simp only [Decl.kind, Decl.name, beq_self_eq_true, Bool.true_and, beq_iff_eq] at hc
          simp only [bne_iff_ne, ne_eq]
          exact fun hq => hc (by rw [← hq])
        | _ => rfl

/-- **A procedure of a well-typed program is typed in a context of functions it sees.**  In a
    program well typed from a context `C0`, a procedure found under the name `n` is typed in a
    context whose every function is one of the factory visible at its entry
    (`Program.factoryBeforeProcedure`) built from the functions of `C0`. -/
theorem ProgramWellTyped.procWellTyped_functions {C0 : LContext CoreLParams} {ts0 : TypeScopes}
    {P : Program} {n : String} {proc : Procedure} (h : ProgramWellTyped C0 ts0 P)
    (hfind : Program.Procedure.find? P ⟨n, ()⟩ = some proc) :
    ∃ C, ProcWellTyped P C ts0 proc ∧
      ∀ nm ∈ C.functions, nm ∈ P.factoryBeforeProcedure n C0.functions := by
  obtain ⟨_, _, hds⟩ := h
  rw [Program.Procedure.find?_eq_go] at hfind
  exact DeclsWellTyped.procWellTyped_functions hds (fun _ h => h) hfind

/-! ### Well-typed bodies declare variables only at monotypes -/

/-- Every variable a well-typed base command declares is declared at a monotype. -/
theorem CmdWellTyped.initTypes_mono {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {c : Cmd Expression} (h : CmdWellTyped C ts c ts') :
    ∀ ty ∈ Cmd.initTypes c, ty.isMonoType = true := by
  intro ty hty
  cases h with
  | init_det =>
    rename_i hxty _ _ _
    subst hxty
    simp only [Cmd.initTypes, List.mem_singleton] at hty
    subst hty
    rfl
  | init_nondet =>
    rename_i hxty _ _
    subst hxty
    simp only [Cmd.initTypes, List.mem_singleton] at hty
    subst hty
    rfl
  | set_det => simp only [Cmd.initTypes, List.not_mem_nil] at hty
  | set_nondet => simp only [Cmd.initTypes, List.not_mem_nil] at hty
  | assert => simp only [Cmd.initTypes, List.not_mem_nil] at hty
  | check => simp only [Cmd.initTypes, List.not_mem_nil] at hty
  | assume => simp only [Cmd.initTypes, List.not_mem_nil] at hty
  | cover => simp only [Cmd.initTypes, List.not_mem_nil] at hty

/-- A well-typed command declares variables only at monotypes, and a well-typed call carries
    only monotypes as type arguments. -/
private theorem CmdExtWellTyped.allDeclTys_mono {C : LContext CoreLParams} {P : Program}
    {ts ts' : TypeScopes} {c : Command} (h : CmdExtWellTyped C P ts c ts') :
    Statement.AllDeclTys (fun ty => ∃ τ, ty = .forAll [] τ) (.cmd c) := by
  cases h with
  | cmd =>
    rename_i hcmd
    have hmonoInit := CmdWellTyped.initTypes_mono hcmd
    cases hcmd with
    | init_det =>
      exact LTy.eq_forAll_nil_of_isMonoType (hmonoInit _ (List.mem_singleton_self _))
    | init_nondet =>
      exact LTy.eq_forAll_nil_of_isMonoType (hmonoInit _ (List.mem_singleton_self _))
    | _ => trivial
  | call _ _ _ _ _ _ _ _ _ _ _ _ htyArgs _ =>
    intro tys htys ty hty
    rw [htyArgs] at htys
    cases htys
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hty
    exact ⟨_, rfl⟩

mutual

/-- A well-typed statement declares variables, and instantiates calls, only at monotypes. -/
theorem StatementWellTyped.allDeclTys_mono {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {s : Statement}
    (h : StatementWellTyped P C ts L s ts') :
    Statement.AllDeclTys (fun ty => ∃ τ, ty = .forAll [] τ) s :=
  match h with
  | .cmd _ _ _ _ _ hc => CmdExtWellTyped.allDeclTys_mono hc
  | .block _ _ _ _ _ _ _ _ _ hb _ => StatementsWellTyped.allDeclTys_mono hb
  | .ite_det _ _ _ _ _ _ _ _ _ _ _ ht he _ =>
    ⟨StatementsWellTyped.allDeclTys_mono ht, StatementsWellTyped.allDeclTys_mono he⟩
  | .ite_nondet _ _ _ _ _ _ _ _ _ ht he _ =>
    ⟨StatementsWellTyped.allDeclTys_mono ht, StatementsWellTyped.allDeclTys_mono he⟩
  | .loop _ _ _ _ _ _ _ _ _ _ _ _ _ hb _ => StatementsWellTyped.allDeclTys_mono hb
  | .exit _ _ _ _ _ _ _ _ => trivial

/-- A well-typed statement list declares variables, and instantiates calls, only at
    monotypes. -/
theorem StatementsWellTyped.allDeclTys_mono {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {ss : List Statement}
    (h : StatementsWellTyped P C ts L ss ts') :
    Statements.AllDeclTys (fun ty => ∃ τ, ty = .forAll [] τ) ss :=
  match h with
  | .nil _ _ _ _ _ => trivial
  | .cons _ _ _ _ _ _ _ hs hss =>
    ⟨StatementWellTyped.allDeclTys_mono hs, StatementsWellTyped.allDeclTys_mono hss⟩

end

/-- Every variable declared anywhere in a well-typed statement list is declared at a
    monotype. -/
theorem StatementsWellTyped.initTypes_mono {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {ss : List Statement}
    (h : StatementsWellTyped P C ts L ss ts') :
    ∀ ty ∈ Imperative.Block.initTypes ss, ty.isMonoType = true := by
  intro ty hty
  obtain ⟨τ, rfl⟩ := Statements.AllDeclTys.of_mem_initTypes ss
    (StatementsWellTyped.allDeclTys_mono h) ty hty
  rfl

/-- In a well-typed procedure with a structured body, every type variable in a local
    declaration's type or a call type argument is a type parameter of the procedure. -/
theorem ProcWellTyped.declTysScoped {P : Program} {C : LContext CoreLParams} {ts : TypeScopes}
    {proc : Procedure} {ss : List Statement} {opq : Bool} (h : ProcWellTyped P C ts proc)
    (hss : proc.body = .structured ss opq) :
    Statements.AllDeclTys (fun ty => ∀ τ, ty = .forAll [] τ →
      ∀ a ∈ LMonoTy.freeVars τ, a ∈ proc.header.typeArgs) ss := by
  have hbound : ∀ v ∈ stmtsCollect annotTyVars LMonoTy.freeVars ss, v ∈ proc.header.typeArgs :=
    fun v hv => h.annotTyVarsBound v (by
      simp only [procCollect, bodyCollect, hss, List.mem_append]
      exact .inr hv)
  refine Statements.AllDeclTys.of_stmtCollect (fe := annotTyVars) (ft := LMonoTy.freeVars)
    (Q := fun a => a ∈ proc.header.typeArgs) ?_ ss hbound
  intro ty hty τ hτ
  subst hτ
  exact hty

/-- In a well-typed procedure with a CFG body, every type variable in a local declaration's
    type is a type parameter of the procedure. -/
theorem ProcWellTyped.cfgInitTysScoped {P : Program} {C : LContext CoreLParams}
    {ts : TypeScopes} {proc : Procedure} {g : DetCFG} {opq : Bool} (h : ProcWellTyped P C ts proc)
    (hg : proc.body = .cfg g opq) :
    ∀ ty ∈ DetCFG.initTypes g, ∀ a ∈ LMonoTy.freeVars ty.toMonoTypeUnsafe,
      a ∈ proc.header.typeArgs := by
  intro ty hty a ha
  simp only [DetCFG.initTypes, List.mem_flatMap] at hty
  obtain ⟨lb, hlb, c, hc, hty⟩ := hty
  refine h.annotTyVarsBound a ?_
  simp only [procCollect, bodyCollect, hg, List.mem_append, List.mem_flatMap]
  refine .inr ⟨lb, hlb, .inl (.inr ⟨c, hc, ?_⟩)⟩
  simp only [cmdCollect, List.mem_append, List.mem_flatMap]
  exact .inl (.inl ⟨ty, hty, ha⟩)

/-- A free type variable of a formal's type (an input or an output type) of a well-typed
    procedure is one of the procedure's type parameters. -/
theorem ProcWellTyped.typeArg_of_mem_freeVars_formal {P : Program} {C : LContext CoreLParams}
    {ts : TypeScopes} {proc : Procedure} (h : ProcWellTyped P C ts proc) {ty : LMonoTy}
    (hty : ty ∈ proc.header.inputs.values ++ proc.header.outputs.values) {a : TyIdentifier}
    (ha : a ∈ ty.freeVars) : a ∈ proc.header.typeArgs := by
  apply h.noUndeclaredVars
  rcases List.mem_append.1 hty with hin | hout
  · exact List.mem_append_left _ (LMonoTys.freeVars_mem_subset hin ha)
  · exact List.mem_append_right _ (LMonoTys.freeVars_mem_subset hout ha)

/-! ### Scopes built from signatures -/

/-- Looking up a name in the scope of a signature that is the concatenation of two signatures
    gives the binding of the second when it has one, and the binding of the first otherwise. -/
private theorem formalsScope_find?_append (a b : @LMonoTySignature Unit) (x : CoreIdent) :
    (formalsScope (a ++ b)).find? x =
      ((formalsScope b).find? x).or ((formalsScope a).find? x) := by
  unfold formalsScope
  have hmap : List.map (fun q : CoreIdent × LMonoTy => (q.1, LTy.forAll [] q.2)) (a ++ b) =
      List.map (fun q : CoreIdent × LMonoTy => (q.1, LTy.forAll [] q.2)) a ++
        List.map (fun q : CoreIdent × LMonoTy => (q.1, LTy.forAll [] q.2)) b := List.map_append
  rw [hmap]
  exact Strata.Util.HMap.find?_ofList_append _ _ x

/-- Pairing each type with the trivial scheme leaves the list of names unchanged. -/
private theorem formalsScope_map_fst (l : List (CoreIdent × LMonoTy)) :
    (l.map (fun q => (q.1, LTy.forAll [] q.2))).map Prod.fst = l.map Prod.fst := by
  simp only [List.map_map, Function.comp_def]

/-- A name that the signature does not bind is unbound in its scope. -/
private theorem formalsScope_find?_of_not_mem (sig : @LMonoTySignature Unit) {x : CoreIdent}
    (hx : x ∉ sig.keys) : (formalsScope sig).find? x = none := by
  unfold formalsScope
  rw [ListMap.keys_eq_map_fst] at hx
  have hkeys : x ∉ (sig.map (fun q => (q.1, LTy.forAll [] q.2))).map Prod.fst := by
    rw [formalsScope_map_fst sig]
    exact hx
  exact Strata.Util.HMap.find?_ofList_of_not_mem hkeys

/-- In the scope of a signature with distinct names, each name has the trivial scheme over
    the type the signature gives it. -/
private theorem formalsScope_find?_of_mem (sig : @LMonoTySignature Unit) (hnd : sig.keys.Nodup)
    {x : CoreIdent} {ty : LMonoTy} (hmem : (x, ty) ∈ sig.toList) :
    (formalsScope sig).find? x = some (.forAll [] ty) := by
  unfold formalsScope
  rw [ListMap.keys_eq_map_fst] at hnd
  have hkeys : ((sig.map (fun q => (q.1, LTy.forAll [] q.2))).map Prod.fst).Nodup := by
    rw [formalsScope_map_fst sig]
    exact hnd
  exact Strata.Util.HMap.find?_ofList_of_mem_of_nodup hkeys
    (List.mem_map.2 ⟨(x, ty), hmem, rfl⟩)

/-- A name that the signature binds is bound in its scope. -/
private theorem formalsScope_find?_isSome_of_mem_keys (sig : @LMonoTySignature Unit)
    {x : CoreIdent} (hx : x ∈ sig.keys) : ∃ t, (formalsScope sig).find? x = some t := by
  unfold formalsScope
  apply Strata.Util.HMap.find?_ofList_of_mem_keys
  rw [ListMap.keys_eq_map_fst] at hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  exact List.mem_map.2 ⟨(q.1, LTy.forAll [] q.2), List.mem_map.2 ⟨q, hq, rfl⟩, rfl⟩

/-- The scope of a procedure body binds, in order of precedence, the inputs, the outputs and the
    `old` copies of the in-out parameters, over the global scopes. -/
private theorem procBodyScopes_find? (ts : TypeScopes) (proc : Procedure) (x : CoreIdent) :
    (procBodyScopes ts proc).find? x =
      ((formalsScope proc.header.inputs).find? x).or
        (((formalsScope proc.header.outputs).find? x).or
          (((formalsScope (oldInoutSig proc.header.getInoutParams.toList)).find? x).or
            (ts.find? x))) := by
  have hscope : procBodyScopes ts proc = ts.push (formalsScope
      (oldInoutSig proc.header.getInoutParams.toList ++ proc.header.outputs ++
        proc.header.inputs)) := rfl
  rw [hscope, HMaps.find?_push]
  simp only [formalsScope_find?_append]
  rw [Option.or_assoc, Option.or_assoc]

/-- In the scope of the `old` copies of distinctly named formals, a bound name is the `old` copy
    of one of the formals, and its scheme is the trivial scheme over the formal's type. -/
private theorem formalsScope_old_find?_some (G : List (CoreIdent × LMonoTy))
    (hnd : (G.map Prod.fst).Nodup) {x : CoreIdent} {ty : LTy}
    (h : (formalsScope (oldInoutSig G)).find? x = some ty) :
    ∃ g t, (g, t) ∈ G ∧ x = CoreIdent.mkOld g.name ∧ ty = .forAll [] t := by
  by_cases hx : x ∈ (oldInoutSig G).keys
  · rw [ListMap.keys_eq_map_fst] at hx
    obtain ⟨q, hq, hqx⟩ := List.mem_map.1 hx
    obtain ⟨⟨g, t⟩, hgt, rfl⟩ := List.mem_map.1 hq
    have hinj : Function.Injective (fun id : CoreIdent => CoreIdent.mkOld id.name) :=
      fun _ _ hab => CoreIdent.eq_of_mkOld_eq hab
    have hnd' : (oldInoutSig G).keys.Nodup := by
      have hmap : ((G.map Prod.fst).map (fun id : CoreIdent => CoreIdent.mkOld id.name)).Nodup :=
        List.Pairwise.map (fun id : CoreIdent => CoreIdent.mkOld id.name)
          (fun _ _ hab hfab => hab (hinj hfab)) hnd
      rw [ListMap.keys_eq_map_fst]
      simp only [oldInoutSig, List.map_map, Function.comp_def] at hmap ⊢
      exact hmap
    have hxg : CoreIdent.mkOld g.name = x := hqx
    subst hxg
    have hq' : (CoreIdent.mkOld g.name, t) ∈ (oldInoutSig G).toList := hq
    rw [formalsScope_find?_of_mem (oldInoutSig G) hnd' hq'] at h
    exact ⟨g, t, hgt, rfl, (Option.some.inj h).symm⟩
  · rw [formalsScope_find?_of_not_mem (oldInoutSig G) hx] at h
    exact nomatch h

/-- Applying a function to the types of a signature applies it to the bodies of the schemes in
    its scope. -/
private theorem formalsScope_find?_map (sig : @LMonoTySignature Unit) (f : LMonoTy → LMonoTy)
    (x : CoreIdent) :
    (formalsScope (sig.map (fun q => (q.1, f q.2)))).find? x =
      ((formalsScope sig).find? x).map (mapLTyTys f) := by
  unfold formalsScope
  have hlist : ∀ l : List (CoreIdent × LMonoTy),
      (Strata.Util.HMap.ofList ((l.map (fun q => (q.1, f q.2))).map
        (fun q => (q.1, LTy.forAll [] q.2)))).find? x =
      ((Strata.Util.HMap.ofList (l.map (fun q => (q.1, LTy.forAll [] q.2)))).find? x).map
        (mapLTyTys f) := by
    intro l
    have hl : (l.map (fun q => (q.1, f q.2))).map (fun q => (q.1, LTy.forAll [] q.2)) =
        (l.map (fun q => (q.1, LTy.forAll [] q.2))).map (fun p => (p.1, mapLTyTys f p.2)) := by
      simp only [List.map_map, Function.comp_def, mapLTyTys]
    rw [hl]
    exact Strata.Util.HMap.find?_ofList_map_snd _ _ x
  exact hlist sig

/-- The `old` copies of the in-out parameters of an instance of a procedure are those of the
    procedure with the types mapped. -/
private theorem oldInoutSig_map (G : List (CoreIdent × LMonoTy)) (f : LMonoTy → LMonoTy) :
    oldInoutSig (G.map (fun q => (q.1, f q.2))) =
      (oldInoutSig G).map (fun q => (q.1, f q.2)) := by
  simp only [oldInoutSig, List.map_map, Function.comp_def]
  rfl

/-- The scope of the body of an instance of a procedure binds each name at the scheme that the
    scope of the procedure body gives it, with the substitution of the type arguments applied
    to the scheme's body, when the global scopes bind nothing. -/
private theorem procBodyScopes_inst_find? {ts0 : TypeScopes} {proc inst : Procedure}
    {tys : List Expression.Ty} (ht0 : ∀ x, ts0.find? x = none)
    (h : proc.instantiateTypes tys = some inst) :
    ∃ ms, tys.mapM LTy.toMonoType? = some ms ∧ ∀ x,
      (procBodyScopes ts0 inst).find? x =
        ((procBodyScopes ts0 proc).find? x).map (mapLTyTys
          (LMonoTy.subst (Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip ms]))) := by
  obtain ⟨ms, hms, hin, hout, -⟩ := Procedure.instantiateTypes_spec h
  obtain ⟨-, hkout⟩ := Procedure.instantiateTypes_keys h
  refine ⟨ms, hms, fun x => ?_⟩
  have hgio : inst.header.getInoutParams.toList =
      proc.header.getInoutParams.toList.map (fun q => (q.1, LMonoTy.subst
        (Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip ms]) q.2)) := by
    unfold Procedure.Header.getInoutParams Core.getInoutParams
    rw [hkout, hin]
    exact List.filter_map
  rw [procBodyScopes_find?, procBodyScopes_find?, hgio, hin, hout, oldInoutSig_map,
    formalsScope_find?_map, formalsScope_find?_map, formalsScope_find?_map, ht0 x]
  cases (formalsScope proc.header.inputs).find? x <;>
    cases (formalsScope proc.header.outputs).find? x <;>
    cases (formalsScope (oldInoutSig proc.header.getInoutParams.toList)).find? x <;> rfl

/-- Instantiating a procedure at type arguments `tys` instantiates the variable typing of its
    body scope: when the global scopes `ts0` declare nothing, the body scope of the instance
    types each name as the body scope of the procedure does, with the substitution of the type
    arguments applied. -/
theorem procBodyScopes_inst {ts0 : TypeScopes} {proc inst : Procedure}
    {tys : List Expression.Ty} (ht0 : ∀ x, ts0.find? x = none)
    (h : proc.instantiateTypes tys = some inst) :
    ∃ ms, tys.mapM LTy.toMonoType? = some ms ∧
      (procBodyScopes ts0 inst).find? =
        (procBodyScopes ts0 proc).instVarTyping
          (Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip ms]) := by
  obtain ⟨ms, hms, hfind⟩ := procBodyScopes_inst_find? ht0 h
  exact ⟨ms, hms, funext hfind⟩

/-- A name that the procedure body scope binds is an input, an output that is not an input, or
    the `old` copy of an in-out parameter, and its scheme is the trivial scheme over the type of
    that formal. The global scopes bind nothing at the name, and the input names are distinct,
    as are the output names. -/
theorem procBodyScopes_find?_some {ts : TypeScopes} {proc : Procedure} {x : CoreIdent}
    {ty : LTy} (hts : ts.find? x = none) (hin : proc.header.inputs.keys.Nodup)
    (hout : proc.header.outputs.keys.Nodup)
    (h : (procBodyScopes ts proc).find? x = some ty) :
    (∃ t, (x, t) ∈ proc.header.inputs.toList ∧ ty = .forAll [] t) ∨
    (x ∉ proc.header.inputs.keys ∧
      ∃ t, (x, t) ∈ proc.header.outputs.toList ∧ ty = .forAll [] t) ∨
    (x ∉ proc.header.inputs.keys ∧ x ∉ proc.header.outputs.keys ∧
      ∃ g t, (g, t) ∈ proc.header.getInoutParams.toList ∧ x = CoreIdent.mkOld g.name ∧
        ty = .forAll [] t) := by
  rw [procBodyScopes_find?, hts, Option.or_none] at h
  by_cases hI : x ∈ proc.header.inputs.keys
  · have hI' := hI
    rw [ListMap.keys_eq_map_fst] at hI'
    obtain ⟨⟨x1, t⟩, hq, hx1⟩ := List.mem_map.1 hI'
    have hx1' : x1 = x := hx1
    subst hx1'
    rw [formalsScope_find?_of_mem proc.header.inputs hin hq] at h
    exact .inl ⟨t, hq, (Option.some.inj h).symm⟩
  · rw [formalsScope_find?_of_not_mem proc.header.inputs hI, Option.none_or] at h
    by_cases hO : x ∈ proc.header.outputs.keys
    · have hO' := hO
      rw [ListMap.keys_eq_map_fst] at hO'
      obtain ⟨⟨x1, t⟩, hq, hx1⟩ := List.mem_map.1 hO'
      have hx1' : x1 = x := hx1
      subst hx1'
      rw [formalsScope_find?_of_mem proc.header.outputs hout hq] at h
      exact .inr (.inl ⟨hI, t, hq, (Option.some.inj h).symm⟩)
    · rw [formalsScope_find?_of_not_mem proc.header.outputs hO, Option.none_or] at h
      have hinL : (proc.header.inputs.toList.map Prod.fst).Nodup := by
        rw [ListMap.keys_eq_map_fst] at hin
        exact hin
      have hGnd : (proc.header.getInoutParams.toList.map Prod.fst).Nodup := by
        have hsub : proc.header.getInoutParams.toList.Sublist proc.header.inputs.toList :=
          List.filter_sublist
        exact (hsub.map Prod.fst).nodup hinL
      obtain ⟨g, t, hgt, hxg, hty⟩ := formalsScope_old_find?_some _ hGnd h
      exact .inr (.inr ⟨hI, hO, g, t, hgt, hxg, hty⟩)

/-- A name that the procedure body scope does not bind is neither an input, nor an output, nor
    the `old` copy of an in-out parameter. -/
theorem procBodyScopes_find?_none {ts : TypeScopes} {proc : Procedure} {x : CoreIdent}
    (h : (procBodyScopes ts proc).find? x = none) :
    x ∉ proc.header.inputs.keys ∧ x ∉ proc.header.outputs.keys ∧
      ∀ g ∈ proc.header.getInoutParams.keys, x ≠ CoreIdent.mkOld g.name := by
  rw [procBodyScopes_find?] at h
  simp only [Option.or_eq_none_iff] at h
  obtain ⟨hin, hout, hold, -⟩ := h
  refine ⟨fun hx => ?_, fun hx => ?_, fun g hg hxg => ?_⟩
  · obtain ⟨t, ht⟩ := formalsScope_find?_isSome_of_mem_keys _ hx
    rw [ht] at hin
    exact nomatch hin
  · obtain ⟨t, ht⟩ := formalsScope_find?_isSome_of_mem_keys _ hx
    rw [ht] at hout
    exact nomatch hout
  · rw [ListMap.keys_eq_map_fst] at hg
    obtain ⟨⟨g1, t⟩, hq, hg1⟩ := List.mem_map.1 hg
    have hg1' : g1 = g := hg1
    subst hg1'
    have hmem : x ∈ (oldInoutSig proc.header.getInoutParams.toList).keys := by
      rw [ListMap.keys_eq_map_fst, hxg]
      exact List.mem_map.2 ⟨(CoreIdent.mkOld g1.name, t), List.mem_map.2 ⟨(g1, t), hq, rfl⟩, rfl⟩
    obtain ⟨t', ht⟩ := formalsScope_find?_isSome_of_mem_keys _ hmem
    rw [ht] at hold
    exact nomatch hold

/-- Over global scopes that bind nothing, two procedure body scopes declare alike. -/
theorem procBodyScopes_find?_eq {ts ts' : TypeScopes} (hts : ∀ x, ts.find? x = none)
    (hts' : ∀ x, ts'.find? x = none) (q : Procedure) (x : CoreIdent) :
    (procBodyScopes ts q).find? x = (procBodyScopes ts' q).find? x := by
  simp only [procBodyScopes, HMaps.find?_push, hts, hts']

/-- The scopes of a procedure's preconditions declare their variables as the scopes of its body
    do, over global scopes declaring nothing. -/
theorem procBodyScopes_of_procInputScopes {ts : TypeScopes} {p : Procedure}
    (hts : ∀ x, ts.find? x = none) {x : Expression.Ident} {T : Expression.Ty}
    (h : (procInputScopes ts p).find? x = some T) : (procBodyScopes ts p).find? x = some T := by
  rw [procInputScopes, HMaps.find?_push, hts x, Option.or_none] at h
  rw [procBodyScopes_find?, h]
  rfl

/-- A procedure that occurs in a program's declarations is what `Program.Procedure.find?`
    returns for its own name, provided the names the program declares as procedures are
    distinct. -/
theorem find?_of_mem_of_programNamesOfKind_nodup
    (P : Program) (q : Procedure) (mdq : MetaData Expression)
    (hnodup : (programNamesOfKind P .proc).Nodup)
    (hmem : Decl.proc q mdq ∈ P.decls) :
    Program.Procedure.find? P q.header.name = some q := by
  have hfilt : P.decls.filter (fun d => declNameKind d == DeclKind.proc) =
      P.decls.filter (fun d => d.kind == DeclKind.proc) := by
    apply List.filter_congr
    intro d _
    cases d <;> rfl
  have hnodup' : ((P.decls.filter (fun d => d.kind == DeclKind.proc)).flatMap
      Decl.names).Nodup := by
    rw [← hfilt]
    exact hnodup
  exact Program.Procedure.find?_of_mem_of_procNames_nodup P.decls q mdq hnodup' hmem

/-! ### Evaluating well-typed expressions -/

/-- Each free variable of a well-typed expression carries an annotation, and
    the scopes declare it at that annotation. -/
private theorem exprWellTyped_declared {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (he : ExprWellTyped C ts e mty) :
    ∀ x ty, (x, ty) ∈ LExpr.freeVars e →
      ∃ τ, ty = some τ ∧ ts.find? x = some (.forAll [] τ) := by
  intro x ty hx
  have hsome := LExpr.HasTypeA.freeVars_annotated he.1 x ty hx
  obtain ⟨τ, rfl⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨τ, rfl, he.2.2.fvarsDeclared x τ hx⟩

/-- Every free variable of an expression that is well typed in scopes `ts`, with the type
    substitution `S` applied to its annotations, is bound in a store that conforms to `ts` with
    `S` applied. -/
theorem exprWellTyped_varsDefined_inst {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} {f : Expression.Factory} {σ : CoreStore}
    (S : Subst) (he : ExprWellTyped C ts e mty)
    (hs : StoreHasTyping f σ (ts.instVarTyping S)) :
    SemanticStore.varsDefined
      (· ∈ HasFvars.getFvars (P := Expression) (mapExprTys (LMonoTy.subst S) e)) σ := by
  rw [getFvars_mapExprTys]
  intro x hx
  have hmem : x ∈ LExpr.LExpr.getVars e := hx
  rw [Lambda.getVars_eq_freeVars_idents, List.mem_map] at hmem
  obtain ⟨⟨x', ty⟩, hfree, rfl⟩ := hmem
  obtain ⟨τ, -, hτ⟩ := exprWellTyped_declared he x' ty hfree
  obtain ⟨v, hv, -⟩ := hs x' _ (TypeScopes.instVarTyping_of_find? hτ)
  simp only [hv, Option.isSome_some]

/-- An expression that is well typed at `mty` in scopes `ts` has, after a substitution `S` is
    applied to its annotations, the declarative type `S mty` under the variable typing of `ts`
    with `S` applied, provided `S mty` is ground. -/
theorem ExprWellTyped.hasType_inst {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (S : Subst) (he : ExprWellTyped C ts e mty)
    (hground : (LMonoTy.subst S mty).IsGround) :
    Expression.HasType (ts.instVarTyping S) (mapExprTys (LMonoTy.subst S) e)
      (.forAll [] (LMonoTy.subst S mty)) := by
  have hdecl := exprWellTyped_declared he
  have hty0 : LExpr.HasTypeA (T := CoreLParams) []
      (LExpr.applyTypeSubst e S) (LMonoTy.subst S mty) := by
    simpa using Lambda.applyTypeSubst_typeCheck (T := CoreLParams) S he.1
  rw [LExpr.applyTypeSubst_eq_replaceUserProvidedType] at hty0
  have hfv : LExpr.freeVars (mapExprTys (LMonoTy.subst S) e) =
      (LExpr.freeVars e).map (fun p => (p.1, p.2.map (LMonoTy.subst S))) :=
    LExpr.freeVars_replaceUserProvidedType e (LMonoTy.subst S)
  have hvarAnn : ∀ x ty, (x, ty) ∈ LExpr.freeVars (mapExprTys (LMonoTy.subst S) e) →
      ∃ τ, ty = some τ ∧
        (fun x => ((ts.instVarTyping S) x).bind LTy.toMonoType?) x = some τ := by
    intro x ty hx
    rw [hfv, List.mem_map] at hx
    obtain ⟨⟨x0, ty0⟩, hmem, hpair⟩ := hx
    obtain ⟨τ, rfl, hτ⟩ := hdecl x0 ty0 hmem
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    refine ⟨LMonoTy.subst S τ, rfl, ?_⟩
    have hfind : ts.find? x0 = some (.forAll [] τ) := hτ
    simp only [TypeScopes.instVarTyping, hfind, Option.map_some, Option.bind_some,
      Lambda.mapLTyTys, LTy.toMonoType?]
  have hvar : (mapExprTys (LMonoTy.subst S) e).annotateFvars
      (fun x => ((ts.instVarTyping S) x).bind LTy.toMonoType?) =
      mapExprTys (LMonoTy.subst S) e :=
    LExpr.annotateFvars_eq_self _ hvarAnn
  have hdef : ∀ x ∈ LExpr.LExpr.getVars (mapExprTys (LMonoTy.subst S) e),
      ((ts.instVarTyping S) x).isSome = true := by
    intro x hx
    rw [Lambda.getVars_eq_freeVars_idents, List.mem_map] at hx
    obtain ⟨⟨x', ty⟩, hmem, rfl⟩ := hx
    obtain ⟨τ, -, hτ⟩ := hvarAnn x' ty hmem
    cases hinst : (ts.instVarTyping S) x' with
    | none => simp only [hinst, Option.bind_none] at hτ; cases hτ
    | some t => simp only [Option.isSome_some]
  have hty : LExpr.HasTypeA []
      ((mapExprTys (LMonoTy.subst S) e).annotateFvars
        (fun x => ((ts.instVarTyping S) x).bind LTy.toMonoType?)) (LMonoTy.subst S mty) := by
    rw [hvar]
    exact hty0
  exact ⟨LMonoTy.subst S mty, rfl, hground, hdef, hty⟩

/-- An expression that is well typed at `mty`, with a substitution `S` applied to its
    annotations so that `S mty` is ground, evaluates in a store that conforms to the scopes with
    `S` applied. The value has type `S mty`. -/
theorem exprWellTyped_eval_progress_inst {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} {f : Expression.Factory} {σ : CoreStore}
    (S : Subst) (he : ExprWellTyped C ts e mty) (hground : (LMonoTy.subst S mty).IsGround)
    (hs : StoreHasTyping f σ (ts.instVarTyping S)) :
    ∃ v, Expression.eval f σ (mapExprTys (LMonoTy.subst S) e) = some v ∧
      HasVal.valueOfTy f v (.forAll [] (LMonoTy.subst S mty)) :=
  eval_of_hasType f (ts.instVarTyping S) σ _ _ (he.hasType_inst S hground) hs

/-- A free variable without an annotation, declared in `ts` at a monotype, is bound in a store
    that conforms to `ts` with the substitution `S` applied, to a value of the monotype with
    `S` applied; and it evaluates to that value. -/
theorem fvar_evaluable {ts : TypeScopes} {m : ExpressionMetadata} {x : Expression.Ident}
    {mty : LMonoTy} {f : Expression.Factory} {σ : CoreStore} (S : Subst)
    (he : ts.find? x = some (.forAll [] mty)) (hs : StoreHasTyping f σ (ts.instVarTyping S)) :
    SemanticStore.varsDefined
        (· ∈ HasFvars.getFvars (P := Expression)
          (mapExprTys (LMonoTy.subst S) (LExpr.read m x none : Expression.Expr))) σ ∧
      ∃ v, Expression.eval f σ
          (mapExprTys (LMonoTy.subst S) (LExpr.read m x none : Expression.Expr)) = some v ∧
        HasVal.valueOfTy f v (.forAll [] (LMonoTy.subst S mty)) := by
  rw [mapExprTys_fvar_none]
  obtain ⟨v, hv, hvty⟩ := hs x _ (TypeScopes.instVarTyping_of_find? he)
  have hval : HasVal.value f v := LawfulHasVal.valueOfTy_isVal f v _ hvty
  refine ⟨?_, v, Lambda.LExpr.denoteEval_fvar hv hval, hvty⟩
  intro y hy
  have hyx : y = x := by
    have hy' : y ∈ LExpr.LExpr.getVars (LExpr.read m x none : Expression.Expr) := hy
    simpa only [LExpr.LExpr.getVars, LocShape.children_identifier, LocShape.vars_identifier, List.attach_nil, List.flatMap_nil, List.append_nil, List.mem_singleton] using hy'
  subst hyx
  simp only [hv, Option.isSome_some]

/-- A well-typed Boolean condition, with a substitution `S` applied to its annotations,
    evaluates in a store that conforms to the scopes with `S` applied to `true` or to `false`. -/
theorem eval_bool_progress_inst {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {f : Expression.Factory} {σ : CoreStore}
    (S : Subst) (he : ExprWellTyped C ts e .bool)
    (hs : StoreHasTyping f σ (ts.instVarTyping S)) :
    ∃ v, Expression.eval f σ (mapExprTys (LMonoTy.subst S) e) = some v ∧
      (v = HasBool.ttVal f ∨ v = HasBool.ffVal f) := by
  have hb : LMonoTy.subst S LMonoTy.bool = LMonoTy.bool := LMonoTy.subst_bool S
  have hground : (LMonoTy.subst S LMonoTy.bool).IsGround := by
    rw [hb]
    simp only [LMonoTy.IsGround]
    rfl
  obtain ⟨v, hv, hvty⟩ := exprWellTyped_eval_progress_inst S he hground hs
  rw [hb] at hvty
  exact ⟨v, hv, valueOfTy_bool f v hvty⟩

/-! ### The scopes a command list ends in -/

/-- A well-typed command list does not declare a variable already in its starting scopes. -/
theorem CmdExtsWellTyped.cmdsInitTy_none {C : LContext CoreLParams} {P : Program}
    {ts ts' : TypeScopes} {cs : List Command} (h : CmdExtsWellTyped C P ts cs ts')
    {x : Expression.Ident} (hx : (ts.find? x).isSome = true) : cmdsInitTy x cs = none := by
  induction h with
  | nil => rfl
  | cons ts ts1 ts2 c cs hc _ ih =>
    have hx1 : (ts1.find? x).isSome = true := by
      obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hx
      rw [CmdExtWellTyped.scopeExtends hc x ty hty]
      rfl
    cases hc with
    | cmd _ _ hcmd =>
      cases hcmd with
      | init_det y _ _ _ _ _ hnone _ _ _ _ _ =>
        simp only [cmdsInitTy]
        split
        · rename_i hyx
          subst hyx
          rw [hnone] at hx
          cases hx
        · exact ih hx1
      | init_nondet y _ _ _ _ hnone _ _ _ =>
        simp only [cmdsInitTy]
        split
        · rename_i hyx
          subst hyx
          rw [hnone] at hx
          cases hx
        · exact ih hx1
      | set_det | set_nondet | assert | check | assume | cover => exact ih hx1
    | call => exact ih hx1

/-- A well-typed command list ends in scopes that give each variable the type of its declaration
    in the list, and otherwise its type in the starting scopes. -/
theorem CmdExtsWellTyped.find?_eq {C : LContext CoreLParams} {P : Program}
    {ts ts' : TypeScopes} {cs : List Command} (h : CmdExtsWellTyped C P ts cs ts')
    (x : Expression.Ident) : ts'.find? x = (cmdsInitTy x cs).or (ts.find? x) := by
  induction h with
  | nil _ _ hEqv => simp only [cmdsInitTy, Option.none_or]; exact hEqv.find? x
  | cons ts ts1 ts2 c cs hc hcs ih =>
    rw [ih]
    cases hc with
    | cmd _ _ hcmd =>
      cases hcmd with
      | init_det y xty _ mty _ _ hnone _ hxty _ _ hEqv =>
        rw [hEqv.find? x]
        simp only [cmdsInitTy]
        by_cases hyx : y = x
        · subst hyx
          have hsome : (ts1.find? y).isSome = true := by
            rw [hEqv.find? y, HMaps.find?_insert_self]
            rfl
          rw [HMaps.find?_insert_self, hcs.cmdsInitTy_none hsome, hxty]
          simp
        · rw [HMaps.find?_insert_ne ts x y _ (Ne.symm hyx)]
          simp only [hyx, ↓reduceIte]
      | init_nondet y xty mty _ _ hnone hxty _ hEqv =>
        rw [hEqv.find? x]
        simp only [cmdsInitTy]
        by_cases hyx : y = x
        · subst hyx
          have hsome : (ts1.find? y).isSome = true := by
            rw [hEqv.find? y, HMaps.find?_insert_self]
            rfl
          rw [HMaps.find?_insert_self, hcs.cmdsInitTy_none hsome, hxty]
          simp
        · rw [HMaps.find?_insert_ne ts x y _ (Ne.symm hyx)]
          simp only [hyx, ↓reduceIte]
      | set_det | set_nondet | assert | check | assume | cover =>
        rename_i hEqv
        simp only [cmdsInitTy]
        rw [hEqv.find? x]
    | call =>
      rename_i hEqv
      simp only [cmdsInitTy]
      rw [hEqv.find? x]

/-- A typed command list does not declare `x` in a command `c` when `x` is in its starting scopes
    or declared by the commands before `c`. -/
theorem CmdExtsWellTyped.not_redeclared {C : LContext CoreLParams} {P : Program}
    {x : Expression.Ident} {c : Command} {rest : List Command} (hc : x ∈ Command.definedVars c) :
    ∀ (pre : List Command) {tsA tsB : TypeScopes},
      CmdExtsWellTyped C P tsA (pre ++ c :: rest) tsB →
      (tsA.find? x).isSome = true ∨ x ∈ pre.flatMap Command.definedVars → False
  | [], tsA, tsB, h, hx => by
    have hx' : (tsA.find? x).isSome = true := by simpa using hx
    have hnone := h.cmdsInitTy_none hx'
    rw [List.nil_append] at hnone
    have hs := cmdsInitTy_cons_of_mem (cs := rest) hc
    rw [hnone] at hs
    cases hs
  | p :: pre, tsA, tsB, h, hx => by
    cases h with
    | cons _ ts1 _ _ _ hp hrest =>
      refine CmdExtsWellTyped.not_redeclared hc pre hrest ?_
      rcases hx with hA | hpre
      · obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hA
        exact .inl (by rw [CmdExtWellTyped.scopeExtends hp x ty hty]; rfl)
      · rcases List.mem_append.mp (List.flatMap_cons ▸ hpre) with hp' | hpre'
        · have h1 : CmdExtsWellTyped C P tsA [p] ts1 :=
            .cons _ _ _ _ _ hp (.nil _ _ (HMaps.Equiv.refl _))
          rw [h1.find?_eq x]
          have := cmdsInitTy_cons_of_mem (cs := []) hp'
          exact .inl (by
            obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp this
            rw [hty]; rfl)
        · exact .inr hpre'

/-- Every command of a typed command list is typed, from some scopes to some scopes. -/
theorem CmdExtsWellTyped.mem_typed {C : LContext CoreLParams} {P : Program}
    {ts ts' : TypeScopes} {cs : List Command} (h : CmdExtsWellTyped C P ts cs ts') :
    ∀ c ∈ cs, ∃ ta tb, CmdExtWellTyped C P ta c tb := by
  induction h with
  | nil => intro c hc; cases hc
  | cons _ _ _ c cs hc _ ih =>
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | h
    · exact ⟨_, _, hc⟩
    · exact ih c' h

/-- Every block of a typed control-flow graph, in `R` or not, has its commands typed from some
    scopes and its guard a boolean in the scopes they end in. -/
theorem CFGWellTypedWith.block_typed {P : Program} {C : LContext CoreLParams}
    {ts : TypeScopes} {g : DetCFG} {R : String → Prop} {Γ : String → TypeScopes}
    (h : CFGWellTypedWith P C ts g R Γ) {t : String}
    {b : Imperative.BasicBlock String Command Expression} (hb : g.blocks.lookup t = some b) :
    ∃ ta tb, CmdExtsWellTyped C P ta b.cmds tb ∧
      ∀ p lt lf md, b.transfer = .condGoto p lt lf md → ExprWellTyped C tb p .bool := by
  by_cases ht : R t
  · obtain ⟨tb, hcs, htr⟩ := h.blocksTyped t b ht hb
    refine ⟨_, tb, hcs, fun p lt lf md hbt => ?_⟩
    rw [hbt] at htr
    cases htr with
    | condGoto _ _ _ _ hp => exact hp
  · obtain ⟨tb, hcs, hg⟩ := h.othersTyped t b ht hb
    exact ⟨_, tb, hcs, hg⟩

/-! ### The variables of a typed control-flow graph -/

/-- Every free variable of a well-typed expression is in scope. -/
private theorem ExprWellTyped.getFvars_inScope {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (he : ExprWellTyped C ts e mty) :
    ∀ x ∈ HasFvars.getFvars (P := Expression) e, (ts.find? x).isSome = true := by
  intro x hx
  have hmem : x ∈ LExpr.LExpr.getVars e := hx
  rw [Lambda.getVars_eq_freeVars_idents, List.mem_map] at hmem
  obtain ⟨⟨x', ty⟩, hfree, rfl⟩ := hmem
  have hsome := LExpr.HasTypeA.freeVars_annotated he.1 x' ty hfree
  obtain ⟨τ, rfl⟩ := Option.isSome_iff_exists.mp hsome
  rw [he.2.2.fvarsDeclared x' τ hfree]
  rfl

/-! ### What a typed contract reads -/

/-- **A well-typed procedure with its body dropped is well formed** (`WF.WFProcedureProp`),
    over global scopes that bind no variable: its preconditions read only inputs, and its
    postconditions only formals and `old` copies of in-out formals, as they are typed in the
    scopes of these names. -/
theorem ProcWellTyped.wf_withAbstractBody {P P' : Program} {C : LContext CoreLParams}
    {ts : TypeScopes} {proc : Procedure} (h : ProcWellTyped P C ts proc)
    (hts : ∀ x, ts.find? x = none) : WF.WFProcedureProp P' { proc with body := .abstract } := by
  have hval : ∀ (l : ListMap CoreLabel Procedure.Check) c, c ∈ l.toList → c.2 ∈ l.values :=
    fun l c hc => by rw [ListMap.values_eq_map_snd]; exact List.mem_map_of_mem hc
  have hpre : ∀ c ∈ proc.spec.preconditions.toList,
      ∀ x ∈ HasFvars.getFvars (P := Expression) c.2.expr, x ∈ proc.header.inputs.keys := by
    intro c hc x hx
    have hsome := ExprWellTyped.getFvars_inScope
      (h.preconditionsTyped c.2 (hval _ c hc)) x hx
    simp only [procInputScopes, HMaps.find?_push, hts, Option.or_none] at hsome
    refine Classical.byContradiction fun hni => ?_
    rw [formalsScope_find?_of_not_mem _ hni] at hsome
    exact Bool.false_ne_true hsome
  have hpost : ∀ c ∈ proc.spec.postconditions.toList,
      ∀ x ∈ HasFvars.getFvars (P := Expression) c.2.expr,
        x ∈ proc.header.inputs.keys ++ proc.header.outputs.keys ∨
          ∃ g ∈ proc.header.getInoutParams.keys, x = CoreIdent.mkOld g.name := by
    intro c hc x hx
    obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.1 (ExprWellTyped.getFvars_inScope
      (h.postconditionsTyped c.2 (hval _ c hc)) x hx)
    rcases procBodyScopes_find?_some (hts x) h.inputsNodup h.outputsNodup hty with
      ⟨t, hm, -⟩ | ⟨-, t, hm, -⟩ | ⟨-, -, g, t, hm, rfl, -⟩
    · exact .inl (List.mem_append_left _ (ListMap.mem_keys_of_mem_toList hm))
    · exact .inl (List.mem_append_right _ (ListMap.mem_keys_of_mem_toList hm))
    · exact .inr ⟨g, ListMap.mem_keys_of_mem_toList hm, rfl⟩
  refine
    { wfstmts := fun _ _ h' => nomatch h'
      wfloclnd := fun _ _ h' => nomatch h'
      inputsNodup := h.inputsNodup
      outputsNodup := h.outputsNodup
      oldNamesFresh := h.oldNamesFresh
      wfspec := ⟨List.Forall_mem_iff.2 fun c hc => ?_, List.Forall_mem_iff.2 fun c hc => ?_⟩
      bodyExitsCovered := fun _ _ h' => nomatch h'
      wfcfg := fun _ _ h' => nomatch h'
      writesAllowed := fun _ h' => absurd h' List.not_mem_nil }
  · exact { fvarsFormals := fun x hx => List.mem_append_left _ (hpre c hc x hx) }
  · exact { fvarsFormalsOrOld := hpost c hc }

/-- A well-typed command reads and writes only variables in scope and declares only variables out
    of scope; its end scopes hold exactly the variables of its start scopes and those it
    declares. -/
theorem CmdExtWellTyped.vars {C : LContext CoreLParams} {P : Program} {ts ts' : TypeScopes}
    {c : Command} (h : CmdExtWellTyped C P ts c ts') :
    (∀ x ∈ HasVarsImp.readVars (P := Expression) c ++ HasVarsImp.modifiedVars (P := Expression) c,
      (ts.find? x).isSome = true) ∧
    (∀ x ∈ HasVarsImp.definedVars (P := Expression) c false, ts.find? x = none) ∧
    (∀ x, (ts'.find? x).isSome = true ↔
      (ts.find? x).isSome = true ∨ x ∈ HasVarsImp.definedVars (P := Expression) c false) := by
  cases h with
  | cmd c _ hc =>
    cases hc with
    | init_det x _ e mty md _ hnone _ _ _ he hEqv =>
      refine ⟨fun y hy => ?_, fun y hy => ?_, fun y => ?_⟩
      · simp only [HasVarsImp.readVars, HasVarsImp.modifiedVars, CmdExt.readVars,
          CmdExt.modifiedVars, Cmd.getVars, Cmd.modifiedVars, ExprOrNondet.getVars,
          List.append_nil] at hy
        exact he.getFvars_inScope y hy
      · simp only [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars,
          List.mem_singleton] at hy
        subst hy
        exact hnone
      · simp only [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars,
          List.mem_singleton]
        rw [hEqv.find? y]
        by_cases hyx : y = x
        · subst hyx
          simp [Strata.Util.HMaps.find?_insert_self]
        · rw [Strata.Util.HMaps.find?_insert_ne _ _ _ _ hyx]
          simp [hyx]
    | init_nondet x _ mty md _ hnone _ _ hEqv =>
      refine ⟨fun y hy => ?_, fun y hy => ?_, fun y => ?_⟩
      · simp [HasVarsImp.readVars, HasVarsImp.modifiedVars, CmdExt.readVars,
          CmdExt.modifiedVars, Cmd.getVars, Cmd.modifiedVars, ExprOrNondet.getVars] at hy
      · simp only [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars,
          List.mem_singleton] at hy
        subst hy
        exact hnone
      · simp only [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars,
          List.mem_singleton]
        rw [hEqv.find? y]
        by_cases hyx : y = x
        · subst hyx
          simp [Strata.Util.HMaps.find?_insert_self]
        · rw [Strata.Util.HMaps.find?_insert_ne _ _ _ _ hyx]
          simp [hyx]
    | set_det x mty e md _ hx he hEqv =>
      refine ⟨fun y hy => ?_, fun y hy => ?_, fun y => ?_⟩
      · simp only [HasVarsImp.readVars, HasVarsImp.modifiedVars, CmdExt.readVars,
          CmdExt.modifiedVars, Cmd.getVars, Cmd.modifiedVars, ExprOrNondet.getVars,
          List.mem_append, Expression.locVars_eq, List.not_mem_nil,
          false_or, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact he.getFvars_inScope y hy
        · rw [hx]; rfl
      · simp [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars] at hy
      · simp [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars, hEqv.find? y]
    | set_nondet x mty md _ hx hEqv =>
      refine ⟨fun y hy => ?_, fun y hy => ?_, fun y => ?_⟩
      · simp only [HasVarsImp.readVars, HasVarsImp.modifiedVars, CmdExt.readVars,
          CmdExt.modifiedVars, Cmd.getVars, Cmd.modifiedVars, ExprOrNondet.getVars,
          List.nil_append, Expression.locVars_eq, List.mem_singleton] at hy
        subst hy
        rw [hx]; rfl
      · simp [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars] at hy
      · simp [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars, hEqv.find? y]
    | assert l e md _ he hEqv =>
      refine ⟨fun y hy => ?_, fun y hy => ?_, fun y => ?_⟩
      · simp only [HasVarsImp.readVars, HasVarsImp.modifiedVars, CmdExt.readVars,
          CmdExt.modifiedVars, Cmd.getVars, Cmd.modifiedVars, List.append_nil] at hy
        exact he.getFvars_inScope y hy
      · simp [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars] at hy
      · simp [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars, hEqv.find? y]
    | check l e md _ he hEqv =>
      refine ⟨fun y hy => ?_, fun y hy => ?_, fun y => ?_⟩
      · simp only [HasVarsImp.readVars, HasVarsImp.modifiedVars, CmdExt.readVars,
          CmdExt.modifiedVars, Cmd.getVars, Cmd.modifiedVars, List.append_nil] at hy
        exact he.getFvars_inScope y hy
      · simp [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars] at hy
      · simp [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars, hEqv.find? y]
    | assume l e md _ he hEqv =>
      refine ⟨fun y hy => ?_, fun y hy => ?_, fun y => ?_⟩
      · simp only [HasVarsImp.readVars, HasVarsImp.modifiedVars, CmdExt.readVars,
          CmdExt.modifiedVars, Cmd.getVars, Cmd.modifiedVars, List.append_nil] at hy
        exact he.getFvars_inScope y hy
      · simp [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars] at hy
      · simp [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars, hEqv.find? y]
    | cover l e md _ he hEqv =>
      refine ⟨fun y hy => ?_, fun y hy => ?_, fun y => ?_⟩
      · simp only [HasVarsImp.readVars, HasVarsImp.modifiedVars, CmdExt.readVars,
          CmdExt.modifiedVars, Cmd.getVars, Cmd.modifiedVars, List.append_nil] at hy
        exact he.getFvars_inScope y hy
      · simp [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars] at hy
      · simp [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars, hEqv.find? y]
  | call pname tyArgs callArgs proc md σ _ hfind hwf hlhs hins _ _ _ hEqv =>
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun y => ?_⟩
    · simp only [HasVarsImp.readVars, HasVarsImp.modifiedVars, CmdExt.readVars,
        CmdExt.modifiedVars, List.mem_append, List.mem_flatMap] at hy
      rcases hy with ⟨e, he, hye⟩ | hy
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        have hcount := (hwf.argsMatch hfind).inputCount
        have hj : i < proc.header.inputs.values.length := by
          rw [ListMap.values_length, ← hcount]
          exact hi
        have hin := hins i hi hj
        split at hin
        · rename_i m z heq
          rw [heq] at hye
          simp only [HasFvars.getFvars, LExpr.LExpr.getVars, LocShape.children_identifier, LocShape.vars_identifier, List.attach_nil, List.flatMap_nil, List.append_nil, List.mem_singleton] at hye
          subst hye
          rw [hin]; rfl
        · exact hin.getFvars_inScope y hye
      · exact hlhs y hy
    · simp [HasVarsImp.definedVars, CmdExt.definedVars] at hy
    · simp [HasVarsImp.definedVars, CmdExt.definedVars, hEqv.find? y]

/-- A well-typed command list reads and writes only variables in scope or declared by the list,
    and declares only variables out of scope; its end scopes hold exactly the variables of its
    start scopes and those it declares. -/
theorem CmdExtsWellTyped.vars {C : LContext CoreLParams} {P : Program} :
    ∀ {ts ts' : TypeScopes} {cs : List Command}, CmdExtsWellTyped C P ts cs ts' →
      (∀ c ∈ cs, ∀ x ∈ HasVarsImp.readVars (P := Expression) c ++
          HasVarsImp.modifiedVars (P := Expression) c,
        (ts.find? x).isSome = true ∨
          x ∈ cs.flatMap fun c => HasVarsImp.definedVars (P := Expression) c false) ∧
      (∀ x ∈ cs.flatMap (fun c => HasVarsImp.definedVars (P := Expression) c false),
        ts.find? x = none) ∧
      (∀ x, (ts'.find? x).isSome = true ↔ (ts.find? x).isSome = true ∨
        x ∈ cs.flatMap fun c => HasVarsImp.definedVars (P := Expression) c false)
  | _, _, _, .nil _ _ hEqv =>
    ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
      fun x => by simp [hEqv.find? x]⟩
  | ts, _, _, .cons _ _ _ c cs hc hcs => by
    obtain ⟨c1, c2, c3⟩ := hc.vars
    obtain ⟨r1, r2, r3⟩ := CmdExtsWellTyped.vars hcs
    refine ⟨fun c' hc' x hx => ?_, fun x hx => ?_, fun x => ?_⟩
    · rcases List.mem_cons.mp hc' with rfl | hc'
      · exact .inl (c1 x hx)
      · rcases r1 c' hc' x hx with h1 | h1
        · rcases (c3 x).mp h1 with h2 | h2
          · exact .inl h2
          · exact .inr (List.mem_append_left _ h2)
        · exact .inr (List.mem_append_right _ h1)
    · rcases List.mem_append.mp hx with hx | hx
      · exact c2 x hx
      · have h1 := r2 x hx
        cases hts : ts.find? x with
        | none => rfl
        | some ty =>
          have : (ts.find? x).isSome = true := by rw [hts]; rfl
          have h2 := (c3 x).mpr (.inl this)
          rw [h1] at h2
          cases h2
    · rw [r3 x, c3 x]
      simp only [List.flatMap_cons, List.mem_append, or_assoc]

/-- A labeled block of a graph with distinct labels is the block its label looks up. -/
private theorem lookup_of_mem {g : DetCFG} (hnd : (g.blocks.map (·.1)).Nodup)
    {lb : String × BasicBlock String Command Expression} (hlb : lb ∈ g.blocks) :
    g.blocks.lookup lb.1 = some lb.2 :=
  List.lookup_of_mem_nodup _ hnd _ _ hlb

/-- **The variables of a typed graph are in scope.** Every variable that a graph typed by
    `CFGWellTypedWith` reads (in a command, guard or loop invariant) or writes, and that no block
    declares, is a body variable; no variable a block declares is one. -/
theorem CFGWellTypedWith.vars_in_scope {P : Program} {C : LContext CoreLParams}
    {ts : TypeScopes} {g : DetCFG} {R : String → Prop} {Γ : String → TypeScopes}
    (h : CFGWellTypedWith P C ts g R Γ) :
    (∀ x ∈ HasVarsImp.modifiedVars (P := Expression) g ++
        HasVarsImp.definedVars (P := Expression) g false ++
        HasVarsImp.readVars (P := Expression) g,
      x ∉ HasVarsImp.definedVars (P := Expression) g false → (ts.find? x).isSome = true) ∧
    (∀ x ∈ HasVarsImp.definedVars (P := Expression) g false, ts.find? x = none) := by
  classical
  -- The locals of one block are locals of the graph.
  have hdefs : ∀ lb ∈ g.blocks, ∀ x ∈ lb.2.cmds.flatMap
      (fun c => HasVarsImp.definedVars (P := Expression) c false),
      x ∈ HasVarsImp.definedVars (P := Expression) g false := by
    intro lb hlb x hx
    simp only [HasVarsImp.definedVars, List.mem_flatMap] at hx ⊢
    obtain ⟨c, hc, hxc⟩ := hx
    exact ⟨lb, hlb, c, hc, hxc⟩
  -- A variable in the start scopes of a block, other than a local of the graph, is a body
  -- variable.
  have hstart : ∀ lb ∈ g.blocks, ∀ x,
      x ∉ HasVarsImp.definedVars (P := Expression) g false →
      ((R lb.1 → ((Γ lb.1).find? x).isSome = true) ∧ (¬ R lb.1 → (ts.find? x).isSome = true)) →
      (ts.find? x).isSome = true := by
    intro lb _ x hx ⟨hR, hnR⟩
    by_cases hr : R lb.1
    · obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp (hR hr)
      rcases h.scopesBounded lb.1 hr x ty hty with hb | hb
      · rw [hb]; rfl
      · exact absurd hb hx
    · exact hnR hr
  -- Each block's commands, with the scopes they start and end in.
  have hblk : ∀ lb ∈ g.blocks, ∃ s0 s1 : TypeScopes,
      CmdExtsWellTyped C P s0 lb.2.cmds s1 ∧
      (R lb.1 → s0 = Γ lb.1) ∧ (¬ R lb.1 → s0 = ts) ∧
      ∀ p lt lf md, lb.2.transfer = .condGoto p lt lf md → ExprWellTyped C s1 p .bool := by
    intro lb hlb
    have hlk := lookup_of_mem h.labelsNodup hlb
    by_cases hr : R lb.1
    · obtain ⟨s1, hcs, htr⟩ := h.blocksTyped lb.1 lb.2 hr hlk
      refine ⟨Γ lb.1, s1, hcs, fun _ => rfl, fun hn => absurd hr hn, ?_⟩
      intro p lt lf md htr'
      rw [htr'] at htr
      cases htr with
      | condGoto _ _ _ _ hp _ _ _ _ => exact hp
    · obtain ⟨s1, hcs, hg⟩ := h.othersTyped lb.1 lb.2 hr hlk
      exact ⟨ts, s1, hcs, fun hr' => absurd hr' hr, fun _ => rfl, hg⟩
  -- A variable in a block's start scopes, other than a local of the graph, is a body variable.
  have hfromStart : ∀ lb ∈ g.blocks, ∀ s0 : TypeScopes, (R lb.1 → s0 = Γ lb.1) →
      (¬ R lb.1 → s0 = ts) → ∀ x, (s0.find? x).isSome = true →
      x ∉ HasVarsImp.definedVars (P := Expression) g false → (ts.find? x).isSome = true := by
    intro lb hlb s0 hR hnR x hx hnd
    refine hstart lb hlb x hnd ⟨fun hr => ?_, fun hr => ?_⟩
    · rw [← hR hr]; exact hx
    · rw [← hnR hr]; exact hx
  refine ⟨fun x hx hnd => ?_, fun x hx => ?_⟩
  · simp only [HasVarsImp.modifiedVars, HasVarsImp.definedVars, HasVarsImp.readVars,
      List.mem_append, List.mem_flatMap] at hx
    rcases hx with (⟨lb, hlb, c, hc, hxc⟩ | hdef) | ⟨lb, hlb, hread⟩
    · -- A variable a command writes.
      obtain ⟨s0, s1, hcs, hR, hnR, -⟩ := hblk lb hlb
      rcases (hcs.vars).1 c hc x (List.mem_append_right _ hxc) with h0 | h0
      · exact hfromStart lb hlb s0 hR hnR x h0 hnd
      · exact absurd (hdefs lb hlb x h0) hnd
    · exact absurd (by simpa only [HasVarsImp.definedVars, List.mem_flatMap] using hdef) hnd
    · obtain ⟨s0, s1, hcs, hR, hnR, hguard⟩ := hblk lb hlb
      obtain ⟨v1, -, v3⟩ := hcs.vars
      -- A variable in the scopes the block's commands end in.
      have hend : ∀ x, (s1.find? x).isSome = true →
          x ∉ HasVarsImp.definedVars (P := Expression) g false → (ts.find? x).isSome = true := by
        intro y hy hyn
        rcases (v3 y).mp hy with h0 | h0
        · exact hfromStart lb hlb s0 hR hnR y h0 hyn
        · exact absurd (hdefs lb hlb y h0) hyn
      rcases hread with (⟨c, hc, hxc⟩ | hguardx) | hinvx
      · -- A variable a command reads.
        rcases v1 c hc x (List.mem_append_left _ hxc) with h0 | h0
        · exact hfromStart lb hlb s0 hR hnR x h0 hnd
        · exact absurd (hdefs lb hlb x h0) hnd
      · -- A variable the guard reads.
        cases htr : lb.2.transfer with
        | finish md => rw [htr] at hguardx; simp at hguardx
        | nondetGoto lt lf md => rw [htr] at hguardx; simp at hguardx
        | condGoto p lt lf md =>
          rw [htr] at hguardx
          exact hend x ((hguard p lt lf md htr).getFvars_inScope x hguardx) hnd
      · -- A variable a loop invariant reads.
        obtain ⟨v, hv, hxv⟩ := hinvx
        cases v with
        | expr e =>
          have hlk := lookup_of_mem h.labelsNodup hlb
          obtain ⟨hinR, hinN⟩ := h.invariantsTyped lb.1 lb.2 hlk e hv
          refine hstart lb hlb x hnd ⟨fun hr => ?_, fun hr => ?_⟩
          · exact (hinR hr).getFvars_inScope x hxv
          · exact (hinN hr).getFvars_inScope x hxv
        | _ => simp at hxv
  · -- A local of the graph is not a body variable.
    simp only [HasVarsImp.definedVars, List.mem_flatMap] at hx
    obtain ⟨lb, hlb, c, hc, hxc⟩ := hx
    obtain ⟨s0, s1, hcs, hR, hnR, -⟩ := hblk lb hlb
    have hnone := (hcs.vars).2.1 x (List.mem_flatMap.mpr ⟨c, hc, hxc⟩)
    by_cases hr : R lb.1
    · cases hts : ts.find? x with
      | none => rfl
      | some ty =>
        have := h.scopesKeepBody lb.1 hr x ty hts
        rw [← hR hr, hnone] at this
        cases this
    · rw [← hnR hr]; exact hnone

/-- The `readWritesDefined` field of `CFGInitEnvWF` for a typed graph: every variable it reads or
    writes, other than its own locals, is bound by a store that binds the body variables. -/
theorem CFGWellTypedWith.readWritesDefined {P : Program} {C : LContext CoreLParams}
    {ts : TypeScopes} {g : DetCFG} {R : String → Prop} {Γ : String → TypeScopes}
    (h : CFGWellTypedWith P C ts g R Γ) {σ : Expression.Ident → Option Expression.Val}
    (hbound : ∀ x, (ts.find? x).isSome = true → (σ x).isSome = true) :
    ∀ x ∈ HasVarsImp.modifiedVars (P := Expression) g ++
        HasVarsImp.definedVars (P := Expression) g false ++
        HasVarsImp.readVars (P := Expression) g,
      x ∉ HasVarsImp.definedVars (P := Expression) g false → (σ x).isSome = true :=
  fun x hx hnd => hbound x (h.vars_in_scope.1 x hx hnd)

/-- The `defsUndefined` field of `CFGInitEnvWF` for a typed graph: no local it declares is bound
    by a store that binds only body variables (`StoreFresh`). -/
theorem CFGWellTypedWith.defsUndefined {P : Program} {C : LContext CoreLParams}
    {ts : TypeScopes} {g : DetCFG} {R : String → Prop} {Γ : String → TypeScopes}
    (h : CFGWellTypedWith P C ts g R Γ) {σ : Expression.Ident → Option Expression.Val}
    (hfresh : StoreFresh σ ts.find?) :
    ∀ x ∈ HasVarsImp.definedVars (P := Expression) g false, (σ x).isNone = true := by
  intro x hx
  rw [hfresh x (h.vars_in_scope.2 x hx)]
  rfl

/-- Every variable a well-typed command list declares is declared at a monotype. -/
theorem CmdExtsWellTyped.initTypes_mono {C : LContext CoreLParams} {P : Program}
    {ts ts' : TypeScopes} {cs : List Command} (h : CmdExtsWellTyped C P ts cs ts') :
    ∀ c ∈ cs, ∀ ty ∈ HasInitTypesImp.initTypes (P := Expression) c, ty.isMonoType = true := by
  induction h with
  | nil => intro c hc; cases hc
  | cons _ _ _ c cs hc _ ih =>
    intro c' hc' ty hty
    rcases List.mem_cons.1 hc' with rfl | hc'
    · cases hc with
      | cmd _ _ hcmd => exact CmdWellTyped.initTypes_mono hcmd ty hty
      | call => simp [HasInitTypesImp.initTypes, CmdExt.initTypes] at hty
    · exact ih c' hc' ty hty

/-- Every variable a graph typed by `CFGWellTypedWith` declares, in any block, is declared at a
    monotype. -/
theorem CFGWellTypedWith.initTypes_mono {P : Program} {C : LContext CoreLParams}
    {ts : TypeScopes} {g : DetCFG} {R : String → Prop} {Γ : String → TypeScopes}
    (h : CFGWellTypedWith P C ts g R Γ) :
    ∀ ty ∈ DetCFG.initTypes g, ty.isMonoType = true := by
  intro ty hty
  simp only [DetCFG.initTypes, List.mem_flatMap] at hty
  obtain ⟨lb, hlb, c, hc, hty⟩ := hty
  have hlk := lookup_of_mem h.labelsNodup hlb
  by_cases hr : R lb.1
  · obtain ⟨_, hcs, -⟩ := h.blocksTyped lb.1 lb.2 hr hlk
    exact hcs.initTypes_mono c hc ty hty
  · obtain ⟨_, hcs, -⟩ := h.othersTyped lb.1 lb.2 hr hlk
    exact hcs.initTypes_mono c hc ty hty

/-! ### Well-typed bodies are well formed to run

`StatementsWellTyped.entry_wf`: a statement list typed from scopes `ts`, with its annotations
mapped, is def-use well formed from the variables of `ts`, has annotations agreeing with the
types of `ts`, defines only variables outside `ts`, and has integer loop measures.  These are
the conditions of the gate (`Core.Logic.BlockInitEnvWF`) that the typing relation gives about
a body run from a store binding exactly the variables of `ts`. -/

/-- A well-typed procedure declares variables in its body only at monotypes
    (`initTypesMono`), whatever its body kind. -/
theorem ProcWellTyped.initTypesMono {P : Program} {C : LContext CoreLParams} {ts : TypeScopes}
    {proc : Procedure} (h : ProcWellTyped P C ts proc) : proc.initTypesMono = true := by
  have hbody : ProcBodyWellTyped P C (procBodyScopes ts proc) proc.body := h.bodyTyped
  simp only [Procedure.initTypesMono]
  generalize proc.body = b at hbody
  cases hbody with
  | structured _ _ _ hstmts =>
    simp only [List.all_eq_true]
    exact StatementsWellTyped.initTypes_mono hstmts
  | cfg _ _ _ _ hw =>
    simp only [List.all_eq_true]
    exact CFGWellTypedWith.initTypes_mono hw
  | abstract => rfl

/-- The free variables of a well-typed expression, with its annotations mapped by `f`, are
    declared in its scopes. -/
private theorem ExprWellTyped.fvars_declared {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (he : ExprWellTyped C ts e mty)
    (f : LMonoTy → LMonoTy) :
    ∀ x ∈ HasFvars.getFvars (P := Expression) (mapExprTys f e), (ts.find? x).isSome := by
  rw [getFvars_mapExprTys]
  intro x hx
  have hmem : x ∈ LExpr.LExpr.getVars e := hx
  rw [Lambda.getVars_eq_freeVars_idents, List.mem_map] at hmem
  obtain ⟨⟨x', ty⟩, hfree, rfl⟩ := hmem
  obtain ⟨τ, -, hτ⟩ := exprWellTyped_declared he x' ty hfree
  simp only [hτ, Option.isSome_some]

/-- The operators of a well-typed expression, with its annotations mapped by `f`, name
    functions of its context. -/
private theorem ExprWellTyped.ops_known {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (he : ExprWellTyped C ts e mty)
    (f : LMonoTy → LMonoTy) :
    ∀ o ∈ HasOps.getOps (P := Expression) (mapExprTys f e), (C.functions[o.name]?).isSome := by
  intro o ho
  have ho' : o ∈ LExpr.getOps (mapExprTys f e) := ho
  rw [mapExprTys, LExpr.getOps_replaceUserProvidedType] at ho'
  exact he.2.2.opsKnown o ho'

/-- The annotations of a well-typed expression, mapped by `f`, agree with a typing that gives
    each variable of the scopes its type mapped by `f`. -/
private theorem ExprWellTyped.annotates_map {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (he : ExprWellTyped C ts e mty)
    (f : LMonoTy → LMonoTy) {Γ : VarTyping Expression}
    (hΓ : ∀ x ty, ts.find? x = some ty → Γ x = some (mapLTyTys f ty)) :
    Γ.annotates (HasFvars.getTypedFvars (P := Expression) (mapExprTys f e)) := by
  intro x ty hx
  simp only [HasFvars.getTypedFvars, Expression.typedFvars, List.mem_filterMap] at hx
  obtain ⟨⟨y, a?⟩, hy, hya⟩ := hx
  have hfv : LExpr.freeVars (mapExprTys f e) =
      (LExpr.freeVars e).map (fun p => (p.1, p.2.map f)) :=
    LExpr.freeVars_replaceUserProvidedType e f
  rw [hfv, List.mem_map] at hy
  obtain ⟨⟨y0, b?⟩, hy0, hpair⟩ := hy
  simp only [Prod.mk.injEq] at hpair
  obtain ⟨rfl, rfl⟩ := hpair
  cases b? with
  | none => simp at hya
  | some b =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hya
    obtain ⟨rfl, rfl⟩ := hya
    simpa only [mapLTyTys] using hΓ _ _ (he.2.2.fvarsDeclared _ _ hy0)

/-- A variable bound in scopes with a fresh variable inserted is the inserted one or bound in the
    scopes. -/
private theorem find?_insert_isSome {ts : TypeScopes} {x y : Expression.Ident} {ty : LTy} :
    ((ts.insert x ty).find? y).isSome = ((ts.find? y).isSome || decide (y ∈ [x])) := by
  by_cases hyx : y = x
  · subst hyx
    simp only [HMaps.find?_insert_self, Option.isSome_some, List.mem_singleton, decide_true,
      Bool.or_true]
  · simp only [HMaps.find?_insert_ne _ _ _ _ hyx, List.mem_singleton, hyx, decide_false,
      Bool.or_false]

/-- **A typed base command is well formed to run.**  A base command typed from scopes `ts`, with
    its annotations mapped by `f`, reads and writes only variables of `ts` (`D` tells them) and
    declares one outside `ts`, uses only functions of its context (which `df` declares), has
    annotations agreeing with a typing `Γ` that gives each variable of `ts` its type mapped by
    `f`; the scopes it ends in bind the variables of `ts` and those it defines, at the types
    `Γ` extended by its definitions gives. -/
private theorem CmdWellTyped.entry_wf {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {c : Cmd Expression} (h : CmdWellTyped C ts c ts') (f : LMonoTy → LMonoTy)
    {D df : Expression.Ident → Bool} {Γ : VarTyping Expression}
    (hD : ∀ x, D x = (ts.find? x).isSome)
    (hdf : ∀ o : Expression.Ident, (C.functions[o.name]?).isSome → df o = Bool.true)
    (hΓ : ∀ x ty, ts.find? x = some ty → Γ x = some (mapLTyTys f ty)) :
    Stmt.defUseWellFormed D df (mapStmtTys f (.cmd (.cmd c))) = Bool.true ∧
      Stmt.fvarTypesWellAnnotated Γ (mapStmtTys f (.cmd (.cmd c))) ∧
      (∀ x ∈ Stmt.definedVars (.cmd (.cmd c) : Statement) false, ts.find? x = none) ∧
      (∀ x, (ts'.find? x).isSome = ((ts.find? x).isSome ||
        decide (x ∈ Stmt.definedVars (mapStmtTys f (.cmd (.cmd c))) Bool.true))) ∧
      (∀ x ty, ts'.find? x = some ty →
        Γ.extend (Stmt.typedDefinedVars (mapStmtTys f (.cmd (.cmd c)))) x =
          some (mapLTyTys f ty)) := by
  have hrd : ∀ {e : Expression.Expr} {τ}, ExprWellTyped C ts e τ →
      (HasFvars.getFvars (P := Expression) (mapExprTys f e)).all D = Bool.true := fun he =>
    List.all_eq_true.2 fun x hx => (hD x).trans (he.fvars_declared f x hx)
  have hop : ∀ {e : Expression.Expr} {τ}, ExprWellTyped C ts e τ →
      (HasOps.getOps (P := Expression) (mapExprTys f e)).all df = Bool.true := fun he =>
    List.all_eq_true.2 fun o ho => hdf o (he.ops_known f o ho)
  have heqv : ∀ {a b : TypeScopes}, HMaps.Equiv a b → ∀ x, a.find? x = b.find? x :=
    fun heq x => HMaps.Equiv.find? heq x
  have hins : ∀ {x : Expression.Ident} {mty : LMonoTy}, ts.find? x = none →
      HMaps.Equiv ts' (ts.insert x (.forAll [] mty)) →
      (∀ y, (ts'.find? y).isSome = ((ts.find? y).isSome || decide (y ∈ [x]))) ∧
      (∀ y ty, ts'.find? y = some ty →
        Γ.extend [(x, mapLTyTys f (.forAll [] mty))] y = some (mapLTyTys f ty)) := by
    intro x mty _ heq
    refine ⟨fun y => (congrArg Option.isSome (heqv heq y)).trans find?_insert_isSome,
      fun y ty hy => ?_⟩
    rw [heqv heq y] at hy
    rw [VarTyping.extend_singleton]
    by_cases hyx : y = x
    · subst hyx
      rw [HMaps.find?_insert_self] at hy
      cases hy
      simp only [ite_true]
    · rw [HMaps.find?_insert_ne _ _ _ _ hyx] at hy
      simp only [hyx, ite_false]
      exact hΓ y ty hy
  have hsame : ∀ {ts''}, HMaps.Equiv ts'' ts →
      (∀ y, (ts''.find? y).isSome = ((ts.find? y).isSome || decide (y ∈ ([] : List _)))) ∧
      (∀ y ty, ts''.find? y = some ty → Γ.extend [] y = some (mapLTyTys f ty)) :=
    fun heq => ⟨fun y => by simp only [heqv heq y, List.not_mem_nil, decide_false,
      Bool.or_false], fun y ty hy => hΓ y ty ((heqv heq y).symm.trans hy)⟩
  cases h with
  | init_det x xty e mty md _ hfind _ hxty _ he heq =>
    subst hxty
    rw [mapStmtTys_cmd, mapCmdTys_init]
    obtain ⟨h4, h5⟩ := hins hfind heq
    refine ⟨?_, he.annotates_map f hΓ, fun y hy => ?_, h4, h5⟩
    · simp only [Stmt.defUseWellFormed, HasVarsImp.readVars, HasVarsImp.modifiedVars,
        HasVarsImp.definedVars, HasOpsImp.getOps, CmdExt.readVars, CmdExt.modifiedVars,
        CmdExt.definedVars, CmdExt.getOps, Cmd.getVars, Cmd.modifiedVars, Cmd.definedVars,
        Cmd.getOps, ExprOrNondet.map, ExprOrNondet.getVars, hrd he, hop he, List.all_nil,
        List.all_cons, hD x, hfind, Option.isSome_none, Bool.and_true, Bool.true_and]
      decide
    · simp only [Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars,
        Cmd.definedVars, List.mem_singleton] at hy
      exact hy ▸ hfind
  | init_nondet x xty mty md _ hfind hxty _ heq =>
    subst hxty
    rw [mapStmtTys_cmd, mapCmdTys_init]
    obtain ⟨h4, h5⟩ := hins hfind heq
    refine ⟨?_, fun _ _ h => by simp [HasTypedVarsImp.typedReadVars,
      CmdExt.typedReadVars, Cmd.getTypedVars, ExprOrNondet.map, ExprOrNondet.getTypedVars] at h,
      fun y hy => ?_, h4, h5⟩
    · simp only [Stmt.defUseWellFormed, HasVarsImp.readVars, HasVarsImp.modifiedVars,
        HasVarsImp.definedVars, HasOpsImp.getOps, CmdExt.readVars, CmdExt.modifiedVars,
        CmdExt.definedVars, CmdExt.getOps, Cmd.getVars, Cmd.modifiedVars, Cmd.definedVars,
        Cmd.getOps, ExprOrNondet.map, ExprOrNondet.getVars, List.all_nil, List.all_cons, hD x,
        hfind, Option.isSome_none]
      decide
    · simp only [Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars,
        Cmd.definedVars, List.mem_singleton] at hy
      exact hy ▸ hfind
  | set_det x mty e md _ hfind he heq =>
    rw [mapStmtTys_cmd, mapCmdTys_set]
    obtain ⟨h4, h5⟩ := hsame heq
    refine ⟨?_, he.annotates_map f hΓ, fun y hy => by
      simp [Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars] at hy,
      h4, h5⟩
    simp only [Stmt.defUseWellFormed, HasVarsImp.readVars, HasVarsImp.modifiedVars,
      HasVarsImp.definedVars, HasOpsImp.getOps, CmdExt.readVars, CmdExt.modifiedVars,
      CmdExt.definedVars, CmdExt.getOps, Cmd.getVars, Cmd.modifiedVars, Cmd.definedVars,
      Cmd.getOps, ExprOrNondet.map, ExprOrNondet.getVars, hrd he, hop he, List.all_nil,
      List.all_cons, hD x, hfind, Option.isSome_some, Bool.and_true, Expression.locVars_eq,
      List.nil_append]
  | set_nondet x mty md _ hfind heq =>
    rw [mapStmtTys_cmd, mapCmdTys_set]
    obtain ⟨h4, h5⟩ := hsame heq
    refine ⟨?_, fun _ _ h => by simp [HasTypedVarsImp.typedReadVars,
      CmdExt.typedReadVars, Cmd.getTypedVars, ExprOrNondet.map, ExprOrNondet.getTypedVars] at h,
      fun y hy => by
      simp [Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars] at hy,
      h4, h5⟩
    simp only [Stmt.defUseWellFormed, HasVarsImp.readVars, HasVarsImp.modifiedVars,
      HasVarsImp.definedVars, HasOpsImp.getOps, CmdExt.readVars, CmdExt.modifiedVars,
      CmdExt.definedVars, CmdExt.getOps, Cmd.getVars, Cmd.modifiedVars, Cmd.definedVars,
      Cmd.getOps, ExprOrNondet.map, ExprOrNondet.getVars, List.all_nil, List.all_cons, hD x,
      hfind, Option.isSome_some, Bool.and_true, Expression.locVars_eq, List.nil_append]
  | assert l e md _ he heq | check l e md _ he heq | assume l e md _ he heq
  | cover l e md _ he heq =>
    first
      | rw [mapStmtTys_cmd, mapCmdTys_assert]
      | rw [mapStmtTys_cmd, mapCmdTys_check]
      | rw [mapStmtTys_cmd, mapCmdTys_assume]
      | rw [mapStmtTys_cmd, mapCmdTys_cover]
    obtain ⟨h4, h5⟩ := hsame heq
    refine ⟨?_, he.annotates_map f hΓ, fun y hy => by
      simp [Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars] at hy,
      h4, h5⟩
    simp only [Stmt.defUseWellFormed, HasVarsImp.readVars, HasVarsImp.modifiedVars,
      HasVarsImp.definedVars, HasOpsImp.getOps, CmdExt.readVars, CmdExt.modifiedVars,
      CmdExt.definedVars, CmdExt.getOps, Cmd.getVars, Cmd.modifiedVars, Cmd.definedVars,
      Cmd.getOps, hrd he, hop he, List.all_nil, Bool.and_true]

/-- An input expression of a typed call, with its annotations mapped by `f`: an unannotated
    variable of the scopes, or a well-typed expression.  Its variables are declared, its
    operators name functions of the context, and its annotations agree with `Γ`. -/
private theorem inputExpr_entry_wf {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {T : LMonoTy} (f : LMonoTy → LMonoTy) {Γ : VarTyping Expression}
    (h : match e with
      | .read _ x none => ts.find? x = some (.forAll [] T)
      | e => ExprWellTyped C ts e T)
    (hΓ : ∀ x ty, ts.find? x = some ty → Γ x = some (mapLTyTys f ty)) :
    (∀ x ∈ HasFvars.getFvars (P := Expression) (mapExprTys f e), (ts.find? x).isSome) ∧
      (∀ o ∈ HasOps.getOps (P := Expression) (mapExprTys f e),
        (C.functions[o.name]?).isSome) ∧
      Γ.annotates (HasFvars.getTypedFvars (P := Expression) (mapExprTys f e)) := by
  split at h
  · rw [mapExprTys_fvar_none]
    refine ⟨fun y hy => ?_, fun o ho => ?_, fun y ty hy => ?_⟩
    · simp only [HasFvars.getFvars, LExpr.LExpr.getVars, LocShape.children_identifier, LocShape.vars_identifier, List.attach_nil, List.flatMap_nil, List.append_nil, List.mem_singleton] at hy
      simp only [hy, h, Option.isSome_some]
    · simp [HasOps.getOps] at ho
    · simp [HasFvars.getTypedFvars, Expression.typedFvars] at hy
  · exact ⟨h.fvars_declared f, h.ops_known f, h.annotates_map f hΓ⟩

/-- `CmdWellTyped.entry_wf` for a typed call. -/
private theorem CmdExtWellTyped.call_entry_wf {C : LContext CoreLParams} {P : Program}
    {ts ts' : TypeScopes} {n : String} {tyArgs : Option (List Expression.Ty)}
    {args : List (CallArg Expression)} {md : MetaData Expression}
    (h : CmdExtWellTyped C P ts (.call n tyArgs args md) ts') (f : LMonoTy → LMonoTy)
    {D df : Expression.Ident → Bool} {Γ : VarTyping Expression}
    (hD : ∀ x, D x = (ts.find? x).isSome)
    (hdf : ∀ o : Expression.Ident, (C.functions[o.name]?).isSome → df o = Bool.true)
    (hΓ : ∀ x ty, ts.find? x = some ty → Γ x = some (mapLTyTys f ty)) :
    Stmt.defUseWellFormed D df (mapStmtTys f (.cmd (.call n tyArgs args md))) = Bool.true ∧
      Stmt.fvarTypesWellAnnotated Γ (mapStmtTys f (.cmd (.call n tyArgs args md))) ∧
      (∀ x ∈ Stmt.definedVars (.cmd (.call n tyArgs args md) : Statement) false,
        ts.find? x = none) ∧
      (∀ x, (ts'.find? x).isSome = ((ts.find? x).isSome ||
        decide (x ∈ Stmt.definedVars (mapStmtTys f (.cmd (.call n tyArgs args md))) Bool.true))) ∧
      (∀ x ty, ts'.find? x = some ty →
        Γ.extend (Stmt.typedDefinedVars (mapStmtTys f (.cmd (.call n tyArgs args md)))) x =
          some (mapLTyTys f ty)) := by
  cases h with
  | call _ _ _ proc _ σ _ hfind hwf hlhs hin _ _ _ heq =>
  have hm := hwf.argsMatch hfind
  have hinLen : (Calls.getInputExprs args).length = proc.header.inputs.values.length := by
    rw [hm.inputCount, ListMap.values_eq_map_snd]
    exact (List.length_map _).symm
  have hE : ∀ e ∈ Calls.getInputExprs args,
      (∀ x ∈ HasFvars.getFvars (P := Expression) (mapExprTys f e), (ts.find? x).isSome) ∧
      (∀ o ∈ HasOps.getOps (P := Expression) (mapExprTys f e),
        (C.functions[o.name]?).isSome) ∧
      Γ.annotates (HasFvars.getTypedFvars (P := Expression) (mapExprTys f e)) := by
    intro e hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    exact inputExpr_entry_wf f (hin i hi (hinLen ▸ hi)) hΓ
  have hmapIn : Calls.getInputExprs (args.map (CallArg.mapInput (mapExprTys f))) =
      (Calls.getInputExprs args).map (mapExprTys f) := CallArg.getInputExprs_map_types f args
  rw [mapStmtTys_cmd, mapCmdTys_call]
  have heqv : ∀ x, ts'.find? x = ts.find? x := fun x => HMaps.Equiv.find? heq x
  refine ⟨?_, ?_, fun y hy => by
    simp [Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars] at hy,
    fun y => by simp [heqv y, Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars],
    fun y ty hy => hΓ y ty ((heqv y).symm.trans hy)⟩
  · simp only [Stmt.defUseWellFormed, HasVarsImp.readVars, HasVarsImp.modifiedVars,
      HasVarsImp.definedVars, HasOpsImp.getOps, CmdExt.readVars, CmdExt.modifiedVars,
      CmdExt.definedVars, CmdExt.getOps, hmapIn, CallArg.getLhs_map_congr, List.all_nil,
      Bool.and_true, Bool.and_eq_true, List.all_eq_true, List.mem_flatMap, List.mem_map]
    refine ⟨⟨?_, fun x hx => (hD x).trans (hlhs x hx)⟩, ?_⟩
    · rintro x ⟨_, ⟨e, he, rfl⟩, hx⟩
      exact (hD x).trans ((hE e he).1 x hx)
    · rintro o ⟨_, ⟨e, he, rfl⟩, ho⟩
      exact hdf o ((hE e he).2.1 o ho)
  · simp only [Stmt.fvarTypesWellAnnotated, HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars,
      hmapIn]
    intro x ty hx
    simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨_, ⟨e, he, rfl⟩, hx⟩ := hx
    exact (hE e he).2.2 x ty hx

mutual

/-- `StatementsWellTyped.entry_wf` for one statement; also, the scopes it ends in bind the
    variables of `ts` and those it defines in them, at the types `Γ` extended by its definitions
    gives. -/
theorem StatementWellTyped.entry_wf {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {s : Statement}
    (h : StatementWellTyped P C ts L s ts') (f : LMonoTy → LMonoTy)
    {D df : Expression.Ident → Bool} {Γ : VarTyping Expression}
    (hD : ∀ x, D x = (ts.find? x).isSome)
    (hdf : ∀ o : Expression.Ident, (C.functions[o.name]?).isSome → df o = Bool.true)
    (hΓ : ∀ x ty, ts.find? x = some ty → Γ x = some (mapLTyTys f ty)) :
    Stmt.defUseWellFormed D df (mapStmtTys f s) = Bool.true ∧
      Stmt.fvarTypesWellAnnotated Γ (mapStmtTys f s) ∧
      (∀ x ∈ Stmt.definedVars s false, ts.find? x = none) ∧
      (∀ m ∈ Stmt.measures (mapStmtTys f s),
        ∃ C₀ ts₀ m₀, m = mapExprTys f m₀ ∧ ExprWellTyped C₀ ts₀ m₀ .int) ∧
      (∀ x, (ts'.find? x).isSome = ((ts.find? x).isSome ||
        decide (x ∈ Stmt.definedVars (mapStmtTys f s) Bool.true))) ∧
      (∀ x ty, ts'.find? x = some ty →
        Γ.extend (Stmt.typedDefinedVars (mapStmtTys f s)) x = some (mapLTyTys f ty)) :=
  have hsame : ∀ {ts''} (s' : Statement), Stmt.definedVars s' Bool.true = [] →
      Stmt.typedDefinedVars s' = [] → HMaps.Equiv ts'' ts →
      (∀ y, (ts''.find? y).isSome = ((ts.find? y).isSome ||
        decide (y ∈ Stmt.definedVars s' Bool.true))) ∧
      (∀ y ty, ts''.find? y = some ty →
        Γ.extend (Stmt.typedDefinedVars s') y = some (mapLTyTys f ty)) :=
    fun s' hd ht heq => ⟨fun y => by simp only [HMaps.Equiv.find? heq y, hd, List.not_mem_nil,
      decide_false, Bool.or_false], fun y ty hy => by
        rw [ht, VarTyping.extend_nil]
        exact hΓ y ty ((HMaps.Equiv.find? heq y).symm.trans hy)⟩
  match h with
  | .cmd _ _ _ c _ hc => by
    cases c with
    | cmd c0 =>
      cases hc with
      | cmd _ _ hc0 =>
        obtain ⟨h1, h2, h3, h5, h6⟩ := CmdWellTyped.entry_wf hc0 f hD hdf hΓ
        refine ⟨h1, h2, h3, fun m hm => ?_, h5, h6⟩
        rw [mapStmtTys_cmd] at hm
        simp [Stmt.measures] at hm
    | call n tyArgs args md =>
      obtain ⟨h1, h2, h3, h5, h6⟩ := CmdExtWellTyped.call_entry_wf hc f hD hdf hΓ
      refine ⟨h1, h2, h3, fun m hm => ?_, h5, h6⟩
      rw [mapStmtTys_cmd] at hm
      simp [Stmt.measures] at hm
  | .block _ _ _ _ label body md _ _ hb heq => by
    obtain ⟨h1, h2, h3, h4⟩ := StatementsWellTyped.entry_wf hb f hD hdf hΓ
    rw [mapStmtTys_block]
    obtain ⟨h5, h6⟩ := hsame (.block label (mapStmtsTys f body) md) (by simp [Stmt.definedVars])
      rfl heq
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  | .ite_det _ _ _ _ _ cond thenb elseb md _ hcond ht he heq => by
    obtain ⟨t1, t2, t3, t4⟩ := StatementsWellTyped.entry_wf ht f hD hdf hΓ
    obtain ⟨e1, e2, e3, e4⟩ := StatementsWellTyped.entry_wf he f hD hdf hΓ
    rw [mapStmtTys_ite]
    obtain ⟨h5, h6⟩ := hsame (.ite ((ExprOrNondet.det cond).map (mapExprTys f ·))
      (mapStmtsTys f thenb) (mapStmtsTys f elseb) md) (by simp [Stmt.definedVars]) rfl heq
    refine ⟨?_, ⟨hcond.annotates_map f hΓ, t2, e2⟩, ?_, ?_, h5, h6⟩
    · simp only [Stmt.defUseWellFormed, ExprOrNondet.map, ExprOrNondet.getVars,
        ExprOrNondet.getOps, t1, e1, Bool.and_true, Bool.and_eq_true, List.all_eq_true]
      exact ⟨fun x hx => (hD x).trans (hcond.fvars_declared f x hx),
        fun o ho => hdf o (hcond.ops_known f o ho)⟩
    · intro x hx
      simp only [Stmt.definedVars, Bool.false_eq_true, ite_false, List.mem_append] at hx
      exact hx.elim (t3 x) (e3 x)
    · intro m hm
      simp only [Stmt.measures, List.mem_append] at hm
      exact hm.elim (t4 m) (e4 m)
  | .ite_nondet _ _ _ _ _ thenb elseb md _ ht he heq => by
    obtain ⟨t1, t2, t3, t4⟩ := StatementsWellTyped.entry_wf ht f hD hdf hΓ
    obtain ⟨e1, e2, e3, e4⟩ := StatementsWellTyped.entry_wf he f hD hdf hΓ
    rw [mapStmtTys_ite]
    obtain ⟨h5, h6⟩ := hsame
      (.ite ((ExprOrNondet.nondet : ExprOrNondet Expression).map (mapExprTys f ·))
        (mapStmtsTys f thenb) (mapStmtsTys f elseb) md) (by simp [Stmt.definedVars]) rfl heq
    refine ⟨?_, ⟨fun x ty hx => by simp [ExprOrNondet.map, ExprOrNondet.getTypedVars] at hx,
      t2, e2⟩, ?_, ?_, h5, h6⟩
    · simp only [Stmt.defUseWellFormed, ExprOrNondet.map, ExprOrNondet.getVars,
        ExprOrNondet.getOps, t1, e1, List.all_nil, Bool.and_self]
    · intro x hx
      simp only [Stmt.definedVars, Bool.false_eq_true, ite_false, List.mem_append] at hx
      exact hx.elim (t3 x) (e3 x)
    · intro m hm
      simp only [Stmt.measures, List.mem_append] at hm
      exact hm.elim (t4 m) (e4 m)
  | .loop _ _ _ _ guard measure invariants body md _ hg hm hinv hb heq => by
    obtain ⟨b1, b2, b3, b4⟩ := StatementsWellTyped.entry_wf hb f hD hdf hΓ
    rw [mapStmtTys_loop]
    obtain ⟨h5, h6⟩ := hsame (.loop (guard.map (mapExprTys f ·)) (measure.map (mapExprTys f ·))
      (invariants.map (fun (l, e) => (l, mapExprTys f e))) (mapStmtsTys f body) md)
      (by simp [Stmt.definedVars]) rfl heq
    refine ⟨?_, ⟨?_, ?_, ?_, b2⟩, b3, ?_, h5, h6⟩
    · simp only [Stmt.defUseWellFormed, b1, Bool.and_true, Bool.and_eq_true, List.all_eq_true]
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · intro x hx
        cases guard with
        | det g => exact (hD x).trans ((hg g rfl).fvars_declared f x hx)
        | nondet => simp [ExprOrNondet.map, ExprOrNondet.getVars] at hx
      · intro o ho
        cases guard with
        | det g => exact hdf o ((hg g rfl).ops_known f o ho)
        | nondet => simp [ExprOrNondet.map, ExprOrNondet.getOps] at ho
      · intro x hx
        cases measure with
        | some m => exact (hD x).trans ((hm m rfl).fvars_declared f x hx)
        | none => simp at hx
      · intro o ho
        cases measure with
        | some m => exact hdf o ((hm m rfl).ops_known f o ho)
        | none => simp at ho
      · intro x hx
        simp only [List.mem_flatMap, List.mem_map] at hx
        obtain ⟨_, ⟨⟨l, e⟩, hp, rfl⟩, hx⟩ := hx
        exact (hD x).trans ((hinv _ hp).fvars_declared f x hx)
      · intro o ho
        simp only [List.mem_flatMap, List.mem_map] at ho
        obtain ⟨_, ⟨⟨l, e⟩, hp, rfl⟩, ho⟩ := ho
        exact hdf o ((hinv _ hp).ops_known f o ho)
    · cases guard with
      | det g => exact (hg g rfl).annotates_map f hΓ
      | nondet => intro x ty hx; simp [ExprOrNondet.map, ExprOrNondet.getTypedVars] at hx
    · cases measure with
      | some m => exact (hm m rfl).annotates_map f hΓ
      | none => intro x ty hx; simp at hx
    · intro x ty hx
      simp only [List.mem_flatMap, List.mem_map] at hx
      obtain ⟨_, ⟨⟨l, e⟩, hp, rfl⟩, hx⟩ := hx
      exact (hinv _ hp).annotates_map f hΓ x ty hx
    · intro m' hm'
      simp only [Stmt.measures, List.mem_append] at hm'
      rcases hm' with hm' | hm'
      · cases measure with
        | some m =>
          simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hm'
          exact ⟨_, _, m, hm', hm m rfl⟩
        | none => simp at hm'
      · exact b4 m' hm'
  | .exit _ _ _ label md _ _ heq => by
    rw [mapStmtTys_exit]
    obtain ⟨h5, h6⟩ := hsame (.exit label md) (by simp [Stmt.definedVars]) rfl heq
    exact ⟨rfl, trivial, fun x hx => by simp [Stmt.definedVars] at hx,
      fun m hm => by simp [Stmt.measures] at hm, h5, h6⟩

/-- **A typed statement list is well formed to run from its scopes.**  A list typed from scopes
    `ts`, with its annotations mapped by `f`, is def-use well formed from the variables of `ts`
    (`D`) for functions of its context (which `df` declares), has annotations agreeing with a
    typing `Γ` that gives each variable of `ts` its type mapped by `f`, defines only variables
    outside `ts`, and has loop measures that are integer expressions typed by the typing
    relation, mapped by `f`. -/
theorem StatementsWellTyped.entry_wf {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {ss : List Statement}
    (h : StatementsWellTyped P C ts L ss ts') (f : LMonoTy → LMonoTy)
    {D df : Expression.Ident → Bool} {Γ : VarTyping Expression}
    (hD : ∀ x, D x = (ts.find? x).isSome)
    (hdf : ∀ o : Expression.Ident, (C.functions[o.name]?).isSome → df o = Bool.true)
    (hΓ : ∀ x ty, ts.find? x = some ty → Γ x = some (mapLTyTys f ty)) :
    Block.defUseWellFormed D df (mapStmtsTys f ss) = Bool.true ∧
      Block.fvarTypesWellAnnotated Γ (mapStmtsTys f ss) ∧
      (∀ x ∈ Block.definedVars ss false, ts.find? x = none) ∧
      (∀ m ∈ Block.measures (mapStmtsTys f ss),
        ∃ C₀ ts₀ m₀, m = mapExprTys f m₀ ∧ ExprWellTyped C₀ ts₀ m₀ .int) :=
  match h with
  | .nil _ _ _ _ _ => by
    rw [mapStmtsTys_nil]
    exact ⟨rfl, trivial, fun x hx => by simp at hx, fun m hm => by simp [Block.measures] at hm⟩
  | .cons _ _ _ _ _ s rest hs hrest => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := StatementWellTyped.entry_wf hs f hD hdf hΓ
    obtain ⟨r1, r2, r3, r4⟩ := StatementsWellTyped.entry_wf hrest f
      (D := fun n => D n || decide (n ∈ Stmt.definedVars (mapStmtTys f s) Bool.true))
      (fun x => by rw [h5 x, hD x]) hdf h6
    rw [mapStmtsTys_cons]
    refine ⟨?_, ⟨h2, r2⟩, ?_, ?_⟩
    · simp only [Block.defUseWellFormed, h1, r1, Bool.and_self]
    · intro x hx
      simp only [Block.definedVars, List.mem_append] at hx
      rcases hx with hx | hx
      · exact h3 x hx
      · cases hf : ts.find? x with
        | none => rfl
        | some ty =>
          cases (StatementWellTyped.scopeExtends hs x ty hf).symm.trans (r3 x hx)
    · intro m hm
      simp only [Block.measures, List.mem_append] at hm
      exact hm.elim (h4 m) (r4 m)

end

/-- **The typing relation's expressions have their types under their own annotations.**  An
    expression typed at a ground monotype `τ` by `ExprWellTyped` has type `τ` under the typing its
    own annotations give its free variables (`Expression.HasType`): it is fully annotated, and
    its annotations agree with the scopes, so two occurrences of a variable carry one
    annotation. -/
theorem ExprWellTyped.hasType_annotationTyping {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {τ : LMonoTy} (h : ExprWellTyped C ts e τ) (hg : τ.IsGround) :
    Expression.HasType (Expression.annotationTyping e) e (.forAll [] τ) :=
  Expression.hasType_annotationTyping_of_hasTypeA h.1 hg fun x a b ha hb => by
    have hab : LTy.forAll [] a = .forAll [] b :=
      Option.some.inj ((h.2.2.fvarsDeclared x a ha).symm.trans (h.2.2.fvarsDeclared x b hb))
    cases hab
    rfl

/-- `ExprWellTyped.hasType_annotationTyping` with a type substitution `S` applied to the
    expression's annotations, for a type `τ` that `S` makes ground. -/
theorem ExprWellTyped.hasType_annotationTyping_inst {C : LContext CoreLParams}
    {ts : TypeScopes} {e : Expression.Expr} {τ : LMonoTy} (h : ExprWellTyped C ts e τ)
    (S : Subst) (hg : (LMonoTy.subst S τ).IsGround) :
    Expression.HasType (Expression.annotationTyping (mapExprTys (LMonoTy.subst S) e))
      (mapExprTys (LMonoTy.subst S) e) (.forAll [] (LMonoTy.subst S τ)) := by
  have hty0 : LExpr.HasTypeA (T := CoreLParams) []
      (LExpr.applyTypeSubst e S) (LMonoTy.subst S τ) := by
    simpa using Lambda.applyTypeSubst_typeCheck (T := CoreLParams) S h.1
  rw [LExpr.applyTypeSubst_eq_replaceUserProvidedType] at hty0
  refine Expression.hasType_annotationTyping_of_hasTypeA hty0 hg fun x a b ha hb => ?_
  have hfv : LExpr.freeVars (mapExprTys (LMonoTy.subst S) e) =
      (LExpr.freeVars e).map (fun p => (p.1, p.2.map (LMonoTy.subst S))) :=
    LExpr.freeVars_replaceUserProvidedType e (LMonoTy.subst S)
  rw [hfv, List.mem_map] at ha hb
  obtain ⟨⟨x1, a1⟩, ha1, hpa⟩ := ha
  obtain ⟨⟨x2, b1⟩, hb1, hpb⟩ := hb
  simp only [Prod.mk.injEq] at hpa hpb
  obtain ⟨rfl, hpa⟩ := hpa
  obtain ⟨rfl, hpb⟩ := hpb
  cases a1 with
  | none => cases hpa
  | some a0 =>
  cases b1 with
  | none => cases hpb
  | some b0 =>
  simp only [Option.map_some, Option.some.injEq] at hpa hpb
  subst hpa hpb
  have hab : LTy.forAll [] a0 = .forAll [] b0 := Option.some.inj
    ((h.2.2.fvarsDeclared _ _ ha1).symm.trans (h.2.2.fvarsDeclared _ _ hb1))
  cases hab
  rfl

/-- The annotations of an expression whose annotations agree with the scopes `ts` agree with
    every typing `Expression.liftTy TyOf` that types each variable as `ts` does. -/
theorem ScopesAnnotAgree.annotates {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {TyOf : Expression.Ident → Option LMonoTy}
    (h : ScopesAnnotAgree C ts e)
    (hag : ∀ x ty, ts.find? x = some ty → Expression.liftTy TyOf x = some ty) :
    (Expression.liftTy TyOf).annotates (HasFvars.getTypedFvars (P := Expression) e) := by
  intro x ty hx
  simp only [HasFvars.getTypedFvars, Expression.typedFvars, List.mem_filterMap] at hx
  obtain ⟨⟨y, a?⟩, hy, hya⟩ := hx
  cases a? with
  | none => simp at hya
  | some a =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hya
    obtain ⟨rfl, rfl⟩ := hya
    exact hag _ _ (h.fvarsDeclared _ _ hy)

/-- An entry store of values that binds each formal of `proc` to a value of its type and the
    `old` copy of each in-out formal to the formal's value conforms to the scopes of the body of
    `proc` over global scopes that bind nothing. The three premises are the input, output and
    `old` conditions of `Procedure.contractPre` (`inputAsPredicate`, `outputAsPredicate`,
    `oldInoutAsPredicate`), unfolded so that this file does not depend on the Hoare layer. -/
theorem storeHasTyping_procBodyScopes {ts0 : TypeScopes} {proc : Procedure}
    {ρ : Imperative.Env Expression} (hts0 : ∀ x, ts0.find? x = none)
    (hin : proc.header.inputs.keys.Nodup) (hout : proc.header.outputs.keys.Nodup)
    (hwfs : WellFormedStore ρ.store ρ.factory)
    (hI : ∀ id ty, (id, ty) ∈ proc.header.inputs.toList →
      ∃ v, ρ.store id = some v ∧ v.sort.toMonoTy = ty)
    (hO : ∀ id ty, (id, ty) ∈ proc.header.outputs.toList →
      ∃ v, ρ.store id = some v ∧ v.sort.toMonoTy = ty)
    (hOld : ∀ id ∈ ListMap.keys proc.header.getInoutParams,
      ρ.store (CoreIdent.mkOld id.name) = ρ.store id) :
    StoreHasTyping ρ.factory ρ.store (procBodyScopes ts0 proc).find? := by
  intro x ty hx
  have hval : ∀ (y : Expression.Ident) t, ρ.store x = ρ.store y →
      (∃ v, ρ.store y = some v ∧ v.sort.toMonoTy = t) →
      ∃ v, ρ.store x = some v ∧ HasVal.valueOfTy ρ.factory v (.forAll [] t) := by
    rintro y t hxy ⟨v, hv, hvt⟩
    rw [← hxy] at hv
    refine ⟨v, hv, hwfs x v hv, ?_⟩
    simp only [Lambda.LTy.toMonoType?_forAll_nil, Option.some.injEq]
    exact hvt.symm
  rcases procBodyScopes_find?_some (hts0 x) hin hout hx with
    ⟨t, hm, rfl⟩ | ⟨-, t, hm, rfl⟩ | ⟨-, -, g, t, hg, rfl, rfl⟩
  · exact hval x t rfl (hI x t hm)
  · exact hval x t rfl (hO x t hm)
  · -- The `old` copy of an in-out formal holds the formal's value.
    have hgin : (g, t) ∈ proc.header.inputs.toList :=
      (List.filter_sublist (l := proc.header.inputs.toList)).subset hg
    have hgk : g ∈ ListMap.keys proc.header.getInoutParams := by
      rw [ListMap.keys_eq_map_fst]
      exact List.mem_map_of_mem hg
    exact hval g t (hOld g hgk) (hI g t hgin)

/-- A store that binds only the entry scope of `proc` (its formals and the `old` copies of its
    in-out formals) binds nothing outside the scopes of the body of `proc`. -/
theorem storeFresh_procBodyScopes {σ : CoreStore} {proc : Procedure} (ts0 : TypeScopes)
    (hD : σ.DomIn proc.entryScope) : StoreFresh σ (TypeSpec.procBodyScopes ts0 proc).find? := by
  intro x hx
  obtain ⟨hI, hO, hOld⟩ := TypeSpec.procBodyScopes_find?_none hx
  cases hs : σ x with
  | none => rfl
  | some _ =>
    have hm := hD x (by simp [hs])
    rw [Procedure.entryScope_eq] at hm
    simp only [List.mem_append, List.mem_map] at hm
    rcases hm with (h | h) | ⟨g, hg, hgx⟩
    · exact absurd h hI
    · exact absurd h hO
    · exact absurd hgx.symm (hOld g hg)

/-- The frame a call builds is fresh for the scopes of the callee's body over global scopes. -/
theorem callEntry_storeFresh {fac : Expression.Factory} {σ σAO : CoreStore} {q : Procedure}
    {args : List (CallArg Expression)} (ts0 : TypeScopes)
    (hent : CallEntry fac σ q args σAO) :
    StoreFresh σAO (TypeSpec.procBodyScopes ts0 q).find? :=
  storeFresh_procBodyScopes ts0 hent.domIn_entryScope

/-! ### Scopes of monotypes, and the parts of typed statements -/

/-- Every type the scopes `ts` declare is a monotype. -/
@[expose] def ScopesMono (ts : TypeScopes) : Prop :=
  ∀ x ty, ts.find? x = some ty → ∃ T, ty = .forAll [] T

/-- Scopes of monotypes agree with their monotypes. -/
theorem ScopesMono.agree {ts : TypeScopes} (hm : ScopesMono ts) :
    ∀ x ty, ts.find? x = some ty → Expression.liftTy ts.monoType? x = some ty := by
  intro x ty hf
  obtain ⟨T, rfl⟩ := hm x ty hf
  simp [Expression.liftTy, TypeScopes.monoType?, hf, LTy.toMonoType?]

/-- Scopes equivalent to scopes of monotypes declare monotypes. -/
theorem ScopesMono.of_equiv {ts ts' : TypeScopes}
    (heq : Strata.Util.HMaps.Equiv ts' ts) (hm : ScopesMono ts) : ScopesMono ts' :=
  fun x ty h => hm x ty ((Strata.Util.HMaps.Equiv.find? heq x).symm.trans h)

/-- Scopes that a store conforms to declare monotypes, as no value has a polymorphic type. -/
theorem ScopesMono.of_storeHasTyping {F : Expression.Factory} {σ : CoreStore} {ts : TypeScopes}
    (h : StoreHasTyping F σ ts.find?) : ScopesMono ts := fun x ty hf => by
  obtain ⟨v, -, -, hmono⟩ := h x ty hf
  match ty, hmono with
  | .forAll [] T, _ => exact ⟨T, rfl⟩
  | .forAll (_ :: _) T, hmono => simp [LTy.toMonoType?] at hmono

/-- A statement typed in scopes of monotypes ends in scopes of monotypes. -/
theorem StatementWellTyped.scopesMono {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {s : Statement}
    (h : StatementWellTyped P C ts L s ts') (hm : ScopesMono ts) : ScopesMono ts' := by
  cases h with
  | cmd _ _ c _ hc =>
    cases hc with
    | cmd _ _ hc0 =>
      cases hc0 with
      | init_det x _ _ mty _ _ _ _ _ _ _ heq | init_nondet x _ mty _ _ _ _ _ heq =>
        refine ScopesMono.of_equiv heq fun y ty hy => ?_
        by_cases hyx : y = x
        · subst hyx
          rw [Strata.Util.HMaps.find?_insert_self] at hy
          cases hy
          exact ⟨_, rfl⟩
        · rw [Strata.Util.HMaps.find?_insert_ne _ _ _ _ hyx] at hy
          exact hm y ty hy
      | set_det _ _ _ _ _ _ _ heq | set_nondet _ _ _ _ _ heq | assert _ _ _ _ _ heq
      | check _ _ _ _ _ heq | assume _ _ _ _ _ heq | cover _ _ _ _ _ heq =>
        exact ScopesMono.of_equiv heq hm
    | call _ _ _ _ _ _ _ _ _ _ _ _ _ _ heq => exact ScopesMono.of_equiv heq hm
  | block _ _ _ _ _ _ _ _ _ heq | ite_det _ _ _ _ _ _ _ _ _ _ _ _ heq
  | ite_nondet _ _ _ _ _ _ _ _ _ _ heq | loop _ _ _ _ _ _ _ _ _ _ _ _ _ heq
  | exit _ _ _ _ _ _ heq => exact ScopesMono.of_equiv heq hm

/-- The body of a typed block is typed with its label enclosing. -/
theorem StatementWellTyped.block_body {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {l : String} {b : Statements}
    {md : MetaData Expression}
    (h : StatementWellTyped P C ts L (.block l b md) ts') :
    ∃ ts_b, StatementsWellTyped P C ts (l :: L) b ts_b := by
  cases h with
  | block _ _ _ _ _ _ _ _ hb _ => exact ⟨_, hb⟩

/-- The branches of a typed conditional are typed. -/
theorem StatementWellTyped.ite_branches {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {g : ExprOrNondet Expression}
    {t e : Statements} {md : MetaData Expression}
    (h : StatementWellTyped P C ts L (.ite g t e md) ts') :
    (∃ ts_t, StatementsWellTyped P C ts L t ts_t) ∧
      ∃ ts_e, StatementsWellTyped P C ts L e ts_e := by
  cases h with
  | ite_det _ _ _ _ _ _ _ _ _ _ ht he _ => exact ⟨⟨_, ht⟩, _, he⟩
  | ite_nondet _ _ _ _ _ _ _ _ ht he _ => exact ⟨⟨_, ht⟩, _, he⟩

/-- The body of a typed loop is typed. -/
theorem StatementWellTyped.loop_body {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {g : ExprOrNondet Expression}
    {m : Option Expression.Expr} {inv : List (String × Expression.Expr)} {b : Statements}
    {md : MetaData Expression}
    (h : StatementWellTyped P C ts L (.loop g m inv b md) ts') :
    ∃ ts_b, StatementsWellTyped P C ts L b ts_b := by
  cases h with
  | loop _ _ _ _ _ _ _ _ _ _ _ _ hb _ => exact ⟨_, hb⟩

section

open Imperative

/-! ### Typing in other scopes, contexts and enclosing labels -/

/-- An expression typed in scopes is typed in any scopes that extend them. -/
theorem ExprWellTyped.of_scopeExtends {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (hext : ScopeExtends ts ts')
    (h : ExprWellTyped C ts e mty) : ExprWellTyped C ts' e mty :=
  ⟨h.1, h.2.1, ⟨fun x ann hx => hext _ _ (h.2.2.fvarsDeclared x ann hx),
    h.2.2.opsInstantiate, h.2.2.opsKnown, h.2.2.ctorsKnown⟩⟩

/-- An expression typed in a context is typed in any context extending it. -/
theorem ExprWellTyped.of_contextExtends {C C' : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (hext : ContextExtends C C')
    (h : ExprWellTyped C ts e mty) : ExprWellTyped C' ts e mty :=
  ⟨h.1, h.2.1.mono hext.knownTypes,
    ⟨h.2.2.fvarsDeclared, fun o ty ho => by
      obtain ⟨f, xs, body, hf, hty, hsub⟩ := h.2.2.opsInstantiate o ty ho
      exact ⟨f, xs, body, hext.functions _ _ hf, hty, hsub⟩,
     fun o ho => by
      obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (h.2.2.opsKnown o ho)
      rw [hext.functions _ _ hf]; rfl,
     LExpr.ctorsIn_mono (FactoryG.isGroundConstr_mono hext.functions) h.2.2.ctorsKnown⟩⟩

/-- An expression the type checker types annotates every free variable. -/
theorem ExprWellTyped.exprAnn {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (h : ExprWellTyped C ts e mty) :
    Lambda.exprAnn e = true :=
  List.all_eq_true.2 fun p hp => h.1.freeVars_annotated p.1 p.2 hp

/-- The free variables of an expression the type checker types are annotated with the types its
    scopes give them. -/
theorem ExprWellTyped.freeVars_typed {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (he : ExprWellTyped C ts e mty) :
    ∀ x t?, (x, t?) ∈ e.freeVars → ∃ s, t? = some s ∧ ts.find? x = some (.forAll [] s) := by
  intro x t? hx
  obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.1 (he.1.freeVars_annotated x t? hx)
  exact ⟨s, rfl, he.2.2.fvarsDeclared x s hx⟩

/-- Every target of a transfer the type checker types is in `R`, with scopes extending the
    target's. -/
theorem TransferWellTyped.targets {C : LContext CoreLParams} {R : String → Prop}
    {Γ : String → TypeScopes} {ts : TypeScopes}
    {tr : TransferCmd String Expression} (h : TransferWellTyped C R Γ ts tr) :
    ∀ t ∈ tr.targets, R t ∧ ScopeExtends (Γ t) ts := by
  intro t ht
  cases h with
  | condGoto p lt lf md _ hlt hlf hxt hxf =>
    rcases (TransferCmd.mem_targets_condGoto ..).1 ht with rfl | rfl
    · exact ⟨hlt, hxt⟩
    · exact ⟨hlf, hxf⟩
  | finish md => simp at ht
  | nondetGoto lt lf md hlt hlf hxt hxf =>
    rcases (TransferCmd.mem_targets_nondetGoto ..).1 ht with rfl | rfl
    · exact ⟨hlt, hxt⟩
    · exact ⟨hlf, hxf⟩

/-- An expression typed in scopes that bind nothing has no free variables. -/
theorem ExprWellTyped.freeVars_eq_nil {C : LContext CoreLParams} {ts : TypeScopes}
    (hts : ∀ x, ts.find? x = none) {e : Expression.Expr} {mty : LMonoTy}
    (he : ExprWellTyped C ts e mty) : LExpr.freeVars e = [] := by
  cases hfv : LExpr.freeVars e with
  | nil => rfl
  | cons xt _ =>
    exfalso
    obtain ⟨x, ty⟩ := xt
    have hx : (x, ty) ∈ LExpr.freeVars e := by rw [hfv]; exact List.mem_cons_self
    obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.1 (he.1.freeVars_annotated x ty hx)
    have := he.2.2.fvarsDeclared x s hx
    rw [hts x] at this
    cases this

mutual

/-- A statement typed with enclosing labels `L` is typed with enclosing labels `L'` that contain
    `L` and add only labels of no block of the statement. -/
theorem StatementWellTyped.of_labels {P : Program}
    {C : LContext CoreLParams} {ts ts' : TypeScopes} {L L' : List String} {s : Statement}
    (hL : ∀ l ∈ L, l ∈ L')
    (hL' : ∀ l ∈ L', l ∉ L → l ∉ Block.getBlockLabels.stmtGetBlockLabels s)
    (h : StatementWellTyped P C ts L s ts') : StatementWellTyped P C ts L' s ts' :=
  match h with
  | .cmd _ _ _ _ _ hc => .cmd _ _ _ _ _ hc
  | .block _ _ _ _ label _ _ _ hl hb heq =>
    .block _ _ _ _ _ _ _ _
      (fun hm => by
        by_cases hmL : label ∈ L
        · exact hl hmL
        · exact hL' label hm hmL (by simp [Block.getBlockLabels.stmtGetBlockLabels]))
      (StatementsWellTyped.of_labels
        (fun l hl => by
          rcases List.mem_cons.1 hl with rfl | hl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hL l hl))
        (fun l hl hnl => by
          have hne : l ≠ label := fun he => hnl (he ▸ List.mem_cons_self)
          have hl' : l ∈ L' := (List.mem_cons.1 hl).resolve_left hne
          have hnL : l ∉ L := fun hm => hnl (List.mem_cons_of_mem _ hm)
          intro hm
          exact hL' l hl' hnL (by simp [Block.getBlockLabels.stmtGetBlockLabels, hm]))
        hb) heq
  | .ite_det _ _ _ _ _ _ _ _ _ _ hc ht he heq =>
    .ite_det _ _ _ _ _ _ _ _ _ _ hc
      (StatementsWellTyped.of_labels hL (fun l hl hnl hm =>
        hL' l hl hnl (by simp [Block.getBlockLabels.stmtGetBlockLabels, hm])) ht)
      (StatementsWellTyped.of_labels hL (fun l hl hnl hm =>
        hL' l hl hnl (by simp [Block.getBlockLabels.stmtGetBlockLabels, hm])) he) heq
  | .ite_nondet _ _ _ _ _ _ _ _ _ ht he heq =>
    .ite_nondet _ _ _ _ _ _ _ _ _
      (StatementsWellTyped.of_labels hL (fun l hl hnl hm =>
        hL' l hl hnl (by simp [Block.getBlockLabels.stmtGetBlockLabels, hm])) ht)
      (StatementsWellTyped.of_labels hL (fun l hl hnl hm =>
        hL' l hl hnl (by simp [Block.getBlockLabels.stmtGetBlockLabels, hm])) he) heq
  | .loop _ _ _ _ _ _ _ _ _ _ hg hm hi hb heq =>
    .loop _ _ _ _ _ _ _ _ _ _ hg hm hi
      (StatementsWellTyped.of_labels hL (fun l hl hnl hm =>
        hL' l hl hnl (by simp [Block.getBlockLabels.stmtGetBlockLabels, hm])) hb) heq
  | .exit _ _ _ _ _ _ hl heq => .exit _ _ _ _ _ _ (hL _ hl) heq

/-- A statement list typed with enclosing labels `L` is typed with enclosing labels `L'` that
    contain `L` and add only labels of no block of the list. -/
theorem StatementsWellTyped.of_labels {P : Program}
    {C : LContext CoreLParams} {ts ts' : TypeScopes} {L L' : List String}
    {ss : List Statement}
    (hL : ∀ l ∈ L, l ∈ L') (hL' : ∀ l ∈ L', l ∉ L → l ∉ Block.getBlockLabels ss)
    (h : StatementsWellTyped P C ts L ss ts') : StatementsWellTyped P C ts L' ss ts' :=
  match h with
  | .nil _ _ _ _ heq => .nil _ _ _ _ heq
  | .cons _ _ _ _ _ _ _ hs hr =>
    .cons _ _ _ _ _ _ _
      (StatementWellTyped.of_labels hL (fun l hl hnl hm =>
        hL' l hl hnl (by simp [Block.getBlockLabels, hm])) hs)
      (StatementsWellTyped.of_labels hL (fun l hl hnl hm =>
        hL' l hl hnl (by simp [Block.getBlockLabels, hm])) hr)

end

/-- Every context extends itself. -/
theorem ContextExtends.refl (C : LContext CoreLParams) : ContextExtends C C :=
  ⟨fun _ _ h => h, KnownTypesExtends.refl _⟩

/-- Extending a context twice extends it. -/
theorem ContextExtends.trans {C₁ C₂ C₃ : LContext CoreLParams} (h₁ : ContextExtends C₁ C₂)
    (h₂ : ContextExtends C₂ C₃) : ContextExtends C₁ C₃ :=
  ⟨fun nm f h => h₂.1 nm f (h₁.1 nm f h), h₁.2.trans h₂.2⟩

/-- Registering a type extends a context. -/
theorem ContextExtends.of_addKnownTypeWithError {C C' : LContext CoreLParams} {k : KnownType}
    {msg : Strata.Message} (h : C.addKnownTypeWithError k msg = .ok C') : ContextExtends C C' :=
  ⟨fun nm f hf => by rw [addKnownTypeWithError_functions_eq C C' k msg h]; exact hf,
    KnownTypesExtends.of_addKnownTypeWithError C C' k msg h⟩

/-- Adding a mutual datatype block extends a context. -/
theorem ContextExtends.of_addMutualBlock {C C' : LContext CoreLParams}
    {block : MutualDatatype Unit} (h : C.addMutualBlock block = .ok C') : ContextExtends C C' := by
  refine ⟨fun nm f hf => ?_, KnownTypesExtends.of_addMutualBlock C C' block h⟩
  obtain ⟨-, _, fgen, fs, _, -, -, hfs, -, rfl⟩ := LContext.addMutualBlock_ok_eq C C' block h
  rw [Lambda.FactoryG.getElem?_addFactory hfs, hf]
  rfl

/-- Adding functions to the factory extends a context. -/
theorem ContextExtends.of_factoryExtendedBy
    {agrees : LFunc CoreLParams → LFunc CoreLParams → Prop}
    {C C' : LContext CoreLParams} {fs : List (LFunc CoreLParams)}
    (h : FactoryExtendedBy agrees C C' fs) : ContextExtends C C' :=
  ⟨h.preserves_old, KnownTypesExtends.of_knownTypes_eq C C' h.knownTypes_eq⟩

/-! ### The expressions passes build -/

/-- The Boolean literal `true` is a boolean. -/
theorem ExprWellTyped.tt (C : LContext CoreLParams) (ts : TypeScopes) :
    ExprWellTyped C ts (HasBool.tt (P := Expression)) .bool :=
  ⟨.const rfl, ⟨by simp [HasBool.tt, Core.true, LExpr.boolConst],
    by simp [HasBool.tt, Core.true, LExpr.boolConst]⟩,
    ⟨by simp [HasBool.tt, Core.true, LExpr.boolConst], by simp [HasBool.tt, Core.true,
      LExpr.boolConst], by simp [HasBool.tt, Core.true, LExpr.boolConst],
      LExpr.ctorsIn_const.2 rfl⟩⟩

/-- The integer literal `0` is an integer. -/
theorem ExprWellTyped.zero (C : LContext CoreLParams) (ts : TypeScopes) :
    ExprWellTyped C ts (HasInt.zero (P := Expression)) .int :=
  ⟨.const rfl, ⟨by simp [HasInt.zero, LExpr.intConst],
    by simp [HasInt.zero, LExpr.intConst]⟩,
    ⟨by simp [HasInt.zero, LExpr.intConst], by simp [HasInt.zero, LExpr.intConst],
      by simp [HasInt.zero, LExpr.intConst], LExpr.ctorsIn_const.2 rfl⟩⟩

/-- A variable declared at `int`, annotated with the integer type, is an integer. -/
theorem ExprWellTyped.intFvar {C : LContext CoreLParams} {ts : TypeScopes}
    {x : Expression.Ident} (hx : ts.find? x = some (.forAll [] .int)) :
    ExprWellTyped C ts (HasFvar.mkTypedFvar (P := Expression) x HasInt.intTy) .int :=
  ⟨.read (fun c hc => by simp at hc), ⟨by simp [HasFvar.mkTypedFvar],
    by simp [HasFvar.mkTypedFvar]⟩,
    ⟨fun y ann hy => by
      simp only [HasFvar.mkTypedFvar, LTy.toMonoType?, HasInt.intTy, LExpr.freeVars_read_identifier,
        List.mem_cons, Prod.mk.injEq, Option.some.injEq, List.not_mem_nil, or_false] at hy
      obtain ⟨rfl, rfl⟩ := hy
      exact hx,
     by simp [HasFvar.mkTypedFvar], by simp [HasFvar.mkTypedFvar],
     LExpr.ctorsIn_readVar⟩⟩

/-- The negation of a boolean is a boolean, in a context whose `Bool.Not` is Core's and that
    registers Core's types. -/
theorem ExprWellTyped.not {C : LContext CoreLParams} {ts : TypeScopes} {g : Expression.Expr}
    (hkt : KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hnot : C.functions["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    (h : ExprWellTyped C ts g .bool) : ExprWellTyped C ts (HasBoolOps.not g) .bool := by
  simp only [HasBoolOps.not]
  split
  · exact ⟨.const rfl, ⟨by simp [LExpr.boolConst], by simp [LExpr.boolConst]⟩,
      ⟨by simp [LExpr.boolConst], by simp [LExpr.boolConst], by simp [LExpr.boolConst],
        LExpr.ctorsIn_const.2 rfl⟩⟩
  · have hop : (Lambda.boolNotFunc (T := CoreLParams)).opExpr =
        (.op default ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)) : Expression.Expr) := rfl
    rw [hop]
    refine ⟨.app .op h.1, ⟨?_, fun o t ht => ?_⟩,
      ⟨fun y ann hy => ?_, fun o ty ho => ?_, fun o ho => ?_,
        LExpr.ctorsIn_app.2 ⟨LExpr.ctorsIn_op, h.2.2.ctorsKnown⟩⟩⟩
    · simpa [LExpr.binderAnnotations] using h.2.1.binder
    · simp only [LExpr.opAnnots, Option.toList_some, List.map_cons, List.map_nil,
        List.singleton_append, List.mem_cons] at ht
      rcases ht with ht | ht
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
        have hb := knownInstance_nullary _ _ (hkt _ _ Core.knownTypes_bool)
        exact knownInstance_arrow _ _ _ (hkt _ _ Core.knownTypes_arrow) hb hb
      · exact h.2.1.op o t ht
    · simp only [LExpr.freeVars, List.nil_append] at hy
      exact h.2.2.fvarsDeclared y ann hy
    · simp only [LExpr.opAnnots, Option.toList_some, List.map_cons, List.map_nil,
        List.singleton_append, List.mem_cons] at ho
      rcases ho with ho | ho
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ho
        exact ⟨_, [], _, hnot, rfl, [], (LMonoTy.subst_nil _).symm⟩
      · exact h.2.2.opsInstantiate o ty ho
    · simp only [LExpr.getOps, List.mem_append, List.mem_singleton] at ho
      rcases ho with rfl | ho
      · simp [hnot]
      · exact h.2.2.opsKnown o ho

/-- The comparison of two integers is a boolean, in a context whose `Int.Lt` is Core's and that
    registers Core's types. -/
theorem ExprWellTyped.lt {C : LContext CoreLParams} {ts : TypeScopes} {a b : Expression.Expr}
    (hkt : KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hlt : C.functions["Int.Lt"]? = some (Lambda.intLtFunc (T := CoreLParams)).func)
    (ha : ExprWellTyped C ts a .int) (hb : ExprWellTyped C ts b .int) :
    ExprWellTyped C ts (HasIntOps.lt a b) .bool := by
  have hop : (Lambda.intLtFunc (T := CoreLParams)).opExpr =
      (.op default ⟨"Int.Lt", ()⟩ (some (.arrow .int (.arrow .int .bool))) : Expression.Expr) :=
    rfl
  simp only [HasIntOps.lt]
  rw [hop]
  refine ⟨.app (.app .op ha.1) hb.1, ⟨?_, fun o t ht => ?_⟩,
    ⟨fun y ann hy => ?_, fun o ty ho => ?_, fun o ho => ?_,
      LExpr.ctorsIn_app.2 ⟨LExpr.ctorsIn_app.2 ⟨LExpr.ctorsIn_op, ha.2.2.ctorsKnown⟩,
        hb.2.2.ctorsKnown⟩⟩⟩
  · intro t ht
    simp only [LExpr.binderAnnotations, List.nil_append, List.mem_append] at ht
    rcases ht with ht | ht
    · exact ha.2.1.binder t ht
    · exact hb.2.1.binder t ht
  · simp only [LExpr.opAnnots, Option.toList_some, List.map_cons, List.map_nil,
      List.singleton_append, List.mem_cons, List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
      have ha := hkt _ _ Core.knownTypes_arrow
      have hi := knownInstance_nullary _ _ (hkt _ _ Core.knownTypes_int)
      exact knownInstance_arrow _ _ _ ha hi (knownInstance_arrow _ _ _ ha hi
        (knownInstance_nullary _ _ (hkt _ _ Core.knownTypes_bool)))
    · exact ha.2.1.op o t ht
    · exact hb.2.1.op o t ht
  · simp only [LExpr.freeVars, List.nil_append, List.mem_append] at hy
    rcases hy with hy | hy
    · exact ha.2.2.fvarsDeclared y ann hy
    · exact hb.2.2.fvarsDeclared y ann hy
  · simp only [LExpr.opAnnots, Option.toList_some, List.map_cons, List.map_nil,
      List.singleton_append, List.mem_cons, List.mem_append] at ho
    rcases ho with (ho | ho) | ho
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ho
      have hty : (Lambda.intLtFunc (T := CoreLParams)).func.type =
          .ok (.forAll [] (.arrow .int (.arrow .int .bool))) := by
        simp [LFuncG.type, LFuncDefined.type, Lambda.intLtFunc, Lambda.binaryOp, ListMap.keys,
          ListMap.values, LMonoTy.destructArrow, LMonoTy.mkArrow, binaryParam1Name,
          binaryParam2Name, LMonoTy.bool, LMonoTy.int, LMonoTy.arrow]
      exact ⟨_, [], _, hlt, hty, [], (LMonoTy.subst_nil _).symm⟩
    · exact ha.2.2.opsInstantiate o ty ho
    · exact hb.2.2.opsInstantiate o ty ho
  · simp only [LExpr.getOps, List.mem_append, List.mem_singleton] at ho
    rcases ho with (rfl | ho) | ho
    · simp [hlt]
    · exact ha.2.2.opsKnown o ho
    · exact hb.2.2.opsKnown o ho

/-! ### The scopes of variables a statement does not declare -/

/-- A command keeps the declaration of a variable it does not declare, and a variable it writes
    is declared at a monotype where it starts. -/
private theorem CmdExtWellTyped.find?_of_not_defined {C : LContext CoreLParams} {P : Program}
    {ts ts' : TypeScopes} {c : Command} (h : CmdExtWellTyped C P ts c ts') {x : Expression.Ident}
    (hx : x ∉ HasVarsImp.definedVars (P := Expression) c false) :
    ts'.find? x = ts.find? x ∧
      (x ∈ HasVarsImp.modifiedVars (P := Expression) c →
        ∃ mty, ts.find? x = some (.forAll [] mty)) := by
  cases h with
  | cmd c _ hc =>
    cases hc with
    | init_det y _ _ _ _ _ _ _ _ _ _ hEqv | init_nondet y _ _ _ _ _ _ _ hEqv =>
      have hxy : x ≠ y := fun he => hx (by
        simp [he, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars])
      refine ⟨by rw [hEqv.find? x, Strata.Util.HMaps.find?_insert_ne _ _ _ _ hxy], ?_⟩
      simp [HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars]
    | set_det y mty _ _ _ hy _ hEqv | set_nondet y mty _ _ hy hEqv =>
      refine ⟨hEqv.find? x, fun hm => ?_⟩
      simp only [HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars,
        Expression.locVars_eq, List.mem_singleton] at hm
      subst hm
      exact ⟨mty, hy⟩
    | assert _ _ _ _ _ hEqv | check _ _ _ _ _ hEqv | assume _ _ _ _ _ hEqv
    | cover _ _ _ _ _ hEqv =>
      exact ⟨hEqv.find? x, by simp [HasVarsImp.modifiedVars, CmdExt.modifiedVars,
        Cmd.modifiedVars]⟩
  | call pname _ callArgs proc _ σ _ hfind hwf _ _ hlhsTy _ _ hEqv =>
    refine ⟨hEqv.find? x, fun hm => ?_⟩
    simp only [HasVarsImp.modifiedVars, CmdExt.modifiedVars] at hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have hj : i < proc.header.outputs.values.length := by
      rw [ListMap.values_length, ← (hwf.argsMatch hfind).resultCount]
      exact hi
    exact ⟨_, hlhsTy i hi hj⟩

mutual

/-- A statement keeps the declaration of a variable it does not declare at any depth, and a
    variable it writes but does not declare is declared at a monotype where it starts. -/
theorem StatementWellTyped.find?_of_not_defined {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {s : Statement}
    (h : StatementWellTyped P C ts L s ts') {x : Expression.Ident}
    (hx : x ∉ Stmt.definedVars s false) :
    ts'.find? x = ts.find? x ∧
      (x ∈ Stmt.modifiedVars s → ∃ mty, ts.find? x = some (.forAll [] mty)) :=
  match h with
  | .cmd _ _ _ _ _ hc => hc.find?_of_not_defined hx
  | .block _ _ _ _ _ _ _ _ _ hb heq =>
    ⟨heq.find? x, fun hm => (StatementsWellTyped.find?_of_not_defined hb
      (by simpa [Stmt.definedVars] using hx)).2 (by simpa [Stmt.modifiedVars] using hm)⟩
  | .ite_det _ _ _ _ _ _ _ _ _ _ _ ht he heq | .ite_nondet _ _ _ _ _ _ _ _ _ ht he heq =>
    ⟨heq.find? x, fun hm => by
      simp only [Stmt.definedVars, Bool.false_eq_true, ↓reduceIte, List.mem_append,
        not_or] at hx
      simp only [Stmt.modifiedVars, List.mem_append] at hm
      rcases hm with hm | hm
      · exact (StatementsWellTyped.find?_of_not_defined ht hx.1).2 hm
      · exact (StatementsWellTyped.find?_of_not_defined he hx.2).2 hm⟩
  | .loop _ _ _ _ _ _ _ _ _ _ _ _ _ hb heq =>
    ⟨heq.find? x, fun hm => (StatementsWellTyped.find?_of_not_defined hb
      (by simpa [Stmt.definedVars] using hx)).2 (by simpa [Stmt.modifiedVars] using hm)⟩
  | .exit _ _ _ _ _ _ _ heq => ⟨heq.find? x, by simp [Stmt.modifiedVars]⟩

/-- A statement list keeps the declaration of a variable it does not declare at any depth, and a
    variable it writes but does not declare is declared at a monotype where it starts. -/
theorem StatementsWellTyped.find?_of_not_defined {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {ss : List Statement}
    (h : StatementsWellTyped P C ts L ss ts') {x : Expression.Ident}
    (hx : x ∉ Block.definedVars ss false) :
    ts'.find? x = ts.find? x ∧
      (x ∈ Block.modifiedVars ss → ∃ mty, ts.find? x = some (.forAll [] mty)) :=
  match h with
  | .nil _ _ _ _ heq => ⟨heq.find? x, by simp [Block.modifiedVars]⟩
  | .cons _ _ _ _ _ _ _ hs hr => by
    simp only [Block.definedVars, List.mem_append, not_or] at hx
    have h1 := StatementWellTyped.find?_of_not_defined hs hx.1
    have h2 := StatementsWellTyped.find?_of_not_defined hr hx.2
    refine ⟨h2.1.trans h1.1, fun hm => ?_⟩
    simp only [Block.modifiedVars, List.mem_append] at hm
    rcases hm with hm | hm
    · exact h1.2 hm
    · rw [← h1.1]; exact h2.2 hm

end

/-! ### Declaring one more variable -/

/-- Scopes with one more variable extend the scopes without it. -/
theorem ScopesAddFresh.scopeExtends {ts₁ ts₂ : TypeScopes} {x : Expression.Ident} {ty : LTy}
    (h : ScopesAddFresh ts₁ ts₂ x ty) : ScopeExtends ts₁ ts₂ := fun y yty hy => by
  have hyx : y ≠ x := fun he => by rw [he, h.fresh] at hy; cases hy
  rw [h.others y hyx]; exact hy

/-- Adding a variable to scopes equivalent to others adds it to the others. -/
private theorem ScopesAddFresh.of_equiv {ts₁ ts₁' ts₂ : TypeScopes} {x : Expression.Ident}
    {ty : LTy}
    (h : ScopesAddFresh ts₁ ts₂ x ty) (hequiv : Strata.Util.HMaps.Equiv ts₁' ts₁) :
    ScopesAddFresh ts₁' ts₂ x ty :=
  ⟨by rw [hequiv.find?]; exact h.fresh, h.found, fun y hy => by
    rw [hequiv.find?]; exact h.others y hy⟩

/-- Declaring a variable `y` other than `x` in both scopes keeps `x` the one more variable. -/
private theorem ScopesAddFresh.insert {ts₁ ts₂ : TypeScopes} {x y : Expression.Ident}
    {ty yty : LTy} (h : ScopesAddFresh ts₁ ts₂ x ty) (hyx : y ≠ x) :
    ScopesAddFresh (ts₁.insert y yty) (ts₂.insert y yty) x ty := by
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · rw [Strata.Util.HMaps.find?_insert_ne _ _ _ _ (Ne.symm hyx)]; exact h.fresh
  · rw [Strata.Util.HMaps.find?_insert_ne _ _ _ _ (Ne.symm hyx)]; exact h.found
  · by_cases hzy : z = y
    · subst hzy; rw [Strata.Util.HMaps.find?_insert_self, Strata.Util.HMaps.find?_insert_self]
    · rw [Strata.Util.HMaps.find?_insert_ne _ _ _ _ hzy,
        Strata.Util.HMaps.find?_insert_ne _ _ _ _ hzy]
      exact h.others z hz

/-- A command typed from scopes is typed from the scopes with one more variable it does not
    declare, ending in its end scopes with that variable. -/
private theorem CmdExtWellTyped.addFresh {C : LContext CoreLParams} {P : Program}
    {ts₁ ts₁' ts₂ : TypeScopes} {c : Command} {x : Expression.Ident} {ty : LTy}
    (h : CmdExtWellTyped C P ts₁ c ts₁') (hadd : ScopesAddFresh ts₁ ts₂ x ty)
    (hx : x ∉ HasVarsImp.definedVars (P := Expression) c false) :
    ∃ ts₂', CmdExtWellTyped C P ts₂ c ts₂' ∧ ScopesAddFresh ts₁' ts₂' x ty := by
  have hext := hadd.scopeExtends
  have hfnd : ∀ y yty, ts₁.find? y = some yty → ts₂.find? y = some yty := hext
  cases h with
  | cmd _ _ hc =>
    cases hc with
    | init_det y _ e mty md _ hnone hy hty hk he hEqv =>
      have hyx : y ≠ x := fun he => hx (by
        simp [he, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars])
      refine ⟨_, .cmd _ _ _ (.init_det _ y _ e mty md _ (by rw [hadd.others y hyx]; exact hnone)
        hy hty hk (he.of_scopeExtends hext) (Strata.Util.HMaps.Equiv.refl _)),
        (hadd.insert hyx).of_equiv hEqv⟩
    | init_nondet y _ mty md _ hnone hty hk hEqv =>
      have hyx : y ≠ x := fun he => hx (by
        simp [he, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars])
      exact ⟨_, .cmd _ _ _ (.init_nondet _ y _ mty md _ (by rw [hadd.others y hyx]; exact hnone)
        hty hk (Strata.Util.HMaps.Equiv.refl _)), (hadd.insert hyx).of_equiv hEqv⟩
    | set_det y mty e md _ hy he hEqv =>
      exact ⟨_, .cmd _ _ _ (.set_det _ y mty e md _ (hfnd _ _ hy) (he.of_scopeExtends hext)
        (Strata.Util.HMaps.Equiv.refl _)), hadd.of_equiv hEqv⟩
    | set_nondet y mty md _ hy hEqv =>
      exact ⟨_, .cmd _ _ _ (.set_nondet _ y mty md _ (hfnd _ _ hy)
        (Strata.Util.HMaps.Equiv.refl _)), hadd.of_equiv hEqv⟩
    | assert l e md _ he hEqv =>
      exact ⟨_, .cmd _ _ _ (.assert _ l e md _ (he.of_scopeExtends hext)
        (Strata.Util.HMaps.Equiv.refl _)), hadd.of_equiv hEqv⟩
    | check l e md _ he hEqv =>
      exact ⟨_, .cmd _ _ _ (.check _ l e md _ (he.of_scopeExtends hext)
        (Strata.Util.HMaps.Equiv.refl _)), hadd.of_equiv hEqv⟩
    | assume l e md _ he hEqv =>
      exact ⟨_, .cmd _ _ _ (.assume _ l e md _ (he.of_scopeExtends hext)
        (Strata.Util.HMaps.Equiv.refl _)), hadd.of_equiv hEqv⟩
    | cover l e md _ he hEqv =>
      exact ⟨_, .cmd _ _ _ (.cover _ l e md _ (he.of_scopeExtends hext)
        (Strata.Util.HMaps.Equiv.refl _)), hadd.of_equiv hEqv⟩
  | call pname _ callArgs proc _ σ _ hfind hwf hlhs hargs hlhsTy hinst hkind hEqv =>
    refine ⟨_, .call _ _ _ _ proc _ σ _ hfind hwf (fun v hv => ?_) (fun i hi hj => ?_)
      (fun i hi hj => hfnd _ _ (hlhsTy i hi hj)) hinst hkind (Strata.Util.HMaps.Equiv.refl _),
      hadd.of_equiv hEqv⟩
    · obtain ⟨vty, hvty⟩ := Option.isSome_iff_exists.1 (hlhs v hv)
      rw [hfnd _ _ hvty]; rfl
    · have hiarg := hargs i hi hj
      split at hiarg
      · exact hfnd _ _ hiarg
      · exact hiarg.of_scopeExtends hext

mutual

/-- A statement typed from scopes is typed from the scopes with one more variable it does not
    declare at any depth, ending in its end scopes with that variable. -/
theorem StatementWellTyped.addFresh {P : Program} {C : LContext CoreLParams}
    {ts₁ ts₁' ts₂ : TypeScopes} {L : List String} {s : Statement} {x : Expression.Ident}
    {ty : LTy} (h : StatementWellTyped P C ts₁ L s ts₁')
    (hadd : ScopesAddFresh ts₁ ts₂ x ty) (hx : x ∉ Stmt.definedVars s false) :
    ∃ ts₂', StatementWellTyped P C ts₂ L s ts₂' ∧ ScopesAddFresh ts₁' ts₂' x ty :=
  have hext := hadd.scopeExtends
  have hrefl := Strata.Util.HMaps.Equiv.refl ts₂
  match h with
  | .cmd _ _ _ _ _ hc =>
    have ⟨ts₂', hc', hadd'⟩ := hc.addFresh hadd hx
    ⟨ts₂', .cmd _ _ _ _ _ hc', hadd'⟩
  | .block _ _ _ _ _ _ _ _ hl hb heq =>
    have ⟨_, hb', _⟩ := StatementsWellTyped.addFresh hb hadd
      (by simpa [Stmt.definedVars] using hx)
    ⟨ts₂, .block _ _ _ _ _ _ _ _ hl hb' hrefl, hadd.of_equiv heq⟩
  | .ite_det _ _ _ _ _ _ _ _ _ _ hc ht he heq =>
    have hx' : x ∉ Block.definedVars _ false ∧ x ∉ Block.definedVars _ false := by
      simpa [Stmt.definedVars, not_or] using hx
    have ⟨_, ht', _⟩ := StatementsWellTyped.addFresh ht hadd hx'.1
    have ⟨_, he', _⟩ := StatementsWellTyped.addFresh he hadd hx'.2
    ⟨ts₂, .ite_det _ _ _ _ _ _ _ _ _ _ (hc.of_scopeExtends hext) ht' he' hrefl,
      hadd.of_equiv heq⟩
  | .ite_nondet _ _ _ _ _ _ _ _ _ ht he heq =>
    have hx' : x ∉ Block.definedVars _ false ∧ x ∉ Block.definedVars _ false := by
      simpa [Stmt.definedVars, not_or] using hx
    have ⟨_, ht', _⟩ := StatementsWellTyped.addFresh ht hadd hx'.1
    have ⟨_, he', _⟩ := StatementsWellTyped.addFresh he hadd hx'.2
    ⟨ts₂, .ite_nondet _ _ _ _ _ _ _ _ _ ht' he' hrefl, hadd.of_equiv heq⟩
  | .loop _ _ _ _ _ _ _ _ _ _ hg hm hi hb heq =>
    have ⟨_, hb', _⟩ := StatementsWellTyped.addFresh hb hadd
      (by simpa [Stmt.definedVars] using hx)
    ⟨ts₂, .loop _ _ _ _ _ _ _ _ _ _ (fun g h => (hg g h).of_scopeExtends hext)
      (fun m h => (hm m h).of_scopeExtends hext) (fun p h => (hi p h).of_scopeExtends hext)
      hb' hrefl, hadd.of_equiv heq⟩
  | .exit _ _ _ _ _ _ hl heq => ⟨ts₂, .exit _ _ _ _ _ _ hl hrefl, hadd.of_equiv heq⟩

/-- A statement list typed from scopes is typed from the scopes with one more variable it does
    not declare at any depth, ending in its end scopes with that variable. -/
theorem StatementsWellTyped.addFresh {P : Program} {C : LContext CoreLParams}
    {ts₁ ts₁' ts₂ : TypeScopes} {L : List String} {ss : List Statement} {x : Expression.Ident}
    {ty : LTy} (h : StatementsWellTyped P C ts₁ L ss ts₁')
    (hadd : ScopesAddFresh ts₁ ts₂ x ty) (hx : x ∉ Block.definedVars ss false) :
    ∃ ts₂', StatementsWellTyped P C ts₂ L ss ts₂' ∧ ScopesAddFresh ts₁' ts₂' x ty :=
  match h with
  | .nil _ _ _ _ heq =>
    ⟨ts₂, .nil _ _ _ _ (Strata.Util.HMaps.Equiv.refl _), hadd.of_equiv heq⟩
  | .cons _ _ _ _ _ _ _ hs hr =>
    have hx' : x ∉ Stmt.definedVars _ false ∧ x ∉ Block.definedVars _ false := by
      simpa [Block.definedVars, not_or] using hx
    have ⟨_, hs', hadd₁⟩ := StatementWellTyped.addFresh hs hadd hx'.1
    have ⟨ts₂', hr', hadd₂⟩ := StatementsWellTyped.addFresh hr hadd₁ hx'.2
    ⟨ts₂', .cons _ _ _ _ _ _ _ hs' hr', hadd₂⟩

end

/-- A variable out of scope is not a free variable of an expression typed in the scopes. -/
theorem ExprWellTyped.not_mem_getFvars {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (h : ExprWellTyped C ts e mty) {x : Expression.Ident}
    (hx : ts.find? x = none) : x ∉ HasFvars.getFvars (P := Expression) e := fun hm => by
  have hin := h.getFvars_inScope x hm
  rw [hx] at hin
  cases hin

end

end -- public section

end TypeSpec
end Core
