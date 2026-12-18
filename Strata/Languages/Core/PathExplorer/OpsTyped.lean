/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.FactoryOK
import all Strata.Languages.Core.PathExplorer.FactoryOK
import all Strata.Languages.Core.PathExplorer.RefSemEntry
import all Strata.Languages.Core.PathExplorer.RefSemWellTyped
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.Interpreter
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.FactoryProps
import all Strata.Util.ListUtilsProps
import all Strata.Languages.Core.Typing.Soundness.Core
import all Strata.DL.Lambda.LExprRenameOps
import Strata.DL.Lambda.LExprCtorsInProps
import Strata.DL.Lambda.LTyWFProps
import Strata.DL.Lambda.LTyProps
import Strata.DL.Lambda.KnownTypesProps
import Strata.DL.Lambda.LExprTypeEnvProps
import Strata.Languages.Core.StatementProps
import Strata.Util.ListMapProps
import Strata.Languages.Core.PathExplorerProps
import Strata.DL.Imperative.StmtProps
import Strata.Languages.Core.PathExplorer.ProcStartCFG

/-! # Operator annotations of a well-typed program are instances of the explored factory's

The path explorer (`--vcgen symexec`) asks that the statements it runs annotate each operator at
an instance of the type of the factory function it names (`stmtOpsOK`, mainline's
`opsInstantiated`), and so does `UserFuncGround` of a function's body. This module derives both
from typing, for a program well typed from the type checker's initial context (`initTyContext`)
that declares no datatype, run without extra functions:

* the functions of every typing context along the program's declarations are Core's built-ins
  or have the signatures of functions the program declares (`ChainCtx`), and the factory the
  symexec phase explores under (`symExecDeclEnv`) holds the same signatures under the same names
  (`fnsAgree_of_chain`): the program's function names are distinct and none is a built-in's;
* a well-typed expression annotates each operator at an instance of the type scheme of the
  context's function (`TypeSpec.ScopesAnnotAgree.opsInstantiate`), and the instance is found by
  matching (`Lambda.opsConsistent_op_of_instance`), so the expression passes `opsInstantiated`
  when it holds no datatype value in a constant (`opsInstantiated_of_exprWellTyped`): type
  checking rejects such constants (`LExpr.inferConst_hasData`), but the typing relation does not
  record that. For function bodies the condition follows from the form `MonoPre.noDataLits`
  states for every expression a declaration carries outside its statements
  (`funcBodies_noDataLits`).

Key definition: `stmtNoDataLits`. Key theorems: `funcBodies_noDataLits`,
`symExecDeclEnv_stmtOpsOK_of_typed` (the
contract-wrapped statements of a procedure pass `stmtOpsOK`; the private
`symExecDeclEnv_cfgOpsOK_of_typed` is the same for the wrapped CFG of a CFG body) and
`symExecDeclEnv_explorerFactoryOK_of_typed` (the explored factory meets `ExplorerFactoryOK`
when the program's functions are monomorphic). -/

open Lambda Imperative

namespace Core.SymExec

public section

/-- A statement's own expressions hold no datatype value in a constant (`LConst.hasData`). -/
@[expose] def stmtNoDataLits (s : Statement) : Bool :=
  (stmtOwnCollect (fun e => [e]) (fun _ => []) s).all fun e => e.getConsts.all (!·.hasData)

/-- **No function body of `p` holds a datatype value in a constant** when no expression a
    declaration of `p` carries outside its statements (`Decl.ownExprs`) does, the form of
    `MonoPre.noDataLits`. -/
theorem funcBodies_noDataLits {p : Program}
    (h : (p.decls.all fun d => d.ownExprs.all fun e => e.getConsts.all (!·.hasData)) = true) :
    ∀ d ∈ p.decls, ∀ f ∈ d.funcs, ∀ e, f.body = some e → ∀ c ∈ e.getConsts, c.hasData = false := by
  intro d hd f hf e he c hc
  have hm : e ∈ d.ownExprs := by
    cases d <;> simp only [Decl.funcs, List.mem_singleton, List.not_mem_nil] at hf
    · subst hf
      simp [Decl.ownExprs, Strata.DL.Util.Func.exprs, he]
    · simp only [Decl.ownExprs, List.mem_flatMap]
      exact ⟨f, hf, by simp [Strata.DL.Util.Func.exprs, he]⟩
  simp only [List.all_eq_true] at h
  simpa using h d hd e hm c hc

/-! ## One expression -/

/-- The function table `fns` gives each function the signature `F` gives it under the same name,
    whose type variables are type parameters and whose output is a registered instance in a table
    registering `arrow` at arity 2. -/
private def FnsAgree (fns F : Lambda.Factory CoreLParams) : Prop :=
  ∀ (nm : String) (f fn : LFunc CoreLParams), fns[nm]? = some f → F[nm]? = some fn →
    fn.typeArgs = f.typeArgs ∧ fn.inputs = f.inputs ∧ fn.output = f.output ∧
    (∀ t ∈ f.inputs.values, t.freeVars ⊆ f.typeArgs) ∧ f.output.freeVars ⊆ f.typeArgs ∧
    ∃ ks : Lambda.KnownTypes, ks["arrow"]? = some 2 ∧ f.output.knownInstance ks = true

/-- An operator annotated at an instance of its function's type, under the substitution unifying
    the two (`OpsConsistent`), passes the interpreter's check of the same (`opsInstantiated`). -/
private theorem opsInstantiated_op_of_opsConsistent {F : Lambda.Factory CoreLParams}
    {m : ExpressionMetadata} {o : CoreIdent} {ty : Option LMonoTy}
    (h : OpsConsistent F (.op m o ty)) : opsInstantiated F (.op m o ty) = true := by
  unfold OpsConsistent at h
  unfold opsInstantiated
  cases hfn : F[o.name]? with
  | none => rfl
  | some fn =>
    simp only [hfn] at h ⊢
    cases hS : fn.opTypeSubst (.op m o ty) <;> cases ty <;> simp_all

/-- **An operator annotated at an instance of the type scheme of its function in `fns` passes
    `opsInstantiated F`**, when `fns` agrees with `F` (`FnsAgree`). -/
private theorem opsInstantiated_op {fns F : Lambda.Factory CoreLParams} (hag : FnsAgree fns F)
    {m : ExpressionMetadata} {o : CoreIdent} {ty : LMonoTy}
    (h : ∃ f xs body, fns[o.name]? = some f ∧ f.type = .ok (.forAll xs body) ∧
      ∃ τ, ty = LMonoTy.subst τ body) :
    opsInstantiated F (.op m o (some ty)) = true := by
  obtain ⟨f, xs, body, hf, hty, τ, rfl⟩ := h
  cases hfn : F[o.name]? with
  | none => simp [opsInstantiated, hfn]
  | some fn =>
    obtain ⟨hta, hin, hout, hins, houtv, ks, harrow, hk⟩ := hag _ _ _ hf hfn
    have hb := LFuncG.type_eq_mkArrow' harrow hty hk
    simp only [LTy.forAll.injEq] at hb
    obtain ⟨-, rfl⟩ := hb
    refine opsInstantiated_op_of_opsConsistent
      (opsConsistent_op_of_instance hfn (fun t ht => ?_) ?_ ⟨τ, ?_⟩)
    · rw [hta]; rw [hin] at ht; exact hins t ht
    · rw [hta, hout]; exact houtv
    · rw [hout, hin]

/-- **An annotated typing gives `opsInstantiated`** when every operator annotation passes it and
    no constant holds a datatype value. -/
private theorem opsInstantiated_of_hasTypeA {F : Lambda.Factory CoreLParams} {Δ : List LMonoTy}
    {e : Expression.Expr} {τ : LMonoTy} (h : LExpr.HasTypeA Δ e τ) :
    (∀ o ty, (o, ty) ∈ LExpr.opAnnots e → ∀ m, opsInstantiated F (.op m o (some ty)) = true) →
    (∀ c ∈ e.getConsts, c.hasData = false) → opsInstantiated F e = true := by
  induction h with
  | const =>
    intro _ hc
    exact LConst.ctorsIn_of_hasData_false F (hc _ (by simp))
  | op => intro hop _; exact hop _ _ (by simp) _
  | read _ | bvar _ => intro _ _; rfl
  | abs _ ih =>
    intro hop hc
    exact ih (fun o ty ho => hop o ty (by rw [LExpr.opAnnots_abs]; exact ho))
      (fun c h => hc c (by rw [LExpr.getConsts_abs]; exact h))
  | quant _ _ ih1 ih2 =>
    intro hop hc
    simp only [opsInstantiated, Bool.and_eq_true]
    exact ⟨ih1 (fun o ty ho => hop o ty (by simp [ho]))
        (fun c h => hc c (by simp [h])),
      ih2 (fun o ty ho => hop o ty (by simp [ho]))
        (fun c h => hc c (by simp [h]))⟩
  | app _ _ ih1 ih2 | eq _ _ ih1 ih2 =>
    intro hop hc
    simp only [opsInstantiated, Bool.and_eq_true]
    exact ⟨ih1 (fun o ty ho => hop o ty (by simp [ho]))
        (fun c h => hc c (by simp [h])),
      ih2 (fun o ty ho => hop o ty (by simp [ho]))
        (fun c h => hc c (by simp [h]))⟩
  | ite _ _ _ ih1 ih2 ih3 =>
    intro hop hc
    simp only [opsInstantiated, Bool.and_eq_true]
    exact ⟨⟨ih1 (fun o ty ho => hop o ty (by simp [ho]))
        (fun c h => hc c (by simp [h])),
      ih2 (fun o ty ho => hop o ty (by simp [ho]))
        (fun c h => hc c (by simp [h]))⟩,
      ih3 (fun o ty ho => hop o ty (by simp [ho]))
        (fun c h => hc c (by simp [h]))⟩

/-- **A well-typed expression passes `opsInstantiated F`** when its context's functions agree
    with `F` (`FnsAgree`) and no constant of it holds a datatype value. -/
private theorem opsInstantiated_of_exprWellTyped {C : LContext CoreLParams}
    {F : Lambda.Factory CoreLParams} (hag : FnsAgree C.functions F) {ts : TypeSpec.TypeScopes}
    {e : Expression.Expr} {τ : LMonoTy} (he : TypeSpec.ExprWellTyped C ts e τ)
    (hc : ∀ c ∈ e.getConsts, c.hasData = false) : opsInstantiated F e = true :=
  opsInstantiated_of_hasTypeA he.1
    (fun o ty ho _ => opsInstantiated_op hag (he.2.2.opsInstantiate o ty ho)) hc

/-! ## The statements of a procedure -/

/-- Every own expression of a statement that holds no datatype value in a constant passes
    `opsInstantiated F`. -/
private def stmtOpsIfNoData (F : Lambda.Factory CoreLParams) (s : Statement) : Bool :=
  (stmtOwnCollect (fun e => [e]) (fun _ => []) s).all fun e =>
    !(e.getConsts.all (!·.hasData)) || opsInstantiated F e

/-- An expression typed in a context with the functions `fns`, or an unannotated variable. -/
private def TypedIn (fns : Lambda.Factory CoreLParams) (e : Expression.Expr) : Prop :=
  (∃ (C : LContext CoreLParams) (ts : TypeSpec.TypeScopes) (τ : LMonoTy), C.functions = fns ∧
    TypeSpec.ExprWellTyped C ts e τ) ∨ ∃ m x, e = .read m x none

/-- An expression `TypedIn` a table agreeing with `F` passes `opsInstantiated F` when it holds no
    datatype value in a constant. -/
private theorem opsIfNoData_of_typedIn {fns F : Lambda.Factory CoreLParams}
    (hag : FnsAgree fns F) {e : Expression.Expr} (h : TypedIn fns e) :
    (!(e.getConsts.all (!·.hasData)) || opsInstantiated F e) = true := by
  cases hd : e.getConsts.all (!·.hasData)
  · rfl
  · simp only [Bool.not_true, Bool.false_or]
    rcases h with ⟨C, ts, τ, rfl, he⟩ | ⟨m, x, rfl⟩
    · exact opsInstantiated_of_exprWellTyped hag he
        (fun c hc => by simpa using List.all_eq_true.1 hd c hc)
    · rfl

/-- A statement whose own expressions are `TypedIn` a table agreeing with `F` passes
    `stmtOpsIfNoData F`. -/
private theorem stmtOpsIfNoData_of {fns F : Lambda.Factory CoreLParams} (hag : FnsAgree fns F)
    {s : Statement} (h : ∀ e ∈ stmtOwnCollect (fun e => [e]) (fun _ => []) s, TypedIn fns e) :
    stmtOpsIfNoData F s = true :=
  List.all_eq_true.2 fun e he => opsIfNoData_of_typedIn hag (h e he)

/-- The expressions a well-typed command reads are `TypedIn` its context's functions. -/
private theorem cmdExprs_typedIn {C : LContext CoreLParams} {P : Program}
    {ts ts' : TypeSpec.TypeScopes} {c : Command} (h : TypeSpec.CmdExtWellTyped C P ts c ts') :
    ∀ e ∈ Statement.cmdExprs c, TypedIn C.functions e := by
  cases h with
  | cmd c _ hc =>
    cases hc <;>
      simp only [Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList, List.mem_singleton,
        List.not_mem_nil, false_imp_iff, forall_const, forall_eq] <;>
      exact .inl ⟨C, _, _, rfl, by assumption⟩
  | call pname tyArgs callArgs proc md σ _ hfind hwf _ hin _ _ _ _ =>
    intro e he
    change e ∈ CallArg.getInputExprs callArgs at he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hj : i < proc.header.inputs.values.length := by
      rw [ListMap.values_length, ← (hwf.argsMatch hfind).inputCount]
      exact hi
    have hx := hin i hi hj
    generalize (CallArg.getInputExprs callArgs)[i] = x at hx ⊢
    split at hx
    · exact .inr ⟨_, _, rfl⟩
    · exact .inl ⟨C, _, _, rfl, hx⟩

/-- The commands of a list the type checker types read expressions `TypedIn` its context's
    functions. -/
private theorem cmdsExprs_typedIn {C : LContext CoreLParams} {P : Program}
    {ts ts' : TypeSpec.TypeScopes} {cs : List Command}
    (h : TypeSpec.CmdExtsWellTyped C P ts cs ts') :
    ∀ c ∈ cs, ∀ e ∈ Statement.cmdExprs c, TypedIn C.functions e := by
  induction h with
  | nil => intro c hc; cases hc
  | cons _ _ _ c cs hc _ ih =>
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact cmdExprs_typedIn hc
    · exact ih d hd

/-- The own expressions of a well-typed statement are `TypedIn` its context's functions. -/
private theorem stmtOwn_typedIn {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeSpec.TypeScopes} {L : List String} {s : Statement}
    (h : TypeSpec.StatementWellTyped P C ts L s ts') :
    ∀ e ∈ stmtOwnCollect (fun e => [e]) (fun _ => []) s, TypedIn C.functions e := by
  cases h with
  | cmd =>
    rename_i hc
    intro e he
    rw [stmtOwnCollect, cmdCollect_of_ft_nil, List.flatMap_singleton'] at he
    exact cmdExprs_typedIn hc e he
  | ite_det =>
    rename_i hc _ _ _
    intro e he
    simp only [stmtOwnCollect, ExprOrNondet.toList, List.flatMap_singleton,
      List.mem_singleton] at he
    subst he
    exact .inl ⟨C, _, _, rfl, hc⟩
  | loop =>
    rename_i hg hm hi _ _
    intro e he
    simp only [stmtOwnCollect, Statement.loopExprs, List.flatMap_singleton', List.mem_append,
      List.mem_map] at he
    rcases he with (he | he) | ⟨q, hq, rfl⟩
    · have hdet : ∀ g : ExprOrNondet Expression, e ∈ g.toList → g = .det e := by
        intro g h; cases g <;> simp_all [ExprOrNondet.toList]
      exact .inl ⟨C, _, _, rfl, hg _ (hdet _ he)⟩
    · exact .inl ⟨C, _, _, rfl, hm _ (Option.mem_toList.1 he)⟩
    · exact .inl ⟨C, _, _, rfl, hi q hq⟩
  | _ => intro e he; simp [stmtOwnCollect, ExprOrNondet.toList] at he

mutual
/-- **Every substatement of a well-typed statement passes `stmtOpsIfNoData F`** when the
    statement's context has the functions `fns` and `fns` agrees with `F`. -/
private theorem stmt_opsIfNoData {P : Program} {fns F : Lambda.Factory CoreLParams}
    (hag : FnsAgree fns F) : ∀ {C : LContext CoreLParams} {ts ts' : TypeSpec.TypeScopes}
      {L : List String} {s : Statement}, TypeSpec.StatementWellTyped P C ts L s ts' →
      C.functions = fns → Stmt.allSubstmts (stmtOpsIfNoData F) s = true
  | _, _, _, _, _, h@(.cmd ..), hf => by
    rw [Stmt.allSubstmts_cmd]; exact stmtOpsIfNoData_of hag (hf ▸ stmtOwn_typedIn h)
  | _, _, _, _, _, h@(.block _ _ _ _ _ _ _ _ _ hb _), hf => by
    rw [Stmt.allSubstmts_block, Bool.and_eq_true]
    exact ⟨stmtOpsIfNoData_of hag (hf ▸ stmtOwn_typedIn h), stmts_opsIfNoData hag hb hf⟩
  | _, _, _, _, _, h@(.ite_det _ _ _ _ _ _ _ _ _ _ _ ht he _), hf => by
    rw [Stmt.allSubstmts_ite, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨stmtOpsIfNoData_of hag (hf ▸ stmtOwn_typedIn h), stmts_opsIfNoData hag ht hf,
      stmts_opsIfNoData hag he hf⟩
  | _, _, _, _, _, h@(.ite_nondet _ _ _ _ _ _ _ _ _ ht he _), hf => by
    rw [Stmt.allSubstmts_ite, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨stmtOpsIfNoData_of hag (hf ▸ stmtOwn_typedIn h), stmts_opsIfNoData hag ht hf,
      stmts_opsIfNoData hag he hf⟩
  | _, _, _, _, _, h@(.loop _ _ _ _ _ _ _ _ _ _ _ _ _ hb _), hf => by
    rw [Stmt.allSubstmts_loop, Bool.and_eq_true]
    exact ⟨stmtOpsIfNoData_of hag (hf ▸ stmtOwn_typedIn h), stmts_opsIfNoData hag hb hf⟩
  | _, _, _, _, _, h@(.exit ..), hf => by
    rw [Stmt.allSubstmts_exit]; exact stmtOpsIfNoData_of hag (hf ▸ stmtOwn_typedIn h)

/-- **Every substatement of a well-typed statement list passes `stmtOpsIfNoData F`** when the
    list's context has the functions `fns` and `fns` agrees with `F`. -/
private theorem stmts_opsIfNoData {P : Program} {fns F : Lambda.Factory CoreLParams}
    (hag : FnsAgree fns F) : ∀ {C : LContext CoreLParams} {ts ts' : TypeSpec.TypeScopes}
      {L : List String} {ss : List Statement}, TypeSpec.StatementsWellTyped P C ts L ss ts' →
      C.functions = fns → Block.allSubstmts (stmtOpsIfNoData F) ss = true
  | _, _, _, _, _, .nil .., _ => Block.allSubstmts_nil _
  | _, _, _, _, _, .cons _ _ _ _ _ _ _ hs hss, hf => by
    rw [Block.allSubstmts_cons, Bool.and_eq_true]
    exact ⟨stmt_opsIfNoData hag hs hf, stmts_opsIfNoData hag hss hf⟩
end

/-! ## The typing contexts along a program's declarations -/

/-- `f` has the name, type parameters, inputs and output of `g`. -/
private def SameSig (f g : LFunc CoreLParams) : Prop :=
  f.name.name = g.name.name ∧ f.typeArgs = g.typeArgs ∧ f.inputs = g.inputs ∧ f.output = g.output

/-- A typing context reached along the declarations of `p` from `initTyContext`: it keeps the
    built-ins and their registered types, and each of its functions is a built-in or has the
    signature of a function `p` declares. -/
private structure ChainCtx (p : Program) (C : LContext CoreLParams) : Prop where
  core : ∀ (nm : String) (f : LFunc CoreLParams), initTyContext.functions[nm]? = some f →
    C.functions[nm]? = some f
  known : KnownTypesExtends initTyContext.knownTypes C.knownTypes
  src : ∀ (nm : String) (f : LFunc CoreLParams), C.functions[nm]? = some f →
    initTyContext.functions[nm]? = some f ∨ ∃ d ∈ p.decls, ∃ g ∈ d.funcs, SameSig f g.toLFunc

/-- `initTyContext` is on the chain. -/
private theorem ChainCtx.init (p : Program) : ChainCtx p initTyContext :=
  ⟨fun _ _ h => h, KnownTypesExtends.refl _, fun _ _ h => .inl h⟩

/-- A context whose functions and known types are those of one on the chain is on it. -/
private theorem ChainCtx.of_eq {p : Program} {C C' : LContext CoreLParams} (h : ChainCtx p C)
    (hf : C'.functions = C.functions) (hk : KnownTypesExtends C.knownTypes C'.knownTypes) :
    ChainCtx p C' :=
  ⟨fun nm f hf' => hf ▸ h.core nm f hf', h.known.trans hk, fun nm f hf' => h.src nm f (hf ▸ hf')⟩

/-- Extending a context on the chain by functions with the signatures of functions `p`
    declares stays on the chain. -/
private theorem ChainCtx.extendedBy {p : Program} {C C' : LContext CoreLParams}
    {new : List (LFunc CoreLParams)} (h : ChainCtx p C)
    (hext : TypeSpec.FactoryExtendedBy (fun f g => g = f) C C' new)
    (hnew : ∀ f ∈ new, ∃ d ∈ p.decls, ∃ g ∈ d.funcs, SameSig f g.toLFunc) : ChainCtx p C' where
  core nm f hf := hext.preserves_old nm f (h.core nm f hf)
  known := by rw [hext.knownTypes_eq]; exact h.known
  src nm f hf := by
    rcases hext.no_other nm (Lambda.FactoryG.getElem?_some_implies_mem hf) with hold | hn
    · obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1
        ((Lambda.FactoryG.mem_iff_getElem?_isSome _ _).1 hold)
      have hg' := hext.preserves_old nm g hg
      rw [hf] at hg'
      cases hg'
      exact h.src nm _ hg
    · obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 hn
      obtain ⟨g, hg, rfl⟩ := hext.contains_new f0 hf0
      rw [hf] at hg
      cases hg
      exact .inr (hnew _ hf0)

/-- A declaration of `p`, other than a datatype block, typed from a context on the chain ends in
    one. -/
private theorem ChainCtx.decl {p : Program} (hdt : ∀ b md, Decl.type (.data b) md ∉ p.decls)
    {C C' : LContext CoreLParams} {ts : TypeSpec.TypeScopes} {d : Decl} (h : ChainCtx p C)
    (hd : d ∈ p.decls) (hw : TypeSpec.DeclWellTyped p C ts d C') : ChainCtx p C' := by
  cases hw with
  | type_con _ _ _ _ hadd =>
    have he := TypeSpec.ContextExtends.of_addKnownTypeWithError hadd
    exact h.of_eq (addKnownTypeWithError_functions_eq _ _ _ _ hadd) he.knownTypes
  | type_data _ _ _ _ _ => exact absurd hd (hdt _ _)
  | func _ _ f md _ _ _ hext =>
    exact h.extendedBy hext fun g hg => by
      rw [List.mem_singleton] at hg
      subst hg
      exact ⟨_, hd, f, by simp [Decl.funcs], rfl, rfl, rfl, rfl⟩
  | recFuncBlock _ _ _ _ funcs md _ _ _ _ _ hfull _ hext _ _ =>
    subst hfull
    exact h.extendedBy hext fun g hg => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg
      exact ⟨_, hd, f, by simpa [Decl.funcs] using hf, rfl, rfl, rfl, rfl⟩
  | _ => exact h

/-- **The typing contexts of a program's procedures and functions are on the chain**, for a
    declaration list of `p` without datatype blocks typed from a context on it: each procedure
    is typed in a context on it, and each declared function is typed in one, with a name the
    context it is added to does not hold. -/
private theorem declsChain {p : Program} (hdt : ∀ b md, Decl.type (.data b) md ∉ p.decls)
    {ts : TypeSpec.TypeScopes} :
    ∀ {C C' : LContext CoreLParams} {ds : List Decl}, TypeSpec.DeclsWellTyped p C ts ds C' →
      (∀ d ∈ ds, d ∈ p.decls) → ChainCtx p C →
      (∀ q md, Decl.proc q md ∈ ds → ∃ Cq, ChainCtx p Cq ∧ TypeSpec.ProcWellTyped p Cq ts q) ∧
      (∀ d ∈ ds, ∀ g ∈ d.funcs, ∃ Ck Cg, ChainCtx p Ck ∧ ChainCtx p Cg ∧
        g.name.name ∉ Ck.functions ∧ TypeSpec.FuncWellTyped Cg ts g)
  | _, _, _, .nil .., _, _ => ⟨fun _ _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | C, _, _, .cons _ C₁ _ _ d ds hd hds, hmem, hC => by
    have hd' : d ∈ p.decls := hmem d List.mem_cons_self
    obtain ⟨ihp, ihf⟩ := declsChain hdt hds (fun d' h => hmem d' (List.mem_cons_of_mem _ h))
      (hC.decl hdt hd' hd)
    refine ⟨fun q md hq => ?_, fun d' hd'' g hg => ?_⟩
    · rcases List.mem_cons.1 hq with heq | hq
      · subst heq
        cases hd with
        | proc _ _ _ hp => exact ⟨C, hC, hp⟩
      · exact ihp q md hq
    · rcases List.mem_cons.1 hd'' with rfl | hd''
      · cases hd with
        | func _ _ f md _ hfresh hft _ =>
          simp only [Decl.funcs, List.mem_singleton] at hg
          subst hg
          exact ⟨C, C, hC, hC, hfresh, hft⟩
        | recFuncBlock Cstub _ _ funcs md stubs _ _ hfresh _ hstubs _ hstubExt _ hft _ =>
          simp only [Decl.funcs] at hg
          refine ⟨C, Cstub, hC, hC.extendedBy hstubExt fun f hf => ?_, hfresh g hg, hft g hg⟩
          subst hstubs
          obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hf
          exact ⟨_, hd', g', by simpa [Decl.funcs] using hg', rfl, rfl, rfl, rfl⟩
        | _ => simp [Decl.funcs] at hg
      · exact ihf d' hd'' g hg

/-- The names of `p`'s declarations of kind `func` are the names of the functions those
    declarations declare. -/
private theorem programNamesOfKind_func (l : List Decl) :
    (l.filter fun d => TypeSpec.declNameKind d == .func).flatMap Decl.names =
      ((l.filter fun d => TypeSpec.declNameKind d == .func).flatMap Decl.funcs).map (·.name) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.filter_cons]
    split
    · rename_i hk
      rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih]
      congr 1
      cases d <;> simp_all [TypeSpec.declNameKind, Decl.kind, Decl.names, Decl.funcs, Decl.name]
    · exact ih

/-- **Functions `p` declares with the same name are the same**, when `p`'s function names are
    distinct. -/
private theorem funcs_unique {p : Program}
    (hnd : (TypeSpec.programNamesOfKind p .func).Nodup) {d d' : Decl} (hd : d ∈ p.decls)
    (hd' : d' ∈ p.decls) {g g' : Function} (hg : g ∈ d.funcs) (hg' : g' ∈ d'.funcs)
    (hn : g.name.name = g'.name.name) : g = g' := by
  unfold TypeSpec.programNamesOfKind at hnd
  rw [programNamesOfKind_func] at hnd
  have hmem : ∀ {d : Decl} {g : Function}, d ∈ p.decls → g ∈ d.funcs →
      g ∈ (p.decls.filter fun d => TypeSpec.declNameKind d == .func).flatMap Decl.funcs := by
    intro d g hd hg
    refine List.mem_flatMap.2 ⟨d, List.mem_filter.2 ⟨hd, ?_⟩, hg⟩
    cases d <;> simp_all [TypeSpec.declNameKind, Decl.kind, Decl.funcs]
  refine List.nodup_map_injOn hnd (hmem hd hg) (hmem hd' hg') ?_
  have hid : ∀ a b : Expression.Ident, a.name = b.name → a = b := by
    intro a b h; cases a; cases b; simp_all
  exact hid _ _ hn

/-- **The functions of a context on the chain agree with the factory the symexec phase explores
    under** (`FnsAgree`), for a program well typed from `initTyContext` that declares no
    datatype, run without extra functions: a function both hold under a name is a built-in in
    both, or a function the program declares, in the factory up to its attributes. -/
private theorem fnsAgree_of_chain {options : VerifyOptions} {p : Program} {E : Env}
    {ts0 : TypeSpec.TypeScopes} (hpwt : TypeSpec.ProgramWellTyped initTyContext ts0 p)
    (hdt : ∀ b md, Decl.type (.data b) md ∉ p.decls)
    (hE : symExecDeclEnv options p Lambda.FactoryG.default = some E) {C : LContext CoreLParams}
    (hC : ChainCtx p C) : FnsAgree C.functions E.exprEnv.config.factory := by
  obtain ⟨hnd, C', hds⟩ := hpwt
  obtain ⟨-, hfns⟩ := declsChain hdt hds (fun _ h => h) (ChainCtx.init p)
  have hinit : initTyContext.functions = Core.Factory := rfl
  have hfresh : ∀ d ∈ p.decls, ∀ g ∈ d.funcs, initTyContext.functions[g.name.name]? = none := by
    intro d hd g hg
    obtain ⟨Ck, -, hk, -, hn, -⟩ := hfns d hd g hg
    cases h : initTyContext.functions[g.name.name]? with
    | none => rfl
    | some f => exact absurd (Lambda.FactoryG.getElem?_some_implies_mem (hk.core _ _ h)) hn
  have hsigD : ∀ d ∈ p.decls, ∀ g ∈ d.funcs,
      (∀ t ∈ g.inputs.values, t.freeVars ⊆ g.typeArgs) ∧ g.output.freeVars ⊆ g.typeArgs ∧
      ∃ ks : Lambda.KnownTypes, ks["arrow"]? = some 2 ∧ g.output.knownInstance ks = true := by
    intro d hd g hg
    obtain ⟨-, Cg, -, hcg, -, hft⟩ := hfns d hd g hg
    exact ⟨fun t ht v hv => hft.noUndeclaredVars v
        (mem_freeVars_mkArrow'_input g.output v _ t ht hv),
      fun v hv => hft.noUndeclaredVars v (mem_freeVars_mkArrow'_output g.output v _ hv),
      Cg.knownTypes, hcg.known _ _ initTyContext_arrow_bool.1,
      LMonoTy.wellKinded_knownInstance _ _ (hft.signatureWellKinded _ List.mem_cons_self)⟩
  have hsigC : ∀ f ∈ initTyContext.functions.toArray,
      (∀ t ∈ f.inputs.values, t.freeVars ⊆ f.typeArgs) ∧ f.output.freeVars ⊆ f.typeArgs ∧
      ∃ ks : Lambda.KnownTypes, ks["arrow"]? = some 2 ∧ f.output.knownInstance ks = true := by
    intro f hf
    have hwf := Core.WFFactory.toFactory_wf.lfuncs_wf f hf
    exact ⟨fun t ht v hv => hwf.inputs_typevars_in_typeArgs t ht hv,
      fun v hv => hwf.output_typevars_in_typeArgs hv, initTyContext.knownTypes,
      initTyContext_arrow_bool.1, factorySigsKnown_init.2 f hf _ List.mem_cons_self⟩
  intro nm f fn hf hfn
  have hfnm := Lambda.FactoryG.getElem?_name hfn
  have hfm := Lambda.FactoryG.getElem?_name hf
  rcases symExecDeclEnv_factory_mem hE hdt fn (Lambda.FactoryG.getElem?_is_some_implies_mem hfn)
    with hcore | ⟨g', a, rfl, hg'⟩
  · have hcF : initTyContext.functions[nm]? = some fn := by
      rw [hinit, ← hfnm]; exact Lambda.FactoryG.getElem?_of_mem_toArray _ fn hcore
    rcases hC.src nm f hf with hcf | ⟨d, hd, g, hg, hsame⟩
    · rw [hcF] at hcf
      cases hcf
      exact ⟨rfl, rfl, rfl, hsigC _ (hinit ▸ hcore)⟩
    · have h1 : g.name.name = nm := by
        have hn := hsame.1
        simp only [LFuncDefined.toLFunc] at hn
        rw [← hn, hfm]
      have hfr := hfresh d hd g hg
      rw [h1, hcF] at hfr
      cases hfr
  · rcases hg' with hmore | ⟨d', hd', g, hg, rfl⟩
    · simp at hmore
    · have hnm : g.name.name = nm := hfnm
      rcases hC.src nm f hf with hcf | ⟨d, hd, g0, hg0, hsame⟩
      · have := hfresh d' hd' g hg
        rw [hnm, hcf] at this
        cases this
      · have hgg := funcs_unique (hnd .func) hd hd' hg0 hg (by
          have h1 := hsame.1
          simp only [LFuncDefined.toLFunc] at h1
          rw [← h1, hfm, hnm])
        subst hgg
        obtain ⟨-, hta, hin, hout⟩ := hsame
        obtain ⟨h1, h2, h3⟩ := hsigD d hd g0 hg0
        simp only [LFuncDefined.toLFunc] at hta hin hout
        refine ⟨hta.symm, hin.symm, hout.symm, ?_, ?_, ?_⟩
        · rw [hta, hin]; exact h1
        · rw [hta, hout]; exact h2
        · rw [hout]; exact h3

/-! ## The statements a run executes, and the bodies of functions -/

/-- Statements of commands whose expressions are `TypedIn` a table agreeing with `F` pass
    `stmtOpsIfNoData F`. -/
private theorem cmds_opsIfNoData {fns F : Lambda.Factory CoreLParams} (hag : FnsAgree fns F)
    {l : List (Imperative.Cmd Expression)} (h : ∀ c ∈ l, ∀ e ∈ c.readExprs, TypedIn fns e) :
    Block.allSubstmts (stmtOpsIfNoData F) (l.map (fun c => Stmt.cmd (CmdExt.cmd c))) = true := by
  induction l with
  | nil => exact Block.allSubstmts_nil _
  | cons c l ih =>
    simp only [List.map_cons, Block.allSubstmts_cons, Stmt.allSubstmts_cmd, Bool.and_eq_true]
    refine ⟨stmtOpsIfNoData_of hag fun e he => ?_, ih fun d hd => h d (List.mem_cons_of_mem _ hd)⟩
    rw [stmtOwnCollect, cmdCollect_of_ft_nil, List.flatMap_singleton'] at he
    exact h c List.mem_cons_self e he

/-- **The contract-wrapped statements of a procedure pass `stmtOpsOK`** under the factory the
    symexec phase explores under (`symExecDeclEnv`), for a program well typed from
    `initTyContext` that declares no datatype, run without extra functions, when those
    statements hold no datatype value in a constant (`stmtNoDataLits`). -/
theorem symExecDeclEnv_stmtOpsOK_of_typed {options : VerifyOptions} {p : Program} {E : Env}
    {ts0 : TypeSpec.TypeScopes} (hpwt : TypeSpec.ProgramWellTyped initTyContext ts0 p)
    (hdt : ∀ b md, Decl.type (.data b) md ∉ p.decls)
    (hE : symExecDeclEnv options p Lambda.FactoryG.default = some E)
    {q : Procedure} {md : MetaData Expression} (hmem : Decl.proc q md ∈ p.decls)
    {body : List Statement} {opq : Bool} (hb : q.body = .structured body opq)
    (hlit : Block.allSubstmts stmtNoDataLits (q.contractWrapped body) = true) :
    Block.allSubstmts (stmtOpsOK E.exprEnv.config.factory) (q.contractWrapped body) = true := by
  have hds := hpwt.2.choose_spec
  obtain ⟨hprocs, -⟩ := declsChain hdt hds (fun _ h => h) (ChainCtx.init p)
  obtain ⟨Cq, hCq, hproc⟩ := hprocs q md hmem
  have hag := fnsAgree_of_chain hpwt hdt hE hCq
  have hbody := hproc.bodyTyped
  rw [hb] at hbody
  cases hbody with
  | structured =>
    rename_i hss
    have hops : Block.allSubstmts (stmtOpsIfNoData E.exprEnv.config.factory)
        (q.contractWrapped body) = true := by
      rw [contractWrapped_eq, Block.allSubstmts_append, Block.allSubstmts_append,
        Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨cmds_opsIfNoData hag ?_, stmts_opsIfNoData hag hss rfl⟩, cmds_opsIfNoData hag ?_⟩
      · intro c hc e he
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
        simp only [HasPassiveCmds.assume, Imperative.Cmd.readExprs, List.mem_singleton] at he
        subst he
        exact .inl ⟨Cq, _, _, rfl, hproc.preconditionsTyped _ (by
          rw [ListMap.values_eq_map_snd]; exact List.mem_map_of_mem hx)⟩
      · intro c hc e he
        obtain ⟨⟨l, ch⟩, hx, rfl⟩ := List.mem_map.1 hc
        cases hattr : ch.attr with
        | Free =>
          simp only [hattr, HasPassiveCmds.assume, Imperative.Cmd.readExprs,
            List.mem_singleton] at he
          subst he
          exact .inl ⟨Cq, ts0, _, rfl, TypeSpec.ExprWellTyped.tt _ ts0⟩
        | Default =>
          simp only [hattr, HasPassiveCmds.assert, Imperative.Cmd.readExprs,
            List.mem_singleton] at he
          subst he
          exact .inl ⟨Cq, _, _, rfl, hproc.postconditionsTyped _ (by
            rw [ListMap.values_eq_map_snd]; exact List.mem_map_of_mem hx)⟩
    refine Block.allSubstmts_of2 (fun s h1 h2 => ?_) _ hlit hops
    unfold stmtNoDataLits at h1
    unfold stmtOpsIfNoData at h2
    unfold stmtOpsOK
    rw [List.all_eq_true] at h1 h2 ⊢
    intro e he
    have := h2 e he
    rw [h1 e he] at this
    simpa using this

/-- **The wrapped CFG of a procedure passes `opsInstantiated`** under the factory the symexec
    phase explores under (`symExecDeclEnv`), for a program well typed from `initTyContext` that
    declares no datatype, run without extra functions, when the wrapped CFG's commands and
    conditional jumps hold no datatype value in a constant. -/
private theorem symExecDeclEnv_cfgOpsOK_of_typed {options : VerifyOptions} {p : Program} {E : Env}
    {ts0 : TypeSpec.TypeScopes} (hpwt : TypeSpec.ProgramWellTyped initTyContext ts0 p)
    (hdt : ∀ b md, Decl.type (.data b) md ∉ p.decls)
    (hE : symExecDeclEnv options p Lambda.FactoryG.default = some E)
    {q : Procedure} {md : MetaData Expression} (hmem : Decl.proc q md ∈ p.decls)
    {g : Core.DetCFG} {o : Bool} (hb : q.body = .cfg g o)
    (hlit : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all
      (fun e => e.getConsts.all (!·.hasData)) = true) :
    (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all
      (opsInstantiated E.exprEnv.config.factory) = true := by
  have hds := hpwt.2.choose_spec
  obtain ⟨hprocs, -⟩ := declsChain hdt hds (fun _ h => h) (ChainCtx.init p)
  obtain ⟨Cq, hCq, hproc⟩ := hprocs q md hmem
  have hag := fnsAgree_of_chain hpwt hdt hE hCq
  have htt : TypedIn Cq.functions HasBool.tt :=
    .inl ⟨Cq, ts0, _, rfl, TypeSpec.ExprWellTyped.tt _ ts0⟩
  have hbody := hproc.bodyTyped
  rw [hb] at hbody
  cases hbody with
  | cfg _ R Γ _ hW =>
  have hty : ∀ e ∈ ContextualRewrite.cfgExprs (wrapProcCFG q g), TypedIn Cq.functions e := by
    intro e he
    rcases mem_cfgExprs_wrapProcCFG he with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, -, rfl⟩ |
      ⟨lb, hlb, ⟨c, hc, he⟩ | ⟨lt, lf, md, ht⟩⟩
    · exact htt
    · exact .inl ⟨Cq, _, _, rfl, hproc.preconditionsTyped _ (by
        rw [ListMap.values_eq_map_snd]; exact List.mem_map_of_mem hx)⟩
    · exact .inl ⟨Cq, _, _, rfl, hproc.postconditionsTyped _ (by
        rw [ListMap.values_eq_map_snd]; exact List.mem_map_of_mem hx)⟩
    · have hlk := List.lookup_of_mem_nodup _ hW.labelsNodup lb.1 lb.2 hlb
      by_cases hR : R lb.1
      · obtain ⟨ts', hcs, -⟩ := hW.blocksTyped _ _ hR hlk
        exact cmdsExprs_typedIn hcs c hc e he
      · obtain ⟨ts', hcs, -⟩ := hW.othersTyped _ _ hR hlk
        exact cmdsExprs_typedIn hcs c hc e he
    · have hlk := List.lookup_of_mem_nodup _ hW.labelsNodup lb.1 lb.2 hlb
      by_cases hR : R lb.1
      · obtain ⟨ts', -, htw⟩ := hW.blocksTyped _ _ hR hlk
        rw [ht] at htw
        cases htw with
        | condGoto _ _ _ _ hwe _ _ _ _ => exact .inl ⟨Cq, _, _, rfl, hwe⟩
      · obtain ⟨ts', -, hg⟩ := hW.othersTyped _ _ hR hlk
        exact .inl ⟨Cq, _, _, rfl, hg _ _ _ _ ht⟩
  rw [List.all_eq_true] at hlit ⊢
  intro e he
  have h := opsIfNoData_of_typedIn hag (hty e he)
  rw [hlit e he] at h
  simpa using h

/-- **The factory the symexec phase explores under meets `ExplorerFactoryOK` for a well-typed
    program** (`TypeSpec.ProgramWellTyped` from `initTyContext`, in global scopes that bind
    nothing), run without extra functions, that declares no datatype and only monomorphic
    functions, whose bodies hold no datatype value in a constant: each declared function is well
    formed (`TypeSpec.lfuncWF_of_funcWellTyped`) and meets `UserFuncGround`, its body annotating
    operators at instances of the factory's functions (`fnsAgree_of_chain`). -/
theorem symExecDeclEnv_explorerFactoryOK_of_typed {options : VerifyOptions} {p : Program}
    {E : Env} {ts0 : TypeSpec.TypeScopes}
    (hpwt : TypeSpec.ProgramWellTyped initTyContext ts0 p) (hts0 : ∀ x, ts0.find? x = none)
    (hE : symExecDeclEnv options p Lambda.FactoryG.default = some E)
    (hdt : ∀ b md, Decl.type (.data b) md ∉ p.decls)
    (hmono : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, f.typeArgs = [])
    (hlit : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, ∀ body, f.body = some body →
      ∀ c ∈ body.getConsts, c.hasData = false) :
    ExplorerFactoryOK E.exprEnv.config.factory := by
  obtain ⟨-, hfns⟩ := declsChain hdt hpwt.2.choose_spec (fun _ h => h) (ChainCtx.init p)
  refine symExecDeclEnv_explorerFactoryOK hE hdt fun g hg => ?_
  rcases hg with hd | ⟨d, hd, f, hf, rfl⟩
  · simp at hd
  · obtain ⟨-, Cg, -, hcg, -, hft⟩ := hfns d hd f hf
    exact ⟨TypeSpec.lfuncWF_of_funcWellTyped hts0 hft (hmono d hd f hf),
      userFuncGround_of_typed hft (hmono d hd f hf) rfl hft.notConstr fun body hb =>
        opsInstantiated_of_exprWellTyped (fnsAgree_of_chain hpwt hdt hE hcg) (hft.bodyTyped body hb)
          (hlit d hd f hf body hb)⟩

end -- public section

end Core.SymExec
