/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Typing.Spec.TypeSpecShared
public import Strata.Languages.Core.Program
public import Strata.Languages.Core.WF
public import Strata.DL.Imperative.CFGDominatorsProps
public import Strata.Util.Relations
public import Strata.DL.Lambda.Denote.LExprAnnotated
public import Strata.DL.Lambda.LTyWFSpec

/-! ## Typing relation: well-typedness of commands, statements, procedures, functions and programs

These relations describe the annotated program that type checking outputs. The
typechecker spec in `ProgramTypeSpec` and the files beside it describes the
program as the user wrote it, which is the checker's input.
Each level pairs its typechecker spec relations with one typing relation:

| Level | Typechecker spec (input) | Typing relation (output) |
|---|---|---|
| Expression | `HasType C Γ (instAnnots Δ e)` | `ExprWellTyped` |
| Command | `CmdHasType` | `CmdWellTyped` |
| Command with calls | `CmdExtHasType` | `CmdExtWellTyped` |
| Statement | `StatementHasType` | `StatementWellTyped` |
| Statements | `StatementsHasType` | `StatementsWellTyped` |
| Procedure body | `ProcBodyHasType` | `ProcBodyWellTyped` |
| Procedure | `ProcHasTypeExact`, `ProcHasType` | `ProcWellTyped` |
| Function | `FuncHasTypeExact`, `FuncHasType` | `FuncWellTyped` |
| Declaration | `DeclHasType` | `DeclWellTyped` |
| Declarations | `DeclsHasType` | `DeclsWellTyped` |
| Program | `ProgramHasType` | `ProgramWellTyped` |

The two kinds differ in what they type and in what they check:
* The spec types the program as written, with Lambda's `HasType`, in a
  `TContext` that has type synonyms, and threads `Δ`,
  the written type variables in scope. The typing relation types the annotated
  output with `HasTypeA`, over `TypeScopes` only, with no synonyms and no `Δ`.
* Only the spec checks what the user wrote: `WrittenAnnotsOk`, `AnnotsInScope`,
  and the renaming of reserved type parameters (the `*AlphaVariant` relations).
  The typing relation also leaves out the cross-kind name conditions.

Datatype blocks are registered with `LContext.addMutualBlock`. -/

namespace Core
namespace TypeSpec

open Lambda LExpr Imperative
open Strata.Util (HMaps)

public section

/-- `e` has the annotated type `mty`, its binder and operator annotations use registered type
    constructors, and its annotations and datatype values agree with the variable scopes `ts`
    and the function table of `C`. -/
@[expose] def ExprWellTyped (C : LContext CoreLParams) (ts : TypeScopes) (e : Expression.Expr)
    (mty : LMonoTy) : Prop :=
  LExpr.HasTypeA [] e mty ∧ AnnotsKnown C e ∧ ScopesAnnotAgree C ts e

/-- Well-typedness of imperative commands from variable scopes `ts` to `ts'`. -/
inductive CmdWellTyped (C : LContext CoreLParams) :
    TypeScopes → Cmd Expression → TypeScopes → Prop where
  /-- `var x : T := e` declares a new `x` at the well-kinded monotype `T` of `e`, where `x` is not
      free in `e`. -/
  | init_det : ∀ ts x (xty : LTy) e mty md ts',
      ts.find? x = none →
      x ∉ HasFvars.getFvars (P := Expression) e →
      xty = .forAll [] mty →
      C.WellKindedTy mty →
      ExprWellTyped C ts e mty →
      HMaps.Equiv ts' (ts.insert x (.forAll [] mty)) →
      CmdWellTyped C ts (.init x xty (.det e) md) ts'
  /-- `var x : T := *` declares a new `x` at the well-kinded monotype `T`. -/
  | init_nondet : ∀ ts x (xty : LTy) mty md ts',
      ts.find? x = none →
      xty = .forAll [] mty →
      C.WellKindedTy mty →
      HMaps.Equiv ts' (ts.insert x (.forAll [] mty)) →
      CmdWellTyped C ts (.init x xty .nondet md) ts'
  /-- `x := e` assigns to a declared `x` of monotype `mty` an `e` of that type. -/
  | set_det : ∀ ts x mty e md ts',
      ts.find? x = some (.forAll [] mty) →
      ExprWellTyped C ts e mty →
      HMaps.Equiv ts' ts →
      CmdWellTyped C ts (.set x (.det e) md) ts'
  /-- `x := *` havocs a declared `x` of a monotype. -/
  | set_nondet : ∀ ts x mty md ts',
      ts.find? x = some (.forAll [] mty) →
      HMaps.Equiv ts' ts →
      CmdWellTyped C ts (.set x .nondet md) ts'
  /-- `assert l e` checks a boolean `e`. -/
  | assert : ∀ ts l e md ts',
      ExprWellTyped C ts e .bool →
      HMaps.Equiv ts' ts →
      CmdWellTyped C ts (.assert l e md) ts'
  /-- `check l e` checks a boolean `e`, which is not assumed afterwards. -/
  | check : ∀ ts l e md ts',
      ExprWellTyped C ts e .bool →
      HMaps.Equiv ts' ts →
      CmdWellTyped C ts (.check l e md) ts'
  /-- `assume l e` assumes a boolean `e`. -/
  | assume : ∀ ts l e md ts',
      ExprWellTyped C ts e .bool →
      HMaps.Equiv ts' ts →
      CmdWellTyped C ts (.assume l e md) ts'
  /-- `cover l e` covers a boolean `e`. -/
  | cover : ∀ ts l e md ts',
      ExprWellTyped C ts e .bool →
      HMaps.Equiv ts' ts →
      CmdWellTyped C ts (.cover l e md) ts'

/-- Well-typedness of extended commands from variable scopes `ts` to `ts'`. -/
inductive CmdExtWellTyped (C : LContext CoreLParams) (P : Program) :
    TypeScopes → Command → TypeScopes → Prop where
  /-- An imperative command is typed by `CmdWellTyped`. -/
  | cmd : ∀ ts c ts',
      CmdWellTyped C ts c ts' →
      CmdExtWellTyped C P ts (.cmd c) ts'
  /-- A well-formed call (`WF.WFcallProp`) of a procedure of `P` whose formals, instantiated by
      `σ`, are the types of its arguments and of its declared left-hand sides. The call stores,
      for each type parameter of the procedure in order, the monotype `σ` sends it to, and each
      stored type argument (a `forAll []` monotype, as the premise above forces) is well
      kinded. -/
  | call : ∀ ts (pname : String) tyArgs callArgs proc md (σ : List (TyIdentifier × LMonoTy)) ts',
      Program.Procedure.find? P pname = some proc →
      WF.WFcallProp P pname callArgs →
      (∀ v, v ∈ CallArg.getLhs callArgs → (ts.find? v).isSome) →
      (∀ i (hi : i < (CallArg.getInputExprs callArgs).length)
           (hj : i < proc.header.inputs.values.length),
        match (CallArg.getInputExprs callArgs)[i] with
        | .read _ x none => ts.find? x =
            some (.forAll [] (LMonoTy.subst (HMaps.ofScopes [σ]) (proc.header.inputs.values[i])))
        | e => ExprWellTyped C ts e
            (LMonoTy.subst (HMaps.ofScopes [σ]) (proc.header.inputs.values[i]))) →
      (∀ i (hi : i < (CallArg.getLhs callArgs).length)
           (hj : i < proc.header.outputs.values.length),
        ts.find? ((CallArg.getLhs callArgs)[i]) =
          some (.forAll [] (LMonoTy.subst (HMaps.ofScopes [σ]) (proc.header.outputs.values[i])))) →
      tyArgs = some (proc.header.typeArgs.map
        (fun a => .forAll [] (LMonoTy.subst (HMaps.ofScopes [σ]) (.ftvar a)))) →
      (∀ tys, tyArgs = some tys → ∀ ty ∈ tys, C.WellKindedTy ty.toMonoTypeUnsafe) →
      HMaps.Equiv ts' ts →
      CmdExtWellTyped C P ts (.call pname tyArgs callArgs md) ts'

/-- The kind of a declaration, counting a recursive function block as functions. -/
@[expose] def declNameKind (d : Decl) : DeclKind :=
  match d with
  | .recFuncBlock _ _ => .func
  | d => d.kind

/-- The names declared in `P` by declarations of kind `k`. -/
@[expose] def programNamesOfKind (P : Program) (k : DeclKind) : List Expression.Ident :=
  (P.decls.filter (fun d => declNameKind d == k)).flatMap Decl.names

mutual

/-- Well-typedness of statements: under program `P`, in context `C`, from variable scopes
    `ts` and enclosing block labels `L`, to `ts'`. Statements declare no types, so `C` is the
    same for every statement. -/
inductive StatementWellTyped (P : Program) :
    LContext CoreLParams → TypeScopes → List String → Statement → TypeScopes → Prop where
  /-- An extended command typed by `CmdExtWellTyped`. -/
  | cmd : ∀ C ts L c ts',
      CmdExtWellTyped C P ts c ts' →
      StatementWellTyped P C ts L (.cmd c) ts'
  /-- A block whose label is not an enclosing one and whose body is typed with its label
      enclosing; its declarations end with it. -/
  | block : ∀ C ts ts_body L label body md ts',
      label ∉ L →
      StatementsWellTyped P C ts (label :: L) body ts_body →
      HMaps.Equiv ts' ts →
      StatementWellTyped P C ts L (.block label body md) ts'
  /-- A conditional on a boolean with typed branches. -/
  | ite_det : ∀ C ts ts_t ts_e L cond thenb elseb md ts',
      ExprWellTyped C ts cond .bool →
      StatementsWellTyped P C ts L thenb ts_t →
      StatementsWellTyped P C ts L elseb ts_e →
      HMaps.Equiv ts' ts →
      StatementWellTyped P C ts L (.ite (.det cond) thenb elseb md) ts'
  /-- A nondeterministic choice between typed branches. -/
  | ite_nondet : ∀ C ts ts_t ts_e L thenb elseb md ts',
      StatementsWellTyped P C ts L thenb ts_t →
      StatementsWellTyped P C ts L elseb ts_e →
      HMaps.Equiv ts' ts →
      StatementWellTyped P C ts L (.ite .nondet thenb elseb md) ts'
  /-- A loop with a boolean guard if deterministic, an integer measure if any, boolean invariants
      and a typed body. -/
  | loop : ∀ C ts ts_body L guard measure invariants body md ts',
      (∀ g, guard = .det g → ExprWellTyped C ts g .bool) →
      (∀ m, measure = some m → ExprWellTyped C ts m .int) →
      (∀ p, p ∈ invariants → ExprWellTyped C ts p.2 .bool) →
      StatementsWellTyped P C ts L body ts_body →
      HMaps.Equiv ts' ts →
      StatementWellTyped P C ts L (.loop guard measure invariants body md) ts'
  /-- An exit to an enclosing block. -/
  | exit : ∀ C ts L label md ts',
      label ∈ L →
      HMaps.Equiv ts' ts →
      StatementWellTyped P C ts L (.exit label md) ts'

/-- Well-typedness of statement lists in context `C`, threading variable scopes. -/
inductive StatementsWellTyped (P : Program) :
    LContext CoreLParams → TypeScopes → List String → List Statement → TypeScopes → Prop where
  /-- The empty list keeps the scopes. -/
  | nil : ∀ C ts L ts',
      HMaps.Equiv ts' ts →
      StatementsWellTyped P C ts L [] ts'
  /-- The first statement is typed, then the rest from its output. -/
  | cons : ∀ C ts ts' ts'' L s ss,
      StatementWellTyped P C ts L s ts' →
      StatementsWellTyped P C ts' L ss ts'' →
      StatementsWellTyped P C ts L (s :: ss) ts''

end

/-- Well-typedness of a list of extended commands (base commands and calls) from variable scopes
    `ts` to `ts'`: each command types from the scopes the one before it ends in, so a variable a
    command declares is in scope for the commands after it. -/
inductive CmdExtsWellTyped (C : LContext CoreLParams) (P : Program) :
    TypeScopes → List Command → TypeScopes → Prop where
  /-- The empty list ends in the scopes it starts in. -/
  | nil : ∀ ts ts',
      HMaps.Equiv ts' ts →
      CmdExtsWellTyped C P ts [] ts'
  /-- The first command types from `ts` to `ts'`, then the rest from `ts'`. -/
  | cons : ∀ ts ts' ts'' c cs,
      CmdExtWellTyped C P ts c ts' →
      CmdExtsWellTyped C P ts' cs ts'' →
      CmdExtsWellTyped C P ts (c :: cs) ts''

/-- Well-typedness of the transfer at the end of a control-flow graph block. `ts` are the scopes
    the block's commands end in, `R` is the set of labels a run can reach, and `Γ t` are the scopes
    a run is in when it enters the block labeled `t`. -/
inductive TransferWellTyped (C : LContext CoreLParams) (R : String → Prop)
    (Γ : String → TypeScopes) (ts : TypeScopes) : TransferCmd String Expression → Prop where
  /-- A conditional jump has a boolean guard, and both targets are in `R`. Every variable in
      scope at a target is in scope at the jump, at the same type (`ScopeExtends (Γ lt) ts`), so
      the store, which matches the scopes at the jump, also matches the target's scopes. -/
  | condGoto : ∀ p lt lf md,
      ExprWellTyped C ts p .bool →
      R lt → R lf →
      ScopeExtends (Γ lt) ts → ScopeExtends (Γ lf) ts →
      TransferWellTyped C R Γ ts (.condGoto p lt lf md)
  /-- `finish` ends the run, so nothing about it needs typing. -/
  | finish : ∀ md, TransferWellTyped C R Γ ts (.finish md)
  /-- A nondeterministic jump has no guard; both targets are in `R`, and their scopes extend the
      scopes at the jump, as for a conditional jump. -/
  | nondetGoto : ∀ lt lf md,
      R lt → R lf →
      ScopeExtends (Γ lt) ts → ScopeExtends (Γ lf) ts →
      TransferWellTyped C R Γ ts (.nondetGoto lt lf md)

/-- The local `x` is declared by a block `d` of `g` other than `t` that dominates `t`: every walk
    along the successor map from the entry to `t` visits `d`. -/
@[expose] def CFGDeclaredAbove (g : DetCFG) (x : Expression.Ident) (t : String) : Prop :=
  ∃ d bd, g.blocks.lookup d = some bd ∧ x ∈ WF.blockInitVars bd ∧ d ≠ t ∧
    Imperative.CFG.WalkDominates g.succMap g.entry d t

/-- No block of `g` with a label in `R` that declares a local reaches, along `g`'s jumps and in one
    or more steps, a block with a label in `R`, itself included, that declares the same local. -/
@[expose] def CFGInitsOnce (g : DetCFG) (R : String → Prop) : Prop :=
  ∀ t u bt bu x, R t → R u → g.blocks.lookup t = some bt → g.blocks.lookup u = some bu →
    x ∈ WF.blockInitVars bt → x ∈ WF.blockInitVars bu →
    ∀ v, Imperative.CFG.Jump g t v → ¬ ReflTrans (Imperative.CFG.Jump g) v u

/-- Well-typedness of a control-flow graph `g` under program `P` and context `C`. `ts` are the
    procedure's body scopes (its inputs, outputs and `old` values), `R` is a set of labels, and
    `Γ t` are the scopes a run is in when it enters the block labeled `t`.

    `R` contains the entry, and every jump from a block in `R` targets a label in `R`
    (`TransferWellTyped`). A run starts at the entry and moves only by these jumps, so it never
    leaves `R`, so the run conditions are stated only for blocks in `R`; every label in `R` is
    reached from the entry (`scopesReachable`), so `R` is exactly the set of labels a run can
    reach. Six fields constrain the whole graph, for facts about every block such as the
    variables it reads and the labels it jumps to. `initsOnce` lets a run declare each local at
    most once.

    Each condition is about one block or one jump, except `initsOnce`, `scopesReachable` and
    `scopesDominated`, which are about paths.
    Locals are scoped by dominance: a local in scope where a block in `R` starts is declared by a
    block that dominates it (`scopesDominated`). -/
structure CFGWellTypedWith (P : Program) (C : LContext CoreLParams) (ts : TypeScopes)
    (g : DetCFG) (R : String → Prop) (Γ : String → TypeScopes) : Prop where
  /-- A run starts at the entry, so the entry is in `R`. -/
  entryReachable : R g.entry
  /-- Every variable in scope at the entry is a body variable, at its body type: the run starts
      from a store that matches the body scopes. -/
  entryScope : ScopeExtends (Γ g.entry) ts
  /-- Every block in `R` has the body variables in scope at their body types, so that the store
      still matches the body scopes when the run finishes. -/
  scopesKeepBody : ∀ t, R t → ScopeExtends ts (Γ t)
  /-- The commands of each block in `R` type from the block's scopes, and its transfer types in
      the scopes those commands end in. -/
  blocksTyped : ∀ t b, R t → g.blocks.lookup t = some b →
    ∃ ts', CmdExtsWellTyped C P (Γ t) b.cmds ts' ∧ TransferWellTyped C R Γ ts' b.transfer
  /-- The labels are distinct. -/
  labelsNodup : (g.blocks.map (·.1)).Nodup
  /-- Every variable in scope at a block in `R` is a body variable, at its body type, or a local
      that some block of the graph declares. -/
  scopesBounded : ∀ t, R t → ∀ x ty, (Γ t).find? x = some ty →
    ts.find? x = some ty ∨ x ∈ HasVarsImp.definedVars (P := Expression) g false
  /-- The commands of each block outside `R` type from the body scopes, and its guard is a
      boolean in the scopes those commands end in. -/
  othersTyped : ∀ t b, ¬ R t → g.blocks.lookup t = some b →
    ∃ ts', CmdExtsWellTyped C P ts b.cmds ts' ∧
      ∀ p lt lf md, b.transfer = .condGoto p lt lf md → ExprWellTyped C ts' p .bool
  /-- Each loop invariant of a block is a boolean in the scopes the block starts in: `Γ t` for a
      block in `R`, the body scopes for any other. -/
  invariantsTyped : ∀ t b, g.blocks.lookup t = some b →
    ∀ e, .expr e ∈ b.md.loopInvariantValues →
      (R t → ExprWellTyped C (Γ t) e .bool) ∧ (¬ R t → ExprWellTyped C ts e .bool)
  /-- Every expression in the metadata of a block has registered binder and operator annotations,
      and its datatype values name ground constructors of `C`: the checker resolves each of
      them, though only a loop invariant must be a boolean. -/
  metadataKnown : ∀ t b, g.blocks.lookup t = some b → ∀ e ∈ b.md.exprs,
    AnnotsKnown C e ∧ LExpr.CtorsIn C.functions e
  /-- Every label in `R` names a block, so a run never jumps to a missing block. -/
  blocksExist : ∀ t, R t → ∃ b, g.blocks.lookup t = some b
  /-- No block in `R` that declares a local reaches a block in `R`, itself included, that declares
      the same local, so a run declares each local at most once. -/
  initsOnce : CFGInitsOnce g R
  /-- Every label in `R` is reached from the entry along jumps. -/
  scopesReachable : ∀ t, R t → ReflTrans (Imperative.CFG.Jump g) g.entry t
  /-- Every branch target of every block labels a block of the graph. -/
  targetsExist : ∀ lb ∈ g.blocks, ∀ t ∈ lb.2.transfer.targets, t ∈ g.blocks.map (·.1)
  /-- Every variable in scope where a block in `R` starts is a body variable, at its body type,
      or a local declared by another block that dominates it. -/
  scopesDominated : ∀ t, R t → ∀ x ty, (Γ t).find? x = some ty →
    ts.find? x = some ty ∨ CFGDeclaredAbove g x t

/-- Well-typedness of a procedure body from context `C` and variable scopes `ts`. -/
inductive ProcBodyWellTyped (P : Program) (C : LContext CoreLParams) (ts : TypeScopes) :
    Procedure.Body → Prop where
  /-- A structured body is a statement list typed with no enclosing block. -/
  | structured : ∀ ss ts' opq,
      StatementsWellTyped P C ts [] ss ts' →
      ProcBodyWellTyped P C ts (.structured ss opq)
  /-- A control-flow graph body is typed by `CFGWellTypedWith`, for some set of labels `R` and
      block scopes `Γ`. -/
  | cfg : ∀ c R Γ opq, CFGWellTypedWith P C ts c R Γ → ProcBodyWellTyped P C ts (.cfg c opq)
  | abstract : ProcBodyWellTyped P C ts .abstract

/-- Well-typedness of a procedure under program `P`, in context `C` and variable scopes
    `ts`. -/
structure ProcWellTyped (P : Program) (C : LContext CoreLParams) (ts : TypeScopes)
    (proc : Procedure) : Prop where
  inputsNodup : proc.header.inputs.keys.Nodup
  outputsNodup : proc.header.outputs.keys.Nodup
  /-- No parameter is the `old` name of an input or in-out parameter
      (`Procedure.Header.oldNamesFresh`). -/
  oldNamesFresh : proc.header.oldNamesFresh
  /-- An in-out parameter has one type: its output type is its input type. -/
  inoutTypesEqual : proc.header.inoutTypesEqual
  typeArgsNodup : proc.header.typeArgs.Nodup
  /-- Every type variable of the signature is a type parameter. -/
  noUndeclaredVars : ∀ v,
    v ∈ LMonoTys.freeVars proc.header.inputs.values ++
        LMonoTys.freeVars proc.header.outputs.values →
    v ∈ proc.header.typeArgs
  /-- Every type variable that the conditions and the body mention is one of the procedure's
      type parameters: in the declared types of locals, in the type arguments stored on calls, and
      in the operator, free-variable and binder annotations of every expression, in a structured
      or control-flow graph body. No local, call or polymorphic operator is left at a type that
      nothing determines. -/
  annotTyVarsBound : ∀ v ∈ procCollect annotTyVars LMonoTy.freeVars proc,
    v ∈ proc.header.typeArgs
  signatureWellKinded : ∀ ty ∈ proc.header.inputs.values ++ proc.header.outputs.values,
    C.WellKindedTy ty
  /-- Every variable the body modifies is an output or defined in the body. -/
  modRights : ∀ v, v ∈ HasVarsImp.modifiedVars (P := Expression) proc.body →
    v ∈ proc.header.outputs.keys ++
        HasVarsImp.definedVars (P := Expression) proc.body false
  /-- Each precondition is boolean over the inputs. -/
  preconditionsTyped : ∀ c ∈ proc.spec.preconditions.values,
    ExprWellTyped C (procInputScopes ts proc) c.expr .bool
  /-- Each postcondition is boolean over the inputs, outputs and `old` in-outs. -/
  postconditionsTyped : ∀ c ∈ proc.spec.postconditions.values,
    ExprWellTyped C (procBodyScopes ts proc) c.expr .bool
  /-- The body is typed over the inputs, outputs and `old` in-outs. -/
  bodyTyped : ProcBodyWellTyped P C (procBodyScopes ts proc) proc.body

/-- Well-typedness of a function in context `C` and variable scopes `ts`. -/
structure FuncWellTyped (C : LContext CoreLParams) (ts : TypeScopes) (func : Function) : Prop
    where
  inputsNodup : func.inputs.keys.Nodup
  typeArgsNodup : func.typeArgs.Nodup
  /-- Every type variable of the signature is a type parameter. -/
  noUndeclaredVars : ∀ v, v ∈ LMonoTy.freeVars (LMonoTy.mkArrow' func.output func.inputs.values) →
    v ∈ func.typeArgs
  /-- Every type parameter occurs in the signature. -/
  typeArgsInSignature : ∀ ta ∈ func.typeArgs,
    ta ∈ LMonoTy.freeVars (LMonoTy.mkArrow' func.output func.inputs.values)
  signatureWellKinded : ∀ ty ∈ func.output :: func.inputs.values, C.WellKindedTy ty
  /-- A body has the return type over the formals. -/
  bodyTyped : ∀ body, func.body = some body →
    ExprWellTyped C (funcScopes ts func) body func.output
  /-- Only a recursive function has a measure. -/
  measureOnlyRecursive : func.isRecursive = false → func.measure = none
  /-- A bare-variable measure is a formal of type `int` or of a registered datatype; any other
      measure has type `int`. -/
  measureTyped : ∀ m, func.measure = some m →
    match m with
    | .read _ x _ => ∃ ty, func.inputs.find? x = some ty ∧
        (ExprWellTyped C (funcScopes ts func) m .int ∨
          ∃ n args, ty = .tcons n args ∧ (C.datatypes.getType n).isSome ∧
            ExprWellTyped C (funcScopes ts func) m (.tcons n args))
    | _ => ExprWellTyped C (funcScopes ts func) m .int
  /-- Each precondition is boolean over the formals. -/
  preconditionsTyped : ∀ p ∈ func.preconditions,
    ExprWellTyped C (funcScopes ts func) p.expr .bool
  /-- Each axiom is boolean over the formals. -/
  axiomsTyped : ∀ ax ∈ func.axioms, ExprWellTyped C (funcScopes ts func) ax .bool
  /-- Every annotation type variable is a type parameter. -/
  annotsScoped : ∀ e ∈ func.exprs, ∀ v ∈ annotTyVars e, v ∈ func.typeArgs
  /-- A declared function is not a constructor: constructors come only from datatype
      declarations. -/
  notConstr : func.isConstr = false

/-- Well-typedness of a declaration under program `P`, from context `C` in variable scopes
    `ts` to context `C'`. -/
inductive DeclWellTyped (P : Program) :
    LContext CoreLParams → TypeScopes → Decl → LContext CoreLParams → Prop where
  /-- A type constructor added to `C` as a new known type. -/
  | type_con : ∀ C C' ts tc md,
      C.addKnownTypeWithError { name := tc.name, metadata := tc.numargs } default = .ok C' →
      DeclWellTyped P C ts (.type (.con tc) md) C'
  /-- A type definition `type N params := body` that is a well-formed alias, with `N` not a known
      type of `C`, whose body is a resolved type. -/
  | type_syn : ∀ C ts syn md,
      TypeAlias.WF { name := syn.name, typeArgs := syn.typeArgs, type := syn.type } →
      ¬ C.knownTypes.containsName syn.name →
      ResolvedTyWF C TyVarAdmissibility.all syn.type →
      DeclWellTyped P C ts (.type (.syn syn) md) C
  /-- A mutual datatype block that `LContext.addMutualBlock` adds to `C`. -/
  | type_data : ∀ C C' ts block md,
      C.addMutualBlock block = .ok C' →
      DeclWellTyped P C ts (.type (.data block) md) C'
  /-- An axiom: a boolean with no annotation type variables. -/
  | ax : ∀ C ts a md,
      ExprWellTyped C ts a.e .bool →
      annotTyVars a.e = [] →
      DeclWellTyped P C ts (.ax a md) C
  /-- A lemma: a boolean whose annotation type variables are its distinct type parameters. -/
  | lemma : ∀ C ts l md,
      ExprWellTyped C ts l.e .bool →
      l.typeArgs.Nodup →
      (∀ v ∈ annotTyVars l.e, v ∈ l.typeArgs) →
      DeclWellTyped P C ts (.lemma l md) C
  /-- A `distinct` declaration: expressions of one monotype, any number of them (fewer than two
      hold trivially), with no annotation type variables. -/
  | distinct : ∀ C ts l es md,
      (∃ mty, ∀ e ∈ es, ExprWellTyped C ts e mty) →
      (∀ e ∈ es, annotTyVars e = []) →
      DeclWellTyped P C ts (.distinct l es md) C
  /-- A procedure typed by `ProcWellTyped`; the context is unchanged. -/
  | proc : ∀ C ts proc md,
      ProcWellTyped P C ts proc →
      DeclWellTyped P C ts (.proc proc md) C
  /-- A non-recursive function, not named like a function of `C`, typed by `FuncWellTyped` and
      added to `C`. -/
  | func : ∀ C C' ts func md,
      ¬ func.isRecursive →
      func.name.name ∉ C.functions →
      FuncWellTyped C ts func →
      FactoryExtendedBy (fun f g => g = f) C C' [func.toLFunc] →
      DeclWellTyped P C ts (.func func md) C'
  /-- A non-empty block of recursive, non-inline functions, none named like a function of `C`,
      each typed against `C` extended with the signatures of all of them; the output adds every
      function to `C`. -/
  | recFuncBlock : ∀ C Cstub C' ts funcs md stubs fullFuncs,
      funcs ≠ [] →
      (∀ f ∈ funcs, f.name.name ∉ C.functions) →
      (∀ f ∈ funcs, ∀ a ∈ f.attr, a ≠ .inline) →
      stubs = funcs.map (fun f => { name := f.name, typeArgs := f.typeArgs,
                                    inputs := f.inputs, output := f.output }) →
      fullFuncs = funcs.map (·.toLFunc) →
      FactoryExtendedBy (fun f g => g = f) C Cstub stubs →
      FactoryExtendedBy (fun f g => g = f) C C' fullFuncs →
      (∀ f ∈ funcs, FuncWellTyped Cstub ts f) →
      (∀ f ∈ funcs, f.isRecursive = true) →
      DeclWellTyped P C ts (.recFuncBlock funcs md) C'

/-- Well-typedness of a declaration list under program `P`, threading the context. -/
inductive DeclsWellTyped (P : Program) :
    LContext CoreLParams → TypeScopes → List Decl → LContext CoreLParams → Prop where
  | nil : ∀ C ts, DeclsWellTyped P C ts [] C
  | cons : ∀ C C' C'' ts d ds,
      DeclWellTyped P C ts d C' →
      DeclsWellTyped P C' ts ds C'' →
      DeclsWellTyped P C ts (d :: ds) C''

/-- Well-typedness of a program in context `C` and variable scopes `ts`: names are
    distinct within each kind of declaration, and the declarations are typed. -/
@[expose] def ProgramWellTyped (C : LContext CoreLParams) (ts : TypeScopes) (P : Program) : Prop :=
  (∀ k, (programNamesOfKind P k).Nodup) ∧ ∃ C', DeclsWellTyped P C ts P.decls C'

end -- public section

end TypeSpec
end Core
