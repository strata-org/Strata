/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.Languages.Core.Statement
import Strata.DL.Lambda.LExprType
import Strata.Languages.Core.StatementType
import Strata.Languages.Core.CallWF
public import Strata.Languages.Core.CmdEval
public import Strata.Languages.Core.Statistics
public import Strata.Languages.Core.StatementSemantics
public import Strata.Languages.Core.InterpreterEval
public import Strata.Languages.Core.CallEvalM
import all Strata.DL.Imperative.Stmt
import all Strata.DL.Imperative.CmdEval
public import Strata.DL.Imperative.CmdEval
public import Strata.Util.Statistics

---------------------------------------------------------------------

public section

namespace Core

/-- Location of expressions this file builds itself. -/
abbrev evalLoc : ExprSourceLoc := ExprSourceLoc.synthesized "eval"

namespace Statement

open Std (ToFormat Format format)
open Imperative

---------------------------------------------------------------------

inductive CondType where
  | Requires
  | Ensures

instance : ToString CondType where
  toString c := match c with
  | .Requires => "Requires"
  | .Ensures => "Ensures"

abbrev VarSubst := List ((Expression.Ident × Option Lambda.LMonoTy) × Expression.Expr)

/-- The metadata of the assumption of postcondition `l` (with check `c`) of `proc` after a call:
    the postcondition's own, naming it as the check the assumption stands for when it is checked
    (`Procedure.postconditionIsChecked`, `MetaData.withAssumedChecks`). -/
private def callPostconditionMd (proc : Procedure) (l : String) (c : Procedure.Check) :
    Imperative.MetaData Expression :=
  if proc.postconditionIsChecked c then
    c.md.withAssumedChecks [Imperative.AssumedCheck.of l c.md]
  else c.md

/--
Create proof obligations and path conditions originating from
a `.call` statement.
-/
private def callConditions (proc : Procedure)
    (condType : CondType) (conditions : ListMap String Procedure.Check)
    (subst :  VarSubst) :
    ListMap String Procedure.Check :=
  let names := List.map
               (fun k => s!"(Origin_{proc.header.name.name}_{condType}){k}")
               conditions.keys
  -- The replacement expressions must be closed (no dangling bvars).
  let sm := subst.map (fun (x, v) => (x.fst, v))
  let exprs := List.map
                (fun p =>
                  { p with expr := Lambda.LExpr.substFvars p.expr sm })
                conditions.values
  List.zip names exprs

/--
Create substitution mapping from formal parameters to actual arguments.
-/
private def mkFormalArgSubst (proc : Procedure) (args : List Expression.Expr) (E : Env) : VarSubst :=
  let args' := args.map (fun a => E.exprEval a)
  let formal_tys := proc.header.inputs.keys.map
                      (fun k => ((k, none) : (Lambda.IdentT Lambda.LMonoTy Unit)))
  List.zip formal_tys args'

/--
Create fresh variables for return and LHS mapping.

Return mapping is used for postcondition substitution, i.e., to map procedure's
return parameter names to fresh variables.

LHS mapping is used for environment updates, i.e., to map caller's LHS variable
names to the _same_ fresh variables as above.

For example, if we have `call x := Inc(8)` where `Inc` returns a variable named `ret`:
Return mapping: `[("ret", fresh_var)]`
LHS mapping: `[("x", fresh_var)]`
-/
def mkReturnSubst (proc : Procedure) (lhs : List Expression.Ident) (E : Env) :
    VarSubst × VarSubst × Env :=
  -- `lhs` and `proc.header.outputs` are positionally aligned and equal length:
  -- type-checking enforces this arity (and the pipeline runs it before symbolic
  -- evaluation), so the declared output type at position `i` is the slot type
  -- for `lhs[i]`. On a caller-state miss, recover that declared type rather than
  -- leaving the fresh var untyped (`none`), which would fail to encode.
  let output_tys := proc.header.outputs.values
  let lhs_tys := lhs.mapIdx fun i l =>
    (E.exprEnv.state.findD l (none, .read evalLoc l none)).fst.orElse fun _ => output_tys[i]?
  let lhs_typed := lhs.zip lhs_tys
  let (lhs_fvars, E') := E.genFVars lhs_typed
  let return_tys := proc.header.outputs.keys.map
      (fun k => ((k, none) : (Lambda.IdentT Lambda.LMonoTy Unit)))
  let return_lhs_subst := List.zip return_tys lhs_fvars
  let lhs_post_subst := List.zip lhs_typed lhs_fvars
  (return_lhs_subst, lhs_post_subst, E')


/--
Extract the type from an expression that has already been typechecked (so e.g.
`.read` and `.op` nodes have their types stored in the `Option Lambda.LMonoTy` field).
-/
private def getExprType (e : Expression.Expr) : Option Lambda.LMonoTy :=
  match e with
  | .read _ _ ty => ty
  | .op _ _ ty => ty
  | .const _ c => some c.ty
  | .app _ fn _ =>
    -- For application, get the return type from the function type
    match getExprType fn with
    | some (.tcons "arrow" [_, ret]) => some ret
    | _ => none
  | .eq _ _ _ => some .bool
  | .quant _ _ _ _ _ _ => some .bool
  | .abs _ _ ty e =>
    match ty, getExprType e with
    | some ty1, some ty2 => some (.arrow ty1 ty2)
    | _, _ => none
  | .ite _ _ e1 e2 =>
    let ty1 := getExprType e1
    if ty1 == getExprType e2 then ty1 else none
  | .bvar _ _ => none

/-- The instance of `proc` at a call that stores `tyArgs`: the type arguments
    `Procedure.callTypeArgs` gives; an unbound `i`-th type parameter is
    `callTyVarPrefix ++ toString i`, and so is every parameter when the matching fails.
    An error means the stored `tyArgs` disagree with the argument types. -/
private def computeTypeSubst (proc : Procedure) (args : List Expression.Expr)
    (lhs : List Expression.Ident) (tyArgs : Option (List Expression.Ty)) (E : Env) :
    Except String Lambda.Subst :=
  let lhs_tys := lhs.map fun l => (E.exprEnv.state.findD l (none, .read evalLoc l none)).fst
  -- TODO: prove that the transformations preserve typing; then this branch is provably
  -- unreachable on pipeline input.
  (proc.callTypeArgs tyArgs (args.map getExprType) lhs_tys).map fun S? =>
    [Lambda.SubstOne.completeParams proc.header.typeArgs Lambda.callTyVarPrefix
      (S?.getD Strata.Util.HMap.empty)]

/--
Evaluate a procedure call by inlining its contract.
`args` and `lhs` are matched positionally against
`proc.header.inputs` and `proc.header.outputs` respectively.  The call's type
arguments `tyArgs` are kept on the returned command and give the callee's type instance when
present.
-/
def Command.inlineCallContract (E : Env)
    (lhs : List Expression.Ident) (pname : String) (tyArgs : Option (List Expression.Ty))
    (args : List Expression.Expr) (md : Imperative.MetaData Expression) : Command × Env :=
  let callArgs := args.map .inArg ++ lhs.map .outArg
  match Program.Procedure.find? E.program pname with
  | none =>
    let c' := CmdExt.call pname tyArgs callArgs md
    let E := { E with error := some (.Misc f!"Procedure {pname} not found!") }
    (c', E)
  | some proc =>
    match computeTypeSubst proc args lhs tyArgs E with
    | .error msg =>
      (CmdExt.call pname tyArgs callArgs md,
       CmdEval.updateError E (.Misc (illFormedCallText msg)))
    | .ok tySubst =>

      -- positional: formal_arg_subst zips header.inputs.keys with args
      let formal_arg_subst := mkFormalArgSubst proc args E
      -- positional: return_lhs_subst zips header.outputs.keys with lhs
      let (return_lhs_subst, lhs_post_subst, E) := mkReturnSubst proc lhs E

      -- Apply type substitution to preconditions to instantiate type variables.
      let preconditions_typed := proc.spec.preconditions.map
          (fun (l, c) => (l, { c with expr := c.expr.applyTypeSubst tySubst }))
      -- Generate precondition proof obligations.
      let preconditions := callConditions proc .Requires preconditions_typed formal_arg_subst
      let preconditions := preconditions.map
          (fun (l, e) => (l, Imperative.Check.mk (E.exprEval e.expr) e.attr e.md))
      let deferred_pre := ProofObligations.createAssertions E.pathConditions.consume preconditions
      let E := { E with deferred := E.deferred ++ deferred_pre }

      -- Apply type substitution to postconditions to instantiate type variables.
      let postconditions_typed := proc.spec.postconditions.map
          (fun (l, c) => (l, { c with expr := c.expr.applyTypeSubst tySubst }))
      -- For inout parameters (in both inputs and outputs), the output mapping
      -- to a fresh post-call variable is the correct one; remove the duplicate
      -- input mapping so there is no ambiguity.
      let outputNames := proc.header.outputs.keys
      let formal_arg_subst_filtered := formal_arg_subst.filter fun ((id, _), _) =>
        !outputNames.contains id
      -- `old p`, for an in-out parameter `p`, is `p`'s argument value at the call.
      let inoutNames := proc.header.getInoutParams.keys
      let old_arg_subst := formal_arg_subst.filterMap fun ((id, ty), v) =>
        if inoutNames.contains id then some ((CoreIdent.mkOld id.name, ty), v) else none
      let postcond_subst := return_lhs_subst ++ formal_arg_subst_filtered ++ old_arg_subst
      let postconditions := callConditions proc .Ensures postconditions_typed postcond_subst

      -- Add postconditions to path conditions.
      let postconditions :=
        ((postconditions.keys.zip (Procedure.Spec.getCheckExprs postconditions)).zip
          proc.spec.postconditions).map
        fun ((label, e), (l, c)) => Imperative.PathConditionEntry.assumption label e
          (callPostconditionMd proc l c)
      let E := { E with pathConditions := (E.pathConditions.addInNewest postconditions)}

      -- Update environment with post-call state.
      let post_vars_mdata := lhs_post_subst.map
          (fun ((old, _), new) => Imperative.MetaDataElem.mk (.var old) (.expr new))
      let md' := md ++ post_vars_mdata.toArray
      let c' := CmdExt.call pname tyArgs callArgs md'
      let E := E.addToContext lhs_post_subst
      (c', E)

def Command.eval (E : Env) (c : Command) : Command × Env :=
  match c with
  | .cmd c =>
    let (c, E) := Imperative.Cmd.eval E c
    (.cmd c, E)
  | .call pname tyArgs callArgs md =>
    if let some msg := callError? E.program pname callArgs then
      (c, CmdEval.updateError E (.Misc (illFormedCallText msg)))
    else
    let lhs := CallArg.getLhs callArgs
    let inArgs := CallArg.getInputExprs callArgs
    Command.inlineCallContract E lhs pname tyArgs inArgs md

---------------------------------------------------------------------

mutual
/--
Generic function to check if a statement contains a specific command type.
-/
def Statement.containsCmd (predicate : Imperative.Cmd Expression → Bool) (s : Statement) : Bool :=
  match s with
  | .cmd (.cmd c) => predicate c
  | .cmd _ => false
  | .block _ inner_ss _ => Statements.containsCmds predicate inner_ss
  | .ite _ then_ss else_ss _ => Statements.containsCmds predicate then_ss ||
                                Statements.containsCmds predicate else_ss
  | .loop _ _ _ body_ss _ => Statements.containsCmds predicate body_ss
  | .exit _ _ => false
  termination_by Imperative.Stmt.sizeOf s

/--
Generic function to check if statements contain a specific command type.
-/
def Statements.containsCmds (predicate : Imperative.Cmd Expression → Bool) (ss : Statements) : Bool :=
  match ss with
  | [] => false
  | s :: ss =>
    Statement.containsCmd predicate s || Statements.containsCmds predicate ss
  termination_by Imperative.Block.sizeOf ss
end

/--
Detect if statements contain any `cover` commands.
-/
def Statements.containsCovers (ss : Statements) : Bool :=
  Statements.containsCmds
    (fun c => match c with
      | .cover _ _ _ => true
      | .assert .. | .check .. | .assume .. | .init .. | .set .. => false) ss

/--
Detect if statements contain any `assert` or `check` commands.
-/
def Statements.containsAsserts (ss : Statements) : Bool :=
  Statements.containsCmds
    (fun c => match c with
      | .assert _ _ _ | .check _ _ _ => true
      | .assume .. | .cover .. | .init .. | .set .. => false) ss

mutual
/--
Collect all `cover` commands from a statement `s` with their labels and metadata.
-/
def Statement.collectCovers (s : Statement) : List (String × Imperative.MetaData Expression) :=
  match s with
  | .cmd (.cmd (.cover label _expr md)) => [(label, md)]
  | .cmd (.cmd (.assert ..)) | .cmd (.cmd (.check ..)) | .cmd (.cmd (.assume ..))
  | .cmd (.cmd (.init ..)) | .cmd (.cmd (.set ..)) | .cmd (.call ..) => []
  | .block _ inner_ss _ => Statements.collectCovers inner_ss
  | .ite _ then_ss else_ss _ => Statements.collectCovers then_ss ++ Statements.collectCovers else_ss
  | .loop _ _ _ body_ss _ => Statements.collectCovers body_ss
  | .exit _ _ => []
  termination_by Imperative.Stmt.sizeOf s
/--
Collect all `cover` commands from statements `ss` with their labels and metadata.
-/
def Statements.collectCovers (ss : Statements) : List (String × Imperative.MetaData Expression) :=
  match ss with
  | [] => []
  | s :: ss =>
    Statement.collectCovers s ++ Statements.collectCovers ss
  termination_by Imperative.Block.sizeOf ss
end

mutual
/--
Collect all `assert` and `check` commands from a statement `s` with their labels and metadata.
-/
def Statement.collectAsserts (s : Statement) : List (String × Imperative.MetaData Expression) :=
  match s with
  | .cmd (.cmd (.assert label _expr md)) | .cmd (.cmd (.check label _expr md)) => [(label, md)]
  | .cmd (.cmd (.assume ..)) | .cmd (.cmd (.cover ..)) | .cmd (.cmd (.init ..))
  | .cmd (.cmd (.set ..)) | .cmd (.call ..) => []
  | .block _ inner_ss _ => Statements.collectAsserts inner_ss
  | .ite _ then_ss else_ss _ => Statements.collectAsserts then_ss ++ Statements.collectAsserts else_ss
  | .loop _ _ _ body_ss _ => Statements.collectAsserts body_ss
  | .exit _ _ => []
  termination_by Imperative.Stmt.sizeOf s
/--
Collect all `assert` and `check` commands from statements `ss` with their labels and metadata.
-/
def Statements.collectAsserts (ss : Statements) : List (String × Imperative.MetaData Expression) :=
  match ss with
  | [] => []
  | s :: ss =>
    Statement.collectAsserts s ++ Statements.collectAsserts ss
  termination_by Imperative.Block.sizeOf ss
end

mutual
/-- The labels the `exit`s of `s` can leave to when `s` never ends normally (every path through
    it takes an `exit` out of it), and `none` when some path can end normally or this is not
    known. A loop whose guard is the literal `true` ends only by an `exit` of its body, to one
    of the labels the body names (`Stmt.labels`); any other loop is not known to. An `if` whose
    guard is the literal `true` (`false`) runs only its then (else) branch; any other `if` never
    ends normally when neither branch does. -/
def Statement.alwaysExitsTo (s : Statement) : Option (List String) :=
  match s with
  | .exit l _ => some [l]
  | .block l ss _ => match Statements.alwaysExitsTo ss with
    | some ls => if ls.contains l then none else some ls
    | none => none
  | .ite c t e _ =>
    let literal : Option Bool := match c with
      | .det g => if g.isTrue then some true else if g.isFalse then some false else none
      | .nondet => none
    match literal with
    | some true => Statements.alwaysExitsTo t
    | some false => Statements.alwaysExitsTo e
    | none => match Statements.alwaysExitsTo t, Statements.alwaysExitsTo e with
      | some lt, some le => some (lt ++ le)
      | _, _ => none
  | .loop (.det g) _ _ body _ =>
    if g.isTrue then some (body.flatMap Imperative.Stmt.labels) else none
  | .loop .nondet _ _ _ _ | .cmd _ => none
  termination_by Imperative.Stmt.sizeOf s
/-- The labels the `exit`s of `ss` can leave to when `ss` never ends normally: those of the first
    statement that never ends normally, together with every `exit` target of the statements
    before it (`Stmt.labels`, which may name more labels than those reachable), since a path can
    take an `exit` in one of those first. `none` when every statement can end normally. -/
def Statements.alwaysExitsTo (ss : Statements) : Option (List String) :=
  match ss with
  | [] => none
  | s :: rest => match Statement.alwaysExitsTo s with
    | some ls => some ls
    | none => (Statements.alwaysExitsTo rest).map (Imperative.Stmt.labels s ++ ·)
  termination_by Imperative.Block.sizeOf ss
end

mutual
/-- The checks (`assert`s and `cover`s) of `s` that no execution reaches because they follow, in
    their list, a statement that never ends normally (`Statement.alwaysExitsTo`), each with its
    kind. -/
def Statement.afterExitIds (s : Statement) :
    List (Imperative.AssertId Expression × Imperative.PropertyType) :=
  match s with
  | .block _ ss _ => Statements.afterExitIds ss
  | .loop _ _ _ ss _ => Statements.afterExitIds ss
  | .ite _ t e _ => Statements.afterExitIds t ++ Statements.afterExitIds e
  | .cmd _ | .exit _ _ => []
  termination_by Imperative.Stmt.sizeOf s
/-- The checks of `ss`, at any depth, that follow in their list a statement that never ends
    normally: no execution reaches them, syntactically. -/
def Statements.afterExitIds (ss : Statements) :
    List (Imperative.AssertId Expression × Imperative.PropertyType) :=
  match ss with
  | [] => []
  | s :: rest =>
    Statement.afterExitIds s ++
      if (Statement.alwaysExitsTo s).isSome then
        (Statements.collectAsserts rest).map
            (fun (l, md) => (⟨l, md⟩, Imperative.convertMetaDataPropertyType md)) ++
          (Statements.collectCovers rest).map (fun (l, md) => (⟨l, md⟩, .cover))
      else Statements.afterExitIds rest
  termination_by Imperative.Block.sizeOf ss
end

/--
Create cover obligations for covers in an unreachable (dead) branch, including
the current path conditions so that a reachability check can detect unreachability.
The obligation expression is `false` (a cover that trivially fails).
-/
private def createUnreachableCoverObligations
    (pathConditions : Imperative.PathConditions Expression)
    (covers : List (String × Imperative.MetaData Expression)) :
    Imperative.ProofObligations Expression :=
  covers.toArray.map
    (fun (label, md) =>
      (Imperative.ProofObligation.mk label .cover pathConditions (Lambda.LExpr.false evalLoc) md))

/--
Create assert obligations for asserts in an unreachable (dead) branch, including
the current path conditions so that a reachability check can detect unreachability.
The obligation expression is `true` (an assert that trivially passes).
-/
private def createUnreachableAssertObligations
    (pathConditions : Imperative.PathConditions Expression)
    (asserts : List (String × Imperative.MetaData Expression)) :
    Imperative.ProofObligations Expression :=
  asserts.toArray.map
    (fun (label, md) =>
      let propType := Imperative.convertMetaDataPropertyType md
      (Imperative.ProofObligation.mk label propType pathConditions (Lambda.LExpr.true evalLoc) md))

/--
The record a finished split leaves on each path that came out of it, so that
`mergeCondPairs` can pair the paths of the two sides.
-/
structure SplitTag where
  /-- Identifies the split: both sides of a split carry the same `splitId`. -/
  splitId : Nat
  /-- The branch condition of the split. -/
  cond : Expression.Expr
  /-- Which branch the path took (`true` = then, `false` = else). -/
  side : Bool
  /-- The number of path-condition scopes the env holds once the split's own scope is pushed,
      i.e. the position of that scope in the stack. -/
  depth : Nat

/--
An environment with an optional exit label.
-/
structure EnvWithNext where
  env  : Env
  /-- `none` = no exit active; `some none` = exit nearest block; `some (some l)` = exit block `l` -/
  exitLabel : Option (Option String) := .none
  /-- Tags of the splits still unmerged on this path, in the order the splits finished. Entries
      are only pushed in `processIteBranches` when `pathCap` is active.

      Key invariant: both sides of a split always share the same `splitId`, `cond` and
      `depth`; only `side` differs. A split pushes its path-condition scope when it starts and
      its tag when it finishes, and `Env.popScope` pops no path-condition scope, so the scope
      of an unmerged split stays on the stack. The tags of one path have distinct depths, and
      none exceeds the number of scopes. The tag whose `depth` equals the number of scopes names
      the newest scope. That is the scope `Env.merge` merges, so `mergeCondPairs` pairs paths
      only on that tag (`EnvWithNext.scopedTag?`), and the merge removes it. For nested splits
      the last tag is not that one: after an inner split finishes inside an outer one, the
      path's tags are `[inner, outer]` while the newest scope is the inner one's. -/
  splitConds : Array SplitTag := #[]

/-- The tag of `e` that names the newest path-condition scope of `e.env`, the scope
    `Env.merge` merges: the one whose `depth` equals the number of scopes. Tags have distinct
    depths, so there is at most one. -/
private def EnvWithNext.scopedTag? (e : EnvWithNext) : Option SplitTag :=
  e.splitConds.find? (fun t => t.depth == e.env.pathConditions.scopes.length)

/-- The tags of `e` once the split that `EnvWithNext.scopedTag?` names has been merged. -/
private def EnvWithNext.withoutScopedTag (e : EnvWithNext) : Array SplitTag :=
  e.splitConds.filter (fun t => t.depth != e.env.pathConditions.scopes.length)

/--
Collect proof obligations for an unreachable (dead) branch.
All covers in the dead branch fail (unreachable), and all asserts pass
(unsatisfiable path conditions).
-/
private def collectDeadBranchDeferred
    (ss_f : Statements) (cond : Expression.Expr)
    (pathConditions : Imperative.PathConditions Expression) :
    Imperative.ProofObligations Expression :=
  if Statements.containsCovers ss_f || Statements.containsAsserts ss_f then
    let deadLabel := toString (f!"<dead_branch: {cond.eraseTypes}>")
    let deadPathConds :=
      pathConditions.push [.assumption deadLabel (Lambda.LExpr.false evalLoc) #[]]
    createUnreachableCoverObligations deadPathConds (Statements.collectCovers ss_f) ++
    createUnreachableAssertObligations deadPathConds (Statements.collectAsserts ss_f)
  else
    #[]

/-- The label of the assumption under which a check after an `exit` is checked
    (`collectDeadAfterExit`): no path reaches it. It is for display only; the assumption is
    recognized by `deadAfterExitMark`. -/
@[expose] def deadAfterExitLabel : String := "<dead_after_exit>"

/-- The metadata of the assumption under which a check after an `exit` is checked
    (`collectDeadAfterExit`): a `MetaDataElem.Value.generatedBy` mark, a value no program text
    writes, so an assumption a program writes is never taken for it. -/
@[expose] def deadAfterExitMark : Imperative.MetaData Expression :=
  Imperative.MetaData.markGenerated #[] deadAfterExitLabel

/-- Whether `e` is an assumption of literal `false` whose metadata carries the mark `tag`
    (`MetaData.markGenerated`). A path assuming it is taken by no execution, whatever the mark,
    so a result on such a path is not a result of any reachable check. -/
@[expose] def isMarkedFalseAssumption (tag : String) :
    Imperative.PathConditionEntry Expression → Bool
  | .assumption _ (.boolConst _ false) md => md.isGeneratedBy tag
  | _ => false

/-- Whether `e` is the assumption `collectDeadAfterExit` adds: `false`, carrying
    `deadAfterExitMark`. -/
@[expose] def isDeadAfterExitAssumption : Imperative.PathConditionEntry Expression → Bool :=
  isMarkedFalseAssumption deadAfterExitLabel

/-- The obligations of statements every path skips after an `exit`: dead code, whose checks get
    the results of a dead branch (`collectDeadBranchDeferred`): an assert passes and a cover
    fails. The verifier reports them in deductive mode only; bug-finding mode reports no line for
    a check no execution reaches. -/
private def collectDeadAfterExit (ss : Statements)
    (pathConditions : Imperative.PathConditions Expression) :
    Imperative.ProofObligations Expression :=
  if Statements.containsCovers ss || Statements.containsAsserts ss then
    let deadPathConds := pathConditions.push
      [.assumption deadAfterExitLabel (Lambda.LExpr.false evalLoc) deadAfterExitMark]
    createUnreachableCoverObligations deadPathConds (Statements.collectCovers ss) ++
    createUnreachableAssertObligations deadPathConds (Statements.collectAsserts ss)
  else
    #[]

private def noStats : Statistics := {}

/--
Extract the first element from `pool` whose tag naming its newest path-condition scope
(`EnvWithNext.scopedTag?`) has the given `splitId`. Returns `(matched_element, remaining_pool)`
or `none`.
-/
private def extractMatchingSplitId (splitId : Nat)
    (pool acc : List EnvWithNext) :
    Option (EnvWithNext × List EnvWithNext) :=
  match pool with
  | [] => none
  | e :: rest =>
    match e.scopedTag? with
    | some t =>
      if t.splitId == splitId then some (e, acc.reverse ++ rest)
      else extractMatchingSplitId splitId rest (e :: acc)
    | none => extractMatchingSplitId splitId rest (e :: acc)

private theorem extractMatchingSplitId_length (splitId : Nat)
    (pool acc : List EnvWithNext) (e : EnvWithNext) (rest : List EnvWithNext)
    (h : extractMatchingSplitId splitId pool acc = some (e, rest)) :
    rest.length + 1 = pool.length + acc.length := by
  induction pool generalizing acc with
  | nil => simp [extractMatchingSplitId] at h
  | cons e_t ts' ih =>
    simp only [extractMatchingSplitId] at h
    split at h
    · next t _ =>
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
        simp [List.length_reverse, List.length_append]; omega
      · have := ih (e_t :: acc) h; simp [List.length] at this ⊢; omega
    · have := ih (e_t :: acc) h; simp [List.length] at this ⊢; omega

private structure CondPairsResult where
  paired      : List EnvWithNext
  unmatched_t : List EnvWithNext
  unmatched_f : List EnvWithNext

/--
Find pairs of paths from opposite sides of the same split. Iterates
over `ts` (true-branch paths), searching `remaining_f` for a
false-branch path with a matching `splitId`. Both paths are matched on the tag that
names their newest path-condition scope (`EnvWithNext.scopedTag?`), because `Env.merge` merges
that scope and no other. Matched pairs are merged via `Env.merge`, lose that tag
(`EnvWithNext.withoutScopedTag`), and are collected in `paired`.

Invariant: every input path appears in exactly one output list.
Called only from `mergeCondPairs` on continuing paths (all have
`exitLabel = .none`), so the merged result inherits `e_t.exitLabel`
without loss.
-/
private def findCondPairs
    (ts unmatched_t remaining_f paired : List EnvWithNext) : CondPairsResult :=
  match ts with
  | [] => ⟨paired.reverse, unmatched_t.reverse, remaining_f⟩
  | e_t :: rest_ts =>
    match e_t.scopedTag? with
    | some t =>
      match extractMatchingSplitId t.splitId remaining_f [] with
      | some (e_f, remaining_f') =>
        let merged : EnvWithNext := {
          env := Env.merge t.cond e_t.env e_f.env,
          exitLabel := .none,
          splitConds := e_t.withoutScopedTag }
        findCondPairs rest_ts unmatched_t remaining_f' (merged :: paired)
      | none =>
        findCondPairs rest_ts (e_t :: unmatched_t) remaining_f paired
    | none =>
      findCondPairs rest_ts (e_t :: unmatched_t) remaining_f paired

/-- Each match consumes one from `ts` and one from `remaining_f` but
    adds only one to `paired` — a net loss of one element per match.
    The `2 *` on `paired` counts each paired element twice: once as
    itself in the output, and once for the input it consumed. With
    empty accumulators (`findCondPairs ts [] fs []`), this simplifies
    to `output_total + r.paired.length = ts.length + fs.length`,
    i.e., `output_total = input_total - num_matches`. -/
private theorem findCondPairs_length
    (ts unmatched_t remaining_f paired : List EnvWithNext) :
    let r := findCondPairs ts unmatched_t remaining_f paired
    2 * r.paired.length + r.unmatched_t.length + r.unmatched_f.length =
      ts.length + unmatched_t.length + remaining_f.length + 2 * paired.length := by
  induction ts generalizing unmatched_t remaining_f paired with
  | nil => simp [findCondPairs, List.length_reverse]; omega
  | cons e_t rest ih =>
    unfold findCondPairs
    split
    · next t _ =>
      split
      · next e_f remaining_f' heq =>
        have hlen := extractMatchingSplitId_length t.splitId remaining_f [] e_f remaining_f' heq
        simp only [List.length_nil, Nat.add_zero] at hlen
        have ih := ih unmatched_t remaining_f' ({
          env := Env.merge t.cond e_t.env e_f.env,
          exitLabel := .none,
          splitConds := e_t.withoutScopedTag } :: paired)
        simp only [List.length_cons] at ih ⊢
        omega
      · have ih := ih (e_t :: unmatched_t) remaining_f paired
        simp only [List.length_cons] at ih ⊢; omega
    · have ih := ih (e_t :: unmatched_t) remaining_f paired
      simp only [List.length_cons] at ih ⊢; omega


/--
Merge paths by matching splitId pairs from `splitConds`, on the tag of each path that names
its newest path-condition scope (`EnvWithNext.scopedTag?`). A merge removes that tag and pops
that scope, so the tag of the split enclosing it names the newest scope next, and a later
round can pair its paths. Each round that finds a pair strictly reduces the path count;
terminates by `ewns.length`. Stops when the path count is at or below `target`, or when no
pair is left (no path has such a tag, or the two sides of a split are not both present), in
which case the remaining paths stay unmerged.
-/
private def mergeCondPairs (ewns : List EnvWithNext)
    (target : Nat) : List EnvWithNext :=
  if ewns.length <= target then ewns
  else
  let p := (fun e : EnvWithNext =>
    match e.scopedTag? with
    | some t => t.side
    | none => true)
  let parts := ewns.partition p
  let r := findCondPairs parts.1 [] parts.2 []
  if h_nonempty : r.paired.isEmpty then
    ewns
  else
    have h_part : parts.1.length + parts.2.length = ewns.length :=
      List.partition_length ewns p
    have h_fcpl : 2 * r.paired.length + r.unmatched_t.length + r.unmatched_f.length =
        parts.1.length + parts.2.length := by
      have h := findCondPairs_length parts.1 [] parts.2 []
      simp only [List.length_nil, Nat.add_zero, Nat.mul_zero] at h; exact h
    have h_pos : r.paired.length ≥ 1 := by
      cases h : r.paired
      · simp [h, List.isEmpty] at h_nonempty
      · simp
    have : (r.paired ++ r.unmatched_t ++ r.unmatched_f).length < ewns.length := by
      simp only [List.length_append]
      omega
    mergeCondPairs (r.paired ++ r.unmatched_t ++ r.unmatched_f) target
  termination_by ewns.length
  decreasing_by assumption

/-- Apply the path cap between statements. Continuing paths (no active
    exit) are merged down to the cap via `mergeCondPairs`. Exiting paths
    are not merged — they skip remaining statements so they don't
    contribute to exponential blowup.
    `pathCap` is read from the first path's `Env`, where it is set once
    at initialization and never modified during evaluation. -/
private def enforcePathCap (ewns : List EnvWithNext) (stats : Statistics) :
    List EnvWithNext × Statistics :=
  match ewns with
  | [] => ([], stats)
  | ewn :: _ =>
    match ewn.env.pathCap with
    | .some cap =>
      -- CLI rejects 0, but clamp defensively: cap 0 would needlessly
      -- attempt to merge a single remaining path below the target.
      let cap := max cap 1
      let (noExit, hasExit) :=
        ewns.partition (fun (e : EnvWithNext) => e.exitLabel.isNone)
      if noExit.length > cap then
        let merged := mergeCondPairs noExit cap
        (merged ++ hasExit,
         stats.increment s!"{Evaluator.Stats.betweenStmt_capMerged}")
      else (ewns, stats)
    | .none => (ewns, stats)

/-- What statement evaluation passes from each path to the next, in evaluation order: the
    next split id, and the name supply, so that no two paths generate the same name. During
    statement evaluation, an env holds an empty name supply except while one of its commands
    runs. -/
structure SharedEvalState where
  nextSplitId : Nat := 0
  names : Lambda.NameSupply := {}

/-- Evaluate a single statement. `evalSub` and `processBranches` are
    the recursive calls from `evalAuxGo` and `processIteBranches`,
    threaded as parameters to break the mutual recursion. -/
private def evalOneStmt
    (Ewn : EnvWithNext) (s : Statement) (shared : SharedEvalState)
    (evalSub : EnvWithNext → Statements → SharedEvalState →
      List EnvWithNext × Statistics × SharedEvalState)
    (processBranches : EnvWithNext → Expression.Expr → Expression.Expr →
      Statements → Statements → SharedEvalState → List EnvWithNext × Statistics × SharedEvalState) :
    List EnvWithNext × Statistics × SharedEvalState :=
  match s with
  | .cmd c =>
    -- Commands are where names are generated: the env holds the supply while the command
    -- runs. The supply and the env are taken out of `shared` and `Ewn` first, so each has one
    -- reference during the command.
    let names := shared.names
    let shared := { shared with names := {} }
    let splitConds := Ewn.splitConds
    let (_, E) := Command.eval (Ewn.env.withNames names) c
    let (names, E) := E.takeNames
    ([{ env := E, exitLabel := .none, splitConds }], noStats, { shared with names })
  | .block label ss _ =>
    let Ewn := { Ewn with env := Ewn.env.pushEmptyScope }
    let (Ewns, blockStats, shared) := evalSub Ewn ss shared
    let Ewns := Ewns.map
                    (fun (ewn : EnvWithNext) =>
                         let exitLabel := match ewn.exitLabel with
                           | .some .none => .none
                           | .some (.some l) => if l == label then .none else .some (.some l)
                           | other => other
                         { ewn with env := ewn.env.popScope,
                                    exitLabel := exitLabel })
    (Ewns, blockStats, shared)
  | .ite cond then_ss else_ss _ =>
    match cond with
    | .nondet =>
      -- A nondeterministic `if *` must be eliminated (by the `nondetElim`
      -- transform) before symbolic evaluation. Reject it so the failure
      -- surfaces rather than producing an incomplete obligation set.
      ([{ Ewn with
            env := { Ewn.env with error := some (.Misc
              f!"nondeterministic `if *` reached symbolic evaluation; run the \
                 nondetElim transform to eliminate nondeterministic control first") },
            exitLabel := .none }],
        noStats, shared)
    | .det c =>
      let cond' := Ewn.env.exprEval c
      match cond' with
      | .true _ | .false _ =>
        let (ss_live, ss_dead) :=
          if cond'.isTrue then (then_ss, else_ss) else (else_ss, then_ss)
        let deadDeferred := collectDeadBranchDeferred ss_dead c Ewn.env.pathConditions.consume
        -- The dead arm's obligations are in source order: before the live arm's when the
        -- dead arm is the then branch, after them otherwise (on the first path only).
        let deadFirst := !cond'.isTrue
        let Ewn := if deadFirst then { Ewn with env.deferred := Ewn.env.deferred ++ deadDeferred }
                   else Ewn
        -- The live arm is scoped as in `processIteBranches`: its declarations
        -- are popped on every resulting path.
        let (Ewns, liveStats, shared) :=
          evalSub { Ewn with env := Ewn.env.pushEmptyScope } ss_live shared
        let Ewns := Ewns.map fun (ewn : EnvWithNext) => { ewn with env := ewn.env.popScope }
        match Ewns with
        | [] => ([], liveStats, shared)
        | first :: restEwns =>
          let first := if deadFirst then first
                       else { first with env.deferred := first.env.deferred ++ deadDeferred }
          (first :: restEwns, liveStats, shared)
      | _ => processBranches Ewn c cond' then_ss else_ss shared
  | .loop _ _ _ _ _ =>
    -- Symbolic evaluation requires `noLoops`; a loop here is reported as an
    -- error rather than a panic.
    ([{ Ewn with env := { Ewn.env with error := some (.Misc
        f!"cannot evaluate a `loop` statement: eliminate loops before symbolic \
           evaluation") } }], noStats, shared)
  | .exit l _ => ([{ Ewn with exitLabel := .some l}], noStats, shared)

mutual
/-- Batch symbolic evaluator: evaluates a statement list for all input
    paths simultaneously. Between each statement, enforces the path cap
    by merging continuing (.none exit) paths. -/
def evalAuxGo (steps : Nat)
    (Ewns : List EnvWithNext) (ss : Statements) (shared : SharedEvalState) :
    List EnvWithNext × Statistics × SharedEvalState :=
  let (errors, good) := Ewns.partition (fun (ewn : EnvWithNext) => ewn.env.error.isSome)
  if good.isEmpty then (Ewns, noStats, shared)
  else
  match steps with
  | 0 => (good.map (fun ewn =>
      { ewn with env := { ewn.env with error := some .OutOfFuel }, exitLabel := .none })
      ++ errors,
      noStats.increment s!"{Evaluator.Stats.simulatingStmtHitOutOfFuel}" good.length,
      shared)
  | steps' + 1 =>
    have _htermination_lemma : wfParam steps' < steps' + 1 := by simp [wfParam]
    match ss with
    | [] => (Ewns, noStats, shared)
    | s :: rest =>
      let (continuing, exiting) :=
        good.partition (fun (ewn : EnvWithNext) => ewn.exitLabel.isNone)
      -- Counted before the paths are evaluated, so each path's env has one reference.
      let continuingCount := continuing.length
      let (resultsRev, stmtStats, shared) := continuing.foldl
        (fun (acc, statsAcc, shared) (ewn : EnvWithNext) =>
          let (res, stmtS, shared) := evalOneStmt ewn s shared
            (fun e ss shared => evalAuxGo steps' [e] ss shared)
            (fun e c c' t f shared => processIteBranches steps' e c c' t f shared)
          (res.reverse ++ acc, statsAcc.merge stmtS, shared))
        ([], noStats, shared)
      let results := resultsRev.reverse
      let stmtStats := stmtStats.increment
        s!"{Evaluator.Stats.simulatedStmts}" continuingCount
      let (results, stmtStats) := enforcePathCap results stmtStats
      -- A statement every path skips after an `exit`: its obligations go on the first exiting
      -- path.
      let exiting := match continuing, exiting with
        | [], first :: more =>
          { first with env.deferred := first.env.deferred ++
              collectDeadAfterExit [s] first.env.pathConditions.consume } :: more
        | _, _ => exiting
      -- Exiting paths first to preserve source order: they were set
      -- to exit before this statement, so their obligations precede
      -- obligations generated by continuing paths.
      let allPaths := exiting ++ results ++ errors
      let (finalResults, restStats, shared) :=
        evalAuxGo steps' allPaths rest shared
      (finalResults, stmtStats.merge restStats, shared)
  termination_by (steps, Imperative.Block.sizeOf ss)

def processIteBranches (steps : Nat) (Ewn : EnvWithNext)
    (cond cond' : Expression.Expr) (then_ss else_ss : Statements)
    (shared : SharedEvalState) : List EnvWithNext × Statistics × SharedEvalState :=
  let splitId := shared.nextSplitId
  let shared := { shared with nextSplitId := shared.nextSplitId + 1 }
  let Ewn := { Ewn with env := Ewn.env.pushEmptyScope }
  let depth := Ewn.env.pathConditions.scopes.length + 1
  let label_true := toString (f!"<label_ite_cond_true: {cond.eraseTypes}>")
  let label_false := toString (f!"<label_ite_cond_false: !({cond.eraseTypes})>")
  let path_conds_true := Ewn.env.pathConditions.push [.assumption label_true cond' #[]]
  let path_conds_false := Ewn.env.pathConditions.push
                            [.assumption label_false (Lambda.LExpr.ite evalLoc cond'
                                (Lambda.LExpr.false evalLoc) (Lambda.LExpr.true evalLoc)) #[]]
  have : 1 <= Imperative.Block.sizeOf then_ss := by
   unfold Imperative.Block.sizeOf; split <;> omega
  have : 1 <= Imperative.Block.sizeOf else_ss := by
   unfold Imperative.Block.sizeOf; split <;> omega
  have : Imperative.Block.sizeOf then_ss < Imperative.Block.sizeOf then_ss +
                                          Imperative.Block.sizeOf else_ss := by
    omega
  have : Imperative.Block.sizeOf else_ss < Imperative.Block.sizeOf then_ss +
                                          Imperative.Block.sizeOf else_ss := by
   omega
  -- Both branches' envs are built before either runs, so the then branch's env holds the
  -- only reference to the obligations so far.
  let pathCap := Ewn.env.pathCap
  let Ewn_t := { Ewn with env := { Ewn.env with pathConditions := path_conds_true } }
  let Ewn_f := { Ewn with env := { Ewn.env with pathConditions := path_conds_false,
                                                deferred := #[] } }
  let (Ewns_t, stats_t, shared) := evalAuxGo steps [Ewn_t] then_ss shared
  let (Ewns_f, stats_f, shared) := evalAuxGo steps [Ewn_f] else_ss shared
  let branchStats := stats_t.merge stats_f
  match Ewns_t, Ewns_f with
  | [{ env := E_t, exitLabel := .none, ..}],
    [{ env := E_f, exitLabel := .none, ..}] =>
    -- Each branch's own scope is popped before merging, so the merge never sees a
    -- variable declared inside a branch.
    ([{ env := Env.merge cond' E_t.popScope E_f.popScope, exitLabel := .none }],
     branchStats.increment s!"{Evaluator.Stats.processIteBranches_merged}",
     shared)
  | _, _ =>
    let popAll (ewns : List EnvWithNext) :=
      ewns.map (fun ewn => { ewn with env := ewn.env.popScope })
    match pathCap with
    | .some _ =>
      let tagSplit (ewns : List EnvWithNext) (side : Bool) : List EnvWithNext :=
        ewns.map (fun ewn =>
          { ewn with splitConds := ewn.splitConds.push ⟨splitId, cond', side, depth⟩ })
      let Ewns_tagged := tagSplit Ewns_t true ++ tagSplit Ewns_f false
      (popAll Ewns_tagged,
       branchStats.increment s!"{Evaluator.Stats.processIteBranches_diverged}",
       shared)
    | .none =>
      (popAll (Ewns_t ++ Ewns_f),
       branchStats.increment s!"{Evaluator.Stats.processIteBranches_diverged}",
       shared)
  termination_by (steps, Imperative.Block.sizeOf then_ss + Imperative.Block.sizeOf else_ss)

end

def evalAux (E : Env) (ss : Statements) (optExit : Option (Option String)) :
  List EnvWithNext × Statistics :=
  -- The name supply leaves `E` and is threaded through every path; each result gets the
  -- final one.
  let (names, E) := E.takeNames
  let ewn : EnvWithNext := { env := E, exitLabel := optExit }
  let (result, stats, shared) := evalAuxGo (Imperative.Block.sizeOf ss) [ewn] ss { names }
  (result.map fun ewn => { ewn with env := ewn.env.withNames shared.names }, stats)

def exitToError : EnvWithNext → Env
  | { env, exitLabel := .none, .. } => env
  | { env, exitLabel := .some (.some l), .. } => ({ env with error := some (.LabelNotExists l) })
  | { env, exitLabel := .some .none, .. } => ({ env with error := some (.Misc "exit outside of any block") })

/--
A symbolic simulator for statements yielding a list of resulting environments.
-/
def eval (E : Env) (ss : Statements) : List Env × Statistics :=
  let (ewns, stats) := evalAux E ss .none
  (ewns.map exitToError, stats)

/--
A symbolic simulator for statements yielding one environment.
-/
def evalOne (E : Env) (ss : Statements) : Env :=
  -- `E` stays alive for the error case without the name supply, so the supply has one
  -- reference during evaluation.
  let (names, E) := E.takeNames
  match (eval (E.withNames names) ss).fst with
  | [E'] => E'
  | _ => ({ E with error := some (.Misc "More than one result environment") })

---------------------------------------------------------------------

/-- The `EvalError` that `Command.runCall` reports for an `EvalM` halt `h`. -/
def evalHaltError : EvalHalt → EvalError Expression
  | .assertFailed a => .AssertFail a.label HasBool.ff a.metadata
  | .stuck .replayFuelExhausted | .stuck .callDepthExceeded => .OutOfFuel
  | .stuck (.assumptionFalseUnderReplay l) => .Misc f!"assume ({l}) condition is false"
  | .stuck (.unsupportedCalleeNotFound p) => .Misc f!"procedure '{p}' not found"
  | h => .Misc h.describe

/-- The options `Command.runCall` runs a call from `E` with in call mode `mode`. -/
def Command.callOpts (mode : Imperative.CallMode) (E : Env) : EvalOpts :=
  { fuel := E.exprEnv.config.fuel
    callMode := mode
    assertPolicy := if E.collectAllAssertFailures then .collect else .halt
    assumePolicy := if E.ignoreAssumes then .ignore else .enforce
    choicePolicy := if E.pickDefaults then .pickDefault else .halt }

/-- `Command.runCall` from the `Program.EvalPrep` `P` of `Command.callOpts mode E` and of `E`
    (`Program.callEvalIn`), so that a caller that runs several calls from `E` builds it once. -/
def Command.runCallIn (P : Program.EvalPrep) (lhs : List Expression.Ident)
    (procName : String) (args : List Expression.Expr) (fuel : Nat) (E : Env) : Env :=
  match fuel, Program.Procedure.find? E.program ⟨procName, ()⟩ with
  | 0, _ => { E with error := some .OutOfFuel }
  | _, none => CmdEval.updateError E (.Misc s!"procedure '{procName}' not found")
  | _ + 1, some proc =>
    let ins := proc.header.inputs.keys
    let outs := proc.header.outputs.keys
    if args.length != ins.length then
      CmdEval.updateError E (.Misc s!"procedure '{procName}': expected {ins.length} arguments, got {args.length}")
    else if lhs.length != outs.length then
      CmdEval.updateError E (.Misc s!"procedure '{procName}': expected {outs.length} output arguments, got {lhs.length}")
    else
    let (tgts, exprEnv) := Env.genVars (lhs.map (·.name)) E.exprEnv
    let E := { E with exprEnv }
    let r := Program.callEvalIn P E procName tgts args fuel
    let E := { E with assertFailures := r.failures.reverse ++ E.assertFailures }
    match r.halt with
    | some h =>
      -- A run that a failed `assert` ended reports that failure.
      let e := match r.failedAssertEnd? with
        | some (l, md) => .AssertFail l HasBool.ff md
        | none => evalHaltError h
      { E with error := some e }
    | none => (lhs.zip r.outputs).foldl (fun E (x, (_, v)) =>
        v.elim E (E.insertInContext (x, none))) E


/--
Run `call procName(args; out lhs)` from `E` under `EvalM` (`Program.callEval`) in call mode `mode`,
with run fuel `fuel` and the evaluation fuel of `E`. A false assertion is collected into
`E.assertFailures` (most recent first) when `E.collectAllAssertFailures` holds and stops the run
otherwise; an `assume` is skipped when `E.ignoreAssumes` holds and enforced otherwise. Unless
`E.pickDefaults` holds, the run stops before it reads a value the program leaves unspecified
(`ChoicePolicy.halt`: a nondeterministic choice whose value an assertion, guard or output may read,
an integer division or remainder by zero, a destructor of another constructor, also inside the
body of a recursive function); with it, such a value is the default of its type
(`ChoicePolicy.pickDefault`). The outputs are computed into fresh targets
(`Env.genVars`), an output that is also an input starting from that input, and copied into `lhs`.
A run that stops sets `error` (`evalHaltError`), and leaves `lhs` unset. A run that a failed
`assert` ends, at the assumption of its condition (`EvalCallResult.failedAssertEnd?`), sets the
`AssertFail` of that assertion.
-/
def Command.runCall (mode : Imperative.CallMode) (lhs : List Expression.Ident)
    (procName : String) (args : List Expression.Expr) (fuel : Nat) (E : Env) : Env :=
  Command.runCallIn (Program.EvalPrep.of (Command.callOpts mode E) E) lhs procName args fuel E

end Statement
end Core

end -- public section

---------------------------------------------------------------------
