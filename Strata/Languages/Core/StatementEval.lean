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
public import Strata.DL.Imperative.StmtEval
public import Strata.Languages.Core.StatementSemantics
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
An environment with an optional exit label.
-/
structure EnvWithNext where
  env  : Env
  /-- `none` = no exit active; `some none` = exit nearest block; `some (some l)` = exit block `l` -/
  exitLabel : Option (Option String) := .none
  /-- Stack of unmerged split conditions. Each entry is
      `(splitId, cond, side)` where `splitId` uniquely identifies the
      split origin (both paths from the same split get the same
      `splitId`), `cond` is the branch condition expression, and
      `side` distinguishes the branches (`true` = then, `false` = else
      for ITE splits). Last element is the most recent (innermost)
      unmerged split.

      Key invariant: both sides of a split always share the same
      `splitId` and `cond`; only `side` differs. Entries are only
      pushed in `processIteBranches` when `pathCap` is active.
      `mergeCondPairs` relies on this to correctly pair and merge
      paths. -/
  splitConds : Array (Nat × Expression.Expr × Bool) := #[]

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
Extract the first element from `pool` whose most recent `splitConds`
entry has the given `splitId`. Returns `(matched_element, remaining_pool)`
or `none`.
-/
private def extractMatchingSplitId (splitId : Nat)
    (pool acc : List EnvWithNext) :
    Option (EnvWithNext × List EnvWithNext) :=
  match pool with
  | [] => none
  | e :: rest =>
    match e.splitConds.back? with
    | some (sid, _, _) =>
      if sid == splitId then some (e, acc.reverse ++ rest)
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
    · next sid _ _ =>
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
false-branch path with a matching most-recent `splitId`. Matched pairs
are merged via `Env.merge` and collected in `paired`.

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
    match e_t.splitConds.back? with
    | some (splitId, split_cond, _) =>
      match extractMatchingSplitId splitId remaining_f [] with
      | some (e_f, remaining_f') =>
        let merged : EnvWithNext := {
          env := Env.merge split_cond e_t.env e_f.env,
          exitLabel := .none,
          splitConds := e_t.splitConds.pop }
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
    · next splitId split_cond _ _ =>
      split
      · next e_f remaining_f' heq =>
        have hlen := extractMatchingSplitId_length splitId remaining_f [] e_f remaining_f' heq
        simp only [List.length_nil, Nat.add_zero] at hlen
        have ih := ih unmatched_t remaining_f' ({
          env := Env.merge split_cond e_t.env e_f.env,
          exitLabel := .none,
          splitConds := e_t.splitConds.pop } :: paired)
        simp only [List.length_cons] at ih ⊢
        omega
      · have ih := ih (e_t :: unmatched_t) remaining_f paired
        simp only [List.length_cons] at ih ⊢; omega
    · have ih := ih (e_t :: unmatched_t) remaining_f paired
      simp only [List.length_cons] at ih ⊢; omega


/--
Merge paths by matching splitId pairs from `splitConds`.
Each round finds at least one pair (when `paired` is non-empty),
strictly reducing the path count. Terminates by `ewns.length`.
Stops when the path count is at or below `target`.
-/
private def mergeCondPairs (ewns : List EnvWithNext)
    (target : Nat) : List EnvWithNext :=
  if ewns.length <= target then ewns
  else
  let p := (fun e : EnvWithNext =>
    match e.splitConds.back? with
    | some (_, _, b) => b
    | none => true)
  let parts := ewns.partition p
  let r := findCondPairs parts.1 [] parts.2 []
  -- processIteBranches always tags both sides of a split with the same
  -- splitId, so findCondPairs always finds at least one pair when paths
  -- from opposite sides exist. This guard prevents an infinite loop if
  -- that invariant were ever violated.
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
          { ewn with splitConds := ewn.splitConds.push (splitId, cond', side) })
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

mutual

/--
Interpret a single procedure call.

Importantly, this creates a separate Env to execute the body of the procedure with,
which initially only contains input/output variables.
The resulting Env is the original passed in Env with the output variables copied back into it.
The call mode `mode` decides how a call to an opaque procedure (`Body.isOpaque`) runs
(`CallMode.runsContract`): under `CallMode.contract` it runs as its contract, under
`CallMode.execute` its body runs; a call to an abstract procedure runs as its contract in both
modes. A call run as its contract asserts the callee's non-free preconditions, and a failing one is
an assertion failure as for any `assert`. Then, for a callee none of whose postconditions reads an
output (inout or output-only), each output gets a fresh value, distinct for each call and each
output, and the postconditions, which read only inputs and the call-time values `old X` of the
input and inout parameters, are assumed (skipped, like every assumption, when the environment
ignores assumptions). A callee with a postcondition that reads an output stops the run with an
error naming that output: the run chooses no value for it, so the contract cannot be followed
concretely. This error does not depend on whether assumptions are ignored, so a postcondition on
an output is never dropped.
-/
def Command.runCall (mode : Imperative.CallMode) (lhs : List Expression.Ident)
    (procName : String) (args : List Expression.Expr) (fuel : Nat) (E : Env) : Env :=
    match fuel with
    | 0 => { E with error := some .OutOfFuel }
    | fuel' + 1 =>
    match Program.Procedure.find? E.program ⟨procName, ()⟩ with
    | none => CmdEval.updateError E (.Misc s!"procedure '{procName}' not found")
    | some proc =>
        match args.mapM (Lambda.LExpr.run E.exprEnv) with
        | .error s => CmdEval.updateError E (.Misc s)
        | .ok argVals =>
          let formalBindings : List (CoreIdent × (Option Lambda.LMonoTy × Expression.Expr)) :=
            proc.header.inputs.keys.zip proc.header.inputs.values |>.zip argVals
            |>.map fun ((name, ty), val) => (name, (some ty, val))
          if argVals.length != proc.header.inputs.keys.length then
            CmdEval.updateError E (.Misc s!"procedure '{procName}': expected {proc.header.inputs.keys.length} arguments, got {argVals.length}")
          else
            -- An output formal starts from the caller's current value of the variable it is
            -- written back to, as `Imperative.CallEntry` reads the caller's `out` variables.
            let outputBindings : List (CoreIdent × (Option Lambda.LMonoTy × Expression.Expr)) :=
              (proc.header.outputs.keys.zip proc.header.outputs.values).zipIdx.map
                fun ((name, ty), i) =>
                  let val := (lhs[i]? >>= E.exprEnv.state.find?).map (·.snd)
                  (name, (some ty, val.getD (Lambda.LExpr.read evalLoc name none)))
            let callEnv : Env := { E with
              exprEnv := { E.exprEnv with
                state := [formalBindings ++ outputBindings] } }
            let ops : Imperative.RunOps Expression Command Env := {
              -- Guards are compared with `HasBool.tt` by `==`, so the result's
              -- locations are normalized to `valueLoc` (metadata does not affect
              -- the value, only the `==` with the located literal `HasBool.tt`).
              evalExpr := fun E e =>
                some ((Lambda.LExpr.evalWithLState E.exprEnv.config.fuel E.exprEnv e).fst.replaceMetadata (fun _ => valueLoc))
              evalCmd := Command.run mode fuel'
              pushScope := fun E => E.pushEmptyScope
              popScope := fun E => E.popScope
              hasError := fun E => E.error.isSome
              addError := fun E msg => CmdEval.updateError E (.Misc msg)
            }
            -- The kind of a callee run as its contract, for diagnostics.
            let kind := if proc.body.isAbstract then "abstract" else "opaque"
            -- The callee's contract, run in place of its body.
            let runContract (_ : Unit) : Imperative.RunConfig Expression Command Env :=
              let constrained := proc.header.outputs.keys.find? fun o =>
                proc.spec.postconditions.values.any fun check =>
                  (Lambda.LExpr.freeVars check.expr).any (·.1 == o)
              let refusal : Option String := constrained.map fun (o : CoreIdent) =>
                s!"its postcondition constrains the havocked output '{o.name}'"
              match refusal with
              | none =>
                -- `old X` of an input or inout parameter `X` denotes its value at the call, as in
                -- call elimination.
                let oldBindings := formalBindings.map
                  fun ((name, v) : CoreIdent × (Option Lambda.LMonoTy × Expression.Expr)) =>
                    (CoreIdent.mkOld name.name, v)
                let contract := proc.contractStmts proc.header.outputs.keys #[]
                Imperative.runStmt ops fuel' (.stmts contract { callEnv with
                  exprEnv := { callEnv.exprEnv with
                    state := [formalBindings ++ outputBindings ++ oldBindings] } })
              | some reason =>
                match Imperative.runStmt ops fuel' (.stmts proc.preconditionAsserts callEnv) with
                | .terminal callEnv' =>
                  if callEnv'.error.isSome then .terminal callEnv' else
                  .terminal (CmdEval.updateError callEnv' (.Misc
                    s!"cannot concretely execute the call to the {kind} procedure '{procName}': \
                      {reason}"))
                | cfg => cfg
            let configAfter := match proc.body with
              | .structured ss _ =>
                if mode.runsContract proc.body then runContract () else
                let config : Imperative.RunConfig Expression Command Env :=
                  .stmts ss callEnv
                Imperative.runStmt ops fuel' config
              | .cfg g _ =>
                if mode.runsContract proc.body then runContract () else
                Imperative.runCFG ops g.blocks fuel' g.entry callEnv
              | .abstract => runContract ()
            match configAfter with
            | .terminal callEnv' =>
              -- The names the call generated stay used, so a later call cannot generate them again.
              let E := { E with
                assertFailures := callEnv'.assertFailures
                havocOrigins := callEnv'.havocOrigins
                exprEnv := { E.exprEnv with config := { E.exprEnv.config with
                  names := callEnv'.exprEnv.config.names } } }
              match callEnv'.error with
              | some _ => { E with error := callEnv'.error }
              | none =>
                if lhs.length != proc.header.outputs.keys.length then
                  CmdEval.updateError E (.Misc s!"procedure '{procName}': expected {proc.header.outputs.keys.length} output arguments, got {lhs.length}")
                else
                  let outputVals := proc.header.outputs.keys.map fun name =>
                    (callEnv'.exprEnv.state.findD name (none,
                        Lambda.LExpr.read evalLoc name none)).snd
                  -- The fresh value the output of a callee run as its contract gets is remembered
                  -- with the call, for a later diagnostic that reads it.
                  let fresh : List (CoreIdent × String × String × String) :=
                    (proc.header.outputs.keys.zip outputVals).filterMap fun (o, v) =>
                      match v with
                      | .read _ x _ => some (x, kind, procName, o.name)
                      | _ => none
                  let E := if mode.runsContract proc.body then
                      { E with havocOrigins := fresh ++ E.havocOrigins }
                    else E
                  lhs.zip outputVals |>.foldl (fun env (name, val) =>
                    env.insertInContext (name, none) val) E
            | cfg => CmdEval.updateError
                { E with assertFailures := cfg.state.assertFailures }
                (.Misc "failed to terminate")

def Command.run (mode : Imperative.CallMode) (fuel : Nat) (E : Env) (c : Command) : Env :=
  match c with
  | .cmd c =>
    Imperative.Cmd.run E c
  | .call pname _ args _md =>
    if let some msg := callError? E.program pname args then
      CmdEval.updateError E (.Misc (illFormedCallText msg))
    else
    Command.runCall mode (CallArg.getLhs args) pname (CallArg.getInputExprs args) fuel E

end

end Statement
end Core

end -- public section

---------------------------------------------------------------------
