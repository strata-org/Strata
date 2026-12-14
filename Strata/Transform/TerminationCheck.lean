/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Pipeline.Messages

public import Strata.Languages.Core.PipelinePhase
import Strata.DL.Lambda.AdtRankAxioms
import Strata.Languages.Core.Factory
import Strata.DL.Lambda.LExprType
import all Strata.DL.Lambda.FactoryProps
import Strata.Util.Tactics
import Strata.Languages.Core.AbstractCalls
import Strata.Util.Name
import Strata.Languages.Core.NameSets

/-! # Termination Checking for Recursive Functions

This transformation generates termination-checking lemmas for recursive
function blocks. For each `recFuncBlock`, it:

1. Determines the termination measure for each function: either structural
   (decreasing on an ADT parameter via `adtRank`) or int-valued (a
   user-supplied integer expression that decreases).
2. For structural recursion, generates `D..adtRank` function declarations and
   per-constructor axioms for the relevant datatypes.
3. Generates one lemma `f_terminates_i` per recursive call site of each
   function `f`, stating that the measure decreases there (and is non-negative
   for int-valued measures), and adds it to `f`'s `lemmas`.
4. Generates one lemma `false`, `f_terminates_unapplied_i`, per use of a function of the
   block in the body of `f` that is not a call passing at least as many arguments as the
   callee has inputs, such as a block function passed as a value, and per use of a function
   of the block in a precondition of `f`, so that `f`'s termination check fails there.
-/

public section

namespace Core
namespace TermCheck

open Lambda
open Strata (Message FileRange)
open Strata.DL.Util (FuncAttr)
open Core.Transform

/-- Prefix of the type variables standing for a callee's type parameters that a call does not
    determine, in a Core termination lemma. A program may use it: the pass then names them apart
    from the program's names (`Program.takenWithPrefix`). -/
@[expose] def termTyVarPrefix : String := "$__termty"

/-- Statistics keys tracked by the termination checking transformation. -/
inductive Stats where
  | termCheckLemmasGenerated
  | adtRankAxiomsGenerated

#derive_prefixed_toString Stats "TermCheck"

/-- Classifies the termination measure for a recursive function. -/
inductive DecreasesKind where
  | structural (paramIdx : Nat) (dtName : String)
  | intValued (measure : Expression.Expr)

/-- Validate that a parameter index refers to a known ADT type, returning `.structural`. -/
private def validateStructuralParam (func : Function) (tf : @TypeFactory Unit)
    (idx : Nat)
    : Except String DecreasesKind := do
  if FuncAttr.findInlineIfConstr func.attr |>.isNone then
    .error s!"recursive function '{func.name.name}': structural recursion requires @[cases]"
  match func.inputs.values[idx]? with
  | some (.tcons n _) =>
    if (tf.getType n).isSome then .ok (.structural idx n)
    else .error s!"recursive function '{func.name.name}': decreasing parameter type '{n}' is not a known datatype"
  | some _ =>
    .error s!"recursive function '{func.name.name}': decreasing parameter must have a datatype type"
  | none =>
    .error s!"recursive function '{func.name.name}': decreasing parameter index {idx} is out of range"

/-- Determine the `DecreasesKind` for a recursive function, validating types
    against the TypeFactory. This is the single source of truth for validating
    ADT-valued (fvar) measures, which require TypeFactory information not
    available during type checking in `FunctionType`. -/
private def getDecreasesKind (func : Function) (tf : @TypeFactory Unit)
    : Except String DecreasesKind := do
  match func.measure with
  | some (.fvar _ id _) =>
    match func.inputs.findWithIdx? id with
    | some (_, .int) => .ok (.intValued (.fvar coreLoc id (.some .int)))
    | some (idx, _) => validateStructuralParam func tf idx
    | none =>
      .error s!"recursive function '{func.name.name}': decreases variable '{id}' is not a parameter"
  | some measure =>
    .ok (.intValued measure)
  | none =>
    match FuncAttr.findInlineIfConstr func.attr with
    | some idx => validateStructuralParam func tf idx
    | none =>
      .error s!"recursive function '{func.name.name}' requires a 'decreases' clause or a '@[cases]' parameter for termination checking"

/-- Extract the datatype name from a monomorphic type.
  Precondition: `ty` must be a `.tcons`
  (enforced by error checking in `termCheck`). -/
private def adtNameOf (ty : LMonoTy) : String :=
  match ty with
  | .tcons n _ => n
  | _ => ""

/-- Check if an expression contains a call to any operation in the given name list. -/
private def containsOpCall (e : Expression.Expr) (names : List String) : Bool :=
  match e with
  | .op _ opName _ => opName.name ∈ names
  | .app _ fn arg => containsOpCall fn names || containsOpCall arg names
  | .ite _ c t f => containsOpCall c names || containsOpCall t names || containsOpCall f names
  | .eq _ e1 e2 => containsOpCall e1 names || containsOpCall e2 names
  | .abs _ _ _ body => containsOpCall body names
  | .quant _ _ _ _ tr body => containsOpCall tr names || containsOpCall body names
  | _ => false

/-- The condition under which the operand at position `i` of the call of `op` to the operands
    `args` is evaluated, when it is the second operand of a short-circuit connective
    (`Lambda.shortCircuitGuard`). `none` for every other operand. -/
private def operandGuard (op : Expression.Expr) (args : List Expression.Expr) (i : Nat) :
    Option Expression.Expr :=
  match op, args, i with
  | .op _ n _, [lhs, _], 1 => shortCircuitGuard coreLoc n lhs
  | _, _, _ => none

/-- Extract termination obligations from an expression. The conditions under which a call is
    evaluated, from the `ite` branches and the second operands of `&&`, `||` and `==>` around it,
    are accumulated and wrapped as implications in the obligation expression, mirroring
    `collectWFObligations`. A call under a binder of `body` (a quantifier or a lambda) gets its
    obligation and the conditions inside the binder quantified universally over the bound
    variable; a trigger is not evaluated and gets none.

    `mkObligations` is called at each occurrence of a function of `recFuncNames` with the
    function's name, its operator annotation and the arguments it is applied to, `[]` for an
    occurrence that is not applied. It returns the obligation expressions (e.g., adtRank
    decrease for structural, or nonNeg + decrease for int-valued). -/
private def extractTermObligations
    (body : Expression.Expr)
    (recFuncNames : List String)
    (mkObligations : String → Option LMonoTy → List Expression.Expr →
      Except String (List Expression.Expr))
    : Except String (List Expression.Expr) :=
  go (LExpr.betaReduceRedexesPreservingArgs body) []
where
  /-- The obligations of the occurrence of `name` annotated `ty` and applied to `args`, under the
      conditions `implications`. -/
  call (name : String) (ty : Option LMonoTy) (args : List Expression.Expr)
      (implications : List (ExpressionMetadata × Expression.Expr)) :
      Except String (List Expression.Expr) :=
    if name ∈ recFuncNames then do
      let obs ← mkObligations name ty args
      .ok (obs.map (wrapImplications (T := CoreLParams) implications ·))
    else .ok []
  /-- The obligations `obs` of the body of a binder named `name` of type `ty`, quantified
      universally over its bound variable. -/
  under (name : String) (ty : Option LMonoTy)
      (obs : List Expression.Expr) : List Expression.Expr :=
    obs.map (LExpr.all coreLoc name ty ·)
  go (e : Expression.Expr) (implications : List (ExpressionMetadata × Expression.Expr))
      : Except String (List Expression.Expr) :=
    match _he: e with
    | .ite _ c t f => do
      let cObs ← go c implications
      let tObs ← go t ((coreLoc, c) :: implications)
      let notC : Expression.Expr :=
        LExpr.mkApp coreLoc (@boolNotFunc CoreLParams).opExpr [c]
      let fObs ← go f ((coreLoc, notC) :: implications)
      return cObs ++ tObs ++ fObs
    | .op _ opName opTy => call opName.name opTy [] implications
    | .app _ fn arg =>
      match _h : getLFuncCall e with
      | (op, args) => do
        let argObs ← args.attach.zipIdx.flatMapM fun (⟨a, _⟩, i) =>
          go a (match operandGuard op args i with
            | some g => (coreLoc, g) :: implications
            | none => implications)
        let callObs ← match op with
          | .op _ opName opTy => call opName.name opTy args implications
          | _ => do
            let fnObs ← go fn implications
            let argObs2 ← go arg implications
            .ok (fnObs ++ argObs2)
        return argObs ++ callObs
    | .eq _ e1 e2 => do
      let obs1 ← go e1 implications
      let obs2 ← go e2 implications
      return obs1 ++ obs2
    | .abs _ name ty body => do
      let obs ← go body (implications.map fun (m, h) => (m, LExpr.liftBVars 1 h))
      return under name ty obs
    | .quant _ _ name ty _ body => do
      let obs ← go body (implications.map fun (m, h) => (m, LExpr.liftBVars 1 h))
      return under name ty obs
    | _ => .ok []
  termination_by e.sizeOf
  decreasing_by
    all_goals (try term_by_mem)
    rename_i a_in
    have h := getLFuncCall_smaller _h a a_in
    subst_vars
    simp_all

/-- The occurrences, with their locations, of the functions of a recursive block in `e` that
    the walk of `extractTermObligations` does not read as a call passing at least as many
    arguments as the callee has inputs: block functions with inputs used as values (such as `g`
    in `app(g, x)`), and partial applications. A function without inputs is called wherever it
    stands, and a call passing more arguments applies the callee's result to the others.
    `arity` lists the block's function names with their input counts. Each use is listed once.
    The walk descends into lambda and quantifier bodies, but not into triggers, which are not
    evaluated. -/
private def unappliedUses (arity : List (String × Nat)) (e : Expression.Expr) :
    List (String × ExpressionMetadata) :=
  go (LExpr.betaReduceRedexesPreservingArgs e)
where
  go (e : Expression.Expr) : List (String × ExpressionMetadata) :=
    match _he : e with
    | .op m o _ => if (arity.lookup o.name).any (· != 0) then [(o.name, m)] else []
    | .ite _ c t f => go c ++ go t ++ go f
    | .app _ fn arg =>
      match _h : getLFuncCall e with
      | (op, args) =>
        let argUses := args.attach.flatMap fun ⟨a, _⟩ => go a
        match op with
        | .op m o _ =>
          match arity.lookup o.name with
          | some n => if n ≤ args.length then argUses else argUses ++ [(o.name, m)]
          | none => argUses
        | _ => go fn ++ go arg
    | .eq _ a b => go a ++ go b
    | .abs _ _ _ b => go b
    | .quant _ _ _ _ _ b => go b
    | _ => []
  termination_by e.sizeOf
  decreasing_by
    all_goals (try term_by_mem)
    · rename_i a_in
      have h := getLFuncCall_smaller _h a a_in
      subst_vars
      simp_all

/-- The occurrences, with their locations, of the functions named in `names` in `e`, whether
    they head a call or not. Triggers, which are not evaluated, are not walked. -/
private def blockOpUses (names : List String) :
    Expression.Expr → List (String × ExpressionMetadata)
  | .op m o _ => if o.name ∈ names then [(o.name, m)] else []
  | .app _ fn arg => blockOpUses names fn ++ blockOpUses names arg
  | .ite _ c t f => blockOpUses names c ++ blockOpUses names t ++ blockOpUses names f
  | .eq _ a b => blockOpUses names a ++ blockOpUses names b
  | .abs _ _ _ b => blockOpUses names b
  | .quant _ _ _ _ _ b => blockOpUses names b
  | _ => []

/-- Build a type substitution that specializes a polymorphic datatype's type
    variables to the concrete type arguments used at a call site.
    E.g., for `MyList` with `typeArgs = ["a"]` and concrete type `MyList int`,
    produces `[("a", int)]`. -/
private def mkTySubst (tf : @TypeFactory Unit) (concreteTy : LMonoTy) : Subst :=
  match concreteTy with
  | .tcons adtName concreteArgs =>
    if concreteArgs.isEmpty then Subst.empty
    else match tf.getType adtName with
      | some dt =>
        if dt.typeArgs.length != concreteArgs.length then Subst.empty
        else Strata.Util.HMaps.ofScopes [dt.typeArgs.zip concreteArgs]
      | none => Subst.empty
  | _ => Subst.empty -- unreachable: termCheck Step 1 rejects non-.tcons types

/-- Whether `e` is a full application of a constructor of the datatype
    `dtName` without a field of a datatype of its block (`LConstr.hasBlockField`).
    The rank of such a value is `0`, which the adtRank axioms allow, since they
    give it a rank of `0` or more and every other value a rank of `1` or more.
    Ranks are defined over the whole block of `dtName`, since a field of one of
    its datatypes can have the type of another. -/
private def isRankZeroConstr (tf : @TypeFactory Unit) (dtName : String) (e : Expression.Expr) :
    Bool :=
  match tf.getType dtName, tf.getBlock? dtName with
  | some d, some block =>
    match datatypeGetConstr d e with
    | some (c, _, args) => args.length == c.args.length && !c.hasBlockField block
    | none => false
  | _, _ => false

/-- Compute the call-site measure expression at the call's type instance
    `inst`. For structural, wraps the decreasing arg with adtRank, or is `0`
    when the arg is a constructor without recursive fields (see
    `isRankZeroConstr`). For int-valued, substitutes formals with actuals. The
    instance is `none` only for an unannotated call, and the rank is then left
    unannotated; `mkTermCheckLemmas` rejects an annotated call whose annotation
    does not instantiate the callee's signature. -/
private def computeCallMeasure
    (tf : @TypeFactory Unit)
    (calleeName : String)
    (calleeKind : DecreasesKind)
    (calleeFormals : List Expression.Ident)
    (calleeInputTys : List LMonoTy)
    (inst : Option SubstOne)
    (callArgs : List Expression.Expr)
    (rankName : String → String := adtRankFuncName)
    : Except String Expression.Expr :=
  match calleeKind with
  | .structural calleeIdx calleeDtName =>
    match callArgs[calleeIdx]?, calleeInputTys[calleeIdx]? with
    | some arg, some calleeAdtTy =>
      -- An argument with a bound variable keeps its rank, so that
      -- `mkTermCheckLemmas` rejects it, even a constructor such as `Leaf(y)`
      -- whose rank is `0` whatever `y` is. The call need not decrease, and an
      -- unproved termination lemma does not stop the function's definition
      -- from being assumed, which may then prove a false assertion.
      if !arg.hasBVar && isRankZeroConstr tf calleeDtName arg then .ok (LExpr.intConst coreLoc 0)
      else
        -- TODO: prove that the transformations preserve typing; then this branch is
        -- provably unreachable on pipeline input.
        let rankTy := inst.map fun σ => LMonoTy.subst [σ] (.arrow calleeAdtTy .int)
        .ok (LExpr.mkApp coreLoc (.op coreLoc (rankName calleeDtName) rankTy) [arg])
    | _, _ => .error s!"termination checking '{calleeName}': decreasing parameter index {calleeIdx} is out of range at call site"
  | .intValued calleeMeasure =>
    if calleeFormals.length != callArgs.length then
      .error s!"termination checking '{calleeName}': call has {callArgs.length} arguments but function expects {calleeFormals.length}"
    else
      let calleeMeasure := match inst with
        | some σ => calleeMeasure.applyTypeSubst [σ]
        -- TODO: prove that the transformations preserve typing; then this branch is
        -- provably unreachable on pipeline input.
        | none => calleeMeasure
      .ok (LExpr.substFvarsLifting calleeMeasure (calleeFormals.zip callArgs))

/-- Compute the caller's measure expression from its DecreasesKind. -/
private def computeCallerMeasure (func : Function) (kind : DecreasesKind)
    (rankName : String → String := adtRankFuncName) : Except String Expression.Expr :=
  match kind with
  | .structural idx dtName =>
    match func.inputs.keys[idx]?, func.inputs.values[idx]? with
    | some param, some adtTy =>
      .ok (LExpr.mkApp coreLoc (.op coreLoc (rankName dtName) (.some (.arrow adtTy .int)))
        [.fvar coreLoc param (.some adtTy)])
    | _, _ => .error s!"termination checking '{func.name.name}': decreasing parameter index {idx} is out of range"
  | .intValued m => .ok m

/-- The phase name the lemmas `termCheck` adds are marked with (`MetaData.markGenerated`): its
    origin map reports them on lines of their own (`generatedByMark`). -/
@[expose] def generatedMark : String := "termCheck"

/-- Generate the termination-checking lemmas for a single function: one per
    obligation, quantified over the function's inputs and generic in its type
    parameters. Returns `[]` if the function has no recursive calls or no
    valid decreasing parameter. The polymorphic `adtRankAxioms` are
    specialized to the type of the function's decreasing parameter and, with
    the function's preconditions, become hypotheses of each lemma, so they
    are not assumed by any other obligation. The preconditions'
    well-formedness is checked by the function's own well-formedness lemmas,
    and the generated axioms do not use partial functions. Calls to the
    functions of `block`, the recursive block of `func`, are abstracted, so
    that the lemmas hold whatever these functions return.

    Each use of a function of `block` in the body of `func` other than as the head of a call
    passing at least as many arguments as the callee has inputs (`unappliedUses`), and each use
    of a function of `block` in a precondition of `func`, called or not (`blockOpUses`), gets a
    lemma `false`, named `<func>_terminates_unapplied_<k>`, without hypotheses, so `func` is
    never proved terminating. In the body, the termination of such a use is not checked, and a
    definition using it need not have a model (`g(x) = h(g, x) + 1` reads `g(x) = g(x) + 1` if
    an axiom states `h(f, x) = f(x)` for a function `h`). In a precondition, the guard that
    precondition elimination adds to the body (`if pre then body else ...`) gives the block a
    model only if the guard does not depend on the block, which the measure cannot justify.
    Each such lemma is returned with the use's location, one lemma per use; the other lemmas
    are returned with `none`. -/
private def mkTermCheckLemmas
    (func : Function)
    (block : List Function)
    (callerKind : DecreasesKind)
    (funcKindMap : List (String × DecreasesKind × Function))
    (adtRankAxioms : List (String × Expression.Expr))
    (tf : @TypeFactory Unit)
    (tyTaken : Std.HashSet String := {})
    (rankName : String → String := adtRankFuncName)
    : Except String (List (Lemma × Option ExpressionMetadata)) := do
  let some body := func.body | return []
  let recFuncNames := block.map (·.name.name)
  let callerMeasure ← computeCallerMeasure func callerKind rankName
  -- Safe to use caller's kind: mixed mutual blocks are rejected in `termCheck`
  let needsNonNeg := match callerKind with
    | .intValued _ => true
    | .structural _ _ => false
  let mkObligations (calleeName : String) (opTy : Option LMonoTy)
      (callArgs : List Expression.Expr) : Except String (List Expression.Expr) := do
    match funcKindMap.find? (fun (n, _, _) => n == calleeName) with
    | some (_, calleeKind, callee) =>
      -- A function of the block used as a value, or applied to too few arguments, is not a
      -- call: its use gets a lemma `false` (`unappliedUses`). Applied to more arguments than its
      -- parameters, as a function that returns a function is, it is called here with the first
      -- ones.
      if callArgs.length < callee.inputs.length then return []
      let callArgs := callArgs.take callee.inputs.length
      let inst := (LFuncDefined.opInstance? callee opTy).map
        (SubstOne.completeParams callee.typeArgs termTyVarPrefix · tyTaken)
      -- A type-checked call's annotation always instantiates the callee's signature. One that
      -- does not would give the call's measure a type the lemma does not bind.
      if opTy.isSome && inst.isNone then
        throw s!"termination checking '{func.name.name}': the type annotation of its call to \
          '{calleeName}' does not instantiate the signature of '{calleeName}'"
      match computeCallMeasure tf calleeName calleeKind callee.inputs.keys
          callee.inputs.values inst callArgs rankName with
      | .ok callMeasure =>
        if callMeasure.hasBVar then
          .error s!"termination checking '{func.name.name}': decreasing argument contains a bound variable"
        else if containsOpCall callMeasure recFuncNames then
          .error s!"termination checking '{func.name.name}': decreasing argument contains a recursive call"
        else
          let decrease := LExpr.mkApp coreLoc (@intLtFunc CoreLParams).opExpr
            [callMeasure, callerMeasure]
          if needsNonNeg then
            let nonNeg := LExpr.mkApp coreLoc (@intLeFunc CoreLParams).opExpr
              [LExpr.intConst coreLoc 0, callMeasure]
            .ok [nonNeg, decrease]
          else
            .ok [decrease]
      | .error msg => .error msg
    | none => .ok []
  let arity := block.map fun g => (g.name.name, g.inputs.length)
  let obligations ← extractTermObligations body recFuncNames mkObligations
  let rankHyps : List Expression.Expr :=
    match callerKind with
    | .structural idx callerDtName =>
      match func.inputs.values[idx]? with
      | some callerAdtTy =>
        let relevantDtNames : List String :=
          match tf.getBlock? callerDtName with
          | some block => block.map (·.name)
          | none => [callerDtName]
        let relevantAxioms := adtRankAxioms.filter fun (dtName, _) =>
          relevantDtNames.contains dtName
        let tySubst := mkTySubst tf callerAdtTy
        relevantAxioms.map fun (_, e) => e.applyTypeSubst tySubst
      | none => []
    | .intValued _ => []
  let hyps := rankHyps ++ func.preconditions.map (·.expr)
  let unapplied := unappliedUses arity body ++
    func.preconditions.flatMap (blockOpUses recFuncNames ·.expr)
  return (obligations.mapIdx fun i ob =>
    let e := hyps.foldr (init := ob) fun p body => LExpr.mkApp coreLoc boolImpliesOp [p, body]
    ({ name := s!"{func.name.name}_terminates_{i}", typeArgs := func.typeArgs,
       e := Lemma.forallAbstractingCalls block func.typeArgs func.inputs.toList e }, none)) ++
    unapplied.mapIdx fun k (_, loc) =>
      ({ name := s!"{func.name.name}_terminates_unapplied_{k}", e := LExpr.false coreLoc },
        some loc)

/-- Result of generating adtRank declarations for a mutual datatype block. -/
private structure AdtRankDecls where
  namedDecls : List (String × Decl)
  /-- Each axiom with the name of the datatype whose rank it constrains. -/
  axioms : List (String × Expression.Expr)

/-- Generate adtRank function declarations and axiom expressions for all
    datatypes in the mutual block containing `adtName`, the rank function of a datatype `D`
    being named `rankName D`. -/
private def mkAdtRankDecls
    (adtName : String) (tf : @TypeFactory Unit)
    (md : Imperative.MetaData Expression)
    (rankName : String → String := adtRankFuncName)
    : AdtRankDecls :=
  match tf.getBlock? adtName with
  | none => ⟨[], []⟩
  | some block =>
    { namedDecls := block.map fun dt =>
        (dt.name, Decl.func (mkAdtRankFunc (T := CoreLParams) dt rankName).toFunc md)
      axioms := block.flatMap fun dt =>
        let axioms := mkAdtRankAxioms (T := CoreLParams) dt block coreLoc rankName
        axioms.map fun ax => (dt.name, ax) }

/-- The metadata `md` located at `loc` instead, when `loc` is a parsed source location. -/
private def atLoc (md : Imperative.MetaData Expression) : Option ExpressionMetadata →
    Imperative.MetaData Expression
  | some { uri := some u, range, .. } =>
    if range.isNone then md
    else (md.filter (·.fld != Imperative.MetaData.provenanceField)).push
      { fld := Imperative.MetaData.provenanceField, value := .provenance (.loc u range) }
  | _ => md

/-- The declaration loop of `termCheck`: generates the rank functions and the termination
    lemmas of each recursive block, and passes every other declaration through. The lemmas name
    the type parameters of a callee that a call does not determine apart from `tyTaken`. The rank
    function of a datatype `D` is `adtRankFuncName D`, or `adtRankFuncName D` with a `_k`
    suffix when that name is in `taken`, is a function the state's factory holds (such as one
    the caller supplies), or is a function `decls` declares (`Strata.Name.freshName`). -/
def termCheckDecls (taken : Std.HashSet String) (decls : List Decl) (tf : @TypeFactory Unit)
    (emittedAdtRank : Std.HashSet String) (tyTaken : Std.HashSet String := {})
    : CoreTransformM (Bool × List Decl) := do
  let rankTaken := ((← getFactory).toArray.foldl (init := taken) fun t f => t.insert f.name.name)
    |>.insertMany ((decls.flatMap Decl.funcNames).map (·.name))
  let rankName (dtName : String) : String :=
    Strata.Name.freshName rankTaken (adtRankFuncName dtName)
  let mut acc : Array Decl := #[]
  let mut changed := false
  let mut remaining := decls
  let mut tf := tf
  let mut emittedAdtRank := emittedAdtRank
  let mut taken := taken
  while h : remaining ≠ [] do
    let d := remaining.head h
    let rest := remaining.tail
    match d with
    | .recFuncBlock funcs md => do
      let fileRange := Imperative.getFileRange md |>.getD FileRange.unknown
      let throwErr (msg : String) : CoreTransformM Unit :=
        throw (Message.withRange fileRange msg)
      -- Step 1: Validate measures and determine DecreasesKind for every
      -- function in the block, polymorphic ones included; downstream passes
      -- specialize and check them at their ground instantiations.  Including
      -- poly members here also keeps `funcKindMap` complete, so a monomorphic
      -- member's recursive call to a polymorphic sibling still gets its
      -- decrease obligation.
      let mut funcKindList : List (String × DecreasesKind × Function) := []
      for func in funcs do
        unless FuncAttr.hasUnverified func.attr do
          match getDecreasesKind func tf with
          | .error msg => throwErr msg
          | .ok kind =>
            funcKindList := (func.name.name, kind, func) :: funcKindList
      let funcKindMap := funcKindList.reverse
      -- Reject mutual blocks that mix structural and int-valued measures.
      let hasStructural := funcKindMap.any fun (_, k, _) => match k with
        | .structural _ _ => true | .intValued _ => false
      let hasIntValued := funcKindMap.any fun (_, k, _) => match k with
        | .intValued _ => true | .structural _ _ => false
      if hasStructural && hasIntValued then
        throwErr "mutual recursive block mixes structural and int-valued termination measures; all functions in a mutual block must use the same kind of measure"
      -- Step 2: Generate adtRank function declarations and per-constructor axioms
      -- for structural functions only.
      let allAdtNames := funcKindMap.filterMap fun (_, kind, _) =>
        match kind with
        | .structural _ dtName => some dtName
        | .intValued _ => none
      let allAdtNames := allAdtNames.eraseDups
      let allAdtRank : AdtRankDecls :=
        let (_, revResults) : Std.HashSet String × List AdtRankDecls :=
          allAdtNames.foldl (init := ({}, [])) fun (seen, acc') adtName =>
            if seen.contains adtName then (seen, acc')
            else
              let r := mkAdtRankDecls adtName tf md rankName
              (r.namedDecls.foldl (fun s (n, _) => s.insert n) seen, r :: acc')
        let results := revResults.reverse
        { namedDecls := results.flatMap (·.namedDecls)
          axioms := results.flatMap (·.axioms) }
      let newRankDecls := allAdtRank.namedDecls.filterMap
        fun (n, d') => if emittedAdtRank.contains n then none else some d'
      emittedAdtRank := allAdtRank.namedDecls.foldl (fun s (n, _) => s.insert n) emittedAdtRank
      incrementStat s!"{Stats.adtRankAxiomsGenerated}" allAdtRank.axioms.length
      -- Step 3: Generate one lemma per recursive call site, stating that the
      -- measure decreases there. Each function lists its lemmas.
      -- A lemma whose name is already declared, or chosen for an earlier
      -- lemma, gets a `_k` suffix; each chosen name is reserved at once.
      let mut revTermLemmass : List (List (Lemma × Option ExpressionMetadata)) := []
      for func in funcs do
        let callerKind := funcKindMap.find? (fun (n, _, _) => n == func.name.name)
        let lemmas ← match callerKind with
          | none => pure []
          | some (_, kind, _) =>
            match mkTermCheckLemmas func funcs kind funcKindMap allAdtRank.axioms tf
                tyTaken rankName with
            | .error msg => do throwErr msg; pure []
            | .ok r => pure r
        let mut revNamed : List (Lemma × Option ExpressionMetadata) := []
        for (l, loc) in lemmas do
          let name := Strata.Name.freshName taken l.name
          taken := taken.insert name
          revNamed := ({ l with name }, loc) :: revNamed
        revTermLemmass := revNamed.reverse :: revTermLemmass
      let termLemmass := revTermLemmass.reverse
      -- Each lemma is marked as this phase's (`generatedMark`) and with its function, position
      -- and count (`terminationMark`), so that a run can tell whether it proved the function's
      -- termination. A lemma for a use of a block function that is not a call, the only lemmas
      -- with a location, is located at the use (`atLoc`) and marked as a refusal
      -- (`terminationRefusalMark`), which every procedure filter keeps.
      let marked : List (Lemma × Imperative.MetaData Expression) :=
        (funcs.zip termLemmass).flatMap fun (func, ls) =>
          ls.mapIdx fun i (l, loc) =>
            let lmd := ((atLoc md loc).markGenerated generatedMark).push
              (terminationMark func.name.name i ls.length)
            (l, if loc.isSome then lmd.push terminationRefusalMark else lmd)
      let termDecls := marked.map fun p => Decl.lemma p.1 p.2
      incrementStat s!"{Stats.termCheckLemmasGenerated}" termDecls.length
      let funcs' := (funcs.zip termLemmass).map fun (func, lemmas) =>
        { func with lemmas := func.lemmas ++ lemmas.map (·.1.name) }
      -- Step 4: Splice the adtRank decls and then the lemmas before the rec
      -- block. The lemmas do not mention the block's functions, so their
      -- definitions are not in scope when the lemmas are checked.
      if newRankDecls.isEmpty && termDecls.isEmpty then
        acc := acc.push d
      else
        changed := true
        acc := acc ++ newRankDecls.toArray
        acc := acc ++ termDecls.toArray
        acc := acc.push (.recFuncBlock funcs' md)
    | .type (.data block) _md => do
      tf := tf.push block
      acc := acc.push d
    | .proc _ _ | .func _ _ | .ax _ _ | .lemma _ _ | .distinct _ _ _
    | .type (.con _) _ | .type (.syn _) _ => do
      acc := acc.push d
    remaining := rest
  return (changed, acc.toList)

/-- Main transformation: iterate over declarations, generating adtRank axioms
    and termination-checking lemmas for each `recFuncBlock`. The lemmas name the type parameters
    of a callee that a call does not determine `termTyVarPrefix` followed by their position, apart
    from the names in `tyTaken`. -/
def termCheck (p : Program) (tyTaken : Std.HashSet String := {}) :
    CoreTransformM (Bool × Program) := do
  -- Generated lemmas are named away from every name of the program.
  let taken := Std.HashSet.ofList p.takenNames
  let (changed, newDecls) ← termCheckDecls taken p.decls TypeFactory.default {} tyTaken
  return (changed, { decls := newDecls })

end TermCheck

end Core

end -- public section
