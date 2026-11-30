/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Procedure
public import Strata.DL.Imperative.StmtCFGCallSemantics
import all Strata.Util.HMaps
import all Strata.DL.Lambda.LTyUnify
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.Statement

/-! # The instance of a polymorphic callee, by evaluation

A call of a polymorphic procedure runs the procedure instantiated at the call's type arguments
(`Calls.typeInstantiatedCallee`, `Procedure.instantiateTypes`). The instance substitutes the
type arguments for the type parameters with a substitution stored in a hash map
(`Strata.Util.HMaps.ofScopes`), whose lookups do not reduce, and maps the body with
`Block.mapExpr`, defined by well-founded recursion, which does not reduce either.
`instantiateTypesL` builds the same instance with the substitution read from the association
list of the type parameters and the type arguments (`substL`) and the body mapped by structural
recursion (`mapTysL`, `stmtsMapL`), which reduce, so the VC generator's tactics can evaluate a
call's instance to a literal procedure (`typeInstantiatedCallee_eq_L`).

Key definitions: `substL`, `stmtsMapL`, `mapTysL`, `instantiateTypesL`. Key theorems:
`subst_ofScopes_eq_substL`, `mapTys_eq_L`, `instantiateTypes_eq_L`,
`typeInstantiatedCallee_eq_L`.
-/

namespace Core.Monadic.LeanVCGen

open Lambda

public section

/-- The binding of the type variable `x` in the association list `l`, its last binding winning,
    as in the hash map `Strata.Util.HMap.ofList l`. -/
@[expose] def lookupL (l : List (TyIdentifier × LMonoTy)) (x : TyIdentifier) : Option LMonoTy :=
  l.reverse.findSome? fun p => if p.1 == x then some p.2 else none

mutual
/-- `t` with every type variable bound in `l` replaced by its binding (`lookupL`). -/
@[expose] def substL (l : List (TyIdentifier × LMonoTy)) : LMonoTy → LMonoTy
  | .ftvar x => match lookupL l x with
    | some t => t
    | none => .ftvar x
  | .bitvec n => .bitvec n
  | .tcons name ts => .tcons name (substsL l ts)

/-- `substL l` on every type of a list. -/
@[expose] def substsL (l : List (TyIdentifier × LMonoTy)) : LMonoTys → LMonoTys
  | [] => []
  | t :: ts => substL l t :: substsL l ts
end

/-- A lookup in the one-scope substitution of an association list is a lookup in the list. -/
private theorem find?_ofScopes (l : List (TyIdentifier × LMonoTy)) (x : TyIdentifier) :
    Strata.Util.HMaps.find? (Strata.Util.HMaps.ofScopes [l]) x = lookupL l x := by
  simp only [Strata.Util.HMaps.ofScopes, List.map_cons, List.map_nil, lookupL,
    ← Strata.Util.HMap.find?_ofList_findSome?, Strata.Util.HMaps.find?]
  cases Strata.Util.HMap.find? (Strata.Util.HMap.ofList l) x <;> rfl

mutual
/-- `substL` is the substitution of the one-scope map of its list. -/
private theorem substCore_ofScopes (l : List (TyIdentifier × LMonoTy)) :
    ∀ t : LMonoTy, LMonoTy.substCore (Strata.Util.HMaps.ofScopes [l]) t = substL l t
  | .ftvar x => by
    simp only [LMonoTy.substCore, substL, find?_ofScopes]
    cases lookupL l x <;> rfl
  | .bitvec n => by simp only [LMonoTy.substCore, substL]
  | .tcons name ts => by
    simp only [LMonoTy.substCore, substL, substsCore_ofScopes l ts]

/-- `substsL` is the substitution of the one-scope map of its list on every type of a list. -/
private theorem substsCore_ofScopes (l : List (TyIdentifier × LMonoTy)) :
    ∀ ts : LMonoTys, LMonoTys.substCore (Strata.Util.HMaps.ofScopes [l]) ts = substsL l ts
  | [] => by simp only [LMonoTys.substCore, substsL]
  | t :: ts => by
    simp only [LMonoTys.substCore, substsL, substCore_ofScopes l t, substsCore_ofScopes l ts]
end

mutual
/-- `substL` of the empty list is the identity. -/
private theorem substL_nil : ∀ t : LMonoTy, substL [] t = t
  | .ftvar x => by simp [substL, lookupL]
  | .bitvec n => by simp only [substL]
  | .tcons name ts => by simp only [substL, substsL_nil ts]

/-- `substsL` of the empty list is the identity. -/
private theorem substsL_nil : ∀ ts : LMonoTys, substsL [] ts = ts
  | [] => by simp only [substsL]
  | t :: ts => by simp only [substsL, substL_nil t, substsL_nil ts]
end

/-- **The substitution of an association list.** The substitution of the one-scope map of `l`
    is `substL l`. -/
theorem subst_ofScopes_eq_substL (l : List (TyIdentifier × LMonoTy)) :
    LMonoTy.subst (Strata.Util.HMaps.ofScopes [l]) = substL l := by
  funext t
  unfold LMonoTy.subst
  split
  · rename_i he
    cases l with
    | nil => exact (substL_nil t).symm
    | cons p l =>
      have hf : (Strata.Util.HMap.ofList (p :: l)).find? p.1 ≠ none := by
        rw [Strata.Util.HMap.find?_ofList_findSome?]
        simp only [List.reverse_cons, ne_eq, List.findSome?_eq_none_iff, List.mem_append,
          List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false]
        exact fun h => by simpa using h p (.inr rfl)
      simp only [Subst.hasEmptyScopes, Strata.Util.HMaps.ofScopes, List.map_cons, List.map_nil,
        List.all_cons, List.all_nil, Bool.and_true] at he
      exact absurd (Strata.Util.HMap.find?_of_isEmpty _ p.1 he) hf
  · exact substCore_ofScopes l t

mutual
/-- `Stmt.mapExpr` by structural recursion: `fe` on the expressions of the statement's structure
    and `fc` on its commands. -/
@[expose] def stmtMapL (fe : Expression.Expr → Expression.Expr) (fc : Command → Command) :
    Statement → Statement
  | .cmd c => .cmd (fc c)
  | .block l ss md => .block l (stmtsMapL fe fc ss) md
  | .ite (.det c) tss ess md => .ite (.det (fe c)) (stmtsMapL fe fc tss) (stmtsMapL fe fc ess) md
  | .ite .nondet tss ess md => .ite .nondet (stmtsMapL fe fc tss) (stmtsMapL fe fc ess) md
  | .loop (.det g) measure inv body md =>
    .loop (.det (fe g)) (measure.map fe) (inv.map fun (l, e) => (l, fe e)) (stmtsMapL fe fc body) md
  | .loop .nondet measure inv body md =>
    .loop .nondet (measure.map fe) (inv.map fun (l, e) => (l, fe e)) (stmtsMapL fe fc body) md
  | .exit l md => .exit l md
  | .typeDecl tc md => .typeDecl tc md

/-- `Block.mapExpr` by structural recursion. -/
@[expose] def stmtsMapL (fe : Expression.Expr → Expression.Expr) (fc : Command → Command) :
    List Statement → List Statement
  | [] => []
  | s :: ss => stmtMapL fe fc s :: stmtsMapL fe fc ss
end

mutual
/-- `Stmt.mapExpr` is `stmtMapL`. -/
private theorem stmt_mapExpr_eq_L (fe : Expression.Expr → Expression.Expr)
    (fc : Command → Command) : ∀ s : Statement, Imperative.Stmt.mapExpr fe fc s = stmtMapL fe fc s
  | .cmd c => by rw [Imperative.Stmt.mapExpr, stmtMapL]
  | .block l ss md => by rw [Imperative.Stmt.mapExpr, stmtMapL, block_mapExpr_eq_L fe fc ss]
  | .ite (.det c) tss ess md => by
    rw [Imperative.Stmt.mapExpr, stmtMapL, block_mapExpr_eq_L fe fc tss,
      block_mapExpr_eq_L fe fc ess]
  | .ite .nondet tss ess md => by
    rw [Imperative.Stmt.mapExpr, stmtMapL, block_mapExpr_eq_L fe fc tss,
      block_mapExpr_eq_L fe fc ess]
  | .loop (.det g) measure inv body md => by
    rw [Imperative.Stmt.mapExpr, stmtMapL, block_mapExpr_eq_L fe fc body]
  | .loop .nondet measure inv body md => by
    rw [Imperative.Stmt.mapExpr, stmtMapL, block_mapExpr_eq_L fe fc body]
  | .exit l md => by rw [Imperative.Stmt.mapExpr, stmtMapL]
  | .typeDecl tc md => by rw [Imperative.Stmt.mapExpr, stmtMapL]

/-- `Block.mapExpr` is `stmtsMapL`. -/
private theorem block_mapExpr_eq_L (fe : Expression.Expr → Expression.Expr)
    (fc : Command → Command) :
    ∀ ss : List Statement, Imperative.Block.mapExpr fe fc ss = stmtsMapL fe fc ss
  | [] => by rw [Imperative.Block.mapExpr, stmtsMapL]
  | s :: ss => by
    rw [Imperative.Block.mapExpr, stmtsMapL, stmt_mapExpr_eq_L fe fc s,
      block_mapExpr_eq_L fe fc ss]
end

/-- `Procedure.mapTys` with the body mapped by `stmtsMapL`. -/
@[expose] def mapTysL (proc : Procedure) (f : LMonoTy → LMonoTy)
    (typeArgs : List TyIdentifier) : Procedure :=
  let mapChecks (cs : ListMap CoreLabel Procedure.Check) :=
    cs.map fun p => (p.1, { p.2 with expr := mapExprTys f p.2.expr })
  { header := { proc.header with
      typeArgs := typeArgs,
      inputs := proc.header.inputs.map fun p => (p.1, f p.2),
      outputs := proc.header.outputs.map fun p => (p.1, f p.2) },
    spec := { proc.spec with
      preconditions := mapChecks proc.spec.preconditions,
      postconditions := mapChecks proc.spec.postconditions },
    body := match proc.body with
      | .structured ss o => .structured (stmtsMapL (mapExprTys f) (mapCmdTys f) ss) o
      | .cfg c o => .cfg (DetCFG.mapCmdsGuards c (mapCmdTys f) (mapExprTys f)) o
      | .abstract => .abstract }

/-- `Procedure.mapTys` is `mapTysL`. -/
theorem mapTys_eq_L (proc : Procedure) (f : LMonoTy → LMonoTy) (typeArgs : List TyIdentifier) :
    proc.mapTys f typeArgs = mapTysL proc f typeArgs := by
  unfold Procedure.mapTys mapTysL
  cases proc.body <;> simp only [mapStmtsTys, block_mapExpr_eq_L]

/-- `Procedure.instantiateTypes` with the substitution read from the association list of the type
    parameters and the type arguments (`substL`) and the body mapped by `mapTysL`. -/
@[expose] def instantiateTypesL (proc : Procedure) (tys : List Expression.Ty) :
    Option Procedure :=
  if proc.header.typeArgs.isEmpty then
    if tys.isEmpty then some proc else none
  else if tys.length ≠ proc.header.typeArgs.length then none
  else if !proc.initTypesMono then none
  else (tys.mapM LTy.toMonoType?).map fun ms =>
    mapTysL proc (substL (proc.header.typeArgs.zip ms)) []

/-- The instance of a procedure is `instantiateTypesL`'s. -/
theorem instantiateTypes_eq_L (proc : Procedure) (tys : List Expression.Ty) :
    proc.instantiateTypes tys = instantiateTypesL proc tys := by
  simp only [Procedure.instantiateTypes, instantiateTypesL, subst_ofScopes_eq_substL, mapTys_eq_L]

/-- **The callee of a call, by evaluation.** The procedure of `π` named `n` instantiated at the
    type arguments `tyArgs` is its `instantiateTypesL` instance. -/
theorem typeInstantiatedCallee_eq_L (π : String → Option Procedure) (n : String)
    (tyArgs : Option (List Expression.Ty)) :
    Imperative.Calls.typeInstantiatedCallee π n tyArgs =
      (π n).bind (instantiateTypesL · (tyArgs.getD [])) := by
  simp only [Imperative.Calls.typeInstantiatedCallee,
    Imperative.ProcedureTypeInstantiation.instantiate, instantiateTypes_eq_L]

end -- public section

end Core.Monadic.LeanVCGen
