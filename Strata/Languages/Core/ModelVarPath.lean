/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Verifier

namespace Core
open Imperative Lambda

public section

/-! # The model variables of a growing path

`collectModelVarsCached` walks the goal and every entry of the obligation's path. Goals on one
path share all but their own expression, so `ModelVarPath` holds what that walk gathers from the
path's entries, extended one entry at a time as a walk extends the path (`ModelVarPath.addEntry`),
and `ModelVarPath.finish` adds a goal. It reads an obligation whose every definition
(`init x := e`) is among `varDefinitions`, so that every definition is a managed one, and whose
variable definitions are those of `varDefinitions`: an obligation from which no definition was
left out, encoded as one frame. -/

/-- What `collectModelVarsCached` gathers from a path's entries, in order: each variable's first
    occurrence (`seen`, `vars`), the names each definition's right-hand side reads (`bodies`, the
    lists of total length `size`), the names the entries other than definitions read closed
    through `bodies` (`reached`), the defined names (`definedNames`), and each constant with the
    definition whose body it is in (`none` outside a definition), at its first occurrence
    (`constantSeen`, `constants`). -/
structure ModelVarPath where
  seen : Std.HashSet (Lambda.IdentT Lambda.LMonoTy Unit) := {}
  vars : Array (Lambda.IdentT Lambda.LMonoTy Unit) := #[]
  bodies : Std.HashMap String (List (List String)) := {}
  size : Nat := 0
  reached : Std.HashSet String := {}
  definedNames : Std.HashSet String := {}
  constantSeen : Std.HashSet (Option String × String) := {}
  constants : Array (Option String × String) := #[]

/-- Add `pending`, and every name they reach through `bodies`, to `reached`. `fuel` bounds the
    names taken from the worklist; a name not yet reached queues the names of its bodies, so the
    names given and those of the bodies are enough. -/
private def ModelVarPath.reachGo (bodies : Std.HashMap String (List (List String))) :
    Nat → List String → Std.HashSet String → Std.HashSet String
  | 0, _, reached | _, [], reached => reached
  | fuel + 1, v :: pending, reached =>
    if reached.contains v then reachGo bodies fuel pending reached
    else reachGo bodies fuel ((bodies.getD v []).flatten ++ pending) (reached.insert v)

/-- `reached` with `names` and every name they reach through `p`'s bodies. -/
private def ModelVarPath.reach (p : ModelVarPath) (reached : Std.HashSet String)
    (names : List String) : Std.HashSet String :=
  ModelVarPath.reachGo p.bodies (names.length + p.size) names reached

/-- The names of the variables `vs`. -/
private def ModelVarPath.namesOf (vs : List (Lambda.IdentT Lambda.LMonoTy Unit)) : List String :=
  vs.map fun (id, _) => id.name

/-- Add the variables `vs` at their first occurrence. -/
private def ModelVarPath.addVars (p : ModelVarPath)
    (vs : List (Lambda.IdentT Lambda.LMonoTy Unit)) : ModelVarPath :=
  let (seen, vars) := vs.foldl (init := (p.seen, p.vars)) fun (seen, out) v =>
    if seen.contains v then (seen, out) else (seen.insert v, out.push v)
  { p with seen, vars }

/-- Add the constants (the operator names) of `facts`, in `owner`'s body. -/
private def ModelVarPath.addConstants (p : ModelVarPath) (owner : Option String)
    (facts : ExprFacts) : ModelVarPath :=
  let (constantSeen, constants) := facts.ops.get.foldl (init := (p.constantSeen, p.constants))
    fun (seen, out) n => if seen.contains (owner, n) then (seen, out)
      else (seen.insert (owner, n), out.push (owner, n))
  { p with constantSeen, constants }

/-- Add an expression that is not a definition's right-hand side. -/
private def ModelVarPath.addRoot (p : ModelVarPath) (e : Expression.Expr) : ModelVarPath :=
  let facts := exprFacts e
  let vs := facts.vars.get
  let p := p.addVars vs
  let p := { p with reached := p.reach p.reached (ModelVarPath.namesOf vs) }
  p.addConstants none facts

/-- Add the next entry of the path. -/
def ModelVarPath.addEntry (p : ModelVarPath) : PathConditionEntry Expression → ModelVarPath
  | .assumption _ e _ => p.addRoot e
  | .distinct _ es => es.foldl ModelVarPath.addRoot p
  | .varDecl name _ (.det rhs) =>
    let facts := exprFacts rhs
    let vs := facts.vars.get
    let names := ModelVarPath.namesOf vs
    let p := p.addVars vs
    let p := { p with bodies := p.bodies.insert name.name (names :: p.bodies.getD name.name []),
                      size := p.size + names.length,
                      definedNames := p.definedNames.insert name.name }
    -- A name already reached reaches what its new body reads.
    let p := if p.reached.contains name.name then { p with reached := p.reach p.reached names }
      else p
    p.addConstants (some name.name) facts
  | .varDecl _ _ .nondet => p

/-- `collectModelVarsCached` of the obligation with goal `goal` on the path `p` holds, its
    variable definitions being the path's definitions (see `ModelVarPath`): the goal's variables
    come first and its constants before the path's, as there. -/
def ModelVarPath.finish (p : ModelVarPath) (goal : Expression.Expr)
    (constantTy? : Option (String → Option LMonoTy) := none) :
    List (Lambda.IdentT Lambda.LMonoTy Unit) :=
  let insertNames := fun (refs : Std.HashSet String)
      (vs : List (Lambda.IdentT Lambda.LMonoTy Unit)) =>
    vs.foldl (fun refs (id, _) => refs.insert id.name) refs
  let goalVars := Lambda.LExpr.freeVars goal
  let (goalSeen, goalOut) := goalVars.foldl (init := (({} : Std.HashSet _), (#[] : Array _)))
    fun (seen, out) v => if seen.contains v then (seen, out) else (seen.insert v, out.push v)
  let vars := goalOut ++ p.vars.filter (!goalSeen.contains ·)
  let relevantNames := p.reach p.reached (ModelVarPath.namesOf goalVars)
  let reportedVars := vars.toList.filter fun (v, ty) =>
    relevantNames.contains v.name && Core.SMT.isReportedName p.definedNames v.name &&
      (ty.bind LMonoTy.isArrow).isNone
  match constantTy? with
  | none => reportedVars
  | some tyOf =>
    let goalConstants := (exprFacts goal).ops.get.filterMap fun n =>
      (tyOf n).map fun ty => ((none : Option String), n, ty)
    let pathConstants := p.constants.toList.filterMap fun (owner, n) =>
      (tyOf n).map fun ty => (owner, n, ty)
    let varNames := insertNames {} reportedVars
    let (_, reportedConstants) := (goalConstants ++ pathConstants).foldl
      (init := (varNames, (#[] : Array (Lambda.IdentT Lambda.LMonoTy Unit))))
      fun (seen, out) (owner, n, ty) =>
        if seen.contains n || !(owner.all relevantNames.contains) then (seen, out)
        else (seen.insert n, out.push ((⟨n, ()⟩ : Expression.Ident), some ty))
    reportedVars ++ reportedConstants.toList

end -- public section
end Core
