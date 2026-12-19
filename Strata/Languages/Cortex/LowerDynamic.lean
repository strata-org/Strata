/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerGlobals

namespace Cortex.LowerDynamic

open Imperative Lambda

public section

def dynamicTy : String := "$Dynamic"
def boxTy : String := "$Box"
def toDynamicOp : String := "$toDynamic"
def fromDynamicOp : String := "$fromDynamic"

def toDynamic (t : LMonoTy) (e : Expr) : Expr :=
  .app Core.coreLoc (.op Core.coreLoc ⟨toDynamicOp, ()⟩ (some (.arrow t (tcon dynamicTy)))) e

def fromDynamic (t : LMonoTy) (e : Expr) : Expr :=
  .app Core.coreLoc (.op Core.coreLoc ⟨fromDynamicOp, ()⟩ (some (.arrow (tcon dynamicTy) t))) e

def boxCtor (t : LMonoTy) : String := s!"$Box${mangle t}"
def boxField (t : LMonoTy) : String := s!"$val${mangle t}"

def dynamicOp? : Expr → Option (Bool × LMonoTy)
  | .op _ o (some (.tcons "arrow" [a, b])) =>
    if o.name == toDynamicOp then some (true, a)
    else if o.name == fromDynamicOp then some (false, b)
    else none
  | _ => none

mutual
@[expose] def boxedTys (e : Expr) : List LMonoTy :=
  match dynamicOp? e with
  | some (_, t) => [t]
  | none => match e with
    | .app _ a b | .eq _ a b => boxedTys a ++ boxedTys b
    | .ite _ c t f => boxedTys c ++ boxedTys t ++ boxedTys f
    | .read _ l _ => boxedTysLoc l
    | .abs _ _ _ b => boxedTys b
    | .quant _ _ _ _ tr b => boxedTys tr ++ boxedTys b
    | _ => []

/-- The types `boxedTys` finds in the receiver, array and index of the location `l`. -/
@[expose] def boxedTysLoc : Location → List LMonoTy
  | .var _ => []
  | .field o _ => boxedTys o
  | .elem a i => boxedTys a ++ boxedTys i
  | .stateAt e _ => boxedTys e
end

def lowerExpr : Expr → Expr :=
  mapExpr fun e => (dynamicOp? e).map fun
    | (true, t) => mkOpAt (boxCtor t) (.arrow t (tcon boxTy))
    | (false, t) => mkOpAt s!"$Box..{boxField t}!" (.arrow (tcon boxTy) t)

mutual
/-- Every `$toDynamic` of `e` annotated with a function type boxes into `$Dynamic`, and every
`$fromDynamic` annotated with a function type unboxes from `$Dynamic`. -/
@[expose] def dynAnnotated : Expr → Bool
  | .op _ o (some (.tcons n [x, y])) =>
    n != "arrow" || (o.name != toDynamicOp || y == tcon dynamicTy) &&
      (o.name != fromDynamicOp || x == tcon dynamicTy)
  | .read _ l _ => dynAnnotatedLoc l
  | .abs _ _ _ e => dynAnnotated e
  | .quant _ _ _ _ tr e => dynAnnotated tr && dynAnnotated e
  | .app _ f x => dynAnnotated f && dynAnnotated x
  | .eq _ f x => dynAnnotated f && dynAnnotated x
  | .ite _ c t e => dynAnnotated c && dynAnnotated t && dynAnnotated e
  | _ => true
/-- `dynAnnotated` of the receiver, the array and the index of a location. -/
@[expose] def dynAnnotatedLoc : Location → Bool
  | .var _ => true
  | .field r _ => dynAnnotated r
  | .elem x i => dynAnnotated x && dynAnnotated i
  | .stateAt e _ => dynAnnotated e
end

def programExprs (p : UnorderedProgram) : List Expr :=
  (p.procedures.flatMap fun pr => match pr.body with
    | some b => b.cfg.blocks.flatMap fun (_, blk) =>
        blk.cmds.flatMap LowerGlobals.cmdExprs ++ blk.transfer.guards
    | none => []) ++
  p.funcExprs ++ p.contractExprs

def mkDatatype (name : String) (ctors : List (LConstr Unit)) (dflt : String) : LDatatype Unit :=
  let cs := if ctors.isEmpty then [{ name := ⟨dflt, ()⟩, args := [] }] else ctors
  have h : cs.length != 0 := by simp only [cs]; split <;> simp_all
  { name, typeArgs := [], constrs := cs, constrs_ne := h }

/-- The types of the state-reading function `f`: its output, and the types of the globals it
reads and of its inputs. -/
@[expose] def sfTys (f : StateFunc) : List LMonoTy :=
  f.output :: (f.globals ++ f.inputs).map (·.2)

/-- Whether the pass can keep the state-reading functions of `p` as they are: their names have no
`$`, so no operator the pass reads back names one of them, and their types mention neither
`$Dynamic` nor `$Box`. -/
def sfKept (p : UnorderedProgram) : Bool :=
  p.stateFunctions.all fun f => !f.name.toList.contains '$' && (sfTys f).all fun t =>
    decide (mapMonoTy (fun n => if n == dynamicTy then some (tcon boxTy) else none) t = t) &&
      decide (mapMonoTy (fun n => if n == boxTy then some (tcon dynamicTy) else none) t = t)

def run (p : UnorderedProgram) : Except String UnorderedProgram :=
  let tys := (programExprs p).flatMap boxedTys |>.foldl (fun acc t => if acc.contains t then acc else acc ++ [t]) []
  let boxDt := mkDatatype boxTy (tys.map fun t => { name := ⟨boxCtor t, ()⟩, args := [(⟨boxField t, ()⟩, t)] }) "$NoBox"
  let q := p.mapProcedures fun pr => { pr with
    requires := pr.requires.map fun pre => { pre with cond := lowerExpr pre.cond }
    ensures := pr.ensures.map fun post => { post with cond := lowerExpr post.cond }
    body := pr.body.map (mapBody (fun c => [mapCmdExprs lowerExpr id c]) lowerExpr) }
  let q := { q with functions := q.functions.map (mapFunctionExprs (viaLoc lowerExpr)) }
  let q := q.mapTys fun n => if n == dynamicTy then some (tcon boxTy) else none
  let (before, after) := q.datatypes.span (·.name != "$Heap")
  if sfKept p then
    if p.contractExprs.all dynAnnotated then .ok { q with datatypes := before ++ boxDt :: after }
    else .error "LowerDynamic: a contract has a `$toDynamic` or a `$fromDynamic` whose type is not \
      a function type from or to `$Dynamic`"
  else .error "LowerDynamic: a state-reading function has a name with `$` or a type that \
    mentions `$Dynamic` or `$Box`"

def pass : Pass := Pass.onUnordered "LowerDynamic" run

end

end Cortex.LowerDynamic
