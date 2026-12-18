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

def programExprs (p : UnorderedProgram) : List Expr :=
  p.procedures.flatMap fun pr => match pr.body with
    | some b => b.cfg.blocks.flatMap fun (_, blk) =>
        blk.cmds.flatMap LowerGlobals.cmdExprs ++ blk.transfer.guards
    | none => []

def mkDatatype (name : String) (ctors : List (LConstr Unit)) (dflt : String) : LDatatype Unit :=
  let cs := if ctors.isEmpty then [{ name := ⟨dflt, ()⟩, args := [] }] else ctors
  have h : cs.length != 0 := by simp only [cs]; split <;> simp_all
  { name, typeArgs := [], constrs := cs, constrs_ne := h }

/-- The lowering of `$Dynamic`: refused for a program with state-reading functions, whose
signatures the renaming of types does not reach. -/
def run (p : UnorderedProgram) : Except String UnorderedProgram :=
  if !p.stateFunctions.isEmpty then
    .error "LowerDynamic: a program with state-reading functions is not supported" else
  let tys := (programExprs p).flatMap boxedTys |>.foldl (fun acc t => if acc.contains t then acc else acc ++ [t]) []
  let boxDt := mkDatatype boxTy (tys.map fun t => { name := ⟨boxCtor t, ()⟩, args := [(⟨boxField t, ()⟩, t)] }) "$NoBox"
  let q := p.mapProcedures fun pr => { pr with body := pr.body.map (mapBody (fun c => [mapCmdExprs lowerExpr id c]) lowerExpr) }
  let q := q.mapTys fun n => if n == dynamicTy then some (tcon boxTy) else none
  let (before, after) := q.datatypes.span (·.name != "$Heap")
  .ok { q with datatypes := before ++ boxDt :: after }

def pass : Pass := Pass.onUnordered "LowerDynamic" run

end

end Cortex.LowerDynamic
