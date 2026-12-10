/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Semantics

/-! # Nullable references collapsed into `Ref`

The rewriting of `LowerCompositesRef.lowerNullable`, on the route over the heap API: the datatype
`NullableRef` at a class payload becomes the reference sort, `Null` being the null reference.

- the type `NullableRef<C>` of the generic declaration (Laurel's `NullableRef<T>`) at a class `C`
  or at `Ref`, and the type `NullableRef` of the monomorphic one (the Java prelude's, whose payload
  is a class), become `Ref`;
- the constructor `Null()` becomes `Null`, `NonNull(r)` becomes `wrap r`, the tester `isNonNull(n)`
  becomes `!(n == Null)`, `isNull(n)` becomes `n == Null` (the testers of the generic declaration
  are `NullableRef..isNonNull` and `NullableRef..isNull`, those of the Java prelude's `isNonNull`
  and `isNull`), the unsafe destructor `value!(n)` becomes `unwrap n`, and the safe destructor
  `value(n)`, whose precondition is that `n` is not null, becomes `unwrapSafe n` (`lowerNullable`
  passes `$Ref.ofComposite`, `$Ref.composite` and `$Ref.value`, which keeps the precondition).

The declarations are recognized by name, which `ExposeRef`, run after, has not yet renamed with
`$user`. An instance `NullableRef<T>` at another payload `T` stays a datatype; the monomorphic
declaration is dropped. No theorem covers the rewriting.
-/

namespace Cortex.CollapseNullable

open Imperative Lambda Cortex.Sem

public section

/-- The name of the datatype of nullable references. -/
def nullableName : String := "NullableRef"

/-- The type `t` is `NullableRef` at a reference payload of `Γ`: at a class or at `Ref`, or the
monomorphic `NullableRef`. -/
def isNullableRef (Γ : UnorderedProgram) : LMonoTy → Bool
  | .tcons n [] => n == nullableName
  | .tcons n [.tcons c []] =>
    n == nullableName && (c == "Ref" || c == "$Composite" || isClassName Γ c)
  | _ => false

/-- `t` with `NullableRef` at a reference payload read as `Ref`. -/
partial def collapseTy (Γ : UnorderedProgram) (refT : LMonoTy) : LMonoTy → LMonoTy
  | t@(.tcons n args) =>
    if isNullableRef Γ t then refT else .tcons n (args.map (collapseTy Γ refT))
  | t => t

/-- The argument type of a function type is `NullableRef` at a reference payload. -/
def argNullable (Γ : UnorderedProgram) : Option LMonoTy → Bool
  | some (.tcons "arrow" [a, _]) => isNullableRef Γ a
  | _ => false

/-- One collapsed expression, the operands collapsed before their application. Each
subexpression is collapsed once: an operand is collapsed by `rw` only when `rw` rewrites its
application, and otherwise by `mapExpr`. -/
partial def collapseExpr (Γ : UnorderedProgram) (null : Expr) (wrap unwrap unwrapSafe : Expr → Expr)
    (e : Expr) : Expr :=
  mapExpr rw e
where
  rw : Expr → Option Expr
  | .op _ n ty =>
    if n.name == "Null" && (ty.any (isNullableRef Γ)) then some null else none
  | .app _ (.op _ n ty) a =>
    let a' (_ : Unit) := collapseExpr Γ null wrap unwrap unwrapSafe a
    let isRes := match ty with
      | some (.tcons "arrow" [_, r]) => isNullableRef Γ r
      | _ => false
    if n.name == "NonNull" && isRes then some (wrap (a' ()))
    else if !argNullable Γ ty then none
    else if n.name == s!"{nullableName}..isNonNull" || n.name == "isNonNull" then
      some (notT (.eq Core.coreLoc (a' ()) null))
    else if n.name == s!"{nullableName}..isNull" || n.name == "isNull" then
      some (.eq Core.coreLoc (a' ()) null)
    else if n.name == s!"{nullableName}..value!" then some (unwrap (a' ()))
    else if n.name == s!"{nullableName}..value" then some (unwrapSafe (a' ()))
    else none
  | _ => none

/-- The rewriting: expressions collapsed first, while the operators still carry their types,
then the types, and the monomorphic declaration dropped. -/
def run (Γ : UnorderedProgram) (refT : LMonoTy) (null : Expr) (wrap : Expr → Expr := id)
    (unwrap : Expr → Expr := id) (unwrapSafe : Expr → Expr := unwrap) : UnorderedProgram :=
  let g := collapseExpr Γ null wrap unwrap unwrapSafe
  let p := { Γ with
    globalInit := Γ.globalInit.map (mapBaseCmd g id)
    constrained := Γ.constrained.map fun (c : ConstrainedDecl) =>
      { c with constraint := g c.constraint }
    functions := Γ.functions.map fun (f : LFunc Core.CoreLParams) =>
      { f with body := f.body.map g, axioms := f.axioms.map g,
               preconditions := f.preconditions.map
                 fun (pre : Strata.DL.Util.FuncPrecondition Expr Core.CoreLParams.Metadata) =>
                   { pre with expr := g pre.expr },
               measure := f.measure.map g }
    procedures := Γ.procedures.map fun (pr : Procedure) =>
      { pr with
        requires := pr.requires.map fun (pre : Precondition) => { pre with cond := g pre.cond }
        ensures := pr.ensures.map fun (post : Postcondition) => { post with cond := g post.cond }
        body := pr.body.map (mapBody (fun c => [mapCmdExprs g id c]) g) } }
  let p := p.mapMonoTys (collapseTy Γ refT)
  { p with
    datatypes := p.datatypes.filter fun d => !(d.name == nullableName && d.typeArgs.isEmpty) }

end -- public section

end Cortex.CollapseNullable
