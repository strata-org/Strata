/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import all Strata.Languages.Cortex.ConcretizeRef

/-!
# Type annotations of the concrete-reference lowering

The reference passes run after the source type checker. These checks pin the types carried by the
operators they introduce, so their immediate outputs are meaningful to the Cortex relation.
-/

namespace Cortex.ConcreteRefAnnotationsTest

meta section

open Imperative Lambda
open LowerComposites (compositeTy tagAccessor typeTagTy)
open LowerCompositesRef
open ConcretizeRef

partial def allOpsTyped : Expr → Bool
  | .op _ n ty =>
    if n.name == "Bool.Or" then
      ty == some (.arrow .bool (.arrow .bool .bool))
    else if n.name == "Bool.Not" then
      ty == some (.arrow .bool .bool)
    else
      ty.isSome
  | .app _ f a => allOpsTyped f && allOpsTyped a
  | .ite _ c t e => allOpsTyped c && allOpsTyped t && allOpsTyped e
  | .eq _ a b => allOpsTyped a && allOpsTyped b
  | .abs _ _ _ e => allOpsTyped e
  | .quant _ _ _ _ trigger e => allOpsTyped trigger && allOpsTyped e
  | _ => true

/-- A hierarchy whose constraint for `A` contains several subtype tests joined by `Bool.Or`. -/
def hierarchy : UnorderedProgram :=
  { composites :=
      [{ name := "A", extending := [], fields := [] },
       { name := "B", extending := ["A"], fields := [] },
       { name := "C", extending := ["A"], fields := [] }],
    procedures := [] }

/-- Every operator introduced in a generated class constraint or reference axiom is typed. -/
def generatedReferenceOpsTyped (p : UnorderedProgram) : Bool :=
  (p.constrained.all fun c => allOpsTyped c.constraint && c.witness.all allOpsTyped) &&
  (p.functions.all fun fn =>
    (fn.body.map LocExpr.ofCore).all allOpsTyped && (fn.axioms.map LocExpr.ofCore).all allOpsTyped)

#guard match tagOf "A" with
  | .op _ n (some ty) => n.name == tagName "A" && ty == tcon tagTy
  | _ => false

#guard match compositeTagOf (mkFvar "o") with
  | .app _ (.op _ n (some ty)) _ =>
      n.name == compositeTagName && ty == .arrow (tcon compositeTy) (tcon tagTy)
  | _ => false

#guard allOpsTyped (tagConstraint hierarchy [] (subclassesRev hierarchy) "A")
#guard (distinctTags ["A", "B", "C"]).all allOpsTyped

#guard match LowerCompositesRef.run hierarchy with
  | .ok p => generatedReferenceOpsTyped p
  | .error _ => false

#guard match LowerCompositesRef.run hierarchy >>= ConcretizeRef.run with
  | .ok p => generatedReferenceOpsTyped p
  | .error _ => false

#guard match concreteOp [(tagName "A", "A$TypeTag")] compositeTagName with
  | some (.op _ n (some ty)) =>
      n.name == tagAccessor && ty == .arrow (tcon compositeTy) (tcon typeTagTy)
  | _ => false

#guard match concreteOp [(tagName "A", "A$TypeTag")] (tagName "A") with
  | some (.op _ n (some ty)) => n.name == "A$TypeTag" && ty == tcon typeTagTy
  | _ => false

end

end Cortex.ConcreteRefAnnotationsTest
