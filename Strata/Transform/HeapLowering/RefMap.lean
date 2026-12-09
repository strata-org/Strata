/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.HeapApi

/-! # Pairwise-uniqueness postconditions over reference maps

Recognize the contract `∀ a b, m[a] ∧ m[b] → a = b` on a map over references, and
instantiate it at parameter pairs, so the split representation keeps the uniqueness
facts a source contract provided without quantifying over references. -/

namespace Core.Heap.RefMap
public section
open Lambda

private def isBinder (i : Nat) : Expr → Bool
  | .bvar _ j => i == j
  | _ => false

/-- Recognize the common uniqueness contract `∀ a b, m[a] ∧ m[b] → a = b`.
    Both bound variables, the domain and both occurrences of the map must match.
    (The operator spellings are the ones behind the factory constants
    `boolImpliesOp`/`boolAndOp`/`mapSelectOp` that `Footprint.lean` uses; they are
    written out here because this is a deep pattern match.) -/
private def uniqueMap? : Expr → Option CoreIdent
  | .quant _ .all _ (some (.tcons "Ref" [])) _ (.quant _ .all _ (some (.tcons "Ref" [])) _
    (.app _ (.app _ (.op _ imp _) (.app _ (.app _ (.op _ andOp _)
      (.app _ (.app _ (.op _ sel1 _) (.fvar _ m1 _)) x))
      (.app _ (.app _ (.op _ sel2 _) (.fvar _ m2 _)) y))) (.eq _ x' y'))) =>
    if imp.name == "Bool.Implies" && andOp.name == "Bool.And" && sel1.name == "select" &&
      sel2.name == "select" && m1 == m2 && isBinder 1 x && isBinder 0 y &&
      isBinder 1 x' && isBinder 0 y' then some m1 else none
  | _ => none

/-- When a contract compares every pair of marked references, also give the
    solver the pairs of reference parameters that the procedure actually returns
    or receives. Keeping the universal makes the strengthened syntax equivalent
    for every map, including maps of infinite support and potentially aliased
    parameters. Each unordered pair needs one instance since uniqueness is symmetric. -/
def instantiatePostconditions (p : Procedure) : Procedure :=
  let refs := ((p.header.inputs.toList ++ p.header.outputs.toList).filterMap fun (id,ty) =>
    if ty == refTy then some id else none).eraseDups
  let expand (e : Expr) := Id.run do
    let some m := uniqueMap? e | return e
    let var (id : CoreIdent) : Expr := .fvar heapLoc id none
    let marked (r : CoreIdent) := mkCall "select" [var m, var r]
    let mut instances := []
    for (r,i) in refs.zipIdx do
      for q in refs.drop (i+1) do
        instances := mkCall "Bool.Implies"
          [allOf [marked r, marked q], .eq heapLoc (var r) (var q)] :: instances
    return allOf (e :: instances)
  {p with spec := {p.spec with postconditions := p.spec.postconditions.map fun (l,c) =>
    (l,{c with expr := expand c.expr})}}

end
end Core.Heap.RefMap
