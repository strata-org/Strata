/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.SeparationSpec
import all Strata.DL.Lambda.LExprWFProps

/-! # Reading a whole-heap contract back is correct

The printer prints a contract that `Core.SeparationSpec.separationSpec` generated back as the
`spec separation(h)` block it stands for, read off the generated clauses by
`Core.SeparationSpec.separationBlock?`. Printing and parsing it back gives the same contract:

- `fragmentOf?_wrap`: `fragmentOf?` inverts `preWrap` and `postWrap`: from the whole-heap
  clauses of locally closed fragment clauses `P` and `Q` about the heap `h`, it reads back `h`,
  `P` and `Q`;
- `separationBlock?_separationSpec`: `separationBlock?` reads, off the contract `separationSpec`
  generates, the heap and the joined fragment clauses, with their labels;
- `separationSpec_separationBlock?`: elaborating that block again, one requires clause and one
  ensures clause, gives a contract with the same labels, expressions and attributes
  (`Procedure.Spec.shape`), whatever the clauses' metadata;
- `isSeparationSpecMd_wrapClause`: every clause `separationSpec` generates carries
  `separationSpecTag`, so the re-elaborated contract is tagged again.

Several requires (or ensures) clauses are joined into one (`joinClauses`), so a block of several
clauses prints back as one clause under the first label, standing for the same contract.
-/

public section

namespace Core.SeparationSpec

open Lambda

/-- The labels, expressions and attributes of the clauses of the contract `s`: what the contract
    says, without the clauses' metadata. -/
@[expose] def _root_.Core.Procedure.Spec.shape (s : Procedure.Spec) :
    List (CoreLabel × Expression.Expr × Procedure.CheckAttr) ×
      List (CoreLabel × Expression.Expr × Procedure.CheckAttr) :=
  (s.preconditions.map fun (l, c) => (l, c.expr, c.attr),
    s.postconditions.map fun (l, c) => (l, c.expr, c.attr))

/-- **Reading a fragment back.**  `fragmentOf?` reads, off the whole-heap clauses `preWrap` and
    `postWrap` build from the locally closed fragment clauses `P` and `Q` about the heap `h`, the
    heap `h` and the clauses `P` and `Q`. -/
theorem fragmentOf?_wrap (m : ExpressionMetadata) (h : Expression.Ident) (K V : LMonoTy)
    (d P' P Q : Expression.Expr) (hP : P.lcAt 0 = true) (hQ : Q.lcAt 0 = true) :
    fragmentOf? (preWrap m h K V d P) (postWrap m h K V d P' Q) = some (h, P, Q) := by
  have hQ1 : (LExpr.varClose 0 (h, some (heapTy K V)) Q).lcAt 1 = true :=
    LExpr.lcAt_varClose hQ
  simp only [fragmentOf?, preWrap, postWrap, sepConjE, boolAndE, heapVarT]
  rw [LExpr.varOpen_varClose_when_lcAt hP (Nat.le_refl _),
    LExpr.varOpen_varClose_when_lcAt hQ1 (Nat.le_refl _),
    LExpr.varOpen_varClose_when_lcAt hQ (Nat.le_refl _)]

/-- **The tag survives re-elaboration.**  The metadata `wrapClause` gives a clause is marked by
    `separationSpecTag`, so every clause `separationSpec` generates, including from a printed
    block parsed again, is refused by the SMT verifier. -/
theorem isSeparationSpecMd_wrapClause (wrap : Expression.Expr → Expression.Expr)
    (c : CoreLabel × Procedure.Check) : isSeparationSpecMd (wrapClause wrap c).2.md = true := by
  simp only [wrapClause]
  split
  · assumption
  · simp [isSeparationSpecMd, separationSpecTag]

/-- **Reading the block back.**  Off the contract `separationSpec` generates from the requires
    clauses `reqs` and the ensures clauses `ens` about the heap `h`, whose joins are locally
    closed, `separationBlock?` reads the heap `h` and the joined clauses, with their labels. -/
theorem separationBlock?_separationSpec (m : ExpressionMetadata) (procName : String)
    (h : Expression.Ident) (K V : LMonoTy) (d : Expression.Expr)
    (reqs ens : ListMap CoreLabel Procedure.Check) (olds : List (Expression.Ident × LMonoTy))
    (hP : (joinClauses s!"{procName}_requires_0" m reqs).2.expr.lcAt 0 = true)
    (hQ : (joinClauses s!"{procName}_ensures_0" m ens).2.expr.lcAt 0 = true) :
    separationBlock? (separationSpec m procName h K V d reqs ens olds) =
      some (h, ((joinClauses s!"{procName}_requires_0" m reqs).1,
          (joinClauses s!"{procName}_requires_0" m reqs).2.expr),
        ((joinClauses s!"{procName}_ensures_0" m ens).1,
          (joinClauses s!"{procName}_ensures_0" m ens).2.expr)) := by
  simp only [separationBlock?, separationSpec, wrapSpec, fragmentSpec, List.map_cons,
    List.map_nil, isSeparationSpecMd_wrapClause, Bool.and_self, ↓reduceIte]
  simp only [wrapClause]
  rw [fragmentOf?_wrap m h K V d _ _ _ hP hQ]
  rfl

/-- **Elaborating the block again gives the same contract.**  The contract `separationSpec`
    generates from one requires clause `P` and one ensures clause `Q`, the joins of `reqs` and
    `ens` under their labels, says what the contract generated from `reqs` and `ens` says
    (`Procedure.Spec.shape`), whatever the metadata of the two clauses. -/
theorem separationSpec_separationBlock? (m : ExpressionMetadata) (procName : String)
    (h : Expression.Ident) (K V : LMonoTy) (d : Expression.Expr)
    (reqs ens : ListMap CoreLabel Procedure.Check) (olds : List (Expression.Ident × LMonoTy))
    (md₁ md₂ : Imperative.MetaData Expression) :
    (separationSpec m procName h K V d
        [((joinClauses s!"{procName}_requires_0" m reqs).1,
          { expr := (joinClauses s!"{procName}_requires_0" m reqs).2.expr, md := md₁ })]
        [((joinClauses s!"{procName}_ensures_0" m ens).1,
          { expr := (joinClauses s!"{procName}_ensures_0" m ens).2.expr, md := md₂ })]
        olds).shape =
      (separationSpec m procName h K V d reqs ens olds).shape := by
  simp only [Procedure.Spec.shape, separationSpec, wrapSpec, fragmentSpec, joinClauses, conj,
    wrapClause, List.map_cons, List.map_nil]

end Core.SeparationSpec

end -- public section
