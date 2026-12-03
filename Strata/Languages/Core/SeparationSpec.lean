/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Procedure
public import Strata.Languages.Core.Logic.SeparationUsingMapHeap
public import Strata.Util.Name

/-! # Separation-logic specifications

`spec separation(h) { requires P; ensures Q; }` states a procedure's contract about the
fragment of the heap `h : Map K V` it owns: `P` and `Q` read `h` as that fragment, and
`old(h)` in `Q` as the entry fragment. `separationSpec` elaborates it into an ordinary
contract about the whole heap, which callers assert and assume at a call:

- the precondition `Map.sepConj(h, fun h' => P[h'/h], fun r => true, d)`: the heap splits into
  a fragment satisfying `P` and a rest;
- the postcondition `exists f0 :: (exists p0 :: P'[p0/h] && forall k :: p0[k] == f0[k]) &&
  Map.sepConj(h, fun h' => Q[h'/h, f0/old(h)],
  fun r => Map.sepConj(old(h), fun f => f == f0, fun r' => r' == r, d), d)`: the heap splits
  into a fragment satisfying `Q` and a rest `r`, the entry heap into the entry fragment `f0`
  and the same `r`, and `f0` has the cells of a map satisfying `P`. `P'` is `P` with every inout
  parameter `x` other than `h` read as `old(x)` (`readAtEntry`), so the postcondition reads
  `P` where it held: at the entry.

`d` is the value of an unallocated cell, `None()` for `V = Option C`. The requires clauses
are joined into one, and so are the ensures clauses (`fragmentSpec`); a joined clause carries
the label of the first.
`Core.Logic.Separation.Procedure.contractTripleTotal_of_contractSepTripleTotal` derives the
whole-heap contract from the fragment one.

## What callers learn about the rest of the heap

Because the entry fragment `f0` satisfies `P`, a caller learns that the procedure left the
cells outside the fragment `P` describes as they were. For example, when `P` is
`singleton(h, a)`, the rest `r` is the entry heap without the cell at `a`. The postcondition
compares cells (`p0[k] == f0[k]`) rather than maps, as maps are not extensional without the
SMT array theory. The variables other than `h` and the inout parameters that `P` reads are
inputs, which the body cannot modify (`Core.Logic.Separation.SeparationHeaderWF.keepsPre`
states it for the proofs). When `P` leaves the fragment open (for example `true`), so does the
postcondition: `f0 = old(h)` and an empty `r` satisfy it.

## Proofs, not SMT

These contracts are proved in Lean, with the separation-logic rules
(`Core.Logic.Separation.Procedure.contractSepTriple` and its total counterpart, and the bridges
to `Core.Logic.Hoare.Procedure.contractTriple`). The SMT verifier (`Core.verify`) does not
support them: `Map.sepConj` takes `fun` arguments and the postcondition quantifies over a map.
The clauses `separationSpec` generates carry the metadata entry `separationSpecTag`, and the
verifier refuses, as unsupported, a program one of whose procedures to verify has such a clause
(`Core.separationSpecProc?`; with `proceduresToVerify` and the default phase list, those it
names and their callees; with a pipeline the caller gives, every procedure),
rather than report its obligations unknown or, for a caller assuming a contract nothing proves,
proved. The refusal keys on where the contract came from, not on the functions it uses: a
`Map.sepConj` written in an ordinary contract, function or assertion reaches the solver, which
reads it through its axiom. Programs without `spec separation(h)` contracts verify as before.
-/

namespace Core.SeparationSpec

open Lambda

public section

/-- The type of a heap with addresses of type `K` and cells of type `V`, `Map K V`. -/
abbrev heapTy (K V : LMonoTy) : LMonoTy := .tcons "Map" [K, V]

/-- `Map.sepConj(h, P1, P2, d)` on heaps with addresses of type `K` and cells of type `V`. -/
@[expose] def sepConjE (m : ExpressionMetadata) (K V : LMonoTy) (h P1 P2 d : Expression.Expr) :
    Expression.Expr :=
  .app m (.app m (.app m (.app m (.op m ⟨"Map.sepConj", ()⟩ (some (mapSepConjTy K V))) h) P1)
    P2) d

/-- The heap variable `h` of address type `K` and cell type `V`, as an annotated free
    variable. -/
@[expose] def heapVarT (h : Expression.Ident) (K V : LMonoTy) :
    IdentT LMonoTy Unit := (h, some (heapTy K V))

/-- The names an expression prints: those of its free variables, operators and binders. -/
@[expose] def printedNames : Expression.Expr → List String
  | .const _ _ | .bvar _ _ => []
  | .op _ o _ => [o.name]
  | .fvar _ x _ => [x.name]
  | .abs _ n _ e => n :: printedNames e
  | .quant _ _ n _ tr e => n :: (printedNames tr ++ printedNames e)
  | .app _ e₁ e₂ => printedNames e₁ ++ printedNames e₂
  | .ite _ c t e => printedNames c ++ printedNames t ++ printedNames e
  | .eq _ e₁ e₂ => printedNames e₁ ++ printedNames e₂

/-- `base`, or `base_k` for the smallest `k` that makes it differ from every name in `taken`: a
    binder name that captures none of the names its body prints. -/
@[expose] def freshFor (taken : List String) (base : String) : String :=
  Strata.Name.freshNameBy taken.contains taken.length base

/-- `e₁ && e₂`. -/
@[expose] def boolAndE (m : ExpressionMetadata) (e₁ e₂ : Expression.Expr) : Expression.Expr :=
  .app m (.app m (.op m ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool)))) e₁) e₂

/-- `e[k]`, for a heap `e` with addresses of type `K` and cells of type `V`. -/
@[expose] def selE (m : ExpressionMetadata) (K V : LMonoTy) (e k : Expression.Expr) :
    Expression.Expr :=
  .app m (.app m (.op m ⟨"select", ()⟩ (some (.arrow (heapTy K V) (.arrow K V)))) e) k

/-- The name of the binder of the fragment in `preWrap … P`, chosen against the names the closed
    `P` prints. -/
@[expose] def preHeapBinder (h : Expression.Ident) (K V : LMonoTy) (P : Expression.Expr) :
    String :=
  freshFor (printedNames (LExpr.varClose 0 (heapVarT h K V) P)) "h"

/-- The whole-heap precondition of the fragment precondition `P`:
    `Map.sepConj(h, fun h' => P[h'/h], fun r => true, d)`, the binder `h'` named by
    `preHeapBinder`. -/
@[expose] def preWrap (m : ExpressionMetadata) (h : Expression.Ident) (K V : LMonoTy)
    (d P : Expression.Expr) : Expression.Expr :=
  sepConjE m K V (.fvar m h (some (heapTy K V)))
    (.abs m (preHeapBinder h K V P) (some (heapTy K V)) (LExpr.varClose 0 (heapVarT h K V) P))
    (.abs m "r" (some (heapTy K V)) (.boolConst m true)) d

/-- The names of the binders of `postWrap … P Q`, each chosen against the names its body prints
    (`freshFor`), so that printing the postcondition captures no name of `h`, `d`, `P` or `Q`:
    the entry fragment `f0`, the map `p0` satisfying `P` and the address `k` at which their
    cells are compared, the final fragment `h'`, the rest `r`, and the binders `f` and `r'` of
    the split of the entry heap. The names do not change what the postcondition means. -/
structure PostNames where
  /-- The entry fragment. -/
  f0 : String
  /-- The map satisfying the precondition. -/
  p0 : String
  /-- The address at which the cells of `p0` and `f0` are compared. -/
  k : String
  /-- The final fragment. -/
  h' : String
  /-- The rest of the heap. -/
  r : String
  /-- The entry fragment, in the split of the entry heap. -/
  f : String
  /-- The rest, in the split of the entry heap. -/
  r' : String

/-- The names of the binders of `postWrap m h K V d P Q`. -/
@[expose] def postNames (h : Expression.Ident) (K V : LMonoTy) (d P Q : Expression.Expr) :
    PostNames :=
  let f0 := freshFor (h.name :: printedNames P ++ printedNames Q ++ printedNames d) "f0"
  let p0 := freshFor (f0 :: printedNames (LExpr.varClose 0 (heapVarT h K V) P)) "p0"
  let k := freshFor [p0, f0] "k"
  let h' := freshFor (f0 :: printedNames (LExpr.varClose 1 (heapVarT (CoreIdent.mkOld h.name) K V)
    (LExpr.varClose 0 (heapVarT h K V) Q))) "h"
  let r := freshFor (h.name :: (CoreIdent.mkOld h.name).name :: f0 :: printedNames d) "r"
  { f0, p0, k, h', r, f := freshFor [f0] "f", r' := freshFor [r] "r'" }

/-- The whole-heap postcondition of the fragment postcondition `Q`, given the fragment
    precondition `P`:
    `exists f0 :: (exists p0 :: P[p0/h] && forall k :: p0[k] == f0[k]) &&
      Map.sepConj(h, fun h' => Q[h'/h, f0/old(h)],
        fun r => Map.sepConj(old(h), fun f => f == f0, fun r' => r' == r, d), d)`,
    the binders named by `postNames`. The entry heap `old(h)` is the entry fragment `f0` and a
    rest `r`, which `f0` holds the cells of a map satisfying `P`, and the heap `h` is a fragment
    satisfying `Q` and the same rest. -/
@[expose] def postWrap (m : ExpressionMetadata) (h : Expression.Ident) (K V : LMonoTy)
    (d P Q : Expression.Expr) : Expression.Expr :=
  let n := postNames h K V d P Q
  .quant m .exist n.f0 (some (heapTy K V)) (.bvar m 0)
    (boolAndE m
      (.quant m .exist n.p0 (some (heapTy K V)) (.bvar m 0)
        (boolAndE m (LExpr.varClose 0 (heapVarT h K V) P)
          (.quant m .all n.k (some K) (.bvar m 0)
            (.eq m (selE m K V (.bvar m 1) (.bvar m 0)) (selE m K V (.bvar m 2) (.bvar m 0))))))
      (sepConjE m K V (.fvar m h (some (heapTy K V)))
        (.abs m n.h' (some (heapTy K V))
          (LExpr.varClose 1 (heapVarT (CoreIdent.mkOld h.name) K V)
            (LExpr.varClose 0 (heapVarT h K V) Q)))
        (.abs m n.r (some (heapTy K V))
          (sepConjE m K V (.fvar m (CoreIdent.mkOld h.name) (some (heapTy K V)))
            (.abs m n.f (some (heapTy K V)) (.eq m (.bvar m 0) (.bvar m 2)))
            (.abs m n.r' (some (heapTy K V)) (.eq m (.bvar m 0) (.bvar m 1))) d)) d))

/-- The expression `old(x)` that stands for `x` when it is one of `olds`, the inout parameters
    whose entry values the restated precondition reads, with their types. -/
@[expose] def oldLook (m : ExpressionMetadata) (olds : List (Expression.Ident × LMonoTy))
    (x : Expression.Ident) : Option Expression.Expr :=
  (olds.lookup x).map fun ty => .fvar m (CoreIdent.mkOld x.name) (some ty)

/-- The precondition `P` read at the entry by a postcondition: every variable `x` of `olds`, an
    inout parameter the body may modify, read as `old(x)`. -/
@[expose] def readAtEntry (m : ExpressionMetadata) (olds : List (Expression.Ident × LMonoTy))
    (P : Expression.Expr) : Expression.Expr :=
  P.substFvarsBy (oldLook m olds)

/-- The conjunction of the clauses `es`, `true` for none. -/
@[expose] def conj (m : ExpressionMetadata) : List Expression.Expr → Expression.Expr
  | [] => .boolConst m true
  | [e] => e
  | e :: es => .app m (.app m (.op m ⟨"Bool.And", ()⟩
      (some (.arrow .bool (.arrow .bool .bool)))) e) (conj m es)

/-- The clause standing for the clauses `cs`: their conjunction, under the label and metadata
    of the first, or `label` and no metadata when there is none. -/
@[expose] def joinClauses (label : CoreLabel) (m : ExpressionMetadata)
    (cs : ListMap CoreLabel Procedure.Check) : CoreLabel × Procedure.Check :=
  let e := conj m (cs.map (·.2.expr))
  match cs with
  | [] => (label, { expr := e })
  | (l, c) :: _ => (l, { expr := e, md := c.md })

/-- The metadata entry that marks a clause as generated from a `spec separation(h)` block: the
    SMT verifier refuses a program that has one (`Core.separationSpecProc?`). -/
@[expose] def separationSpecTag : Imperative.MetaDataElem Expression :=
  { fld := .label "separationSpec", value := .switch true }

/-- Whether the metadata `md` marks its clause as generated from a `spec separation(h)` block. -/
@[expose] def isSeparationSpecMd (md : Imperative.MetaData Expression) : Bool :=
  md.any fun e => match e.fld, e.value with
    | .label "separationSpec", .switch true => true
    | _, _ => false

/-- The clause `c` with its expression `wrap`ped, its label kept, and its metadata kept and
    marked by `separationSpecTag` (once). -/
@[expose] def wrapClause (wrap : Expression.Expr → Expression.Expr)
    (c : CoreLabel × Procedure.Check) : CoreLabel × Procedure.Check :=
  (c.1, { expr := wrap c.2.expr,
          md := if isSeparationSpecMd c.2.md then c.2.md else c.2.md.push separationSpecTag })

/-- **The fragment contract of a separation specification** `spec separation(h)` with the
    requires clauses `reqs` and the ensures clauses `ens`: one requires clause and one ensures
    clause, their conjunctions. -/
@[expose] def fragmentSpec (m : ExpressionMetadata) (procName : String)
    (reqs ens : ListMap CoreLabel Procedure.Check) : Procedure.Spec :=
  { preconditions := [joinClauses s!"{procName}_requires_0" m reqs],
    postconditions := [joinClauses s!"{procName}_ensures_0" m ens] }

/-- The whole-heap contract of the fragment contract `s` about the fragment of `h`, a heap with
    addresses of type `K` and cells of type `V` that hold `d` when unallocated: its clauses
    wrapped by `preWrap` and `postWrap`, the latter reading the conjunction of the
    preconditions at the entry fragment, and at the entry values of the inout parameters
    `olds` (`readAtEntry`). -/
@[expose] def wrapSpec (m : ExpressionMetadata) (h : Expression.Ident) (K V : LMonoTy)
    (d : Expression.Expr) (olds : List (Expression.Ident × LMonoTy)) (s : Procedure.Spec) :
    Procedure.Spec :=
  { preconditions := s.preconditions.map (wrapClause (preWrap m h K V d)),
    postconditions := s.postconditions.map
      (wrapClause (postWrap m h K V d
        (readAtEntry m olds (conj m (s.preconditions.map (·.2.expr)))))) }

/-- **The whole-heap contract of a separation specification** `spec separation(h)` with the
    requires clauses `reqs` and the ensures clauses `ens` about the fragment of `h`, a heap with
    addresses of type `K` and cells of type `V` that hold `d` when unallocated. `olds` are the
    inout parameters other than `h`, with their types, which the postcondition reads the
    requires clauses at the entry values of. -/
@[expose] def separationSpec (m : ExpressionMetadata) (procName : String) (h : Expression.Ident)
    (K V : LMonoTy) (d : Expression.Expr) (reqs ens : ListMap CoreLabel Procedure.Check)
    (olds : List (Expression.Ident × LMonoTy) := []) : Procedure.Spec :=
  wrapSpec m h K V d olds (fragmentSpec m procName reqs ens)

/-! ## Reading a whole-heap contract back

The printer prints a contract that `separationSpec` generated (its clauses carry
`separationSpecTag`) back as the `spec separation(h)` block it stands for. It reads the heap and
the fragment clauses off the generated clauses (`fragmentOf?`, `separationBlock?`), which
inverts `preWrap` and `postWrap` on locally closed clauses
(`Core.SeparationSpec.fragmentOf?_wrap`); re-elaborating the block gives the same contract
(`Core.SeparationSpec.separationSpec_separationBlock?`). A tagged contract that no longer has the
generated shape, for example one edited in Lean or given another clause, prints as an ordinary
`spec`: parsing it again gives an untagged contract, which the SMT verifier does not refuse. -/

/-- The heap and the fragment clauses that the whole-heap requires clause `pre` and ensures
    clause `post` stand for, when they have the shape `preWrap` and `postWrap` give them:
    `Map.sepConj(h, fun h' => P', …)` and `exists f0 :: … && Map.sepConj(h, fun h' => Q', …)`,
    with `h` and `old h` opened back into `P'` and `Q'`. -/
@[expose] def fragmentOf? (pre post : Expression.Expr) :
    Option (Expression.Ident × Expression.Expr × Expression.Expr) :=
  match pre, post with
  | .app _ (.app _ (.app _ (.app _ (.op _ ⟨"Map.sepConj", ()⟩ _) (.fvar _ h (some hty)))
        (.abs _ _ _ pc)) _) _,
    .quant _ .exist _ _ _ (.app _ (.app _ (.op _ ⟨"Bool.And", ()⟩ _) _)
        (.app _ (.app _ (.app _ (.app _ (.op _ ⟨"Map.sepConj", ()⟩ _) _) (.abs _ _ _ qc)) _) _)) =>
    some (h, LExpr.varOpen 0 (h, some hty) pc,
      LExpr.varOpen 0 (h, some hty) (LExpr.varOpen 1 (CoreIdent.mkOld h.name, some hty) qc))
  | _, _ => none

/-- The `spec separation(h)` block that the contract `s` stands for, when `s` is one requires
    clause and one ensures clause that `separationSpec` generated (`separationSpecTag`): the heap,
    and the labelled fragment requires and ensures clauses. -/
@[expose] def separationBlock? (s : Procedure.Spec) :
    Option (Expression.Ident × (CoreLabel × Expression.Expr) × (CoreLabel × Expression.Expr)) :=
  match s.preconditions, s.postconditions with
  | [(lp, cp)], [(lq, cq)] =>
    if isSeparationSpecMd cp.md && isSeparationSpecMd cq.md then
      (fragmentOf? cp.expr cq.expr).map fun (h, P, Q) => (h, (lp, P), (lq, Q))
    else none
  | _, _ => none

end -- public section

end Core.SeparationSpec
