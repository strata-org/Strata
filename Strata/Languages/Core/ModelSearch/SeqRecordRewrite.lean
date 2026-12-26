/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Program
public import Strata.Languages.Core.CoreOp
public import Strata.DL.Imperative.EvalContext
public import Strata.DL.Lambda.LExprWF
public import Strata.Languages.Core.ModelSearch.ModelSearchEncoding
public import Strata.Languages.Core.ModelSearch.SeqRecordNames
public import Strata.Languages.Core.NameMangling

/-! # Sequences as records, for the model search

The model-search encoding of sequences (`encoding`, a `ModelSearchEncoding`). `Sequence a` becomes
the datatype `$__SeqRec a`, whose one constructor is `$__mkSeq(len : int, elems : Map int a)`,
and each sequence operation is defined on it (`opTerm`). A solver can build every finite list as
such a record. The factory's axioms of `Sequence` have no finite model, so without the encoding a
solver cannot answer `sat` once a check builds a sequence with `Sequence.build` or
`Sequence.append`.

The model search reports a `sat` of the encoded obligation only when its model, read back as
sequences, passes the VC check of the original obligation, and it does not use an `unsat`. So the
encoded obligation need not be equivalent to the original: it has a model for each of the
original's counterexamples (`SeqRecordRewriteModel`, `SeqRecordRewriteProps`).

A record holds an array, and a solver's model finding on a quantifier over arrays can need
constant arrays, which some solver configurations reject. So `append`, `take!` and `drop!` are
uninterpreted functions defined by facts about each of their applications in the obligation
(`useFacts`), each quantified over an integer index at most. Only an application whose arguments
read a bound variable, or one in a declaration, needs the same facts quantified over records
(`opAxioms`).

An equality of sequences that can fail compares their records in range (`extEq`): records that
stand for the same list may differ out of range.

Key definitions: `recDatatype`, `rewriteTy`, `opTerm`, `extEq`, `litRec`, `seqOpRule`, `wf`,
`useFacts`, `encoding`. -/

public section

namespace Core.SeqRecordRewrite

open Lambda ModelSearchEncoding ModelSearchEncoding.Build

/-- The record datatype: `$__SeqRec a = $__mkSeq(len : int, elems : Map int a)`. -/
def recDatatype : LDatatype Unit :=
  { name := recName, typeArgs := ["a"],
    constrs := [{ name := ⟨ctorName, ()⟩,
                  args := [(⟨"len", ()⟩, .int), (⟨"elems", ()⟩, mapTy .int (.ftvar "a"))] }],
    constrs_ne := rfl }

/-- The record type of sequences of `a`. -/
@[expose] def recTy (a : LMonoTy) : LMonoTy := .tcons recName [a]

/-- `ty` with every `Sequence a` replaced by `$__SeqRec a`. -/
def rewriteTy : LMonoTy → LMonoTy
  | .tcons "Sequence" [a] => recTy (rewriteTy a)
  | .tcons n args => .tcons n (args.map rewriteTy)
  | ty => ty

end Core.SeqRecordRewrite

/-! ## Building record terms -/

namespace Core.SeqRecordRewrite.Build

open Lambda ModelSearchEncoding.Build SeqRecordRewrite

/-- `a + b`. -/
def iAdd (a b : Expression.Expr) : Expression.Expr :=
  app (op "Int.Add" (arr [.int, .int] .int)) [a, b]
/-- `a - b`. -/
private def iSub (a b : Expression.Expr) : Expression.Expr :=
  app (op "Int.Sub" (arr [.int, .int] .int)) [a, b]
/-- `a < b`. -/
def iLt (a b : Expression.Expr) : Expression.Expr :=
  app (op "Int.Lt" (arr [.int, .int] .bool)) [a, b]
/-- `a <= b`. -/
def iLe (a b : Expression.Expr) : Expression.Expr :=
  app (op "Int.Le" (arr [.int, .int] .bool)) [a, b]

/-- `len(s)` of a record of elements `a`. -/
def len (a : LMonoTy) (s : Expression.Expr) : Expression.Expr :=
  app (op (destructorFuncName recDatatype ⟨"len", ()⟩) (arr [recTy a] .int)) [s]
/-- `elems(s)` of a record of elements `a`. -/
def elems (a : LMonoTy) (s : Expression.Expr) : Expression.Expr :=
  app (op (destructorFuncName recDatatype ⟨"elems", ()⟩) (arr [recTy a] (mapTy .int a))) [s]
/-- The record of length `n` and elements `m`. -/
def mk (a : LMonoTy) (n m : Expression.Expr) : Expression.Expr :=
  app (op ctorName (arr [.int, mapTy .int a] (recTy a))) [n, m]
/-- `m[i]` of a map from `k` to `v`. -/
def mapSel (k v : LMonoTy) (m i : Expression.Expr) : Expression.Expr :=
  app (op "select" (arr [mapTy k v, k] v)) [m, i]
/-- `m[i]` of a map of elements `a`. -/
def sel (a : LMonoTy) (m i : Expression.Expr) : Expression.Expr := mapSel .int a m i
/-- `m[i := v]` of a map of elements `a`. -/
def upd (a : LMonoTy) (m i v : Expression.Expr) : Expression.Expr :=
  app (op "update" (arr [mapTy .int a, .int, a] (mapTy .int a))) [m, i, v]
/-- `0 <= i < n`. -/
def inRange (n i : Expression.Expr) : Expression.Expr := bAnd (iLe (int 0) i) (iLt i n)

end Core.SeqRecordRewrite.Build

namespace Core.SeqRecordRewrite

open Lambda ModelSearchEncoding ModelSearchEncoding.Build Build

/-! ## The functions the rewritten expressions use, one of each per element type -/

/-- The name of the helper `base` at element type `a`, distinct for distinct element types
    (`NameMangling.mangleTy`). -/
def helperName (base : String) (a : LMonoTy) : String :=
  s!"{helperPrefix}{base}${NameMangling.mangleTy a}"

/-- What canonical records of elements `a` hold outside their range. -/
def junk (a : LMonoTy) : Expression.Expr := op (helperName "Junk" a) (mapTy .int a)
/-- The empty record, of elements of type `a`. -/
def emptyRec (a : LMonoTy) : Expression.Expr := mk a (int 0) (junk a)
/-- The record `s` of elements `a` with `v` put at its end. -/
def buildRec (a : LMonoTy) (s v : Expression.Expr) : Expression.Expr :=
  mk a (iAdd (len a s) (int 1)) (upd a (elems a s) (len a s) v)
/-- One step of `litRec`: from an index and an element map, the next index, and the map with `x`
    put at the index. -/
def litStep (a : LMonoTy) (acc : Nat × Expression.Expr) (x : Expression.Expr) :
    Nat × Expression.Expr :=
  (acc.1 + 1, upd a acc.2 (int acc.1) x)

/-- The record of the elements `xs`, in order: their number, and the junk map with each element
    put at its index. Each element term occurs once. -/
def litRec (a : LMonoTy) (xs : List Expression.Expr) : Expression.Expr :=
  let r := xs.foldl (litStep a) (0, junk a)
  mk a (int r.1) r.2

/-- `select!` out of range, which Core leaves unconstrained. -/
def oob (a : LMonoTy) (s i : Expression.Expr) : Expression.Expr :=
  app (op (helperName "Oob" a) (arr [recTy a, .int] a)) [s, i]
/-- The uninterpreted functions on records the rewrite defines by facts: `append`, `take!` and
    `drop!`. -/
inductive Helper where
  | append
  | take
  | drop
  deriving DecidableEq, Repr

/-- The helpers `Helper` names. -/
def Helper.all : List Helper := [.append, .take, .drop]

/-- The base of the helper's name (`helperName`). -/
def Helper.base : Helper → String
  | .append => "Append"
  | .take => "Take"
  | .drop => "Drop"

/-- The type of the helper's second argument at element type `a`: a record for `append`, a count
    for `take!` and `drop!`. -/
def Helper.argTy (a : LMonoTy) : Helper → LMonoTy
  | .append => recTy a
  | .take | .drop => .int

/-- The helper `h` at element type `a` applied to `s` and `t`. -/
def opFn (h : Helper) (a : LMonoTy) (s t : Expression.Expr) : Expression.Expr :=
  app (op (helperName h.base a) (arr [recTy a, h.argTy a] (recTy a))) [s, t]

/-- The rewrite of the sequence operation `k` at element type `a` applied to `args`, or `none`
    for a wrong number of arguments. The bound variable `contains` introduces is the innermost:
    the arguments' bound variables are shifted past it (`liftBVars`). -/
def opTerm (k : SeqOpKind) (a : LMonoTy) (args : List Expression.Expr) : Option Expression.Expr :=
  match k, args with
  | .Length, [s] => some (len a s)
  | .Empty, [] => some (emptyRec a)
  | .Build, [s, v] => some (buildRec a s v)
  | .Select, [s, i] | .SelectUnsafe, [s, i] =>
    some (.ite loc (inRange (len a s) i) (sel a (elems a s) i) (oob a s i))
  | .Update, [s, i, v] | .UpdateUnsafe, [s, i, v] =>
    -- Out of range, Core's `update` leaves the sequence as it is.
    some (.ite loc (inRange (len a s) i) (mk a (len a s) (upd a (elems a s) i v)) s)
  | .Contains, [s, v] =>
    let s := LExpr.liftBVars 1 s
    let v := LExpr.liftBVars 1 v
    let j : Expression.Expr := .bvar loc 0
    some (.quant loc .exist "j" (some .int) (LExpr.noTrigger loc)
      (bAnd (inRange (len a s) j) (.eq loc (sel a (elems a s) j) v)))
  | .Append, [s, t] => some (opFn .append a s t)
  | .Take, [s, n] | .TakeUnsafe, [s, n] => some (opFn .take a s n)
  | .Drop, [s, n] | .DropUnsafe, [s, n] => some (opFn .drop a s n)
  | .Length, _ | .Empty, _ | .Build, _ | .Select, _ | .SelectUnsafe, _ | .Update, _
  | .UpdateUnsafe, _ | .Contains, _ | .Append, _ | .Take, _ | .TakeUnsafe, _
  | .Drop, _ | .DropUnsafe, _ => none

/-- The equality of the records `s` and `t` of sequences of `a` in range: the same length, and the
    same elements at each position below it. Records that stand for the same list satisfy it
    whatever they hold out of range (`SeqRecordRewriteModel.extEq_iff`). -/
def extEq (a : LMonoTy) (s t : Expression.Expr) : Expression.Expr :=
  let s1 := LExpr.liftBVars 1 s
  let t1 := LExpr.liftBVars 1 t
  let i : Expression.Expr := .bvar loc 0
  bAnd (.eq loc (len a s) (len a t))
    (.quant loc .all "i" (some .int) (LExpr.noTrigger loc)
      (bImplies (inRange (len a s1) i) (.eq loc (sel a (elems a s1) i) (sel a (elems a t1) i))))

/-- The element type of a sequence operation from its type annotation: the element type of the
    first `Sequence` among its argument and result types. -/
private def elemOfOpTy (ty : LMonoTy) : Option LMonoTy :=
  (LMonoTy.destructArrow ty).findSome? fun
    | .tcons "Sequence" [a] => some a
    | _ => none

/-- Whether the type `ty` mentions `Sequence`. -/
def mentionsSequence (ty : LMonoTy) : Bool := tyNameAppearsIn "Sequence" ty

/-! ## Well-formed records -/

/-- How deep `wf` looks into nested types: a datatype's fields count one level, a sequence's
    elements and a map's values one more. -/
private def wfDepth : Nat := 4

/-- The fact that the record value `x`, of the original type `ty`, stands for a value of `ty`:
    every sequence in it has a length that is not negative, read through sequence elements in
    range, map values, and the fields of the datatypes `dts`, up to `depth` levels; `none` when
    `ty` holds no sequence that far down. With `quantified` false the fact has no quantifier: it
    does not read sequence elements or map values. A quantifier the rewrite meets ranges over such
    values only (`quantRule`), so that an axiom over a type holding sequences says nothing of
    records that stand for no list. -/
def wf (dts : List (LDatatype Unit)) (quantified : Bool) :
    Nat → LMonoTy → Expression.Expr → Option Expression.Expr
  | 0, _, _ => none
  | n + 1, ty, x =>
    let all (t : LMonoTy) (b : Expression.Expr) : Expression.Expr :=
      .quant loc .all "" (some t) (LExpr.noTrigger loc) b
    match ty with
    | .tcons "Sequence" [a] =>
      let a' := rewriteTy a
      let nonNeg := iLe (int 0) (len a' x)
      let x1 := LExpr.liftBVars 1 x
      let j : Expression.Expr := .bvar loc 0
      match if quantified then wf dts quantified n a (sel a' (elems a' x1) j) else none with
      | none => some nonNeg
      | some w => some (bAnd nonNeg (all .int (bImplies (inRange (len a' x1) j) w)))
    | .tcons "Map" [k, v] =>
      if !quantified then none else
      let k' := rewriteTy k
      let xk := mapSel k' (rewriteTy v) (LExpr.liftBVars 1 x) (.bvar loc 0)
      (wf dts quantified n v xk).map (all k')
    | .tcons name args =>
      match dts.find? (·.name == name) with
      | none => none
      | some d =>
        let S := Subst.ofZip d.typeArgs args
        let dTy := rewriteTy ty
        let facts := d.constrs.flatMap fun c =>
          let fields := c.args.filterMap fun (f, t) =>
            let t := LMonoTy.subst S t
            wf dts quantified n t (app (op (destructorFuncName d f) (arr [dTy] (rewriteTy t))) [x])
          if fields.isEmpty then [] else
          let conj := fields.tail.foldl bAnd fields.head!
          if d.constrs.length == 1 then [conj] else
          [bImplies (app (op c.testerName (arr [dTy] .bool)) [x]) conj]
        facts.head?.map fun f => facts.tail.foldl bAnd f
    | _ => none

/-- The sequence operation the operator or free variable `e` names (`ProgramInfo.base`), with its
    element type, when `e` carries its type annotation. -/
private def seqOpAt? (info : ProgramInfo) : Expression.Expr → Option (SeqOpKind × LMonoTy)
  | .op _ n (some ty) | .read _ n (some ty) =>
    match CoreOp.ofString (info.base n.name) with
    | .seq k => (elemOfOpTy ty).map fun a => (k, rewriteTy a)
    | _ => none
  | _ => none

/-- The rule for a sequence operation applied to its arguments, whose own sequences are already
    records: its definition on records (`opTerm`). A nullary one may be a free variable (a
    monomorphized copy of `Sequence.empty` read as a constant). -/
private def seqOpRule (info : ProgramInfo) : Simplify.NodeRule := fun e =>
  match ContextualRewrite.spine? e [] with
  | some (h, args) => (seqOpAt? info h).bind fun (k, a) =>
    -- `contains` lifts its arguments under a binder (`liftBVars`), which reads them as trees.
    if k matches .Contains &&
        args.any (LExpr.sizeCached ·.2 > maxRewrittenSize) then none else
    opTerm k a (args.map (·.2))
  | none => match e with
    | .read .. => (seqOpAt? info e).bind fun (k, a) => opTerm k a []
    | _ => none

/-- The record a sequence literal stands for: `litRec` of its elements, each rewritten in
    turn. -/
def seqLiteral (m : ExprSourceLoc) : LConst → Expression.Expr
  | .sequenceConst sort xs =>
    let a := rewriteTy sort.toMonoTy
    let xs := xs.attach.toList.map fun ⟨x, _⟩ => seqLiteral m x
    litRec a xs
  | c => .const m c
termination_by c => sizeOf c
decreasing_by
  have hmem := Array.sizeOf_lt_of_mem ‹x ∈ xs›
  simp_wf
  omega

/-- The rule for a sequence literal (`seqLiteral`). -/
private def seqLiteralRule : Simplify.NodeRule
  | .const m c@(.sequenceConst ..) => some (seqLiteral m c)
  | _ => none

/-- The element types of the record types in the type `ty`. -/
private def recordArgs : LMonoTy → List LMonoTy
  | .tcons n args =>
    (if n == recName then args.take 1 else []) ++ (args.attach.flatMap fun ⟨a, _⟩ => recordArgs a)
  | _ => []

/-- The facts that define the helper `h` at the arguments `s` and
    `t` (for `Take` and `Drop`, the count `n`), on records of elements `a`, each quantified over
    an index `i : int` at most, and that give its result a length that is not negative:
    - `len(append(s, t)) = len(s) + len(t)`, and its element at `i` is that of `s` at `i` below
      `len(s)`, of `t` at `i - len(s)` below the sum, else `junk[i]`;
    - where `0 <= n <= len(s)`, `take!(s, n)` has length `n` and the element of `s` at `i` below
      `n`, else `junk[i]`; `drop!(s, n)` has length `len(s) - n` and the element of `s` at
      `i + n` below that length, else `junk[i]`.
    `s` and `t` are shifted past the index's binder (`liftBVars`). -/
def useFacts (h : Helper) (a : LMonoTy) (s t : Expression.Expr) : List Expression.Expr :=
  let f := opFn h a s t
  let s1 := LExpr.liftBVars 1 s
  let t1 := LExpr.liftBVars 1 t
  let f1 := opFn h a s1 t1
  let i : Expression.Expr := .bvar loc 0
  let all (b : Expression.Expr) : Expression.Expr :=
    .quant loc .all "i" (some .int) (LExpr.noTrigger loc) b
  let inBounds := bAnd (iLe (int 0) t) (iLe t (len a s))
  let inBounds1 := bAnd (iLe (int 0) t1) (iLe t1 (len a s1))
  let nonNeg := iLe (int 0) (len a f)
  match h with
  | .append =>
    [ .eq loc (len a f) (iAdd (len a s) (len a t)),
      all (.eq loc (sel a (elems a f1) i)
        (.ite loc (inRange (len a s1) i) (sel a (elems a s1) i)
          (.ite loc (bAnd (iLe (len a s1) i) (iLt i (iAdd (len a s1) (len a t1))))
            (sel a (elems a t1) (iSub i (len a s1))) (sel a (junk a) i)))) ]
  | .take =>
    [ bAnd nonNeg (bImplies inBounds (.eq loc (len a f) t)),
      all (bImplies inBounds1 (.eq loc (sel a (elems a f1) i)
        (.ite loc (inRange t1 i) (sel a (elems a s1) i) (sel a (junk a) i)))) ]
  | .drop =>
    [ bAnd nonNeg (bImplies inBounds (.eq loc (len a f) (iSub (len a s) t))),
      all (bImplies inBounds1 (.eq loc (sel a (elems a f1) i)
        (.ite loc (inRange (iSub (len a s1) t1) i) (sel a (elems a s1) (iAdd i t1))
          (sel a (junk a) i)))) ]

/-- `useFacts` at every pair of arguments, each fact quantified over two records (for `Take` and
    `Drop`, a record and a count), with its name. They quantify over records, so they are given
    only for the applications `useFacts` cannot be given for (`uses`). -/
def opAxioms (a : LMonoTy) : List (String × Expression.Expr) :=
  Helper.all.flatMap fun h =>
    let all (ty : LMonoTy) (b : Expression.Expr) : Expression.Expr :=
      .quant loc .all "" (some ty) (LExpr.noTrigger loc) b
    (useFacts h a (.bvar loc 1) (.bvar loc 0)).zipIdx.map fun (f, k) =>
      (helperName s!"{h.base}{k}" a, all (recTy a) (all (h.argTy a) f))

/-- The applications of `append`, `take!` and `drop!` in the rewritten expression `e` applied to
    `args`, each with the helper, its element type, its arguments, and whether the arguments read
    no variable bound inside `e` (`LExpr.lcAt`), so that `useFacts` can be given for it. -/
def uses : Expression.Expr → List Expression.Expr →
    List (Helper × LMonoTy × Expression.Expr × Expression.Expr × Bool)
  | .app _ f a, args => uses a [] ++ uses f (a :: args)
  | .op _ n (some ty), [s, t] =>
    if !n.name.startsWith helperPrefix then [] else
    Helper.all.filterMap fun h =>
      match (LMonoTy.destructArrow ty).getLast? with
      | some (.tcons _ [a]) =>
        if n.name == helperName h.base a then
          some (h, a, s, t, LExpr.lcAt 0 s && LExpr.lcAt 0 t)
        else none
      | _ => none
  | .abs _ _ _ b, _ => uses b []
  | .quant _ _ _ _ tr b, _ => uses tr [] ++ uses b []
  | .ite _ c t f, _ => uses c [] ++ uses t [] ++ uses f []
  | .eq _ a b, _ => uses a [] ++ uses b []
  | _, _ => []

/-- The facts for the applications among `us` whose arguments read no bound variable
    (`useFacts`), and the element types of the others, which need `opAxioms`. -/
private def factsOfUses (us : List (Helper × LMonoTy × Expression.Expr × Expression.Expr × Bool)) :
    List Expression.Expr × List LMonoTy :=
  (us.flatMap fun (b, a, s, t, c) => if c then useFacts b a s t else [],
   us.filterMap fun (_, a, _, _, c) => if c then none else some a)

/-- The declarations the rewritten expressions of element types `as` use: the record datatype,
    and at each element type the junk map, `select!` out of range, `append`, `take!` and
    `drop!`. Their facts are the obligation's (`useFacts`, `opAxioms`). -/
def helperDecls (as : List LMonoTy) : List Decl :=
  let md : Imperative.MetaData Expression := default
  let r (a : LMonoTy) := recTy a
  let fn (n : String) (ins : List LMonoTy) (out : LMonoTy) : Decl :=
    .func { name := ⟨n, ()⟩, inputs := ins.zipIdx.map (fun (t, k) => (⟨s!"x{k}", ()⟩, t)),
            output := out } md
  .type (.data [recDatatype]) md ::
  as.eraseDups.flatMap fun a =>
    [ fn (helperName "Junk" a) [] (mapTy .int a),
      fn (helperName "Oob" a) [r a, .int] a,
      fn (helperName "Append" a) [r a, r a] (r a),
      fn (helperName "Take" a) [r a, .int] (r a),
      fn (helperName "Drop" a) [r a, .int] (r a) ]

/-- The keys of the helpers applied in `e`: the element types of its `append`, `take!` and
    `drop!` applications. -/
def usedHelpers (e : Expression.Expr) : List LMonoTy := (uses e []).map (·.2.1)

/-- The model-search encoding of sequences as records of a length and an element map. -/
def encoding : ModelSearchEncoding where
  encodeTy := rewriteTy
  mentions := mentionsSequence
  isOp n := CoreOp.ofString n matches .seq _
  rules info := [seqOpRule info, seqLiteralRule]
  -- `wf` gives `none` for a type that holds no sequence (`datatypesHolding`, computed once for
  -- the datatypes).
  wf dts :=
    let isSeq (t : LMonoTy) := t matches .tcons "Sequence" [_]
    let holding := Core.datatypesHolding isSeq dts
    fun quantified ty x =>
      if LMonoTy.holdsIn isSeq holding ty then wf dts quantified wfDepth ty x else none
  arrayType n := n == "Sequence"
  helperKeys := recordArgs
  helperDecls := helperDecls
  useFacts e := factsOfUses (uses e [])
  usedHelpers := usedHelpers
  helperAxioms := opAxioms
  ownsName n := n.startsWith helperPrefix || n.startsWith recName || n == ctorName
  extEq
    | .tcons "Sequence" [a], s, t => some (extEq (rewriteTy a) s t)
    | _, _, _ => none

end Core.SeqRecordRewrite

end -- public section
