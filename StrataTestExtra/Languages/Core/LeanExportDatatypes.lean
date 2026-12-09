/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import all StrataTest.Util.LeanExport
meta import all Strata.Languages.Core.LeanExport
meta import Lean
import all Strata.Languages.SMT.SmtArray

/-! # Lean export of validity queries with SMT datatypes

The proposition of a query that reaches a datatype binds, after the declared sorts, each datatype
the query reaches (a type, or a type constructor for a parametric datatype), its constructors, the
testers and the selectors the query uses (a selector of a parametric datatype at each instance
the query applies it at), and their laws as one premise, the file's definition `datatypeLaws`. The
file's witness `datatypes_have_a_model` states with the same definition that the binders have a
model, and proves it with Lean inductives. These tests check, with a Lean environment, what the
export cannot check itself:

- every exported file (`datatypeExport`) defines the laws once and applies them in the
  proposition and in the witness, reads back to the expressions it was printed from (the
  proposition and the witness's statement, the laws unfolded), states a `Nonempty` for each
  instance of a datatype the query names, and compiles alone with the open proof of `vc` as its
  only message, so that its witness is proved;
- the bridge of each query (`*_at_model`): the kernel checks that the file's proposition,
  instantiated at a model of the datatypes written here by hand (Lean's `List`, and inductives
  of this file, with testers and selectors written here), is the statement of the query that
  this file writes by hand over that model;
- the kernel proves the propositions of files whose queries hold by a law (disjointness,
  injectivity in each field, induction over a mutual block, each direction of a tester's law,
  the selectors' laws; and a termination check of the corpus, by induction), and refutes those
  of queries a solver refutes, at the solver's countermodel (`*_refuted`): among them the value
  of a selector on a value of another constructor, which SMT-LIB leaves open, both ways;
- the shapes a datatype can have, datatypes and declared sorts named like the names the model and
  the witness use or like identifiers Lean reads specially, the size of a file and of its witness,
  and the datatypes the export refuses; each section below says what it covers.
-/

open Strata.SMT

meta section

open Lean Elab Command Strata.SMT.LeanExport Core.LeanExport Core.LeanExport.Tests

/-! ## The datatypes, as Core declares them -/

/-- A datatype of Core with the constructors `first :: rest`, each with its fields. -/
private def datatype (name : String) (params : List String)
    (first : String × List (String × Lambda.LMonoTy))
    (rest : List (String × List (String × Lambda.LMonoTy)) := []) : Lambda.LDatatype Unit :=
  let constructor := fun ((c, fields) : String × List (String × Lambda.LMonoTy)) =>
    ({ name := ⟨c, ()⟩, args := fields.map fun (f, ty) => (⟨f, ()⟩, ty) } : Lambda.LConstr Unit)
  { name, typeArgs := params, constrs := constructor first :: rest.map constructor
    constrs_ne := by simp }

/-- `IntList := Nil | Cons (hd : int) (tl : IntList)`. -/
private def intList : Lambda.LDatatype Unit :=
  datatype "IntList" [] ("Nil", []) [("Cons", [("hd", .int), ("tl", .tcons "IntList" [])])]

/-- The mutual block `RoseTree := Leaf (val : int) | Node (children : RoseList)`,
`RoseList := RNil | RCons (hd : RoseTree) (tl : RoseList)`. -/
private def rose : List (Lambda.LDatatype Unit) :=
  [datatype "RoseTree" [] ("Leaf", [("val", .int)])
     [("Node", [("children", .tcons "RoseList" [])])],
   datatype "RoseList" [] ("RNil", [])
     [("RCons", [("hd", .tcons "RoseTree" []), ("tl", .tcons "RoseList" [])])]]

/-- `MyList a := Nil | Cons (hd : a) (tl : MyList a)`. -/
private def myList : Lambda.LDatatype Unit :=
  datatype "MyList" ["a"] ("Nil", [])
    [("Cons", [("hd", .ftvar "a"), ("tl", .tcons "MyList" [.ftvar "a"])])]

/-- `Transformer := MkTransformer (f : int -> int) (base : int)`: the function field is an SMT
array. -/
private def transformer : Lambda.LDatatype Unit :=
  datatype "Transformer" [] ("MkTransformer",
    [("f", .tcons "arrow" [.int, .int]), ("base", .int)])

/-- `Color := Red | Green | Blue`. -/
private def color : Lambda.LDatatype Unit :=
  datatype "Color" [] ("Red", []) [("Green", []), ("Blue", [])]

/-- `LL := LNil | LCons (lhd : IntList) (ltl : LL)`: a field of another datatype. -/
private def ll : Lambda.LDatatype Unit :=
  datatype "LL" [] ("LNil", [])
    [("LCons", [("lhd", .tcons "IntList" []), ("ltl", .tcons "LL" [])])]

/-- `Pair a b := MkPair (fst : a) (snd : b)`: two type parameters. -/
private def pair : Lambda.LDatatype Unit :=
  datatype "Pair" ["a", "b"] ("MkPair", [("fst", .ftvar "a"), ("snd", .ftvar "b")])

/-- `Flags := NoFlag | Flag (f1 : bool) (f2 : int)` and `Wrap := MkWrap (b : bool)`: fields of
sort Bool, which the model gives the type `Prop`. -/
private def flags : Lambda.LDatatype Unit :=
  datatype "Flags" [] ("NoFlag", []) [("Flag", [("f1", .bool), ("f2", .int)])]
private def wrap : Lambda.LDatatype Unit := datatype "Wrap" [] ("MkWrap", [("b", .bool)])

/-- `E := E0 | E1 (n : int)`, `D := MkD (m : int -> E) | Other` and `K := MkK (k : E -> int)`:
an SMT array whose value sort, or index sort, is a datatype. -/
private def eDt : Lambda.LDatatype Unit := datatype "E" [] ("E0", []) [("E1", [("n", .int)])]
private def dDt : Lambda.LDatatype Unit :=
  datatype "D" [] ("MkD", [("m", .tcons "arrow" [.int, .tcons "E" []])]) [("Other", [])]
private def kDt : Lambda.LDatatype Unit :=
  datatype "K" [] ("MkK", [("k", .tcons "arrow" [.tcons "E" [], .int])])

/-- Datatypes named like names of Lean's library that the model and the witness use:
`True := T0 | T1 (tv : int)`, `Int := I0 | I1 (iv : True) (ib : bool)`,
`False := F0 | F1 (fv : int)` and `Nonempty := N0 | N1 (nf : int -> Int)`. -/
private def trueDt : Lambda.LDatatype Unit := datatype "True" [] ("T0", []) [("T1", [("tv", .int)])]
private def intDt : Lambda.LDatatype Unit :=
  datatype "Int" [] ("I0", []) [("I1", [("iv", .tcons "True" []), ("ib", .bool)])]
private def falseDt : Lambda.LDatatype Unit :=
  datatype "False" [] ("F0", []) [("F1", [("fv", .int)])]
private def nonemptyDt : Lambda.LDatatype Unit :=
  datatype "Nonempty" [] ("N0", []) [("N1", [("nf", .tcons "arrow" [.int, .tcons "Int" []])])]

/-- `Over := MkOver (o1 : SMTModel) (o2 : Classical) (o3 : Iff) (o4 : False) | NoOver`, over
declared sorts named like the model's namespace and names of Lean's library that the witness's
proof uses. -/
private def over : Lambda.LDatatype Unit :=
  datatype "Over" [] ("MkOver", [("o1", .tcons "SMTModel" []), ("o2", .tcons "Classical" []),
    ("o3", .tcons "Iff" []), ("o4", .tcons "False" [])]) [("NoOver", [])]

private def intListTy : TermType := .constr "IntList" []
private def treeTy : TermType := .constr "RoseTree" []
private def forestTy : TermType := .constr "RoseList" []

private def nil : Strata.SMT.Term := construct "Nil" [] intListTy
private def cons (h t : Strata.SMT.Term) : Strata.SMT.Term := construct "Cons" [h, t] intListTy
private def hd (x : Strata.SMT.Term) : Strata.SMT.Term := selector "IntList..hd" x .int
private def tl (x : Strata.SMT.Term) : Strata.SMT.Term := selector "IntList..tl" x intListTy
private def xs : UF := constant "xs" intListTy
private def ys : UF := constant "ys" intListTy
private def y : UF := constant "y" .int
private def lists (ufs : Array UF) : Core.SMT.Context := datatypeContext #[[intList]] ufs

/-- The conjunction of `first` and `rest`, of two arguments each: the typed semantics, which a
query with datatypes has to type-check in (`checkTyped`), has no `and` of more. -/
private def allOf (first : Strata.SMT.Term) (rest : List Strata.SMT.Term) : Strata.SMT.Term :=
  rest.foldl (fun a b => .app .and [a, b] .bool) first

/-- The disjunction of `first` and `rest`, of two arguments each. -/
private def anyOf (first : Strata.SMT.Term) (rest : List Strata.SMT.Term) : Strata.SMT.Term :=
  rest.foldl (fun a b => .app .or [a, b] .bool) first

/-! ## The checks of every exported file -/

/-- Export `goal` in `ctx`, and check the file: it defines
`datatypeLaws` once and applies it in the proposition and in the witness, it compiles alone with
the open proof of `vc` as its only message (so its witness is proved), its proposition and the
statement of its witness, read back with their laws unfolded, are the expressions they were
printed from (metadata aside), the witness states a `Nonempty` for each instance of a datatype
that the query names (`DatatypeUses.sorts`), its proof introduces the binders before the
datatypes under names of its own (`«w:<k>»`), no binder of the file has a name of `unnamed`, and
the file has at most `maxBytes` bytes.
The file's laws and proposition are then declared as `datatypeLaws_<name>` and `vcProp_<name>`. -/
private def datatypeExport (name : String) (goal : Strata.SMT.Term) (ctx : Core.SMT.Context)
    (assumptions : List Strata.SMT.Term := []) (unnamed : List String := [])
    (maxBytes : Option Nat := none) : CommandElabM Unit := do
  let text ← liftM (m := IO) <| exportOne goal (ctx := ctx) (assumptions := assumptions)
    (alone := true)
  if let some limit := maxBytes then
    unless text.utf8ByteSize ≤ limit do
      throwError "{name}: the file has {text.utf8ByteSize} bytes, more than {limit}"
  -- No binder of the file has one of the names `unnamed` (the printer renames them).
  if let some n := unnamed.find? fun n => has text s!"(«{n}» : " then
    throwError "{name}: a binder of the file is named `{n}`: {text}"
  unless occurrences text "\ndef datatypeLaws " == 1 && occurrences text "(@datatypeLaws " == 2 &&
      occurrences text "\ntheorem datatypes_have_a_model :\n" == 1 &&
      has ((text.splitOn "\ntheorem datatypes_have_a_model :\n")[1]!) "(@datatypeLaws " do
    throwError "{name}: the file does not define the laws once and apply them in the proposition \
      and in the witness: {text}"
  -- The witness's proof introduces the binders before the datatypes under names of its own.
  let proof := ((text.splitOn "\ntheorem datatypes_have_a_model :\n")[1]!.splitOn " := by\n")[1]!
  if let some line := (proof.splitOn "\n").find? (·.startsWith "  intro ") then
    unless ((line.drop 8).toString.splitOn " ").all (·.startsWith "«w:") do
      throwError "{name}: the witness's proof introduces a name of the statement: {line}"
  -- The definition of the laws takes the binders the laws refer to (and those their types refer
  -- to): neither an instance binder of a declared sort nor a law of the array theory.
  let laws ← ofExcept (lawsOf text)
  if has laws "«inst" || has laws "«select_store" || has laws "«ext»" then
    throwError "{name}: the definition of the laws takes binders it does not refer to: {laws}"
  declareExported text name
  liftTermElabM do
    let query ← prepare ctx assumptions goal [] []
    let laws ← realizeGlobalConstNoOverload (mkIdent (.mkSimple s!"datatypeLaws_{name}"))
    let prop ← realizeGlobalConstNoOverload (mkIdent (.mkSimple s!"vcProp_{name}"))
    let some value := (← getEnv).find? prop |>.bind (·.value?)
      | throwError "{name}: no proposition"
    let expanded ← Meta.deltaExpand value (· == laws)
    unless sameUpToBinderNames (unshare expanded) (unshare (stripMData query.validity)) do
      throwError "{name}: the exported text elaborates to a different expression"
    let some witness := query.witness | throwError "{name}: no witness"
    let stated ← realizeGlobalConstNoOverload (mkIdent (.mkSimple s!"witness_{name}"))
    let some statement := (← getEnv).find? stated |>.bind (·.value?)
      | throwError "{name}: no statement of the witness"
    let expanded ← Meta.deltaExpand statement (· == laws)
    unless sameUpToBinderNames (unshare expanded) (unshare (stripMData witness)) do
      throwError "{name}: the witness's statement elaborates to a different expression"
    unless witnessNonempty witness == query.uses.sorts.size do
      throwError "{name}: the witness states {witnessNonempty witness} `Nonempty`, for \
        {query.uses.sorts.size} instances of datatypes that the query names"

/-- Whether exporting `goal` in `ctx` writes no file, with a diagnostic that has `diagnostic`. -/
private def exportRefusedWith (diagnostic : String) (goal : Strata.SMT.Term)
    (ctx : Core.SMT.Context) : CommandElabM Unit := do
  match ← liftM (m := IO) (exportOne goal (ctx := ctx)).toBaseIO with
  | .ok _ => throwError "the export writes a file (expected: {diagnostic})"
  | .error error =>
    unless has (toString error) diagnostic do
      throwError "the export is refused with another diagnostic: {error}"

/-- Whether preparing `goal` in `ctx` fails with a diagnostic that has `diagnostic`. -/
private def refusedWith (diagnostic : String) (goal : Strata.SMT.Term) (ctx : Core.SMT.Context) :
    CommandElabM Unit := do
  match prepareClosed ctx [] goal [] [] with
  | .ok _ => throwError "the query is not refused (expected: {diagnostic})"
  | .error message =>
    let message ← message.toString
    unless has message diagnostic do
      throwError "the query is refused with another diagnostic: {message}"

/-! ## Queries over `IntList` -/

-- `is-Cons xs → tl xs = xs`, which a solver refutes at `xs = Cons 0 Nil`.
run_cmd do
  datatypeExport "tl" (.app .implies [tester "Cons" (call xs), equality (tl (call xs)) (call xs)]
    .bool) (lists #[xs])

-- `hd Nil = 0` and `hd Nil ≠ 0`: the value of a selector on a value of another constructor, which
-- SMT-LIB leaves open, so that a solver refutes both.
run_cmd datatypeExport "hdNil" (equality (hd nil) (.int 0)) (lists #[])
run_cmd datatypeExport "hdNilNe" (.app .not [equality (hd nil) (.int 0)] .bool) (lists #[])

-- Queries that hold by one law each: `Cons 1 xs = Cons y ys → y = 1 ∧ xs = ys` (injectivity in
-- both fields); `is-Cons (Cons 0 Nil)` (a tester's law, from right to left); `hd (Cons 3 Nil) = 3`
-- and `tl (Cons 3 Nil) = Nil` (the selectors' laws).
run_cmd do
  datatypeExport "injective"
    (.app .implies [equality (cons (.int 1) (call xs)) (cons (call y) (call ys)),
      .app .and [equality (call y) (.int 1), equality (call xs) (call ys)] .bool] .bool)
    (lists #[xs, ys, y])
run_cmd datatypeExport "testerOf" (tester "Cons" (cons (.int 0) nil)) (lists #[])
run_cmd do
  datatypeExport "selectors" (.app .and [equality (hd (cons (.int 3) nil)) (.int 3),
    equality (tl (cons (.int 3) nil)) nil] .bool) (lists #[])

/-! ## Three constructors, and a field of another datatype -/

-- `Green ≠ Blue`, by the disjointness of the last two of three constructors.
run_cmd do
  let colorTy : TermType := .constr "Color" []
  datatypeExport "greenBlue" (.app .not [equality (construct "Green" [] colorTy)
    (construct "Blue" [] colorTy)] .bool) (datatypeContext #[[color]])

-- `is-LNil l → l = LNil`: the query names `LL` only, and `IntList` is bound for its field.
run_cmd do
  let llTy : TermType := .constr "LL" []
  let l := constant "l" llTy
  datatypeExport "nested" (.app .implies [tester "LNil" (call l),
    equality (call l) (construct "LNil" [] llTy)] .bool) (datatypeContext #[[intList], [ll]] #[l])

-- A termination check of the corpus, `merge_terminates_0` of the program `IntRecursionTests`
-- (number 5), which the solver leaves undecided: the query as the solver is sent it. Its file holds
-- by induction (`mergeTerminates_proved`).
run_cmd do
  let l1 := constant "l1@1" intListTy
  let l2 := constant "l2@1" intListTy
  let listLen : UF := { id := "listLen", args := [intListTy], out := .int }
  let lenOf (x : Strata.SMT.Term) : Strata.SMT.Term := .app (.uf listLen) [x] .int
  let bv0 : TermVar := { id := "$__bv0", ty := .int }
  let bv1 : TermVar := { id := "$__bv1", ty := intListTy }
  let step := cons (.var bv0) (.var bv1)
  let imp (a b : Strata.SMT.Term) : Strata.SMT.Term := .app .implies [a, b] .bool
  let nonneg (x : Strata.SMT.Term) : Strata.SMT.Term := .app .ge [lenOf x, .int 0] .bool
  let goal := imp (nonneg (call l1)) (imp (nonneg (call l2))
    (imp (.app .le [hd (call l1), hd (call l2)] .bool)
      (imp (.app .not [tester "Nil" (call l2)] .bool)
        (imp (.app .not [tester "Nil" (call l1)] .bool)
          (.app .le [.int 0, .app .add [lenOf (tl (call l1)), lenOf (call l2)] .int] .bool)))))
  datatypeExport "mergeTerminates" goal { lists #[l2, l1, listLen] with
    axms := .ofArray #[equality (lenOf nil) (.int 0),
      .quant .all [bv0, bv1] [[lenOf step]]
        (equality (lenOf step) (.app .add [.int 1, lenOf (.var bv1)] .int))] }

/-! ## A mutual block: `size t ≥ 1` for every tree, by induction over the block -/

run_cmd do
  let sizeT : UF := { id := "sizeT", args := [treeTy], out := .int }
  let sizeL : UF := { id := "sizeL", args := [forestTy], out := .int }
  let apply (f : UF) (x : Strata.SMT.Term) : Strata.SMT.Term := .app (.uf f) [x] .int
  let v : TermVar := { id := "v", ty := .int }
  let c : TermVar := { id := "c", ty := forestTy }
  let h : TermVar := { id := "h", ty := treeTy }
  let t : TermVar := { id := "t", ty := forestTy }
  let x : TermVar := { id := "x", ty := treeTy }
  datatypeExport "roseSize" (.quant .all [x] [] (.app .ge [apply sizeT (.var x), .int 1] .bool))
    (datatypeContext #[rose] #[sizeT, sizeL])
    [.quant .all [v] [] (equality (apply sizeT (construct "Leaf" [.var v] treeTy)) (.int 1)),
     .quant .all [c] [] (equality (apply sizeT (construct "Node" [.var c] treeTy))
       (.app .add [.int 1, apply sizeL (.var c)] .int)),
     equality (apply sizeL (construct "RNil" [] forestTy)) (.int 0),
     .quant .all [h, t] [] (equality (apply sizeL (construct "RCons" [.var h, .var t] forestTy))
       (.app .add [apply sizeT (.var h), apply sizeL (.var t)] .int))]

/-! ## A parametric datatype, at `Int` and at a declared sort -/

run_cmd do
  let intsTy : TermType := .constr "MyList" [.int]
  let zs := constant "zs" intsTy
  datatypeExport "myListHead" (.app .implies [tester "Cons" (call zs),
    equality (selector "MyList..hd" (call zs) .int) (.int 1)] .bool)
    (datatypeContext #[[myList]] #[zs])
  let s : TermType := .constr "S" []
  let ss := constant "ss" (.constr "MyList" [s])
  let e := constant "e" s
  datatypeExport "myListSort"
    (equality (selector "MyList..hd" (construct "Cons" [call e, call ss] (.constr "MyList" [s])) s)
      (call e))
    (datatypeContext #[[myList]] #[ss, e] #[declaredSort "S"])

/-! ## A field of an SMT array sort -/

run_cmd do
  let t := constant "t" (.constr "Transformer" [])
  let arr : TermType := .constr "Array" [.int, .int]
  let applied := Term.app .select [selector "Transformer..f" (call t) arr,
    selector "Transformer..base" (call t) .int] .int
  datatypeExport "arrayField" (equality applied applied) (datatypeContext #[[transformer]] #[t])

/-! ## Two type parameters -/

-- `snd p = true` for `p : Pair Int Bool`, which a solver refutes at `MkPair 0 false`
-- (`pairSnd_refuted`), and `snd (MkPair 1 true) = true`, by the selector's law at the instance.
run_cmd do
  let pairTy : TermType := .constr "Pair" [.int, .bool]
  let p := constant "p" pairTy
  datatypeExport "pairSnd" (equality (selector "Pair..snd" (call p) .bool) (.bool true))
    (datatypeContext #[[pair]] #[p])
  datatypeExport "pairBuilt" (equality (selector "Pair..snd"
      (construct "MkPair" [.int 1, .bool true] pairTy) .bool) (.bool true))
    (datatypeContext #[[pair]])

/-! ## Fields of sort Bool -/

-- `is-Flag fl → f1 fl` (a solver refutes it at `Flag false 0`, `f1set_refuted`) and `is-MkWrap w`
-- (the tester of the only constructor): the witness proves the testers' laws of constructors
-- with fields of sort Bool.
run_cmd do
  let flagsTy : TermType := .constr "Flags" []
  let fl := constant "fl" flagsTy
  datatypeExport "f1set" (.app .implies [tester "Flag" (call fl),
    selector "Flags..f1" (call fl) .bool] .bool) (datatypeContext #[[flags]] #[fl])
  let w := constant "w" (.constr "Wrap" [])
  datatypeExport "wrapped" (tester "MkWrap" (call w)) (datatypeContext #[[wrap]] #[w])

/-! ## An SMT array over a datatype -/

-- `is-MkD d → d = MkD (m d)` and `k (MkK f) = f`: the witness gives `Nonempty` of an array over a
-- model's inductive from the array theory's instance, applied to proofs it writes out.
run_cmd do
  let dTy : TermType := .constr "D" []
  let d := constant "d" dTy
  let field : TermType := .constr "Array" [.int, .constr "E" []]
  datatypeExport "arrayOfDatatype" (.app .implies [tester "MkD" (call d),
    equality (call d) (construct "MkD" [selector "D..m" (call d) field] dTy)] .bool)
    (datatypeContext #[[eDt], [dDt]] #[d])
  let kTy : TermType := .constr "K" []
  let index : TermType := .constr "Array" [.constr "E" [], .int]
  let f := constant "f" index
  datatypeExport "arrayIndexDatatype"
    (equality (selector "K..k" (construct "MkK" [call f] kTy) index) (call f))
    (datatypeContext #[[eDt], [kDt]] #[f])

/-! ## Names of Lean's library and of the model -/

-- Datatypes named `True`, `Int`, `False` and `Nonempty`: the model's declarations, which live in
-- the namespace `SMTModel` beside them, name Lean's `True`, `Int`, `False` and `Nonempty` from the
-- root (a tester's `| _ => False` among them). (The solver is sent `Int` as `$__Strata_Int`,
-- `Core.smtSortName`.)
run_cmd do
  let trueTy : TermType := .constr "True" []
  let intTy : TermType := .constr (Core.smtSortName "Int") []
  let falseTy : TermType := .constr "False" []
  let neTy : TermType := .constr "Nonempty" []
  let x := constant "x" trueTy
  let i := constant "i" intTy
  let y := constant "y" falseTy
  let n := constant "n" neTy
  let nf : TermType := .constr "Array" [.int, intTy]
  datatypeExport "libraryNames" (allOf
      (.app .implies [tester "T0" (call x), equality (call x) (construct "T0" [] trueTy)] .bool) [
      .app .implies [tester "I1" (call i), equality (call i) (construct "I1"
        [selector "Int..iv" (call i) trueTy, selector "Int..ib" (call i) .bool] intTy)] .bool,
      .app .implies [tester "F1" (call y),
        equality (call y) (construct "F1" [selector "False..fv" (call y) .int] falseTy)] .bool,
      .app .implies [tester "N1" (call n),
        equality (call n) (construct "N1" [selector "Nonempty..nf" (call n) nf] neTy)] .bool])
    (datatypeContext #[[trueDt], [intDt], [falseDt], [nonemptyDt]] #[x, i, y, n])

-- Declared sorts named `SMTModel`, `Classical`, `Iff` and `False`: binders of the witness's
-- statement, which its proof introduces by these names; the proof names the model and Lean's
-- library from the root.
run_cmd do
  let overTy : TermType := .constr "Over" []
  let x := constant "x" overTy
  let field (s : String) (sort : String) : Strata.SMT.Term :=
    selector s!"Over..{s}" (call x) (.constr sort [])
  datatypeExport "modelNames" (.app .implies [tester "MkOver" (call x),
      equality (call x) (construct "MkOver" [field "o1" "SMTModel", field "o2" "Classical",
        field "o3" "Iff", field "o4" "False"] overTy)] .bool)
    (datatypeContext #[[over]] #[x] #[declaredSort "SMTModel", declaredSort "Classical",
      declaredSort "Iff", declaredSort "False"])

-- Datatypes named `SMTModel` and `rec`: in the namespace `SMTModel.«SMTModel»` of a selector of the
-- model's `SMTModel`, a name `SMTModel.«rec»` would be that inductive's recursor; the model names
-- its datatypes from the root.
run_cmd do
  let recDt := datatype "rec" [] ("R0", []) [("R1", [("n", .int)])]
  let modelDt := datatype "SMTModel" [] ("MkS", [("r", .tcons "rec" [])]) [("NoS", [])]
  let modelTy : TermType := .constr "SMTModel" []
  let s := constant "s" modelTy
  datatypeExport "modelNamespace" (.app .implies [tester "MkS" (call s), equality (call s)
      (construct "MkS" [selector "SMTModel..r" (call s) (.constr "rec" [])] modelTy)] .bool)
    (datatypeContext #[[recDt], [modelDt]] #[s])

/-! ## A datatype that only a function's signature names -/

-- `is-Cons l ∧ ∀ x, x + 1 ≥ x`, where the quantifier's trigger applies `g : Color → Int` to
-- `f x : Color`: no term outside the trigger names `Color`, which the file binds as a sort of
-- the functions the query keeps (`Translate.querySorts` reads their signatures).
run_cmd do
  let colorTy : TermType := .constr "Color" []
  let f : UF := { id := "f", args := [.int], out := colorTy }
  let g : UF := { id := "g", args := [colorTy], out := .int }
  let x : TermVar := { id := "x", ty := .int }
  let body := Term.app .ge [.app .add [.var x, .int 1] .int, .var x] .bool
  let trigger : List (List Strata.SMT.Term) := [[.app (.uf g) [.app (.uf f) [.var x] colorTy] .int]]
  let l := constant "l" intListTy
  datatypeExport "triggerOnlySignature" (.app .and [tester "Cons" (call l),
    .quant .all [x] trigger body] .bool) (datatypeContext #[[intList], [color]] #[l, f, g])

/-! ## A mutual block whose first datatype has a value only through the second -/

-- `A := MkA (b : B)`, `B := B0`: the first round over the block finds `B` only, the second `A`.
run_cmd do
  let aTy : TermType := .constr "A" []
  let block := [datatype "A" [] ("MkA", [("b", .tcons "B" [])]),
    datatype "B" [] ("B0", [])]
  let a := constant "a" aTy
  datatypeExport "twoRounds" (equality (call a)
      (construct "MkA" [selector "A..b" (call a) (.constr "B" [])] aTy))
    (datatypeContext #[block] #[a])

/-! ## Names Lean reads specially

Each of `specialIdentifiers` stands as a declared sort that a datatype's field has, as a constant
beside it, and as a datatype with a constructor of that name. Every file compiles alone and has no
binder of that name (the printer renames it; the witness's proof introduces its binders under
names of its own, which every file's check pins; the model's inductives have names of the file's
own, `SMTModel.«d:<k>»`, so a datatype `_root_` or `_hyg` is no declaration's name). -/

/-- Names that Lean reads in a way of its own, and the components of the names Lean generates
itself. -/
private def specialIdentifiers : List String :=
  ["_root_", "rfl", "this", "_", "sorry", "Type", "Sort", "Prop", "fun", "by", "at", "let", "have",
   "show", "from", "match", "with", "do", "_hyg", "_private", "_uniq", "_auxLemma"]

run_cmd do
  for (n, i) in specialIdentifiers.zipIdx do
    -- The solver is sent a sort `let` or `match` under the prefix of `Core.smtSortName`.
    let sort : TermType := .constr (Core.smtSortName n) []
    let boxTy : TermType := .constr "SBox" []
    let box := datatype "SBox" [] ("MkSBox", [("item", .tcons n []), ("k", .int)]) [("NoSBox", [])]
    let b := constant "b" boxTy
    let c := constant n .int
    datatypeExport s!"specialSort{i}" (.app .and [
        .app .implies [tester "MkSBox" (call b), equality (call b) (construct "MkSBox"
          [selector "SBox..item" (call b) sort, selector "SBox..k" (call b) .int] boxTy)] .bool,
        equality (call c) (call c)] .bool)
      (datatypeContext #[[box]] #[b, c] #[declaredSort (Core.smtSortName n)]) (unnamed := [n])
    let named := datatype n [] (n, [("v", .int)]) [("Other", [])]
    let ty : TermType := .constr (Core.smtSortName n) []
    let x := constant "x" ty
    let goal := Term.app .implies [tester n (call x),
      equality (call x) (construct n [selector s!"{n}..v" (call x) .int] ty)] .bool
    datatypeExport s!"specialDatatype{i}" goal (datatypeContext #[[named]] #[x]) (unnamed := [n])

/-! ## The size of a datatype file and of its witness -/

/-- Export `goal` in `ctx` with the bound `limit` on the file's bytes: the text of the one file
written, or the diagnostics of the export. -/
private def exportWithin (limit : Nat) (goal : Strata.SMT.Term) (ctx : Core.SMT.Context) :
    IO (Except (Array String) String) :=
  IO.FS.withTempDir fun dir => do
    let (config, events) ← recording dir
    ({ config with maxFileBytes := limit } : ExportConfig).exportValidity .unknown ctx [] goal []
      [] "one"
    let files ← leanFiles dir
    if h : files.size = 1 then return .ok (← IO.FS.readFile files[0])
    return .error ((← events.get).map (·.diagnostic))

-- A chain `D₀ (a) := mk0`, `Dᵢ₊₁ (a) := mkᵢ₊₁ (x : Dᵢ (Map a a))`, with `x = x` at `Dₙ Int`:
-- each instance doubles the type argument of the next, so the witness's sorts double in text
-- (`D₁₅` writes 2,780,315 bytes). Each sort's text and all of them together count against the
-- file's bound as they are written (`modelSort`, `sortText`): `D₃` is written, `D₁₅` is refused
-- under a bound of 1,000,000 bytes, and `D₄₀` under the default bound, quickly.
run_cmd do
  let chain (n : Nat) : Core.SMT.Context × Strata.SMT.Term :=
    let param := Lambda.LMonoTy.ftvar "a"
    let ds := (List.range n).map fun i => [datatype s!"D{i + 1}" ["a"]
      (s!"mk{i + 1}", [("x", .tcons s!"D{i}" [.tcons "Map" [param, param]])])]
    let x := constant "x" (.constr s!"D{n}" [.int])
    (datatypeContext (#[[datatype "D0" ["a"] ("mk0", [])]] ++ ds.toArray) #[x]
      #[declaredSort "Map" 2], equality (call x) (call x))
  let (ctx, goal) := chain 3
  datatypeExport "chain3" goal ctx
  for (n, limit) in [(15, 1000000), (40, 8 * 1024 * 1024)] do
    let (ctx, goal) := chain n
    match ← liftM (m := IO) (exportWithin limit goal ctx) with
    | .ok text => throwError "D{n} is written ({text.utf8ByteSize} bytes) under {limit}"
    | .error ds =>
      unless ds.any (has · "The model of the datatypes is too large to write") do
        throwError "D{n} is refused otherwise: {ds}"

-- A sort whose text is long at its first use: `x : Box T` with `T := Map^14 Int`, its arguments
-- shared (a sort the SMT interface can build): `modelSort` refuses the text as soon as a part of it
-- is longer than the bound, before the whole text is built.
run_cmd do
  let box := datatype "Box" ["a"] ("mk", [("v", .ftvar "a")])
  let t : Strata.SMT.TermType := (List.range 14).foldl (fun t _ => .constr "Map" [t, t]) .int
  let x := constant "x" (.constr "Box" [t])
  match ← liftM (m := IO) (exportWithin 100000 (equality (call x) (call x))
      (datatypeContext #[[box]] #[x] #[declaredSort "Map" 2])) with
  | .ok text => throwError "Box (Map^14 Int) is written ({text.utf8ByteSize} bytes) under 100000"
  | .error ds =>
    unless ds.any (has · "the text of a sort is longer than 100000 bytes") do
      throwError "Box (Map^14 Int) is refused otherwise: {ds}"

-- All the sections of a datatype file count against one bound: an enum of 35
-- constructors is refused under a bound of 32,000 bytes (its file has 50,664), and one of 100
-- under 300,000 bytes, which each of its sections is under (the largest, the laws, has 196,633
-- bytes) and all of them together exceed (its file has 364,345).
run_cmd do
  let enum (k : Nat) : Core.SMT.Context × Strata.SMT.Term :=
    let d : Lambda.LDatatype Unit := {
      name := "E", typeArgs := []
      constrs := { name := ⟨"V0", ()⟩, args := [] } ::
        (List.range (k - 1)).map fun i => { name := ⟨s!"V{i + 1}", ()⟩, args := [] }
      constrs_ne := by simp }
    let x := constant "x" (.constr "E" [])
    (datatypeContext #[[d]] #[x], equality (call x) (call x))
  for (k, limit) in [(35, 32000), (100, 300000)] do
    let (ctx, goal) := enum k
    match ← liftM (m := IO) (exportWithin limit goal ctx) with
    | .ok text => throwError "the enum of {k} is written ({text.utf8ByteSize} bytes) under {limit}"
    | .error ds =>
      unless ds.any (has · s!"its datatype sections are longer than {limit} bytes") do
        throwError "the enum of {k} is refused otherwise: {ds}"

-- The model is charged line by line against the bytes the other sections leave of the bound
-- (`n` datatypes `Dᵢ := Cᵢ` beside `m` declared sorts, each inductive of the model
-- repeating the `m` sorts as parameters): at `n = 100`, `m = 16` the file has 183,905 bytes, and
-- under a bound of 80,000 the model is refused before it is built.
run_cmd do
  let ds := (List.range 100).map fun i => [datatype s!"D{i}" [] (s!"C{i}", [])]
  let xs := (List.range 100).map fun i => constant s!"x{i}" (.constr s!"D{i}" [])
  let ys := (List.range 16).map fun j => constant s!"y{j}" (.constr s!"S{j}" [])
  let ctx := datatypeContext ds.toArray (xs ++ ys).toArray
    ((List.range 16).map fun j => declaredSort s!"S{j}").toArray
  let goal := allOf (.bool true) ((xs ++ ys).map fun c => equality (call c) (call c))
  match ← liftM (m := IO) (exportWithin 80000 goal ctx) with
  | .ok text => throwError "the model of 100 datatypes and 16 sorts is written \
      ({text.utf8ByteSize} bytes) under 80000"
  | .error ds =>
    unless ds.any (has · "The model of the datatypes is too large to write: its declarations") do
      throwError "the model of 100 datatypes and 16 sorts is refused otherwise: {ds}"

-- A constructor with 128 fields beside one without, and its tester: the tester's law
-- holds by `Iff.rfl` of the model's tester, so that the witness compiles alone in about a second.
run_cmd do
  let d : Lambda.LDatatype Unit := {
    name := "W", typeArgs := []
    constrs := [{ name := ⟨"Z", ()⟩, args := [] },
      { name := ⟨"Big", ()⟩, args := (List.range 128).map fun i => (⟨s!"f{i}", ()⟩, .int) }]
    constrs_ne := by simp }
  let x := constant "x" (.constr "W" [])
  datatypeExport "wide128" (tester "Big" (call x)) (datatypeContext #[[d]] #[x])

-- Each datatype has two fields of the one before (a family of sixteen): the witness binds
-- the value of each instance once (`let «v:<k>»`), so the file grows with the datatypes, not with
-- the values written out, and compiles alone.
run_cmd do
  let name (i : Nat) := s!"Double{i}"
  let mut blocks := #[[datatype (name 0) [] ("V0", [])]]
  for i in [1:16] do
    let ty := Lambda.LMonoTy.tcons (name (i - 1)) []
    blocks := blocks.push [datatype (name i) [] (s!"V{i}", [("l", ty), ("r", ty)])]
  let x := constant "x" (.constr (name 15) [])
  datatypeExport "doubling" (equality (call x) (call x)) (datatypeContext blocks #[x])
    (maxBytes := some 65536)

/-! ## Datatypes the export refuses -/

-- A query whose witness Lean could not check in reasonable time and memory (`maxWitnessCounts`):
-- too many pairs of constructors (an enumeration of 200, and two of 100 together), too many fields
-- under the pairs (100 constructors of 11 fields), too many objects (104 constructors of 6 fields
-- beside one without, with every tester and selector of the 104 used; such a file was measured
-- at 15 GiB), and too many fields. An enumeration of 126 constructors is within the bounds.
run_cmd do
  let datatypeOf (name : String) (k f : Nat) : Lambda.LDatatype Unit :=
    let rest (i : Nat) : Lambda.LConstr Unit :=
      { name := ⟨s!"{name}{i + 1}", ()⟩
        args := (List.range f).map fun j => (⟨s!"f{i + 1}_{j}", ()⟩, .int) }
    { name := name, typeArgs := []
      constrs := { name := ⟨s!"{name}0", ()⟩, args := [] } :: (List.range (k - 1)).map rest
      constrs_ne := by simp }
  let tooLarge := "the witness that the datatypes of the query have a model would be too large"
  let x := constant "x" (.constr "E" [])
  let same := equality (call x) (call x)
  refusedWith s!"{tooLarge} for Lean to check: 19900 pairs of constructors, more than 8000" same
    (datatypeContext #[[datatypeOf "E" 200 0]] #[x])
  let a := constant "a" (.constr "A" [])
  let b := constant "b" (.constr "B" [])
  refusedWith s!"{tooLarge} for Lean to check: 9900 pairs of constructors, more than 8000"
    (.app .and [equality (call a) (call a), equality (call b) (call b)] .bool)
    (datatypeContext #[[datatypeOf "A" 100 0], [datatypeOf "B" 100 0]] #[a, b])
  refusedWith "fields under the pairs of constructors, more than 100000" same
    (datatypeContext #[[datatypeOf "E" 100 11]] #[x])
  let used (i : Nat) : Strata.SMT.Term := allOf (tester s!"E{i + 1}" (call x))
    ((List.range 6).map fun j => equality (selector s!"E..f{i + 1}_{j}" (call x) .int) (.int 0))
  refusedWith "835 datatypes, their instances, constructors, testers and selectors, more than 400"
    (anyOf (.bool false) ((List.range 104).map used))
    (datatypeContext #[[datatypeOf "E" 105 6]] #[x])
  match prepareClosed (datatypeContext #[[datatypeOf "E" 126 0]] #[x]) [] same [] [] with
  | .ok _ => pure ()
  | .error message => throwError "an enumeration of 126 constructors is refused: {message}"
  -- Too many fields: twelve datatypes of one constructor of 255 fields each, and a mutual block of
  -- 60 datatypes of one field each (its 60 fields count for each of the 60).
  let record (m : Nat) := datatype s!"W{m}" []
    (s!"MkW{m}", (List.range 255).map fun j => (s!"w{m}_{j}", .int))
  let ws := (List.range 12).map fun m => constant s!"w{m}" (.constr s!"W{m}" [])
  refusedWith "3060 fields of constructors"
    (allOf (.bool true) (ws.map fun w => equality (call w) (call w)))
    (datatypeContext ((List.range 12).map fun m => [record m]).toArray ws.toArray)
  let ring := (List.range 60).map fun i => datatype s!"R{i}" [] (s!"R{i}Leaf", [])
    [(s!"R{i}C", [(s!"r{i}n", .tcons s!"R{(i + 1) % 60}" [])])]
  let r := constant "r" (.constr "R0" [])
  refusedWith "3600 fields of constructors" (equality (call r) (call r))
    (datatypeContext #[ring] #[r])
  -- Too many parameters of an inductive of the model: 17 declared sorts beside `IntList`, and a
  -- datatype of 17 type parameters. 16 declared sorts are within the bound.
  let sortsBeside (n : Nat) :=
    let us := (List.range n).map fun i => constant s!"u{i}" (.constr s!"S{i}" [])
    (allOf (equality nil nil) (us.map fun u => equality (call u) (call u)),
      datatypeContext #[[intList]] us.toArray
        ((List.range n).map fun i => declaredSort s!"S{i}").toArray)
  let tooMany := "17 declared sorts and type parameters of a datatype, more than 16"
  refusedWith tooMany (sortsBeside 17).1 (sortsBeside 17).2
  match prepareClosed (sortsBeside 16).2 [] (sortsBeside 16).1 [] [] with
  | .ok _ => pure ()
  | .error message => throwError "16 declared sorts beside a datatype are refused: {message}"
  let wide := datatype "Wide" ((List.range 17).map fun i => s!"a{i}") ("MkWide", [])
  let w := constant "w" (.constr "Wide" (List.replicate 17 .int))
  refusedWith tooMany (equality (call w) (call w)) (datatypeContext #[[wide]] #[w])

-- The model and the witness's proof nest deeper than the proposition when a field passes a type
-- argument on in a sort of its own: a chain of 25 datatypes, each passing its parameter to the
-- datatype before it through 40 applications of a declared sort `S`, has a sort 1,000 deep at the
-- end of the chain. The file's recursion limit counts it, and the file compiles alone.
run_cmd do
  let wrapped : Lambda.LMonoTy := (List.range 40).foldl (fun t _ => .tcons "S" [t]) (.ftvar "a")
  let chain := (List.range 25).map fun i => datatype s!"D{i}" ["a"]
    (s!"C{i}", [(s!"f{i}", if i == 0 then .ftvar "a" else .tcons s!"D{i - 1}" [wrapped])])
  let x := constant "x" (.constr "D24" [.int])
  let _ ← liftM (m := IO) <| exportOne (equality (call x) (call x)) (alone := true)
    (ctx := datatypeContext (chain.map fun d => [d]).toArray #[x] #[declaredSort "S" 1])

-- A type parameter is not a reference to a datatype of its name: `Box (E) := Wrap (v : E)` and a
-- later, unrelated `E` with a field of sort String; a query over `Box Int` does not reach `E`.
run_cmd do
  let boxE := datatype "Box" ["E"] ("Wrap", [("v", .ftvar "E")])
  let laterE := datatype "E" [] ("Cook", [("s", .tcons "string" [])])
  let w := construct "Wrap" [.int 1] (.constr "Box" [.int])
  datatypeExport "paramNotLater" (equality w w) (datatypeContext #[[boxE], [laterE]])
  -- Nor does the parameter make `Box` wait for a value of the later `Later`, which has a `Box`.
  let boxL := datatype "Box" ["Later"] ("Boxed", [("v", .ftvar "Later")])
  let later := datatype "Later" [] ("MakeLater", [("b", .tcons "Box" [.int])])
  let x := constant "x" (.constr "Box" [.constr "Later" []])
  datatypeExport "paramNamedLater" (equality (call x) (call x))
    (datatypeContext #[[boxL], [later]] #[x])

-- An alias the query does not use is no reason to look at the datatype its definition names
-- (`Unused := E`, `E` with a String field): the goal `true` is exported.
run_cmd do
  let e := datatype "E" [] ("Cook", [("s", .tcons "string" [])])
  let ctx := { datatypeContext #[[e]] with tySubst := [("Unused", .constr "E" [])] }
  let _ ← liftM (m := IO) <| exportOne (.bool true) (ctx := ctx) (alone := true)

-- A constructor of more than `maxFields` fields: Lean does not compile the model's constructor.
run_cmd do
  let d : Lambda.LDatatype Unit := {
    name := "W", typeArgs := []
    constrs := [{ name := ⟨"MkW", ()⟩
                  args := (List.range 256).map fun i => (⟨s!"f{i}", ()⟩, .int) }]
    constrs_ne := by simp }
  let x := constant "x" (.constr "W" [])
  refusedWith "its constructor 'MkW' has 256 fields, more than 255" (equality (call x) (call x))
    (datatypeContext #[[d]] #[x])

-- A query with datatypes that the typed semantics does not type-check (`checkTyped`) is refused
-- before it is translated: a tester whose result is not Bool (two such literals, `is-Nil Nil` and
-- `is-Cons Nil` at a declared sort `S`, are unconstrained in Core, while the file would read them
-- as the testers and prove them different), a selector whose result is not its field's sort, a
-- constructor at the sort of another datatype or applied to an argument of another sort than its
-- field's, an argument whose operator does not give the sort written on it (`0 + 0` and `256 + 0`
-- written at `BitVec 8`: the file would read both as the same bit-vector), and a connective of
-- three arguments, which the semantics does not have.
run_cmd do
  let s : TermType := .constr "S" []
  let ctx := datatypeContext #[[intList]] #[] #[declaredSort "S"]
  let isAt (c : String) : Strata.SMT.Term := .app (.datatype_op .tester c) [nil] s
  refusedWith "tester: not a constructor of the datatype of its operand, or the result is not Bool"
    (.app .not [equality (isAt "Nil") (isAt "Cons")] .bool) ctx
  let hdAt : Strata.SMT.Term := selector "IntList..hd" (cons (.int 1) nil) s
  refusedWith "selector: not a selector of the datatype of its operand at the result sort"
    (equality hdAt hdAt) ctx
  let color := datatype "Color" [] ("Red", []) [("Blue", [])]
  let nilAt := construct "Nil" [] (.constr "Color" [])
  refusedWith "constructor: not a constructor of the datatype of its result sort"
    (equality nilAt nilAt)
    (datatypeContext #[[intList], [color]])
  let fieldsDiffer := "constructor: the arguments do not have the sorts of the fields"
  let consAt := cons (.bool true) nil
  refusedWith fieldsDiffer (equality consAt consAt) ctx
  let byteTy : TermType := .constr "Byte" []
  let byte (n : Int) := construct "MkByte" [.app .add [.int n, .int 0] (.bitvec 8)] byteTy
  refusedWith fieldsDiffer (.app .not [equality (byte 0) (byte 256)] .bool)
    (datatypeContext #[[datatype "Byte" [] ("MkByte", [("b", .bitvec 8)])]])
  let same := equality nil nil
  refusedWith "the goal is not well typed in Strata's typed SMT semantics: unsupported or \
    malformed term" (.app .and [same, same, same] .bool) ctx
  -- The query is checked as it was sent too: normalizing `distinct (Nil, Cons 1 Nil)` written at
  -- Int gives the well-typed `Nil ≠ Cons 1 Nil`.
  refusedWith "'distinct' expects at least two operands of a common type and a Bool result"
    (.app .distinct [nil, cons (.int 1) nil] .int) ctx
  -- It is checked when only the query as it was sent reaches a datatype: normalizing drops the
  -- one operand of `distinct (Cons true Nil)`, and the translator drops a trigger.
  refusedWith "the goal is not well typed" (.app .distinct [consAt] .bool) ctx
  let n : TermVar := { id := "n", ty := .int }
  refusedWith "the goal is not well typed"
    (.quant .all [n] [[consAt]] (equality (.var n) (.var n))) ctx
  -- The check's work is bounded: two applications of two functions are four steps.
  match checkTyped (lists #[xs, ys]) [] (equality (call xs) (call ys)) (maxSteps := 3) with
  | .ok () => throwError "a check of four steps passes a bound of three"
  | .error message =>
    unless has message "too large to type-check" do
      throwError "the check is refused with another diagnostic: {message}"
  match checkTyped (lists #[xs, ys]) [] (equality (call xs) (call ys)) (maxSteps := 4) with
  | .ok () => pure ()
  | .error message => throwError "a check of four steps does not pass a bound of four: {message}"

-- The witness binds a value for each instance that the fields of the datatypes reach, which can be
-- many more than the query names: in a chain of 12 datatypes, each with two fields of the datatype
-- before it at the instances `F a` and `G a`, the one instance `D11 Int` needs 6,143 values, and
-- the file is not written.
run_cmd do
  let chain := (List.range 12).map fun i => datatype s!"D{i}" ["a"] (s!"C{i}",
    if i == 0 then [("v", .ftvar "a")] else
      [(s!"l{i}", .tcons s!"D{i - 1}" [.tcons "F" [.ftvar "a"]]),
       (s!"r{i}", .tcons s!"D{i - 1}" [.tcons "G" [.ftvar "a"]])])
  let x := constant "x" (.constr "D11" [.int])
  exportRefusedWith "it needs values of more than 4000 sorts" (equality (call x) (call x))
    (datatypeContext (chain.map fun d => [d]).toArray #[x]
      #[declaredSort "F" 1, declaredSort "G" 1])

-- A query that reaches no datatype is not charged for the datatypes of its context: an integer
-- check beside an enumeration of 1,500 constructors is exported, without the enumeration.
run_cmd do
  let big := datatype "Big" [] ("B0", []) ((List.range 1499).map fun i => (s!"B{i + 1}", []))
  let text ← liftM (m := IO) <| exportOne (equality (call y) (call y))
    (ctx := datatypeContext #[[big]] #[y])
  if has text "datatypeLaws" then
    throwError "the file of a check that reaches no datatype binds one: {text.take 2000}"

-- A type parameter named like a datatype declared before it: `E := EZero | EOne`, then
-- `Box (E) := MkBox (item : E)`. Core's encoder writes a field of the datatype `E` (reached through
-- a type alias) and a field of the parameter `E` alike, and the file would read either as the
-- parameter: at a one-value type argument it would say that `Box` has one value, while the Core
-- datatype with a field of the datatype `E` has two.
run_cmd do
  let e := datatype "E" [] ("EZero", []) [("EOne", [])]
  let box := datatype "Box" ["E"] ("MkBox", [("item", .ftvar "E")])
  let one := datatype "Singleton" [] ("Sole", [])
  let x := constant "x" (.constr "Box" [.constr "Singleton" []])
  refusedWith "its type parameter 'E' has the name of a declared sort or of a datatype declared \
    before it or with it" (equality (call x) (call x))
    (datatypeContext #[[e], [box], [one]] #[x])

run_cmd do
  let named := datatype "Named" [] ("MkNamed", [("name", .tcons "string" [])])
  let n := constant "n" (.constr "Named" [])
  refusedWith "field 'Named..name' of constructor 'MkNamed' has the sort String (the solver's \
    strings are not Lean's `String`), which is not translated"
    (equality (call n) (call n)) (datatypeContext #[[named]] #[n])
  let a := datatype "A" ["x"] ("MkA", [("b", .tcons "B" [.ftvar "y"])])
  let b := datatype "B" ["y"] ("MkB", [("v", .ftvar "y")]) [("Stop", [])]
  let aSort := constant "a" (.constr "A" [.int])
  refusedWith "the datatypes of its mutual block have different type parameters"
    (equality (call aSort) (call aSort)) (datatypeContext #[[a, b]] #[aSort])
  let foo := datatype "Foo" [] ("Mk", [("x", .tcons "Foo" [])])
  let f := constant "f" (.constr "Foo" [])
  refusedWith "the export cannot write the witness"
    (equality (call f) (call f)) (datatypeContext #[[foo]] #[f])
  -- A datatype whose only constructor has an array over a datatype without a value: no value of
  -- either can be built.
  let g := datatype "G" [] ("MkG", [("gf", .tcons "arrow" [.int, .tcons "Foo" []])])
  let gs := constant "g" (.constr "G" [])
  refusedWith "the export cannot write the witness"
    (equality (call gs) (call gs)) (datatypeContext #[[foo], [g]] #[gs])
  -- Fields the export does not state: of sort Real, of a sort neither declared nor a datatype,
  -- and of a sort in which a datatype of the field's own block is nested.
  let real := datatype "R" [] ("MkR", [("r", .tcons "real" [])])
  let r := constant "r" (.constr "R" [])
  refusedWith "field 'R..r' of constructor 'MkR' has the sort Real, which is not translated"
    (equality (call r) (call r)) (datatypeContext #[[real]] #[r])
  let unknown := datatype "U" [] ("MkU", [("u", .tcons "Undeclared" [])])
  let u := constant "u" (.constr "U" [])
  refusedWith "field 'U..u' of constructor 'MkU' has the sort 'Undeclared' of 0 arguments, \
    neither declared nor a datatype, which is not translated"
    (equality (call u) (call u)) (datatypeContext #[[unknown]] #[u])
  let nested := datatype "N" [] ("NLeaf", [])
    [("NNode", [("kids", .tcons "Pair" [.tcons "N" [], .tcons "N" []])])]
  let n := constant "n" (.constr "N" [])
  refusedWith "field 'N..kids' of constructor 'NNode': datatype 'N' of its own block stands in \
    its sort other than as the whole sort at the block's type parameters"
    (equality (call n) (call n)) (datatypeContext #[[pair], [nested]] #[n])
  -- A type parameter named twice, and a name that the model cannot quote.
  let dup := datatype "Dup" ["a", "a"] ("MkDup", [("d1", .ftvar "a")])
  let d := constant "d" (.constr "Dup" [.int, .bool])
  refusedWith "datatype 'Dup': a type parameter is named twice"
    (equality (call d) (call d)) (datatypeContext #[[dup]] #[d])
  let quote := datatype "Q»x" [] ("MkQ", [("q", .int)])
  let q := constant "q" (.constr "Q»x" [])
  exportRefusedWith "The name 'Q»x' cannot be written in the model of the datatypes"
    (equality (call q) (call q)) (datatypeContext #[[quote]] #[q])

end

/-! ## Models of the datatypes, for the bridges and the refutations -/

/-- Induction over `List`, in the form of the laws' induction. -/
private theorem list_induction {α : Type} (P : List α → Prop) (h0 : P [])
    (hc : ∀ a t, P t → P (a :: t)) : ∀ x, P x := by
  intro x
  induction x with
  | nil => exact h0
  | cons a t ih => exact hc a t ih

/-- `[]` is not a `cons`. -/
private theorem list_disjoint {α : Type} : ∀ (y0 : α) (y1 : List α), [] ≠ y0 :: y1 :=
  fun _ _ h => nomatch h

/-- `cons` is injective. -/
private theorem list_injective {α : Type} : ∀ (x0 : α) (x1 : List α) (y0 : α) (y1 : List α),
    x0 :: x1 = y0 :: y1 → x0 = y0 ∧ x1 = y1 :=
  fun _ _ _ _ h => List.cons.inj h

/-- The tester of `nil` on `List`: equality with `[]`. -/
private def isNil {α : Type} (v : List α) : Prop := v = []

/-- The tester of `cons` on `List`: having a head and a tail. -/
private def isCons {α : Type} (v : List α) : Prop := ∃ (x0 : α) (x1 : List α), v = x0 :: x1

/-- The bridge of `tl`: at `List Int`, with `tl` the tail, the file states that a list with a head
is its own tail. -/
private theorem tl_at_model : vcProp_tl → ∀ xs : List Int, isCons xs → xs.tail = xs :=
  fun h => h (List Int) [] (· :: ·) isCons List.tail (by
    unfold datatypeLaws_tl
    exact ⟨list_disjoint, list_injective, list_induction, fun _ => Iff.rfl, fun _ _ => rfl⟩)

/-- `tl` is refuted at `xs = Cons 0 Nil`. -/
private theorem tl_refuted : ¬ vcProp_tl := fun h =>
  absurd (tl_at_model h [0] ⟨0, [], rfl⟩) (by simp)

/-- The bridge of `hdNil`, at `List Int` with the head of `[]` given as `d`. -/
private theorem hdNil_at_model (d : Int) : vcProp_hdNil → [].headD d = 0 :=
  fun h => h (List Int) [] (· :: ·) (·.headD d) (by
    unfold datatypeLaws_hdNil
    exact ⟨list_disjoint, list_injective, list_induction, fun _ _ => rfl⟩)

/-- `hd Nil = 0` is refuted where the head of `Nil` is 1. -/
private theorem hdNil_refuted : ¬ vcProp_hdNil := fun h => absurd (hdNil_at_model 1 h) (by decide)

/-- The bridge of `hdNilNe`, at `List Int` with the head of `[]` given as `d`. -/
private theorem hdNilNe_at_model (d : Int) : vcProp_hdNilNe → [].headD d ≠ 0 :=
  fun h => h (List Int) [] (· :: ·) (·.headD d) (by
    unfold datatypeLaws_hdNilNe
    exact ⟨list_disjoint, list_injective, list_induction, fun _ _ => rfl⟩)

/-- `hd Nil ≠ 0` is refuted where the head of `Nil` is 0. -/
private theorem hdNilNe_refuted : ¬ vcProp_hdNilNe := fun h => hdNilNe_at_model 0 h rfl

/-- The bridge of `injective`. -/
private theorem injective_at_model : vcProp_injective →
    ∀ xs ys : List Int, ∀ y : Int, 1 :: xs = y :: ys → y = 1 ∧ xs = ys :=
  fun h => h (List Int) [] (· :: ·) (by
    unfold datatypeLaws_injective
    exact ⟨list_disjoint, list_injective, list_induction⟩)

/-- `Cons 1 xs = Cons y ys → y = 1 ∧ xs = ys` holds by injectivity in both fields. -/
private theorem injective_proved : vcProp_injective := by
  unfold vcProp_injective datatypeLaws_injective
  intro _ _ _ ⟨_, inj, _⟩ xs ys y e
  obtain ⟨h1, h2⟩ := inj _ _ _ _ e
  exact ⟨h1.symm, h2⟩

/-- The bridge of `testerOf`. -/
private theorem testerOf_at_model : vcProp_testerOf → isCons [(0 : Int)] :=
  fun h => h (List Int) [] (· :: ·) isCons (by
    unfold datatypeLaws_testerOf
    exact ⟨list_disjoint, list_injective, list_induction, fun _ => Iff.rfl⟩)

/-- `is-Cons (Cons 0 Nil)` holds by the tester's law, from right to left. -/
private theorem testerOf_proved : vcProp_testerOf := by
  unfold vcProp_testerOf datatypeLaws_testerOf
  intro _ _ _ _ ⟨_, _, _, tester⟩
  exact (tester _).mpr ⟨_, _, rfl⟩

/-- The bridge of `selectors`. -/
private theorem selectors_at_model : vcProp_selectors →
    [(3 : Int)].headD 0 = 3 ∧ [(3 : Int)].tail = [] :=
  fun h => h (List Int) [] (· :: ·) (·.headD 0) List.tail (by
    unfold datatypeLaws_selectors
    exact ⟨list_disjoint, list_injective, list_induction, fun _ _ => rfl, fun _ _ => rfl⟩)

/-- `hd (Cons 3 Nil) = 3 ∧ tl (Cons 3 Nil) = Nil` holds by the selectors' laws. -/
private theorem selectors_proved : vcProp_selectors := by
  unfold vcProp_selectors datatypeLaws_selectors
  intro _ _ _ _ _ ⟨_, _, _, hd, tl⟩
  exact ⟨hd _ _, tl _ _⟩

/-- The bridge of `mergeTerminates`, at `List Int` with the head of `[]` given as 0. -/
private theorem mergeTerminates_at_model : vcProp_mergeTerminates →
    ∀ (l2 l1 : List Int) (listLen : List Int → Int), listLen [] = 0 →
      (∀ a b, listLen (a :: b) = 1 + listLen b) → listLen l1 ≥ 0 → listLen l2 ≥ 0 →
      l1.headD 0 ≤ l2.headD 0 → ¬ isNil l2 → ¬ isNil l1 → 0 ≤ listLen l1.tail + listLen l2 :=
  fun h => h (List Int) [] (· :: ·) isNil (·.headD 0) List.tail (by
    unfold datatypeLaws_mergeTerminates
    exact ⟨list_disjoint, list_injective, list_induction, fun _ => Iff.rfl, fun _ _ => rfl,
      fun _ _ => rfl⟩)

/-- The termination check `merge_terminates_0` holds by induction: `listLen` is never negative. -/
private theorem mergeTerminates_proved : vcProp_mergeTerminates := by
  unfold vcProp_mergeTerminates datatypeLaws_mergeTerminates
  intro _ _ _ _ _ tl ⟨_, _, ind, _, _, _⟩ l2 l1 listLen h0 hc _ _ _ _ _
  have nonneg : ∀ x, 0 ≤ listLen x := ind _ (by omega) (fun a t ih => by rw [hc]; omega)
  have h1 := nonneg (tl l1)
  have h2 := nonneg l2
  omega

/-- A model of `Color`. -/
private inductive Hue where
  | red
  | green
  | blue

/-- The bridge of `greenBlue`, at `Hue`. -/
private theorem greenBlue_at_model : vcProp_greenBlue → Hue.green ≠ Hue.blue :=
  fun h => h Hue .red .green .blue (by
    unfold datatypeLaws_greenBlue
    exact ⟨(nomatch ·), (nomatch ·), (nomatch ·),
      fun P c0 c1 c2 x => Hue.rec (motive := P) c0 c1 c2 x⟩)

/-- `Green ≠ Blue` holds by the disjointness of the last two constructors. -/
private theorem greenBlue_proved : vcProp_greenBlue := by
  unfold vcProp_greenBlue datatypeLaws_greenBlue
  intro _ _ _ _ ⟨_, _, disj, _⟩
  exact disj

/-- The bridge of `nested`, at lists of lists of integers. -/
private theorem nested_at_model : vcProp_nested → ∀ l : List (List Int), isNil l → l = [] :=
  fun h => h (List Int) (List (List Int)) [] (· :: ·) [] (· :: ·) isNil (by
    unfold datatypeLaws_nested
    exact ⟨list_disjoint, list_injective, list_induction, list_disjoint, list_injective,
      list_induction, fun _ => Iff.rfl⟩)

/-- `is-LNil l → l = LNil` holds by the tester's law. -/
private theorem nested_proved : vcProp_nested := by
  unfold vcProp_nested datatypeLaws_nested
  intro _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, tester⟩ l h
  exact (tester l).mp h

mutual
/-- A model of `RoseTree`. -/
private inductive Tree where
  | leaf (v : Int)
  | node (c : Forest)
/-- A model of `RoseList`. -/
private inductive Forest where
  | nil
  | cons (h : Tree) (t : Forest)
end

/-- The laws of the mutual block at `Tree` and `Forest`, in the order of the file's laws. -/
private theorem rose_laws :
    (∀ (x0 : Int) (y0 : Forest), Tree.leaf x0 ≠ Tree.node y0) ∧
    (∀ (x0 y0 : Int), Tree.leaf x0 = Tree.leaf y0 → x0 = y0) ∧
    (∀ (x0 y0 : Forest), Tree.node x0 = Tree.node y0 → x0 = y0) ∧
    (∀ (y0 : Tree) (y1 : Forest), Forest.nil ≠ Forest.cons y0 y1) ∧
    (∀ (x0 : Tree) (x1 : Forest) (y0 : Tree) (y1 : Forest),
      Forest.cons x0 x1 = Forest.cons y0 y1 → x0 = y0 ∧ x1 = y1) ∧
    (∀ (P : Tree → Prop) (Q : Forest → Prop), (∀ x0, P (Tree.leaf x0)) →
      (∀ x0, Q x0 → P (Tree.node x0)) → Q Forest.nil →
      (∀ x0 x1, P x0 → Q x1 → Q (Forest.cons x0 x1)) → (∀ x, P x) ∧ (∀ x, Q x)) :=
  ⟨fun _ _ h => (nomatch h), fun _ _ h => Tree.leaf.inj h, fun _ _ h => Tree.node.inj h,
   fun _ _ h => (nomatch h), fun _ _ _ _ h => Forest.cons.inj h,
   fun P Q c0 c1 c2 c3 => ⟨fun x => Tree.rec (motive_1 := P) (motive_2 := Q) c0 c1 c2 c3 x,
     fun x => Forest.rec (motive_1 := P) (motive_2 := Q) c0 c1 c2 c3 x⟩⟩

/-- The bridge of `roseSize`, at `Tree` and `Forest`. -/
private theorem roseSize_at_model : vcProp_roseSize →
    ∀ (sizeT : Tree → Int) (sizeL : Forest → Int), (∀ v, sizeT (.leaf v) = 1) →
      (∀ c, sizeT (.node c) = 1 + sizeL c) → sizeL .nil = 0 →
      (∀ h t, sizeL (.cons h t) = sizeT h + sizeL t) → ∀ x, sizeT x ≥ 1 :=
  fun h => h Tree Forest Tree.leaf Tree.node Forest.nil Forest.cons (by
    unfold datatypeLaws_roseSize
    exact rose_laws)

/-- `sizeT x ≥ 1` holds by induction over the mutual block. -/
private theorem roseSize_proved : vcProp_roseSize := by
  unfold vcProp_roseSize datatypeLaws_roseSize
  intro _ _ _ _ _ _ ⟨_, _, _, _, _, ind⟩ sizeT sizeL hl hn h0 hc
  refine (ind (fun x => sizeT x ≥ 1) (fun x => sizeL x ≥ 0) (fun v => ?_) (fun c ih => ?_)
    (by omega) (fun a t iha iht => ?_)).1
  · rw [hl]; omega
  · rw [hn]; omega
  · rw [hc]; omega

/-- The bridge of `myListHead`, at `List`, with the head of `[]` given as 0. -/
private theorem myListHead_at_model : vcProp_myListHead →
    ∀ zs : List Int, isCons zs → zs.headD 0 = 1 :=
  fun h => h List (fun {_} => []) (fun {_} => (· :: ·)) (fun {_} => isCons) (·.headD 0) (by
    unfold datatypeLaws_myListHead
    exact ⟨list_disjoint, list_injective, list_induction, fun _ => Iff.rfl, fun _ _ => rfl⟩)

/-- The bridge of `myListSort`, at `List` and the declared sort at `Bool`. -/
private theorem myListSort_at_model : vcProp_myListSort →
    ∀ (ss : List Bool) (e : Bool), (e :: ss).headD false = e :=
  fun h => @h Bool ⟨false⟩ List (fun {_} => []) (fun {_} => (· :: ·)) (·.headD false) (by
    unfold datatypeLaws_myListSort
    exact ⟨list_disjoint, list_injective, list_induction, fun _ _ => rfl⟩)

/-- `hd (Cons e ss) = e` holds by the law of the selector at the declared sort. -/
private theorem myListSort_proved : vcProp_myListSort := by
  unfold vcProp_myListSort datatypeLaws_myListSort
  intro _ _ _ _ _ _ ⟨_, _, _, hd⟩ ss e
  exact hd _ _

/-- The bridge of `arrayField`, at Strata's function arrays (`SmtArray`) and pairs of an array and
an integer. -/
private theorem arrayField_at_model : vcProp_arrayField →
    ∀ t : SmtArray Int Int × Int, t.1.select t.2 = t.1.select t.2 :=
  fun h => @h SmtArray (fun a i => a.select i)
    (fun a i v => @SmtArray.store _ _ (Classical.typeDecidableEq _) a i v)
    (fun a i v => @SmtArray.select_store_self _ _ (Classical.typeDecidableEq _) a i v)
    (fun a i j v hji => @SmtArray.select_store_of_ne _ _ (Classical.typeDecidableEq _) a i j v hji)
    (fun a b hab => SmtArray.ext a b hab)
    (fun _ _ _ hβ => hβ.elim fun b => ⟨SmtArray.const b⟩)
    (SmtArray Int Int × Int) Prod.mk Prod.fst Prod.snd (by
      unfold datatypeLaws_arrayField
      exact ⟨fun _ _ _ _ h => Prod.mk.inj h, fun P h x => h x.1 x.2, fun _ _ => rfl,
        fun _ _ => rfl⟩)

/-- The bridge of `pairSnd`, at `Prod`, its selector `Prod.snd` at the instance `Int × Prop`. -/
private theorem pairSnd_at_model : vcProp_pairSnd → ∀ p : Int × Prop, p.2 = True :=
  fun h => h Prod (fun {_ _} x y => (x, y)) Prod.snd (by
    unfold datatypeLaws_pairSnd
    exact ⟨fun _ _ _ _ h => Prod.mk.inj h, fun _ h x => h x.1 x.2, fun _ _ => rfl⟩)

/-- `snd p = true` is refuted at `p = MkPair 0 false`. -/
private theorem pairSnd_refuted : ¬ vcProp_pairSnd := fun h =>
  cast (pairSnd_at_model h (0, False)).symm trivial

/-- The bridge of `f1set`, at `Flags := Option (Prop × Int)` (`NoFlag` is `none`), with its tester
and its selector `f1`, which gives `False` on `none`. -/
private theorem f1set_at_model : vcProp_f1set →
    ∀ fl : Option (Prop × Int), (∃ a b, fl = some (a, b)) → (fl.map (·.1)).getD False :=
  fun h => h (Option (Prop × Int)) none (fun a b => some (a, b)) (fun v => ∃ a b, v = some (a, b))
    (fun v => (v.map (·.1)).getD False) (by
    unfold datatypeLaws_f1set
    exact ⟨fun _ _ h => (nomatch h), fun _ _ _ _ h => Prod.mk.inj (Option.some.inj h),
      fun P h0 h1 x => Option.rec (motive := P) h0 (fun p => h1 p.1 p.2) x,
      fun _ => Iff.rfl, fun _ _ => rfl⟩)

/-- `is-Flag fl → f1 fl` is refuted at `fl = Flag false 0`. -/
private theorem f1set_refuted : ¬ vcProp_f1set := fun h =>
  f1set_at_model h (some (False, 0)) ⟨False, 0, rfl⟩
