/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.SMT.Lean.Query
meta import all StrataTest.Util.LeanExport
meta import Lean
meta import Strata.DL.Imperative.SMTUtils
import all Strata.Languages.SMT.DenoteTyped

meta section

open Lean Strata SMT LeanExport Elab Command Core.LeanExport.Tests

private def intConst (name : String) : UF :=
  { id := name, args := [], out := .int }

-- These fixtures exercise preparation through the same API as the export.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let x := intConst "x"
  let q ← prepare {} [] (equality (call x) (call x))
    [] [{ name := "x", ty := .int }]
  unless q.context.ufs.size == 1 do throwError "missing declared symbol"
  let expected ← Lean.Elab.Term.elabTerm (← `(∀ x : Int, x = x)) none
  unless ← Meta.isDefEq q.validity expected do
    throwError "the declared variable was not closed over as `∀ x : Int, x = x`"
  Meta.check q.validity

#eval show CommandElabM Unit from runTermElabM fun _ => do
  let x := intConst "x"
  let y := intConst "y"
  let z := intConst "z"
  let q ← prepare
    { ufs := .ofArray #[x, y] } [] (equality (call z) (call x))
    [{ name := "y", ty := .int, body := call x },
     { name := "z", ty := .int, body := call y }] []
  unless q.context.ufs.size == 1 && q.context.ifs.size == 2 do
    throwError "ordered definitions or shadowing lost"
  Meta.check q.validity

#eval show CommandElabM Unit from runTermElabM fun _ => do
  let x := intConst "x"
  let axm := equality (call x) (.int 3)
  let q ← prepare
    { ufs := .ofArray #[x], axms := .ofArray #[axm] } [] (.bool true) [] []
  unless q.context.axms.toArray == #[axm] && q.context.ufs.size == 1 do
    throwError "an axiom or its symbol was dropped"
  let expected ← Lean.Elab.Term.elabTerm (← `(∀ x : Int, x = 3 → True)) none
  unless ← Meta.isDefEq q.validity expected do
    throwError "context axiom missing from the translated proposition"

#eval show CommandElabM Unit from runTermElabM fun _ => do
  let x := intConst "x"
  let q ← prepare { ufs := .ofArray #[x] }
    [.app .le [.int 0, call x] .bool]
    (.app .lt [.int 0, call x] .bool) [] []
  let expected ← Lean.Elab.Term.elabTerm (← `(∀ x : Int, 0 ≤ x → 0 < x)) none
  unless ← Meta.isDefEq q.validity expected do
    throwError "assumption-to-goal translation changed"

-- Division and modulo by a literal zero are not folded: SMT-LIB leaves their value open.
#guard Factory.intDiv (.int 7) (.int 0) == .app .div [.int 7, .int 0] .int
#guard Factory.intMod (.int 7) (.int 0) == .app .mod [.int 7, .int 0] .int
#guard Factory.intDiv (.int 7) (.int 2) == .int 3
#guard Factory.intMod (.int 7) (.int 2) == .int 1

-- Preparation leaves a division or modulo by zero as it is; the translator gives it its meaning:
-- the proposition quantifies over `divByZero` and `modByZero` and reads `x div y` as
-- `if y = 0 then divByZero x else x / y`. The claim `7 div 0 = 0` is then not provable, as it
-- is not valid for the solver.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let d : SMT.Term := .app .div [.int 7, .int 0] .int
  let q ← prepare {} [] (equality d (.int 0)) [] []
  unless q.goal == equality d (.int 0) do
    throwError "preparation changed a division by zero: {repr q.goal}"
  unless q.context.ufs.size == 0 && q.context.ifs.size == 0 do
    throwError "preparation declared or defined a symbol for a division"
  let expected ← Lean.Elab.Term.elabTerm (← `(∀ divByZero _modByZero : Int → Int,
    (if (0 : Int) = 0 then divByZero 7 else 7 / 0) = 0)) none
  unless ← Meta.isDefEq q.validity expected do
    throwError "a division by zero is not read with `divByZero`: {q.validity}"
  let m : SMT.Term := .app .mod [.int 7, .int 0] .int
  let q ← prepare {} [] (equality m (.int 0)) [] []
  unless q.goal == equality m (.int 0) do
    throwError "preparation changed a modulo by zero: {repr q.goal}"
  unless q.context.ufs.size == 0 && q.context.ifs.size == 0 do
    throwError "preparation declared or defined a symbol for a modulo"
  let expected ← Lean.Elab.Term.elabTerm (← `(∀ _divByZero modByZero : Int → Int,
    (if (0 : Int) = 0 then modByZero 7 else 7 % 0) = 0)) none
  unless ← Meta.isDefEq q.validity expected do
    throwError "a modulo by zero is not read with `modByZero`: {q.validity}"

#eval show CommandElabM Unit from runTermElabM fun _ => do
  -- A query without division or modulo is translated without `divByZero` and `modByZero`.
  let x := intConst "x"
  let q ← prepare { ufs := .ofArray #[x] } []
    (equality (.app .add [call x, .int 1] .int) (.app .add [.int 1, call x] .int)) [] []
  unless q.context.ufs.size == 1 && q.context.ifs.size == 0 do
    throwError "preparation added a symbol to a query without division or modulo"
  let expected ← Lean.Elab.Term.elabTerm (← `(∀ x : Int, x + 1 = 1 + x)) none
  unless ← Meta.isDefEq q.validity expected do
    throwError "a query without division or modulo binds more than its symbol: {q.validity}"

#eval show CommandElabM Unit from runTermElabM fun _ => do
  -- Nested divisions and modulos in the goal, a modulo in an axiom and a division in the body of
  -- a definition of the obligation are left as they are, and preparation declares nothing else.
  let x := intConst "x"
  let y := intConst "y"
  let d := intConst "d"
  let nested := .app .mod [.app .div [.app .div [call x, call y] .int, call y] .int, call x] .int
  let axm := equality (.app .mod [call y, call x] .int) (.int 0)
  let dBody := .app .div [call x, call y] .int
  let q ← prepare
    { ufs := .ofArray #[x, y], axms := .ofArray #[axm] } [] (equality nested (call d))
    [{ name := "d", ty := .int, body := dBody }] []
  unless q.goal == equality nested (call d) do
    throwError "nested divisions and modulos were changed: {repr q.goal}"
  unless q.context.axms.toArray == #[axm] do
    throwError "the modulo in an axiom was changed: {repr q.context.axms.toArray}"
  unless q.context.ifs.toArray == #[{ id := "d", args := [], out := .int, body := dBody }] do
    throwError "the division in a definition was changed: {repr q.context.ifs.toArray}"
  unless q.context.ufs.toArray == #[x, y] do
    throwError "preparation declared other symbols: {repr q.context.ufs.toArray}"
  Meta.check q.validity

#eval show CommandElabM Unit from runTermElabM fun _ => do
  -- Preparation adds no names of its own and renames nothing: a query with a division and a
  -- modulo whose symbols, definitions, declarations and binders have names such as `_smt_div_0`
  -- is prepared as it is.
  let taken := ["_smt_div_0", "_smt_mod_0", "_smt_x_0", "_smt_y_0", "_smt_div0_0", "_smt_mod0_0"]
  let used := taken.map intConst
  let sum := used.foldl (fun t v => .app .add [t, call v] .int) (.int 0)
  let goal := equality (.app .mod [.app .div [sum, call used[0]!] .int, call used[1]!] .int)
    (.int 0)
  let q ← prepare { ufs := .ofArray used.toArray } [] goal [] []
  unless q.goal == goal && q.context.ifs.size == 0 do
    throwError "a query with names like `_smt_div_0` was changed: {repr q.goal}"
  unless q.context.ufs.toArray == used.toArray do
    throwError "the query's own symbols were renamed: {repr q.context.ufs.toArray}"
  Meta.check q.validity
  -- The same names for definitions and for managed declarations.
  let x := intConst "x"
  let named (name : String) := call (intConst name)
  let goal := equality
    (.app .mod [.app .div [call x, named "_smt_div_0"] .int, named "_smt_y_0"] .int)
    (.app .add [named "_smt_mod_0", named "_smt_mod0_0"] .int)
  let q ← prepare
    { ufs := .ofArray #[x, intConst "_smt_x_0", intConst "_smt_div0_0"] } [] goal
    [{ name := "_smt_div_0", ty := .int,
       body := .app .div [named "_smt_x_0", named "_smt_div0_0"] .int },
     { name := "_smt_mod0_0", ty := .int, body := .int 1 }]
    [{ name := "_smt_y_0", ty := .int }, { name := "_smt_mod_0", ty := .int }]
  unless q.goal == goal do
    throwError "a query with definitions like `_smt_div_0` was changed: {repr q.goal}"
  unless q.context.ufs.toArray.map (·.id) ==
      #["x", "_smt_x_0", "_smt_div0_0", "_smt_y_0", "_smt_mod_0"] do
    throwError "declared symbols were renamed: {repr q.context.ufs.toArray}"
  unless q.context.ifs.toArray.map (·.id) == #["_smt_div_0", "_smt_mod0_0"] do
    throwError "definitions were renamed: {repr q.context.ifs.toArray}"
  Meta.check q.validity
  -- The same names for a quantified variable and a definition parameter.
  let v : TermVar := ⟨"_smt_div_0", .int⟩
  let p : TermVar := ⟨"_smt_x_0", .int⟩
  let g : SMT.IF := { id := "g", args := [p], out := .int, body := .app .mod [.var p, .int 2] .int }
  let goal := .quant .all [v] [] (equality (.app .div [.var v, call x] .int)
    (.app (.uf g.toUF) [.app .mod [call x, .int 2] .int] .int))
  let q ← prepare { ufs := .ofArray #[x], ifs := .ofArray #[g] } [] goal [] []
  unless q.goal == goal && q.context.ifs.toArray == #[g] do
    throwError "a query binding names like `_smt_div_0` was changed: {repr q.goal}"
  Meta.check q.validity

#eval show CommandElabM Unit from runTermElabM fun _ => do
  let q ← prepare {} []
    (equality (.app .bvudiv [.bitvec (7 : BitVec 8), .bitvec (0 : BitVec 8)]
      (.bitvec 8)) (.bitvec (255 : BitVec 8))) [] []
  let proof ← Meta.mkDecideProof q.validity
  Meta.check proof

/-- Run `action` and require that it fails with a message that contains `expected`. -/
private def rejects (expected : String) (action : MetaM PreparedQuery) : MetaM Unit := do
  let rejected ← try
      let _ ← action
      pure false
    catch e =>
      let message ← e.toMessageData.toString
      unless (message.splitOn expected).length > 1 do
        throwError "Expected rejection containing '{expected}', got:\n{message}"
      pure true
  unless rejected do throwError "Query unexpectedly accepted: {expected}"

/-- Prove `prop` by `intros; rfl` and require a complete proof: the tactic runs at once (it is not
postponed), and the proof has no open goal and no `sorry` and type-checks. -/
private def provesByIntrosRfl (prop : Expr) : Elab.Term.TermElabM Unit :=
  Elab.Term.withoutErrToSorry do
    let proof ← Elab.Term.elabTermEnsuringType (← `(by intros; rfl)) prop
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let proof ← instantiateMVars proof
    if proof.hasMVar || proof.hasSorry then
      throwError "the proof of {prop} by `intros; rfl` is not complete"
    Meta.check proof

/-- The proposition that `stx` elaborates to, with no metavariable left. -/
private def elabProp (stx : TSyntax `term) : Elab.Term.TermElabM Expr := do
  let e ← Elab.Term.elabTerm stx (some (mkSort .zero))
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

-- The helper refuses a false proposition, so the cases that use it check what they prove.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let wrong ← Elab.Term.elabTerm (← `(∀ x : Nat, x = x + 1)) none
  let refused ← try provesByIntrosRfl wrong; pure false catch _ => pure true
  unless refused do throwError "a false proposition was proved by `intros; rfl`"

-- `sameUpToBinderNames` tells an instance binder from an explicit one, which `==` does not, and
-- does not look at the names of binders.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let instanceBinder ← elabProp (← `(∀ (U : Type) [inst : Nonempty U], True))
  let explicit ← elabProp (← `(∀ (U : Type) (inst : Nonempty U), True))
  let renamed ← elabProp (← `(∀ (V : Type) [h : Nonempty V], True))
  unless instanceBinder == explicit && !sameUpToBinderNames instanceBinder explicit do
    throwError "an instance binder was taken for an explicit one"
  unless sameUpToBinderNames instanceBinder renamed do
    throwError "two propositions that differ in binder names only were told apart"

-- A name both declared and defined is refused, since the solver's encoders do not send the
-- definition then (or reject the query); a context symbol that the obligation defines, as a
-- common subexpression is, is stated with its definition, as the encoders send it.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let x := intConst "x"
  let five : SMT.IF := { id := "x", args := [], out := .int, body := .int 5 }
  rejects "has the name of a definition in the context" (prepare { ifs := .ofArray #[five] } []
    (equality (call x) (.int 5)) [] [{ name := "x", ty := .int }])
  rejects "has the name of a declaration" (prepare {} [] (equality (call x) (.int 5))
    [{ name := "x", ty := .int, body := .int 5 }] [{ name := "x", ty := .int }])
  let q ← prepare { ufs := .ofArray #[x] } [] (equality (call x) (.int 5))
    [{ name := "x", ty := .int, body := .int 5 }] []
  unless q.context.ufs.size == 0 && q.context.ifs.size == 1 do
    throwError "a defined context symbol is not stated by its definition"
  let expected ← Lean.Elab.Term.elabTerm (← `(have x : Int := 5; x = 5)) none
  unless ← Meta.isDefEq q.validity expected do
    throwError "a defined context symbol is not stated by its definition"

#eval show CommandElabM Unit from runTermElabM fun _ => do
  let f := intConst "f"
  let v : TermVar := ⟨"f", .int⟩
  let ambiguous := .quant .exist [v] []
    (.app .not [equality (call f) (.var v)] .bool)
  -- SMT reads both occurrences as the bound f. Translating the UF as an
  -- independent global instead would turn this false goal into a valid one.
  for (assumptions, goal, axioms) in
      [([], ambiguous, []), ([ambiguous], .bool true, []),
       ([], .bool true, [ambiguous])] do
    rejects "shadowed by an SMT binder" (prepare
      { ufs := .ofArray #[f], axms := .ofArray axioms.toArray }
      assumptions goal [] [])
  let defined : SMT.IF := {
    id := "g", args := [v], out := .int, body := call f }
  rejects "shadowed by an SMT binder" (prepare
    { ufs := .ofArray #[f], ifs := .ofArray #[defined] } []
    (equality (.app (.uf defined.toUF) [.int 0] .int) (.int 0)) [] [])
  let inner : TermVar := ⟨"f", .bool⟩
  rejects "nearest SMT binder" (prepare {} []
    (.quant .all [v] [] (.quant .all [inner] []
      (equality (.var v) (.var v)))) [] [])
  let q ← prepare {} []
    (.quant .all [v] [] (.quant .all [inner] []
      (equality (.var inner) (.var inner)))) [] []
  provesByIntrosRfl q.validity

#eval show CommandElabM Unit from runTermElabM fun _ => do
  let v : TermVar := ⟨"true", .bool⟩
  rejects "shadowed by an SMT binder" (prepare {} []
    (.quant .exist [v] []
      (.app .not [equality (.bool true) (.var v)] .bool)) [] [])
  -- A declared function with the name of a constant: no binder, and the diagnostic says so.
  let f : UF := { id := "true", args := [], out := .bool }
  rejects "Symbol 'true' is also the name of a function the query declares or defines" (prepare
    { ufs := .ofArray #[f] } [] (equality (call f) (.bool true)) [] [])
  let v : TermVar := ⟨"none", .option .int⟩
  rejects "shadowed by an SMT binder" (prepare {} []
    (.quant .exist [v] [] (equality (.none .int) (.var v))) [] [])
  let v : TermVar := ⟨"not", .bool⟩
  rejects "shadowed by an SMT binder" (prepare {} []
    (.quant .exist [v] [] (.app .not [.var v] .bool)) [] [])
  -- Escaping keeps this variable distinct from the actual addition operator.
  let v : TermVar := ⟨"+", .int⟩
  let sum := .app .add [.var v, .int 1] .int
  let q ← prepare {} []
    (.quant .all [v] [] (equality sum sum)) [] []
  provesByIntrosRfl q.validity

#eval show CommandElabM Unit from runTermElabM fun _ => do
  rejects "Conflicting managed" (prepare
    { ufs := .ofArray #[intConst "x"] } [] (.bool true)
    [] [{ name := "x", ty := .bool }])
  rejects "Duplicate definition" (prepare {} [] (.bool true)
    [{ name := "x", ty := .int, body := .int 0 },
     { name := "x", ty := .int, body := .int 1 }] [])
  -- A function the context does not list is declared on first use, as the solver's encoder
  -- declares it; a second signature for a listed name is still refused.
  let q ← prepare {} []
    (equality (call (intConst "missing")) (.int 0)) [] []
  unless q.context.ufs.toArray.any (·.id == "missing") do
    throwError "a function applied without a declaration was not declared on first use"
  rejects "Missing function" (prepare
    { ufs := .ofArray #[intConst "f"] } []
    (equality (call { id := "f", args := [], out := .bool }) (.bool true)) [] [])
  let recursive : SMT.IF := {
    id := "f", args := [], out := .int
    body := .int 0, isRec := true }
  rejects "Recursive define-fun" (prepare
    { ifs := .ofArray #[recursive] } [] (equality (call recursive.toUF) (.int 0)) [] [])

#eval show CommandElabM Unit from runTermElabM fun _ => do
  -- Sort aliases stay in the query for the translator's own `define-sort` handling;
  -- preparation resolves them only to check the sort. A name defined once with the alias and
  -- once with the sort it stands for has two signatures, which the assembly refuses rather than
  -- guesses about.
  let alias : TermType := .constr "Alias" []
  let first : SMT.IF := { id := "f", args := [], out := alias, body := .int 0 }
  let second : SMT.IF := { id := "f", args := [], out := .int, body := .int 1 }
  let ctx : Core.SMT.Context := {
    tySubst := [("Alias", .int)], ifs := .ofArray #[first, second] }
  unless ctx.ifs.size == 2 do throwError "collision fixture lost a definition"
  rejects "Conflicting signature" (prepare ctx []
    (equality (call second.toUF) (.int 1)) [] [])
  let q ← prepare { ctx with ifs := .ofArray #[first] } []
    (equality (call first.toUF) (call first.toUF)) [] []
  unless q.context.ifs.size == 1 && q.context.ifs.toArray[0]!.out == alias do
    throwError "the alias was resolved away instead of being left to the translator"
  provesByIntrosRfl q.validity

-- Arrays are translated for every implementation of the laws of `ArraysEx` with the instance of
-- `Translate.arrayTheoryBinders`: a query that reaches `Array Int Int`,
-- through a declared symbol, a quantified variable or a sort alias, binds the array theory in
-- front of its proposition, which `intros; rfl` proves, and the kernel checks its bridge to
-- `SmtArray` (`checkBridge`). A datatype the context does not have, and the solver's Option, are
-- not translated: a query that reaches one is refused with a diagnostic, one that only declares
-- them is not. A
-- declared sort is translated: a query that reaches `U` binds it as a type, followed by an instance
-- binder that it is not empty.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let arrayTy : TermType := .constr "Array" [.int, .int]
  let a : UF := { id := "a", args := [], out := arrayTy }
  let index : TermVar := { id := "i", ty := .int }
  let select := .app .select [call a, .var index] .int
  let reflexive (ty : TermType) : SMT.Term :=
    let v : TermVar := { id := "a", ty }
    .quant .all [v] [] (equality (.var v) (.var v))
  for (name, q) in [
      ("declaredArray", ← prepare { ufs := .ofArray #[a] } []
        (.quant .all [index] [] (equality select select)) [] []),
      ("quantifiedArray", ← prepare {} [] (reflexive arrayTy) [] []),
      ("aliasOfArray", ← prepare { tySubst := [("Alias", arrayTy)] } []
        (reflexive (.constr "Alias" [])) [] [])] do
    unless _root_.Translate.bindsArrayTheory q.validity do
      throwError "{name}: the proposition does not bind the array theory: {q.validity}"
    provesByIntrosRfl q.validity
    checkBridge name q
  let color : TermType := .constr "Color" []
  let red := .app (.datatype_op .constructor "red") [] color
  rejects "unsupported sort" (prepare {} [] (equality red red) [] [])
  -- A datatype the context has, at another number of arguments than its type parameters, is
  -- refused too.
  let colorType : Lambda.LDatatype Unit :=
    { name := "Color", typeArgs := [], constrs := [{ name := ⟨"red", ()⟩, args := [] }],
      constrs_ne := rfl }
  let redAt := .app (.datatype_op .constructor "red") [] (.constr "Color" [.int])
  rejects "unsupported sort" (prepare (datatypeContext #[[colorType]]) []
    (equality redAt redAt) [] [])
  rejects "unsupported sort" (prepare {} []
    (equality (.none .int) (.none .int)) [] [])
  let u : UF := { id := "u", args := [], out := .constr "U" [] }
  let q ← prepare
    { sorts := .ofArray #[{ name := "U", arity := 0 }], ufs := .ofArray #[u] } []
    (equality (call u) (call u)) [] []
  unless q.context.sorts.toArray == #[{ name := "U", arity := 0 }] do
    throwError "the declared sort the query reaches is not kept: {repr q.context.sorts.toArray}"
  let expected ← elabProp (← `(∀ (U : Type) [inst : Nonempty U] (u : U), u = u))
  unless sameUpToBinderNames q.validity expected do
    throwError "a declared sort is not bound as a type with its instance: {q.validity}"
  let q ← prepare
    { sorts := .ofArray #[{ name := "U", arity := 0 }], ufs := .ofArray #[a, u] } []
    (.bool true) [] []
  unless q.context.ufs.size == 0 && q.context.sorts.size == 0 do
    throwError "unreached declarations were retained"
  unless q.validity.isConstOf ``True do
    throwError "an unreached sort declaration changed the proposition: {q.validity}"

#eval show CommandElabM Unit from runTermElabM fun _ => do
  let bad : UF := { id := "real", args := [], out := .real }
  rejects "unsupported sort" (prepare
    { ufs := .ofArray #[bad] } [] (equality (call bad) (call bad)) [] [])
  rejects "unsupported sort" (prepare
    { ufs := .ofArray #[bad], axms := .ofArray #[equality (call bad) (call bad)] }
    [] (.bool true) [] [])
  let q ← prepare
    { ufs := .ofArray #[bad] } [] (.bool true) [] []
  unless q.context.ufs.size == 0 do throwError "unused unsupported declaration retained"
  let regex : UF := { id := "regex", args := [], out := .regex }
  rejects "regex" (prepare
    { ufs := .ofArray #[regex] } [] (equality (call regex) (call regex)) [] [])
  -- Strings are refused wherever they occur: the solver's strings are not Lean's. That covers
  -- an operation on literals, a literal compared with a literal, a declared string symbol and a
  -- quantified string variable.
  rejects "unsupported sort 'String'" (prepare {} []
    (.app .str_contains [Term.string! "hello", Term.string! "e"] .bool) [] [])
  rejects "unsupported sort 'String'"
    (prepare {} [] (equality (Term.string! "a") (Term.string! "a")) [] [])
  let str : UF := { id := "s", args := [], out := .string }
  rejects "unsupported sort 'String'" (prepare
    { ufs := .ofArray #[str] } [] (equality (call str) (call str)) [] [])
  let sv : TermVar := ⟨"t", .string⟩
  rejects "unsupported sort 'String'" (prepare {} []
    (.quant .all [sv] [] (equality (.var sv) (.var sv))) [] [])
  -- The diagnostic of an unsupported sort is one line, also when the sort is printed on several.
  let long : TermType := .constr "Pair"
    [.constr "Array" [.int, .constr "Array" [.int, .int]], .constr "Array" [.int, .int]]
  unless (reprStr long).contains '\n' do
    throwError "the sort of the case is printed on one line: {reprStr long}"
  let pair : UF := { id := "a", args := [], out := long }
  try
    let _ ← prepare { ufs := .ofArray #[pair] } [] (equality (call pair) (call pair)) [] []
    throwError "a query over an undeclared sort was accepted"
  catch e =>
    let message ← e.toMessageData.toString
    unless (message.splitOn "unsupported sort").length > 1 && !message.contains '\n' do
      throwError "the unsupported-sort diagnostic is not one line: {message}"

-- `bindsArrayTheory` tells binder kinds apart: the array theory's binders with the first type
-- argument of `select` explicit, as `==` would take them, are not the array theory; the binders
-- as they are are.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let explicitFirst : Expr → Expr
    | .forallE n t b _ => .forallE n t b .default
    | t => t
  let close (binders : Array (Name × Expr × BinderInfo)) : Expr :=
    binders.foldr (fun (n, t, bi) b => .forallE n t b bi) (mkConst ``True)
  let binders := _root_.Translate.arrayTheoryBinders
  let changed := binders.modify 1 fun (n, t, bi) => (n, explicitFirst t, bi)
  unless _root_.Translate.bindsArrayTheory (close binders) do
    throwError "the array theory's binders are not taken for it"
  unless (close changed) == (close binders) do
    throwError "the changed binders differ in more than a binder kind"
  if _root_.Translate.bindsArrayTheory (close changed) then
    throwError "binders with an explicit type argument of `select` are taken for the array theory"

-- `prepareTerms` admits the array query of `arrayContext_wf` (QueryCorrectTests), so that the
-- hypothesis `prepareTerms … = .ok p` of `prepareTerms_sound` holds for it: a constant
-- `a : Array Int Int`, a function `first` over arrays, a definition `get0 b = select b 0`, an axiom
-- with `store` under a quantifier, and the goal `select (store a k 5) k = 5 ∧ get0 a = select a 0`.
-- The prepared query keeps all of them, and its proposition binds the array theory and bridges to
-- `SmtArray`. `completeContext` gives the context back with the same declarations, definitions,
-- axioms and sorts, as the pin of `prepareTerms_sound` there takes as its hypothesis.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let arrayTy : TermType := .constr "Array" [.int, .int]
  let a : UF := { id := "a", args := [], out := arrayTy }
  let k := intConst "k"
  let first : UF := { id := "first", args := [arrayTy], out := .int }
  let b : TermVar := { id := "b", ty := arrayTy }
  let select (x i : SMT.Term) : SMT.Term := .app .select [x, i] .int
  let store (x i v : SMT.Term) : SMT.Term := .app .store [x, i, v] arrayTy
  let get0 : SMT.IF := { id := "get0", args := [b], out := .int, body := select (.var b) (.int 0) }
  let axm := .quant .all [b] []
    (equality (.app (.uf first) [.var b] .int) (select (store (.var b) (.int 0) (.int 1)) (.int 0)))
  let goal := .app .and [equality (select (store (call a) (call k) (.int 5)) (call k)) (.int 5),
    equality (.app (.uf get0.toUF) [call a] .int) (select (call a) (.int 0))] .bool
  let context : Core.SMT.Context :=
    { ufs := .ofArray #[a, k, first], ifs := .ofArray #[get0], axms := .ofArray #[axm] }
  match prepareTerms context [] goal [] [] with
  | .error e => throwError "the array query of `arrayContext_wf` was refused: {e}"
  | .ok p =>
    unless p.context.ufs.toArray == #[a, k, first] && p.context.ifs.toArray == #[get0] &&
        p.context.axms.toArray == #[axm] && p.goal == goal do
      throwError "preparation changed the array query: {repr p.context.ufs.toArray}"
  match completeContext context [] [] with
  | .error e => throwError "the assembly of the array query failed: {e}"
  | .ok c =>
    unless c.ufs.toArray == context.ufs.toArray && c.ifs.toArray == context.ifs.toArray &&
        c.axms.toArray == context.axms.toArray && c.sorts.toArray == context.sorts.toArray &&
        c.tySubst == context.tySubst do
      throwError "the assembly changed the array context: {repr c.ufs.toArray}"
  let q ← prepare context [] goal [] []
  unless _root_.Translate.bindsArrayTheory q.validity do
    throwError "the proposition of the array query does not bind the array theory"
  checkBridge "arrayContext" q

-- A binder shaped like a name the solver's encoder generates (`<name>@<n>`, `f.<n>`) is refused:
-- in the solver's text it could capture the renamed symbol, here it would not. Other names with
-- `@` or `.` are accepted.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let renamed : TermVar := ⟨"abs@1", .int⟩
  let abs := intConst "abs"
  rejects "has the shape of a name the solver's encoder generates" (prepare
    { ufs := .ofArray #[abs] } []
    (.quant .exist [renamed] [] (.app .not [equality (.var renamed) (call abs)] .bool)) [] [])
  let generated : TermVar := ⟨"f.0", .int⟩
  rejects "has the shape of a name the solver's encoder generates" (prepare {} []
    (.quant .all [generated] [] (equality (.var generated) (.var generated))) [] [])
  let plain : TermVar := ⟨"x.y@z", .int⟩
  let q ← prepare {} [] (.quant .all [plain] [] (equality (.var plain) (.var plain))) [] []
  Meta.check q.validity

-- The node bound counts binders: Lean cannot represent a variable that crosses 2^20 binders, so
-- a quantifier over more variables than `maxPreparedNodes` is refused before any pass walks it,
-- and so is a query that declares more symbols than that.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let v : TermVar := ⟨"v", .int⟩
  let wide : SMT.Term :=
    .quant .all (List.replicate (maxPreparedNodes + 1) v) [] (.app .le [.var v, .var v] .bool)
  unless (withinPreparedNodes {} [] wide [] []).toBool == false do
    throwError "a quantifier over more variables than the bound was not refused"
  rejects "too large to export" (prepare {} [] wide [] [])
  let many := (List.range (maxPreparedNodes + 1)).map fun i => intConst s!"c{i}"
  let declared : Core.SMT.Context := { ufs := .ofArrayUnchecked many.toArray }
  unless (withinPreparedNodes declared [] (.bool true) [] []).toBool == false do
    throwError "a query declaring more symbols than the bound was not refused"

-- A query with an array sort counts the 40 binders of the array theory too (the 7 binders and
-- the 33 binders inside their types). A query of `maxPreparedNodes` nodes otherwise is refused
-- when a quantified variable has an array sort, and is not when it has none. With an array sort,
-- a query of `maxPreparedNodes - 40` nodes otherwise is accepted and one of
-- `maxPreparedNodes - 39` refused.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let arrayTy : TermType := .constr "Array" [.int, .int]
  let goal (ty : TermType) : SMT.Term :=
    let v : TermVar := ⟨"a", ty⟩
    .quant .all [v] [] (equality (.var v) (.var v))
  let some (size, _) := normalizedNodes maxPreparedNodes (goal .int)
    | throwError "the goal is counted as too large"
  -- A declared sort of `n` arguments counts `n + 2` nodes: `withNodes n` has `n` nodes with the
  -- goal.
  let withNodes (n : Nat) : Core.SMT.Context :=
    { sorts := .ofArray #[{ name := "S", arity := n - size - 2 }] }
  let accepts (ctx : Core.SMT.Context) (ty : TermType) : Bool :=
    (withinPreparedNodes ctx [] (goal ty) [] []).toBool
  unless accepts (withNodes maxPreparedNodes) .int do
    throwError "a query at the bound without an array sort was refused"
  if accepts (withNodes maxPreparedNodes) arrayTy then
    throwError "a query at the bound with an array sort was not refused"
  unless accepts (withNodes (maxPreparedNodes - 40)) arrayTy &&
      !accepts (withNodes (maxPreparedNodes - 39)) arrayTy do
    throwError "the binders of the array theory do not count 40 nodes"

-- A declared sort that only a field of a datatype the query reaches names is kept, so that the
-- translator binds it before the datatype: `Box := MkBox (item : S)` keeps `S`, and the proposition
-- binds it, its instance, `Box`, `MkBox` and the laws, and proves `b = b` by `intros; rfl`.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let box : Lambda.LDatatype Unit := {
    name := "Box", typeArgs := []
    constrs := [{ name := ⟨"MkBox", ()⟩, args := [(⟨"item", ()⟩, .tcons "S" [])] }]
    constrs_ne := rfl }
  let b : UF := { id := "b", args := [], out := .constr "Box" [] }
  let ctx := datatypeContext #[[box]] #[b] #[declaredSort "S", declaredSort "T"]
  let q ← prepare ctx [] (equality (call b) (call b)) [] []
  unless q.context.sorts.toArray == #[{ name := "S", arity := 0 }] do
    throwError "the declared sort of the datatype's field is not kept, or another one is: \
      {repr q.context.sorts.toArray}"
  unless q.witness.isSome && q.datatypes.length == 1 do
    throwError "the query with a datatype has no witness"
  provesByIntrosRfl q.validity

/-- A place where a query can have an array sort, for the size bound's test: the query's context,
assumptions, definitions, declarations and goal, given the sort `ty` to put in that place, and
`extra`, the nodes the place counts besides its terms (the binders of its functions, definitions,
declarations, aliases and declared sorts, and the parameters of its functions). -/
private structure SortPlace where
  name : String
  context : TermType → Core.SMT.Context := fun _ => {}
  assumptions : TermType → List SMT.Term := fun _ => []
  definitions : TermType → List Core.VarDefinition := fun _ => []
  declarations : TermType → List Core.VarDeclaration := fun _ => []
  goal : TermType → SMT.Term := fun _ => .bool true
  extra : Nat := 0

/-- A constant of sort `ty` that no declaration lists, so that it is declared on first use. -/
private def firstUse (ty : TermType) : SMT.Term := call { id := "c", args := [], out := ty }

/-- A function from `ty` to `Int` that no declaration lists, applied to `firstUse ty`. -/
private def appliedTo (ty : TermType) : SMT.Term :=
  .app (.uf { id := "s", args := [ty], out := .int }) [firstUse ty] .int

/-- The places of an array sort that the size bound (`withinPreparedNodes`) looks at. The last three
follow `collectTermSorts` and `collectSort`: the argument sort of an applied function, a `some` term
and an `Option` sort. On a query that is well typed and has no `Option` sort, each of them is
reached only together with another place (an argument has the argument sort, and `Option` is refused
later), so these three are pinned by an ill-typed query and by queries with `Option`. -/
private def sortPlaces : List SortPlace :=
  let declaredT (ty : TermType) : UF := { id := "t", args := [], out := .constr "T" [ty] }
  [{ name := "a function's signature", extra := 1,
     context := fun ty => { ufs := .ofArray #[{ id := "f", args := [ty], out := .int }] } },
   { name := "a definition's parameter", extra := 2,
     context := fun ty =>
       { ifs := .ofArray #[{ id := "g", args := [⟨"x", ty⟩], out := .int, body := .int 0 }] } },
   { name := "a declaration", extra := 1, declarations := fun ty => [{ name := "d", ty }] },
   { name := "a definition", extra := 1,
     definitions := fun ty => [{ name := "e", ty, body := .bool true }] },
   { name := "a sort alias's definition", extra := 1,
     context := fun ty => { tySubst := [("A", ty)] } },
   { name := "a quantified variable the goal does not use",
     goal := fun ty => .quant .all [⟨"x", ty⟩] [] (.bool true) },
   { name := "an argument of a declared sort", extra := 4,
     context := fun ty =>
       { sorts := .ofArray #[{ name := "T", arity := 1 }], ufs := .ofArray #[declaredT ty] },
     goal := fun ty => equality (call (declaredT ty)) (call (declaredT ty)) },
   { name := "a constant declared on first use, in the goal",
     goal := fun ty => equality (firstUse ty) (firstUse ty) },
   { name := "the body of a quantifier",
     goal := fun ty => .quant .all [⟨"y", .int⟩] [] (equality (firstUse ty) (firstUse ty)) },
   { name := "a trigger",
     goal := fun ty => .quant .all [⟨"y", .int⟩] [[firstUse ty]] (.bool true) },
   { name := "an assumption", assumptions := fun ty => [equality (firstUse ty) (firstUse ty)] },
   { name := "a definition's body", extra := 1,
     definitions := fun ty =>
       [{ name := "e", ty := .bool, body := equality (firstUse ty) (firstUse ty) }] },
   { name := "an axiom",
     context := fun ty => { axms := .ofArray #[equality (firstUse ty) (firstUse ty)] } },
   { name := "a define-fun body", extra := 2,
     context := fun ty =>
       let g : SMT.IF := { id := "g", args := [⟨"y", .int⟩], out := .int, body := appliedTo ty }
       { ifs := .ofArray #[g] } },
   { name := "the argument sort of an applied function, alone (an ill-typed query)",
     goal := fun ty =>
       equality (.app (.uf { id := "f", args := [ty], out := .int }) [.int 0] .int) (.int 0) },
   { name := "a `some` term",
     goal := fun ty => equality (.some (appliedTo ty)) (.some (appliedTo ty)) },
   { name := "an `Option` sort in a signature", extra := 1,
     context := fun ty => { ufs := .ofArray #[{ id := "u", args := [], out := .option ty }] } }]

-- An array sort in each place of `sortPlaces` counts the 40 nodes of the array theory. A
-- declared sort `S` pads each query: with `Int` in the place, a query of `maxPreparedNodes`
-- nodes is accepted and one of `maxPreparedNodes + 1` refused, which checks the place's count;
-- with `Array Int Int`, one of `maxPreparedNodes - 40` nodes is accepted and one of `- 39` refused.
-- The size bound is called directly, since preparation refuses `Option` afterwards.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let arrayTy : TermType := .constr "Array" [.int, .int]
  for p in sortPlaces do
    let terms := p.goal arrayTy :: p.assumptions arrayTy ++
      (p.definitions arrayTy).map (·.body) ++ (p.context arrayTy).axms.toList ++
      (p.context arrayTy).ifs.toList.map (·.body)
    let mut size := 0
    for t in terms do
      let some (n, _) := normalizedNodes maxPreparedNodes t
        | throwError "a term of {p.name} is counted as too large"
      size := size + n
    let fits (ty : TermType) (n : Nat) : Bool :=
      let ctx := p.context ty
      (withinPreparedNodes { ctx with sorts := .ofArray (ctx.sorts.toArray.push
          { name := "S", arity := n - size - 2 - p.extra }) } (p.assumptions ty) (p.goal ty)
        (p.definitions ty) (p.declarations ty)).toBool
    unless fits .int maxPreparedNodes && !fits .int (maxPreparedNodes + 1) do
      throwError "the query of {p.name} does not count the nodes the test expects"
    unless fits arrayTy (maxPreparedNodes - 40) && !fits arrayTy (maxPreparedNodes - 39) do
      throwError "an array sort in {p.name} does not count the 40 nodes of the array theory"

-- `distinct` expands into its pairs, conjoined as a balanced tree: forty operands give 780
-- pairs, a conjunction ten levels deep, and the proposition still elaborates. Seven hundred
-- give 244,650 pairs, about 1.2 million nodes, more than the bound allows: refused by the count
-- alone.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let consts (n : Nat) := (List.range n).map fun i => intConst s!"c{i}"
  let q ← prepare { ufs := .ofArray (consts 40).toArray } []
    (.app .distinct ((consts 40).map call) .bool) [] []
  Meta.check q.validity
  let rec depth : SMT.Term → Nat
    | .app (.core .and) [a, b] _ => 1 + max (depth a) (depth b)
    | _ => 0
  unless depth q.goal ≤ 10 do throwError "the conjunction of the pairs is {depth q.goal} deep"
  rejects "too large to export" (prepare { ufs := .ofArray (consts 700).toArray } []
    (.app .distinct ((consts 700).map call) .bool) [] [])

-- `normalizeTerm`, rule by rule. `prepareTerms_sound` proves only the rule for `distinct` of two
-- or more operands (its fragment has no `and`/`or` of fewer than two operands, no chains of
-- three or more operands, no n-ary `div` and no `distinct` of fewer than two operands), so each
-- `#guard` below pins the exact term one rule gives.
private def ix : SMT.Term := call (intConst "x")
private def iy : SMT.Term := call (intConst "y")
private def iz : SMT.Term := call (intConst "z")
private def iw : SMT.Term := call (intConst "w")
private def bp : SMT.Term := call { id := "p", args := [], out := .bool }
private def tv : TermVar := ⟨"v", .int⟩

/-- `¬(a = b)`, the shape of one pair of `distinct`. -/
private def differ (a b : SMT.Term) : SMT.Term := .app .not [equality a b] .bool

-- `and []` is `true`, `or []` is `false`.
#guard normalizeTerm (.app .and [] .bool) == .bool true
#guard normalizeTerm (.app .or [] .bool) == .bool false
-- `and [p]` and `or [p]` are `p`.
#guard normalizeTerm (.app .and [bp] .bool) == bp
#guard normalizeTerm (.app .or [bp] .bool) == bp
-- A chain of three operands is the conjunction of its two links, in order, operands in place.
#guard normalizeTerm (.app .eq [ix, iy, iz] .bool) ==
  .app .and [.app .eq [ix, iy] .bool, .app .eq [iy, iz] .bool] .bool
#guard normalizeTerm (.app .le [ix, iy, iz] .bool) ==
  .app .and [.app .le [ix, iy] .bool, .app .le [iy, iz] .bool] .bool
#guard normalizeTerm (.app .lt [ix, iy, iz] .bool) ==
  .app .and [.app .lt [ix, iy] .bool, .app .lt [iy, iz] .bool] .bool
#guard normalizeTerm (.app .ge [ix, iy, iz] .bool) ==
  .app .and [.app .ge [ix, iy] .bool, .app .ge [iy, iz] .bool] .bool
#guard normalizeTerm (.app .gt [ix, iy, iz] .bool) ==
  .app .and [.app .gt [ix, iy] .bool, .app .gt [iy, iz] .bool] .bool
-- Four operands: three links `x ≤ y`, `y ≤ z`, `z ≤ w`, conjoined as `l₁ ∧ (l₂ ∧ l₃)`, for
-- every chained operator.
#guard normalizeTerm (.app .le [ix, iy, iz, iw] .bool) ==
  .app .and [.app .le [ix, iy] .bool,
    .app .and [.app .le [iy, iz] .bool, .app .le [iz, iw] .bool] .bool] .bool
#guard normalizeTerm (.app .eq [ix, iy, iz, iw] .bool) ==
  .app .and [.app .eq [ix, iy] .bool,
    .app .and [.app .eq [iy, iz] .bool, .app .eq [iz, iw] .bool] .bool] .bool
#guard normalizeTerm (.app .lt [ix, iy, iz, iw] .bool) ==
  .app .and [.app .lt [ix, iy] .bool,
    .app .and [.app .lt [iy, iz] .bool, .app .lt [iz, iw] .bool] .bool] .bool
#guard normalizeTerm (.app .ge [ix, iy, iz, iw] .bool) ==
  .app .and [.app .ge [ix, iy] .bool,
    .app .and [.app .ge [iy, iz] .bool, .app .ge [iz, iw] .bool] .bool] .bool
#guard normalizeTerm (.app .gt [ix, iy, iz, iw] .bool) ==
  .app .and [.app .gt [ix, iy] .bool,
    .app .and [.app .gt [iy, iz] .bool, .app .gt [iz, iw] .bool] .bool] .bool
-- Binary forms are kept.
#guard normalizeTerm (.app .lt [ix, iy] .bool) == .app .lt [ix, iy] .bool
#guard normalizeTerm (.app .div [ix, iy] .int) == .app .div [ix, iy] .int
#guard normalizeTerm (.app .mod [ix, iy] .int) == .app .mod [ix, iy] .int
-- n-ary `div` is a left fold of binary `div`: `div x y z` is `div (div x y) z`.
#guard normalizeTerm (.app .div [ix, iy, iz] .int) ==
  .app .div [.app .div [ix, iy] .int, iz] .int
#guard normalizeTerm (.app .div [ix, iy, iz, iw] .int) ==
  .app .div [.app .div [.app .div [ix, iy] .int, iz] .int, iw] .int
-- `mod` is not normalized: of three operands it stays as it is, for the translator to refuse.
#guard normalizeTerm (.app .mod [ix, iy, iz] .int) == .app .mod [ix, iy, iz] .int
-- `distinct` of two operands is its one pair; of three, `x ≠ y ∧ (x ≠ z ∧ y ≠ z)`.
#guard normalizeTerm (.app .distinct [ix, iy] .bool) == differ ix iy
#guard normalizeTerm (.app .distinct [ix, iy, iz] .bool) ==
  .app .and [differ ix iy, .app .and [differ ix iz, differ iy iz] .bool] .bool
-- Four operands: six pairs, first operand outermost, split three and three (balanced).
#guard normalizeTerm (.app .distinct [ix, iy, iz, iw] .bool) ==
  .app .and [
    .app .and [differ ix iy, .app .and [differ ix iz, differ ix iw] .bool] .bool,
    .app .and [differ iy iz, .app .and [differ iy iw, differ iz iw] .bool] .bool] .bool
-- `distinct` of fewer than two operands (outside `SMTQuery.WF`) has no pairs: `true`.
#guard normalizeTerm (.app .distinct [] .bool) == .bool true
#guard normalizeTerm (.app .distinct [ix] .bool) == .bool true
-- `conjunction` of no term is `true`, of one term that term.
#guard conjunction [] == .bool true
#guard conjunction [bp] == bp
-- The rules apply under other operators and quantifiers, to normalized operands.
#guard normalizeTerm (.app .not [.app .and [.app .or [] .bool] .bool] .bool) ==
  .app .not [.bool false] .bool
#guard normalizeTerm (.quant .all [tv] [] (.app .le [ix, .var tv, iy] .bool)) ==
  .quant .all [tv] [] (.app .and [.app .le [ix, .var tv] .bool, .app .le [.var tv, iy] .bool] .bool)
#guard normalizeTerm (.app .add [.app .div [ix, iy, iz] .int, iw] .int) ==
  .app .add [.app .div [.app .div [ix, iy] .int, iz] .int, iw] .int

/-- `prepareTerms` on a query with no definitions or declarations of the obligation: `none` when
it refuses the query, `some true` when it gives back the goal, the assumptions, the declared
symbols, the definitions and the axioms as they are, `some false` when it changes one of them. -/
private def keeps (context : Core.SMT.Context) (assumptions : List SMT.Term) (goal : SMT.Term) :
    Option Bool :=
  match prepareTerms context assumptions goal [] [] with
  | .ok p => some (p.goal == goal && p.assumptions == assumptions &&
      p.context.ufs.toArray == context.ufs.toArray &&
      p.context.ifs.toArray == context.ifs.toArray &&
      p.context.axms.toArray == context.axms.toArray)
  | .error _ => none

/-- A context that declares the integer constants `names`. -/
private def declaring (names : List String) : Core.SMT.Context :=
  { ufs := .ofArray (names.map intConst).toArray }

private def ia : TermVar := ⟨"a", .int⟩
private def ib : TermVar := ⟨"b", .int⟩
private def unary : UF := { id := "f", args := [.int], out := .int }

-- Preparation leaves a binary integer `div` or `mod` exactly as it is, wherever it occurs: in
-- the goal, in an assumption, in an axiom, in a definition body (over constants or over the
-- parameters), under a quantifier and in its trigger, in the argument of a function, nested, and
-- with a literal zero divisor.
#guard keeps (declaring ["x", "y"]) []
  (equality (.app .div [ix, iy] .int) (.app .mod [ix, iy] .int)) == some true
#guard keeps (declaring ["x", "y"])
  [equality (.app .div [ix, iy] .int) (.int 1), equality (.app .mod [ix, iy] .int) (.int 0)]
  (equality ix iy) == some true
#guard keeps { declaring ["x", "y"] with
    axms := .ofArray #[equality (.app .div [ix, iy] .int) (.app .mod [iy, ix] .int)] } []
  (.bool true) == some true
#guard keeps { declaring ["x", "y"] with ifs := .ofArray #[
    { id := "d", args := [], out := .int, body := .app .div [ix, iy] .int },
    { id := "h", args := [ia, ib], out := .int,
      body := .app .add [.app .div [.var ia, .var ib] .int, .app .mod [.var ia, .var ib] .int]
        .int }] } []
  (equality (call { id := "d", args := [], out := .int })
    (.app (.uf { id := "h", args := [.int, .int], out := .int }) [ix, .int 2] .int)) == some true
#guard keeps (declaring ["x"]) [] (.quant .all [tv] [[.app .div [.var tv, ix] .int]]
  (equality (.app .div [.var tv, ix] .int) (.app .mod [.var tv, ix] .int))) == some true
#guard keeps { ufs := .ofArray #[intConst "x", unary] } []
  (equality (.app (.uf unary) [.app .div [ix, .int 2] .int] .int)
    (.app (.uf unary) [.app .mod [ix, .int 2] .int] .int)) == some true
#guard keeps (declaring ["x", "y"]) []
  (equality (.app .mod [.app .div [.app .div [ix, iy] .int, iy] .int, ix] .int) (.int 0)) ==
  some true
#guard keeps {} []
  (equality (.app .div [.int 7, .int 0] .int) (.app .mod [.int 7, .int 0] .int)) == some true
-- Preparation adds no names of its own, so a query that uses names such as `_smt_div_0` is kept.
#guard keeps (declaring ["_smt_div_0", "_smt_div0_0", "_smt_mod_0", "_smt_x_0"]) []
  (equality (.app .div [call (intConst "_smt_div_0"), call (intConst "_smt_div0_0")] .int)
    (.app .mod [call (intConst "_smt_mod_0"), call (intConst "_smt_x_0")] .int)) == some true
-- `keeps` notices a changed goal, assumption, axiom or definition, and a pruned declaration.
#guard keeps (declaring ["x", "y", "z"]) []
  (equality (.app .div [ix, iy, iz] .int) (.int 1)) == some false
#guard keeps (declaring ["x"]) [.app .and [] .bool] (equality ix ix) == some false
#guard keeps { declaring ["x"] with axms := .ofArray #[.app .and [equality ix ix] .bool] } []
  (.bool true) == some false
#guard keeps { declaring ["x"] with
    ifs := .ofArray #[{ id := "d", args := [], out := .bool, body := .app .or [] .bool }] } []
  (equality (call { id := "d", args := [], out := .bool }) (equality ix ix)) == some false
#guard keeps (declaring ["x", "y"]) [] (equality ix ix) == some false

-- In a query, an n-ary `div` becomes nested binary `div`s: three operands in the goal and in a
-- definition body, four in an assumption and in an axiom.
#guard match prepareTerms { declaring ["x", "y", "z", "w"] with
    axms := .ofArray #[equality (.app .div [ix, iy, iz, iw] .int) (.int 1)] }
    [equality (.app .div [ix, iy, iz, iw] .int) (.int 0)]
    (equality (.app .div [ix, iy, iz] .int) (call (intConst "d")))
    [{ name := "d", ty := .int, body := .app .div [ix, iy, iz] .int }] [] with
  | .ok p =>
    let three := .app .div [.app .div [ix, iy] .int, iz] .int
    let four := .app .div [three, iw] .int
    p.goal == equality three (call (intConst "d")) &&
      p.assumptions == [equality four (.int 0)] &&
      p.context.axms.toArray == #[equality four (.int 1)] &&
      p.context.ifs.toArray.map (·.body) == #[three]
  | .error _ => false

#eval show CommandElabM Unit from runTermElabM fun _ => do
  -- Through `prepare`, so that the translator runs: an n-ary division becomes nested binary
  -- divisions, the inner one first, each read with `divByZero`; a division in the argument of
  -- an uninterpreted function stays there.
  let x := intConst "x"
  let y := intConst "y"
  let z := intConst "z"
  let q ← prepare { ufs := .ofArray #[x, y, z] } []
    (equality (.app .div [call x, call y, call z] .int) (.int 1)) [] []
  unless q.goal == equality (.app .div [.app .div [call x, call y] .int, call z] .int) (.int 1) do
    throwError "n-ary division did not become nested binary divisions: {repr q.goal}"
  let expected ← Lean.Elab.Term.elabTerm (← `(∀ divByZero _modByZero : Int → Int, ∀ x y z : Int,
    (if z = 0 then divByZero (if y = 0 then divByZero x else x / y)
      else (if y = 0 then divByZero x else x / y) / z) = 1)) none
  unless ← Meta.isDefEq q.validity expected do
    throwError "the nested divisions are not read with `divByZero`: {q.validity}"
  let f : UF := { id := "f", args := [.int], out := .int }
  let goal := equality (.app (.uf f) [.app .div [call x, .int 2] .int] .int) (.int 0)
  let q ← prepare { ufs := .ofArray #[x, f] } [] goal [] []
  unless q.goal == goal do
    throwError "the division in a function argument was changed: {repr q.goal}"
  Meta.check q.validity
  -- `mod` of three operands is not normalized, and the translator refuses it.
  rejects "'mod' expects exactly two operands, got '3'" (prepare { ufs := .ofArray #[x, y, z] } []
    (equality (.app .mod [call x, call y, call z] .int) (.int 0)) [] [])

-- A `distinct` whose pairs alone pass the bound is refused before its operands are visited.
-- Visiting 2,000 operands would allocate at least one result per operand; the refusal
-- allocates next to nothing. The term passes through a reference, so that the compiler
-- builds it before the measurement starts and cannot build or count it ahead of time.
#eval show IO Unit from do
  let width ← IO.mkRef 2000
  let n ← width.get
  let built ← IO.mkRef (SMT.Term.app .distinct
    ((List.range n).map fun i => call (intConst s!"c{i}")) .bool)
  let wide ← built.get
  let before ← IO.getNumHeartbeats
  unless (normalizedNodes maxPreparedNodes wide).isNone do
    throw (IO.userError "a distinct of 2,000 operands was not refused")
  let used := (← IO.getNumHeartbeats) - before
  unless used < 1000 do
    throw (IO.userError s!"refusing a wide distinct visited its operands: {used} allocations")
  -- The positive control: the same measurement around an `and` of 2,000 operands, which are
  -- visited, counts at least 10,000 allocations, far more than the 1,000 the refusal may use,
  -- so the measurement does notice a visit.
  let built ← IO.mkRef (SMT.Term.app .and
    ((List.range n).map fun i => equality (call (intConst s!"c{i}")) (.int 0)) .bool)
  let conj ← built.get
  let before ← IO.getNumHeartbeats
  unless (normalizedNodes maxPreparedNodes conj).isSome do
    throw (IO.userError "an and of 2,000 operands was refused")
  let used := (← IO.getNumHeartbeats) - before
  unless used ≥ 10000 do
    throw (IO.userError s!"visiting 2,000 operands counted only {used} allocations")

-- Aliases that name one another are refused, directly and through a compound sort; a long
-- chain that ends in a sort is resolved.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let a : UF := { id := "a", args := [], out := .constr "A" [] }
  for tySubst in [[("A", .constr "A" [])], [("A", .constr "B" []), ("B", .constr "A" [])],
      [("A", .option (.constr "B" [])), ("B", .constr "A" [])]] do
    rejects "Cyclic sort alias" (prepare { ufs := .ofArray #[a], tySubst } []
      (equality (call a) (call a)) [] [])
  let chain : List (String × TermType) := (List.range 20000).map fun i =>
    (s!"A{i}", if i == 0 then .int else .constr s!"A{i - 1}" [])
  let a : UF := { id := "a", args := [], out := .constr "A19999" [] }
  match resolveSort { tySubst := chain } a.out with
  | .ok ty => unless ty == .int do throwError "a chain of 20,000 aliases resolved to {repr ty}"
  | .error e => throwError "a chain of 20,000 aliases was not resolved: {e}"

-- Two quantified variables of one name in one quantifier, and two parameters of one name in a
-- definition, are refused.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let v : TermVar := ⟨"v", .int⟩
  rejects "Duplicate SMT quantifier binder" (prepare {} []
    (.quant .all [v, v] [] (equality (.var v) (.var v))) [] [])
  let g : SMT.IF := { id := "g", args := [v, v], out := .int, body := .var v }
  rejects "Duplicate SMT parameter in 'g'" (prepare { ifs := .ofArray #[g] } []
    (equality (.app (.uf g.toUF) [.int 0, .int 1] .int) (.int 0)) [] [])

-- A sort alias defined twice is refused: the query's lookup would take the first definition and
-- the translator the last.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let a : UF := { id := "a", args := [], out := .constr "A" [] }
  rejects "Duplicate sort alias" (prepare
    { ufs := .ofArray #[a], tySubst := [("A", .int), ("A", .bool)] } []
    (equality (call a) (call a)) [] [])

-- An alias defined by another is reached through it, however long the chain, and an alias the
-- query does not reach is dropped.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  -- Each alias is defined by the one before it, as the translator introduces them in order.
  let chain : List (String × TermType) :=
    (List.range 50).map fun i => (s!"A{i}", if i == 0 then .int else .constr s!"A{i - 1}" [])
  let a : UF := { id := "a", args := [], out := .constr "A49" [] }
  let q ← prepare { ufs := .ofArray #[a], tySubst := chain ++ [("Unused", .bool)] } []
    (equality (call a) (call a)) [] []
  unless q.context.tySubst.length == 50 do
    throwError "the alias chain is not reached whole: {q.context.tySubst.length} aliases"
  Meta.check q.validity

-- The node bound counts sort aliases as binders.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let aliases := (List.range (maxPreparedNodes + 1)).map fun i => (s!"A{i}", TermType.int)
  unless (withinPreparedNodes { tySubst := aliases } [] (.bool true) [] []).toBool == false do
    throwError "a query with more sort aliases than the bound was not refused"

-- A String that occurs only in a trigger is refused, although the translator drops triggers:
-- the sort check visits them (fail closed). A String in the body is refused too.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let v : TermVar := ⟨"v", .int⟩
  rejects "unsupported sort 'String'" (prepare {} []
    (.quant .all [v] [[.app .eq [Term.string! "a", Term.string! "a"] .bool]]
      (equality (.var v) (.var v)))
    [] [])
  rejects "unsupported sort 'String'" (prepare {} []
    (.quant .all [v] [] (equality (Term.string! "a") (Term.string! "a"))) [] [])

-- A String or an `Option` that occurs only in the body of a definition the goal applies is
-- refused: the sort check visits the bodies of definitions.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let d : UF := { id := "d", args := [], out := .bool }
  rejects "unsupported sort 'String'" (prepare {} [] (call d)
    [{ name := "d", ty := .bool, body := equality (Term.string! "a") (Term.string! "a") }] [])
  rejects "Option is not translated" (prepare {} [] (call d)
    [{ name := "d", ty := .bool, body := equality (.none .int) (.none .int) }] [])

-- Preparation keeps exactly the declared sorts that the pruned query reaches, in their order of
-- declaration, whatever order the query reaches them in: through the sort of a term, a trigger,
-- or the definition of a sort alias it reaches, also through another alias. A sort named only by
-- a function the query does not apply or by an alias it does not reach is dropped, and so is an
-- unreached sort that would be refused if it were reached (`Array`, or a name declared twice).
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let sortA : TermType := .constr "A" []
  let sortC : TermType := .constr "C" []
  let a := constant "a" sortA
  let c := constant "c" sortC
  let g : UF := { id := "g", args := [.constr "B" []], out := .int }
  let q ← prepare
    { sorts := .ofArray #[declaredSort "A", declaredSort "B", declaredSort "C", declaredSort "D"],
      ufs := .ofArray #[a, c, g] } []
    (.app .and [equality (call c) (call c), equality (call a) (call a)] .bool) [] []
  unless q.context.sorts.toArray == #[declaredSort "A", declaredSort "C"] &&
      q.context.ufs.toArray == #[a, c] do
    throwError "the reached sorts are not kept in their order: {repr q.context.sorts.toArray}"
  let expected ← elabProp (← `(∀ (A : Type) [inst : Nonempty A] (C : Type) [inst : Nonempty C]
    (a : A) (c : C), c = c ∧ a = a))
  unless sameUpToBinderNames q.validity expected do
    throwError "the reached sorts are not bound in their order: {q.validity}"
  -- A sort that only a function applied in a trigger names.
  let v : TermVar := ⟨"v", .int⟩
  let lift : UF := { id := "lift", args := [.int], out := .constr "T" [] }
  let q ← prepare
    { sorts := .ofArray #[declaredSort "Unused", declaredSort "T"], ufs := .ofArray #[lift] } []
    (.quant .all [v] [[.app (.uf lift) [.var v] (.constr "T" [])]] (equality (.var v) (.var v)))
    [] []
  unless q.context.sorts.toArray == #[declaredSort "T"] && q.context.ufs.toArray == #[lift] do
    throwError "a sort reached in a trigger is not kept: {repr q.context.sorts.toArray}"
  let expected ← elabProp (← `(∀ (T : Type) [inst : Nonempty T] (lift : Int → T),
    ∀ v : Int, v = v))
  unless sameUpToBinderNames q.validity expected do
    throwError "a sort reached in a trigger is not bound: {q.validity}"
  -- A declared sort applied to another, `S T`: both are kept.
  let s := constant "s" (.constr "S" [.constr "T" []])
  let q ← prepare
    { sorts := .ofArray #[declaredSort "S" 1, declaredSort "T"], ufs := .ofArray #[s] } []
    (equality (call s) (call s)) [] []
  unless q.context.sorts.toArray == #[declaredSort "S" 1, declaredSort "T"] do
    throwError "a sort applied to another is not kept with it: {repr q.context.sorts.toArray}"
  -- A sort that only the definition of an alias names, and that alias only through another.
  let b := constant "b" (.constr "Outer" [])
  let q ← prepare
    { sorts := .ofArray #[declaredSort "T", declaredSort "Unused"], ufs := .ofArray #[b],
      tySubst := [("Inner", .constr "T" []), ("Outer", .constr "Inner" []),
        ("Other", .constr "Unused" [])] } []
    (equality (call b) (call b)) [] []
  unless q.context.sorts.toArray == #[declaredSort "T"] &&
      q.context.tySubst.map (·.1) == ["Inner", "Outer"] do
    throwError "a sort reached through aliases is not kept with them: \
      {repr q.context.sorts.toArray}"
  let expected ← elabProp (← `(∀ (T : Type) [inst : Nonempty T], let Inner : Type := T;
    let Outer : Type := Inner; ∀ b : Outer, b = b))
  unless sameUpToBinderNames q.validity expected do
    throwError "a sort reached through aliases is not bound before them: {q.validity}"
  -- An alias of a declared sort of two arguments applied to itself: `Map` is bound once.
  let m := constant "m" (.constr "A" [])
  let mapTy (k v : TermType) : TermType := .constr "Map" [k, v]
  let q ← prepare
    { sorts := .ofArray #[declaredSort "Map" 2], ufs := .ofArray #[m],
      tySubst := [("A", mapTy .int (mapTy .int .int))] } []
    (equality (call m) (call m)) [] []
  unless q.context.sorts.toArray == #[declaredSort "Map" 2] do
    throwError "the declared sort an alias names is not kept: {repr q.context.sorts.toArray}"
  let expected ← elabProp (← `(∀ (Map : Type → Type → Type)
    [inst : ∀ α β : Type, Nonempty (Map α β)], let A : Type := Map Int (Map Int Int);
    ∀ m : A, m = m))
  unless sameUpToBinderNames q.validity expected do
    throwError "an alias of a declared sort is not stated over it: {q.validity}"
  -- Declared sorts the query does not reach do not refuse it, whatever their names.
  let w := constant "w" (.constr "W" [])
  let unreached :=
    #[declaredSort "Array" 1, declaredSort "U", declaredSort "U" 1, declaredSort "Int"]
  let q ← prepare { sorts := .ofArray (unreached.push (declaredSort "W")), ufs := .ofArray #[w] } []
    (equality (call w) (call w)) [] []
  unless q.context.sorts.toArray == #[declaredSort "W"] do
    throwError "unreached sorts are kept: {repr q.context.sorts.toArray}"
  let q ← prepare { sorts := .ofArray unreached } [] (equality (.int 1) (.int 1)) [] []
  unless q.context.sorts.size == 0 do
    throwError "unreached sorts are kept: {repr q.context.sorts.toArray}"

-- Core's default encoding of maps: the sort `Map` declared with two arguments, the functions
-- `select` and `update`, and the two read-over-write axioms of `update`, with their triggers. The
-- prepared query keeps the sort, the functions and both axioms, and the proposition starts with
-- the sort, bound as a type of two arguments, and its instance binder.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let mapTy : TermType := .constr "Map" [.int, .int]
  let select : UF := { id := "select", args := [mapTy, .int], out := .int }
  let update : UF := { id := "update", args := [mapTy, .int, .int], out := mapTy }
  let read (m k : SMT.Term) : SMT.Term := .app (.uf select) [m, k] .int
  let write (m k v : SMT.Term) : SMT.Term := .app (.uf update) [m, k, v] mapTy
  let m : TermVar := ⟨"m", mapTy⟩
  let k : TermVar := ⟨"k", .int⟩
  let kk : TermVar := ⟨"kk", .int⟩
  let v : TermVar := ⟨"v", .int⟩
  let readOwn := read (write (.var m) (.var k) (.var v)) (.var k)
  let readOther := read (write (.var m) (.var kk) (.var v)) (.var k)
  let axioms := #[
    .quant .all [m, k, v] [[readOwn]] (equality readOwn (.var v)),
    .quant .all [m, k, kk, v] [[readOther]] (.app .ite [equality (.var k) (.var kk), .bool true,
      equality readOther (read (.var m) (.var k))] .bool)]
  let m0 := constant "m0" mapTy
  let stored := write (write (call m0) (.int 1) (.int 5)) (.int 2) (.int 7)
  let q ← prepare
    { sorts := .ofArray #[declaredSort "Map" 2], ufs := .ofArray #[select, update, m0],
      axms := .ofArray axioms } [] (equality (read stored (.int 1)) (.int 5)) [] []
  unless q.context.sorts.toArray == #[declaredSort "Map" 2] && q.context.axms.size == 2 &&
      q.context.ufs.toArray == #[select, update, m0] do
    throwError "the map query was not prepared whole: {repr q.context.sorts.toArray}"
  -- The expected sort and instance, the instance under the binder of the sort.
  let expected ← elabProp
    (← `(∀ (Map : Type → Type → Type), (∀ α β : Type, Nonempty (Map α β)) → True))
  let .forallE _ mapType (.forallE _ instanceType _ _) _ := expected
    | throwError "unexpected shape of the expected binders: {expected}"
  match q.validity with
  | .forallE _ sortTy (.forallE _ instTy _ .instImplicit) .default =>
    unless sortTy == mapType && instTy == instanceType do
      throwError "the map sort or its instance is not bound as expected: {q.validity}"
  | _ => throwError "the map proposition does not start with the sort and its instance binder"

-- The size bound counts a declared sort of `k` arguments as `k + 2` binders, the sort, its
-- instance binder and the `k` arguments the instance's type binds, before pruning, and the goal
-- `true` as one node. Of sorts of no, one and two arguments, the fewest that pass the bound are too
-- large, and one sort fewer is not.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  for arity in [0, 1, 2] do
    let n := (maxPreparedNodes + arity + 1) / (arity + 2)
    let many : Array SMT.Sort := (Array.range n).map fun i => declaredSort s!"S{i}" arity
    rejects "too large" (prepare { sorts := .ofArray many } [] (.bool true) [] [])
    let q ← prepare { sorts := .ofArray many.pop } [] (.bool true) [] []
    unless q.context.sorts.size == 0 do throwError "unreached sorts are kept"

-- The sorts of the assumptions and of the axioms count, not only the goal's: an `Option` that only
-- a variable quantified in an assumption or an axiom has is refused, and a declared sort that only
-- such a variable has is kept.
#eval show CommandElabM Unit from runTermElabM fun _ => do
  let o : TermVar := ⟨"o", .option .int⟩
  let aboutO := .quant .all [o] [] (equality (.var o) (.var o))
  rejects "Option is not translated" (prepare {} [aboutO] (.bool true) [] [])
  rejects "Option is not translated" (prepare { axms := .ofArray #[aboutO] } [] (.bool true) [] [])
  let u : TermVar := ⟨"u", .constr "U" []⟩
  let aboutU := .quant .all [u] [] (equality (.var u) (.var u))
  for (assumptions, axioms) in [([aboutU], #[]), ([], #[aboutU])] do
    let q ← prepare { sorts := .ofArray #[declaredSort "U"], axms := .ofArray axioms } assumptions
      (.bool true) [] []
    unless q.context.sorts.toArray == #[declaredSort "U"] do
      throwError "a declared sort reached only outside the goal is not kept: \
        {repr q.context.sorts.toArray}"

/-! The public `admissible`, called alone, collects the sorts the query reaches itself: it refuses
an equality of two string literals, as `prepareTerms` does. -/
#eval show CommandElabM Unit from runTermElabM fun _ => do
  match admissible {} [] (equality (Term.string! "a") (Term.string! "b")) with
  | .error e =>
    unless (e.splitOn "unsupported sort 'String'").length > 1 do
      throwError "admissible refused an equality of string literals for another reason: {e}"
  | .ok () => throwError "admissible accepted an equality of string literals"

end
