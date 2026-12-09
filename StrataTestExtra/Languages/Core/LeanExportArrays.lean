/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import all StrataTest.Util.LeanExport
meta import all Strata.Languages.Core.LeanExport
meta import Lean
import all Strata.Languages.SMT.DenoteTyped

/-! # Lean export of validity queries with SMT arrays

The proposition of a query with an SMT array sort starts with the binders of
`Translate.arrayTheoryBinders`. These tests check, with a Lean environment, what the export cannot
check itself: every exported file passes the checks of `arrayExport` (for a query that reads an
array through a sort alias, the bridge goes to the query with its aliases expanded); a goal `False`
gives a proposition whose negation the kernel checks, so the binders are consistent; the kernel
proves or refutes the propositions of some files, as the laws and the instance decide; and a
variable whose type starts with an implicit binder is written with `@` under a `fun`, a `let` and a
`have` too.
-/

/-! ## A model of the laws without constant arrays

`InjArr α β`: when some function `α → β` is injective outside a finite list of indices, the
functions that are; otherwise every function. It satisfies the three laws and the instance of
the array theory's binders, and no array of `Int` in it is 0 everywhere. -/

/-- `f` is injective outside the indices of `l`. -/
private def InjOutside {α β : Type} (f : α → β) (l : List α) : Prop :=
  ∀ x y, x ∉ l → y ∉ l → f x = f y → x = y

/-- Arrays from `α` to `β` that satisfy the laws of the array theory without constant arrays: when
some function `α → β` is injective outside a finite list of indices, the functions that are; when
none is, every function. -/
private def InjArr (α β : Type) : Type :=
  { f : α → β // (∃ (g : α → β) (l : List α), InjOutside g l) → ∃ l, InjOutside f l }

/-- `store` on `InjArr` (the arrays injective outside a finite list of indices, where such arrays
exist): the array with index `i` set to `v`, which is injective outside the list with `i` added. -/
private noncomputable def injStore {α β : Type} (a : InjArr α β) (i : α) (v : β) : InjArr α β :=
  ⟨fun x => @ite _ (x = i) (Classical.propDecidable _) v (a.1 x), fun hg => by
    obtain ⟨l, hl⟩ := a.2 hg
    refine ⟨i :: l, fun x y hx hy hxy => ?_⟩
    have hxi : x ≠ i := fun e => hx (e ▸ List.mem_cons_self ..)
    have hyi : y ≠ i := fun e => hy (e ▸ List.mem_cons_self ..)
    have hxl : x ∉ l := fun m => hx (List.mem_cons_of_mem _ m)
    have hyl : y ∉ l := fun m => hy (List.mem_cons_of_mem _ m)
    have hxy' : a.1 x = a.1 y := by
      have e : @ite _ (x = i) (Classical.propDecidable _) v (a.1 x) =
          @ite _ (y = i) (Classical.propDecidable _) v (a.1 y) := hxy
      rwa [ite_eq_right hxi, ite_eq_right hyi] at e
    exact hl x y hxl hyl hxy'⟩

/-- `InjArr`, the arrays injective outside a finite list of indices (all functions where no such
array exists), has an array whenever the value type has an element: an injective one if there is
one, a constant one otherwise. So it meets the array theory's hypothesis that an array type is not
empty when its index and value types are not. -/
private theorem injArr_nonempty : ∀ (α β : Type) [Nonempty α] [Nonempty β],
    Nonempty (InjArr α β) := by
  intro α β _ hβ
  by_cases hg : ∃ (g : α → β) (l : List α), InjOutside g l
  · obtain ⟨g, l, hl⟩ := hg
    exact ⟨⟨g, fun _ => ⟨l, hl⟩⟩⟩
  · exact hβ.elim fun b => ⟨⟨fun _ => b, fun h => absurd h hg⟩⟩

/-- A natural number in a list is at most the sum of the list. -/
private theorem le_sum_of_mem : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.sum
  | [], _, h => nomatch h
  | a :: l, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [List.sum_cons]
      omega
    · have hx := le_sum_of_mem l x h
      simp only [List.sum_cons]
      omega

/-- No array of `Int` in `InjArr` (the arrays of `Int` injective outside a finite list of indices)
is 0 everywhere: it would take the value 0 at two integers outside the list. -/
private theorem injArr_no_zero : ¬ ∃ a : InjArr Int Int, ∀ i, a.1 i = 0 := by
  rintro ⟨⟨f, hf⟩, h0⟩
  obtain ⟨l, hl⟩ := hf ⟨fun x => x, [], fun x y _ _ e => e⟩
  have fresh : ∀ k : Nat, (((l.map Int.natAbs).sum + k + 1 : Nat) : Int) ∉ l := fun k m => by
    have hz := le_sum_of_mem _ _ (List.mem_map_of_mem (f := Int.natAbs) m)
    omega
  have e := hl _ _ (fresh 0) (fresh 1) ((h0 _).trans (h0 _).symm)
  omega

/-- The statement of an exported file whose query states `goal` of its arrays: `goal` holds for
every `Arr`, `select` and `store` that satisfy the three laws of the array theory's binders
(`Translate.arrayTheoryBinders`), with an array type that is not empty when its index and value
types are not. -/
private def ArraysExStatement
    (goal : ∀ (Arr : Type → Type → Type), (∀ {α β : Type}, Arr α β → α → β) →
      (∀ {α β : Type}, Arr α β → α → β → Arr α β) → Prop) : Prop :=
  ∀ (Arr : Type → Type → Type) (select : ∀ {α β : Type}, Arr α β → α → β)
    (store : ∀ {α β : Type}, Arr α β → α → β → Arr α β),
    (∀ {α β : Type} (a : Arr α β) (i : α) (v : β), select (store a i v) i = v) →
    (∀ {α β : Type} (a : Arr α β) (i j : α) (v : β),
      j ≠ i → select (store a i v) j = select a j) →
    (∀ {α β : Type} (a b : Arr α β), (∀ i, select a i = select b i) → a = b) →
    ∀ [∀ (α β : Type) [Nonempty α] [Nonempty β], Nonempty (Arr α β)],
    goal Arr @select @store

/-- The statement of an exported file for "some array of `Int` is 0 everywhere" is false: the arrays
injective outside a finite list of indices (`InjArr`) satisfy the three laws and the hypothesis
that an array type is not empty when its index and value types are not, and none of them of `Int`
is 0 everywhere. -/
private theorem zeroEverywhere_false :
    ¬ ArraysExStatement fun Arr select _ => ∃ a : Arr Int Int, ∀ i, select a i = 0 := fun h =>
  injArr_no_zero (@h InjArr (fun a i => a.1 i) injStore
    (fun _ _ _ => ite_eq_left rfl) (fun _ _ _ _ hji => ite_eq_right hji)
    (fun _ _ hab => Subtype.ext (funext hab)) injArr_nonempty)

/-- The statement of an exported file for "some array of `Int` has 1 at index `k`" holds in every
implementation of the three laws whose array types are not empty when their index and value types
are not: take an array of `Int`, and store 1 at `k`. -/
private theorem oneAtIndex_holds :
    ArraysExStatement fun Arr select _ => ∀ k : Int, ∃ a : Arr Int Int, select a k = 1 :=
  fun _ _ store h1 _ _ inst k => (inst Int Int).elim fun a0 => ⟨store a0 k 1, h1 a0 k 1⟩

/-- The statement of an exported file for "`x[0] = x[0]`" with `x` of a sort alias of
`Array Int Int` holds (the alias unfolded). -/
private theorem selectThroughAlias_holds :
    ArraysExStatement fun Arr select _ => ∀ x : Arr Int Int, select x 0 = select x 0 :=
  fun _ _ _ _ _ _ _ _ => rfl

/-- The statement of an exported file for "`(store y 0 1)[0] = 1`" with `y` of an alias of an
alias of `Array Int Int` holds (the aliases unfolded), by the first law. -/
private theorem storeThroughAliases_holds :
    ArraysExStatement fun Arr select store => ∀ y : Arr Int Int, select (store y 0 1) 0 = 1 :=
  fun _ _ _ h1 _ _ _ y => h1 y 0 1

meta section

open Lean Strata.SMT Strata.SMT.LeanExport Core.LeanExport Core.LeanExport.Tests

private def arrayOf (κ ν : TermType) : TermType := .constr "Array" [κ, ν]
private def sel (a i : Strata.SMT.Term) (ν : TermType) : Strata.SMT.Term := .app .select [a, i] ν
private def sto (a i v : Strata.SMT.Term) (τ : TermType) : Strata.SMT.Term :=
  .app .store [a, i, v] τ

private def ii : TermType := arrayOf .int .int
private def a : UF := constant "a" ii
private def k : UF := constant "k" .int

/-- Export `goal` and check the file: it says in its header that it binds the arrays, its text
elaborates to the expression it was printed from, it compiles alone, and the kernel checks that
its proposition, instantiated at `SmtArrayTheory`, implies the proposition the translator gives
at `SmtArray` (the bridge, the theorem `bridge_<name>`; not with `bridge := false`). Returns the
proposition as elaborated from the file and the text of the file. -/
private def arrayExport (name : String) (goal : Strata.SMT.Term) (ctx : Core.SMT.Context)
    (assumptions : List Strata.SMT.Term := []) (bridge : Bool := true) :
    Elab.TermElabM (Expr × String) := do
  let query ← prepare ctx assumptions goal [] []
  unless _root_.Translate.bindsArrayTheory query.validity do
    throwError "{name}: the proposition does not bind the array theory"
  let text ← liftM (m := IO) <| exportOne goal (ctx := ctx) (assumptions := assumptions)
    (alone := true)
  unless has text "-- The query has SMT arrays: `vcProp` quantifies over every `Arr`, `select` and \
      `store` that\n-- satisfy the laws of SMT-LIB's ArraysEx (read over write at the same index \
      and at another\n-- index, extensionality), with an array type that is not empty when its \
      index and value\n-- types are not. A solver can have arrays that these laws do not give \
      (z3 has constant\n-- arrays), so its answer `unsat` does not mean that `vcProp` holds.\n" do
    throwError "{name}: the header does not say that the file binds the arrays, or that the \
      solver's `unsat` does not mean that it holds"
  -- The instance is written with its binder kinds (`arrayInstanceText`).
  unless has text arrayInstanceText do
    throwError "{name}: the guarded instance is not written with its binder kinds: {text}"
  let proposition ← ofExcept (propositionOf text)
  let elaborated ← elabProposition proposition
  unless sameUpToBinderNames (unshare elaborated) (unshare query.validity) do
    throwError "{name}: the exported text elaborates to a different expression"
  if bridge then checkBridge name query elaborated
  return (elaborated, text)

-- A map read after a write, a set membership after an insert, a nested map, and arrays in a
-- quantifier, a function, a definition and an assumption.
#guard_msgs in
run_elab do
  let _ ← arrayExport "readOverWrite" (equality (sel (sto (call a) (call k) (.int 5) ii)
    (call k) .int) (.int 5)) { ufs := .ofArray #[a, k] }
  let ib := arrayOf .int .bool
  let s := constant "s" ib
  let _ ← arrayExport "inserted" (sel (sto (call s) (.int 1) (.bool true) ib) (.int 1) .bool)
    { ufs := .ofArray #[s] }
  let nested := arrayOf .int ii
  let m := constant "m" nested
  let inner := sel (call m) (call k) ii
  let _ ← arrayExport "nested"
    (equality (sel (sel (sto (call m) (call k) (sto inner (.int 0) (.int 7) ii) nested)
      (call k) ii) (.int 0) .int) (.int 7)) { ufs := .ofArray #[m, k] }
  let x : TermVar := { id := "x", ty := ii }
  let f : UF := { id := "f", args := [ii], out := .int }
  let g : IF := { id := "g", args := [x], out := .int, body := sel (.var x) (.int 0) .int }
  let _ ← arrayExport "quantified"
    (.quant .all [x] [] (equality (.app (.uf f) [.var x] .int) (.app (.uf g.toUF) [.var x] .int)))
    { ufs := .ofArray #[f], ifs := .ofArray #[g] }
    [.quant .all [x] [] (equality (.app (.uf f) [.var x] .int) (sel (.var x) (.int 0) .int))]

-- An array query with an integer division has both groups of generated binders: the seven of the
-- array theory first, then `divByZero` and `modByZero` (the one the query does not use as an
-- arrow). The file reads back, compiles alone and bridges: instantiated at `SmtArrayTheory`, what
-- follows the array theory's binders is the translation at `SmtArray`, the division's binders
-- included.
#guard_msgs in
run_elab do
  let n := constant "n" .int
  let quotient : Strata.SMT.Term := .app .div [call n, .int 0] .int
  let (_, text) ← arrayExport "withDivision"
    (equality (sel (sto (call a) (call k) quotient ii) (call k) .int) quotient)
    { ufs := .ofArray #[a, k, n] }
  let [arrayBinders, _] := text.splitOn "∀ («divByZero» : (@Int →\n@Int)),\n"
    | throwError "the file does not bind `divByZero` exactly once: {text}"
  unless arrayBinders.endsWith arrayInstanceText do
    throwError "the binders of the array theory do not stand right before `divByZero`: {text}"

-- The binders are consistent: with the goal `False`, under an assumption that holds of every
-- array `a` (`a[0] = a[0]`, so that the query keeps `a` and its array sort), the file states
-- `False` for every implementation of the laws, and the kernel checks its negation: instantiated
-- at `SmtArrayTheory`, with `a := SmtArray.const 0` and `rfl`, it gives `False`. With the
-- instance unguarded (`Translate.arrayTheoryBinders`) this check would fail, since the
-- instantiation supplies the guarded form only.
#guard_msgs in
run_elab do
  let a0 := sel (call a) (.int 0) .int
  let (elaborated, _) ← arrayExport "falseGoal" (.bool false) { ufs := .ofArray #[a] }
    [equality a0 a0]
  let int := mkConst ``Int
  let element := mkApp3 (.const ``SmtArray.const [0, 0]) int int (toExpr (0 : Int))
  let read := mkAppN (.const ``DenoteTyped.ArrayTheory.select [])
    #[.const ``DenoteTyped.SmtArrayTheory [], int, int, element, toExpr (0 : Int)]
  kernelChecks `refuted_falseGoal (mkForall `h .default elaborated (mkConst ``False))
    (mkLambda `h .default elaborated (mkAppN (.bvar 0)
      (smtArrayFields ++ #[element, mkApp2 (.const ``Eq.refl [1]) int read])))

-- The array theory's binders are outermost and take the names `Arr`, `select`, `store` and
-- `inst`; a sort and symbols of the query with those names are written renamed, and the file
-- reads back, compiles and bridges. The declared sort's own instance takes `inst_1`. The name
-- `const`, which Strata's `ArrayTheory` gives its constant arrays but which binds nothing here,
-- and the name `h` (of the instance's premises, bound inside its type only) are not taken, and a
-- symbol of either name keeps it.
#guard_msgs in
run_elab do
  let arrSort : TermType := .constr "Arr" []
  let ufs := #[a, constant "select" .int, constant "store" .int, constant "inst" arrSort,
    constant "const" .int, constant "h" .int]
  let goal := .app .and [equality (call a) (call a), .app .and [
      equality (call ufs[1]!) (call ufs[2]!), .app .and [equality (call ufs[3]!) (call ufs[3]!),
        equality (call ufs[4]!) (call ufs[5]!)] .bool] .bool] .bool
  let (_, text) ← arrayExport "renamed" goal
    { sorts := .ofArray #[declaredSort "Arr"], ufs := .ofArray ufs }
  for binder in ["∀ («Arr_1» : (Sort 1)),", "∀ («select_1» : @Int),",
      "∀ («store_1» : @Int),", "∀ («inst_2» : «Arr_1»),", "∀ («const» : @Int),",
      "∀ («h» : @Int),"] do
    unless has text s!"\n{binder}\n" do
      throwError "the query's symbol is not bound as `{binder}`: {text}"

-- An array out of nothing comes from the instance and `store`: the file of "some array of `Int`
-- has 1 at index `k`" is proved by the kernel (`oneAtIndex_holds`). A constant array does not:
-- the file of "some array of `Int` is 0 everywhere", which holds with constant arrays, is false,
-- and the kernel checks its negation at a model of the laws and the instance without constant
-- arrays (`zeroEverywhere_false`).
#guard_msgs in
run_elab do
  let x : TermVar := { id := "x", ty := ii }
  let i : TermVar := { id := "i", ty := .int }
  let (oneAt, _) ← arrayExport "oneAtIndex"
    (.quant .exist [x] [] (equality (sel (.var x) (call k) .int) (.int 1))) { ufs := .ofArray #[k] }
  kernelChecks `proved_oneAtIndex oneAt (mkConst ``oneAtIndex_holds)
  let (zero, _) ← arrayExport "zeroEverywhere"
    (.quant .exist [x] [] (.quant .all [i] [] (equality (sel (.var x) (.var i) .int) (.int 0)))) {}
  kernelChecks `refuted_zeroEverywhere (mkForall `h .default zero (mkConst ``False))
    (mkConst ``zeroEverywhere_false)

-- An array of a sort alias, and of an alias of an alias, is read and written: the translator
-- reads the array sort through the aliases' definitions. The files read back and compile alone,
-- and the kernel proves their propositions (`selectThroughAlias_holds`,
-- `storeThroughAliases_holds`). At `SmtArray` the translator reads no array through an alias, so
-- the bridge goes to the translation at `SmtArray` of the same query with its aliases expanded.
#guard_msgs in
run_elab do
  let selectSelf (x : UF) := equality (sel (call x) (.int 0) .int) (sel (call x) (.int 0) .int)
  let x := constant "x" (.constr "A" [])
  let (readThrough, _) ← arrayExport "selectThroughAlias" (selectSelf x)
    { ufs := .ofArray #[x], tySubst := [("A", ii)] } (bridge := false)
  let xExpanded := constant "x" ii
  checkBridge "selectThroughAlias"
    (← prepare { ufs := .ofArray #[xExpanded] } [] (selectSelf xExpanded) [] []) readThrough
  kernelChecks `proved_selectThroughAlias readThrough (mkConst ``selectThroughAlias_holds)
  let storeRead (y : UF) :=
    equality (sel (sto (call y) (.int 0) (.int 1) y.out) (.int 0) .int) (.int 1)
  let y := constant "y" (.constr "B" [])
  let (writeThrough, _) ← arrayExport "storeThroughAliases" (storeRead y)
    { ufs := .ofArray #[y], tySubst := [("A", ii), ("B", .constr "A" [])] } (bridge := false)
  let yExpanded := constant "y" ii
  checkBridge "storeThroughAliases"
    (← prepare { ufs := .ofArray #[yExpanded] } [] (storeRead yExpanded) [] []) writeThrough
  kernelChecks `proved_storeThroughAliases writeThrough (mkConst ``storeThroughAliases_holds)

-- The printer writes a variable whose type starts with an implicit binder with `@`, so that Lean
-- inserts no argument where the text names it, wherever the variable is bound. The translator
-- binds such a variable by `∀` only (the array theory's `select` and `store`), so the expressions
-- here are built by hand: `f : ∀ {α : Type}, α → α` bound by a `fun`, a `let` and a `have`, and
-- used as `f n`. Each text names `f` as `@«f»` and elaborates to the expression it was printed
-- from, also when the type of `f` carries metadata, which the text does not keep.
#guard_msgs in
run_elab do
  let type := mkSort (.succ .zero)
  let poly := Expr.forallE `α type (.forallE `x (.bvar 0) (.bvar 1) .default) .implicit
  let nat := mkConst ``Nat
  -- `f n = n` under `n` and, innermost, `f`.
  let body := mkApp3 (mkConst ``Eq [.succ .zero]) nat (mkApp2 (.bvar 0) nat (.bvar 1)) (.bvar 1)
  -- `∀ (g : ∀ {α : Type}, α → α) (n : Nat), inner`, with `g` given for `f`.
  let under (inner : Expr) := Expr.forallE `g poly (.forallE `n nat inner .default) .default
  -- The three expressions with `f` of type `type`.
  let bound (type : Expr) := [("fun", under (.app (.lam `f type body .default) (.bvar 1))),
    ("let", under (.letE `f type (.bvar 1) body false)),
    ("have", under (.letE `f type (.bvar 1) body true))]
  for (binder, e) in bound poly, (_, annotated) in bound (.mdata {} poly) do
    Meta.check e
    for printed in [e, annotated] do
      let (text, _) ← ofExcept (render (8 * 1024 * 1024) printed)
      unless has text "(@«f» @Nat «n»)" && has text binder do
        throwError "a variable bound by `{binder}` is not written with `@`: {text}"
      unless sameUpToBinderNames (← elabProposition text) e do
        throwError "the text of a variable bound by `{binder}` elaborates to another expression: \
          {text}"

-- A query without an array binds no array theory, and its file has no line about arrays.
#guard_msgs in
run_elab do
  let n := constant "n" .int
  let goal := equality (.app .add [call n, .int 1] .int) (.app .add [.int 1, call n] .int)
  let query ← prepare { ufs := .ofArray #[n] } [] goal [] []
  if _root_.Translate.bindsArrayTheory query.validity then
    throwError "a query without an array binds the array theory"
  let text ← liftM (m := IO) <| exportOne goal (ctx := { ufs := .ofArray #[n] }) (alone := true)
  if has text "SMT arrays" || has text "«Arr»" then
    throwError "the file of a query without an array speaks of arrays: {text}"
