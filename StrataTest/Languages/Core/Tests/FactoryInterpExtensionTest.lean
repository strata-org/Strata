/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core.FactoryInterp

/-! # The model of Core's built-ins over an extension

* With no extension, a type constructor Core does not interpret is `Unit`, in the model and in
  `Core.factoryInterp`.
* An extension gives those type constructors their carriers: here a pair is Lean's product, and
  the carriers of maps and sequences over pairs are built from it; the real operations keep their
  meaning.
* `consistent_of_agrees` applies to an interpretation that gives a function Core does not declare
  a meaning of its own: here the first projection of a pair, a name shown not to be a built-in
  by the kernel.
* An extension's meaning of a constructor is the value of a datatype literal built with it.
* A generic extension reads a datatype's field with Core's clauses (`Carrier.mono`) over the
  carriers of the datatypes declared before it: here `Foo a` has a field `Map a Bar`. -/

namespace FactoryInterpExtensionTest

open Lambda Core Core.FactoryInterpModel

-- No extension.
example : tcInterp "Pair" [.int, .bool] = Unit := rfl
example : factoryInterp.tcInterp "Pair" [.int, .bool] = Unit := rfl

section

/-- Pairs as Lean's products, every other type constructor Core does not interpret `Unit`. -/
local instance pairs : Extension where
  carrier
    | "Pair", [A, B] => A × B
    | _, _ => Unit
  nonempty n Xs h := by
    split
    · exact ⟨(Classical.choice (h _ (by simp)), Classical.choice (h _ (by simp)))⟩
    · exact ⟨()⟩

-- The extension's carriers, and the built-in carriers over them.
example : tcInterp "Pair" [.int, .bool] = (Int × Bool) := rfl
example : Carrier (.tcons "Map" [.int, .tcons "Pair" [.int, .bool]]) = (Int → Int × Bool) := rfl
example : Carrier (.tcons "Sequence" [.tcons "Pair" [.string, .int]]) =
    List (Strata.SmtStr × Int) := rfl
example : tcInterp "Other" [.int] = Unit := rfl

/-- The real operations mean what they mean without the extension. -/
example (x y : Strata.Util.Real) :
    (opInterp "Real.Add" (realBinSort .real) : Strata.Util.Real → Strata.Util.Real → Strata.Util.Real)
      x y = x + y := by
  rw [FactoryInterpModel.realsAsReal.add]

/-- The sort `Pair int bool → int`. -/
abbrev fstSort : LSort := .tcons "arrow" [.tcons "Pair" [.int, .bool], .int]

/-- The model's meanings of the built-ins, and the first projection for `Pair.fst` at
`fstSort`: a meaning the model does not give it. -/
noncomputable def withFst : OpInterp tcInterp := fun name s =>
  if name ∈ Core.Factory then opInterp name s
  else if h : name = "Pair.fst" ∧ s = fstSort then h.2 ▸ (Prod.fst : Int × Bool → Int)
  else opInterp name s

/-- `Pair.fst` is not a built-in, by the kernel over the built-ins' names. -/
private theorem pairFst_not_builtin : "Pair.fst" ∉ Core.Factory :=
  not_mem_factory_of_names (by decide +kernel)

example : withFst "Pair.fst" fstSort = (Prod.fst : Int × Bool → Int) := by
  simp [withFst, pairFst_not_builtin]
  rfl

/-- `withFst` interprets `Core.Factory` consistently and satisfies its axioms. -/
example :
    FactoryG.InterpConsistent tcInterp withFst Core.Factory ∧
      FactoryG.AxiomsSatisfied tcInterp withFst Core.Factory :=
  consistent_of_agrees withFst fun name hn => by funext s; simp [withFst, hn]

section

/-- The sort `Pair int bool`. -/
abbrev pairSort : LSort := .tcons "Pair" [.int, .bool]

/-- The sort `int → bool → Pair int bool` of `Pair.mk`. -/
abbrev mkSort : LSort := LSort.mkArrow pairSort [.int, .bool]

/-- `Pair.mk` at `mkSort` is the pairing function; the extension gives no other function a
meaning. -/
local instance pairMk : ExtensionOp where
  op name s :=
    if h : name = "Pair.mk" ∧ s = mkSort then some (h.2 ▸ (Prod.mk : Int → Bool → Int × Bool))
    else Option.none

/-- A datatype literal is the extension's meaning of its constructor applied to the values of
its arguments. -/
example :
    constVal tcInterp opInterp pairSort
        (.dataConst "Pair.mk" [.int, .bool] pairSort #[.intConst 1, .boolConst true]) =
      some ((1, true) : Int × Bool) := by
  rw [constVal_dataConst _ _ _ _ (by decide)]
  simp only [constValArgs, constVal_intConst, constVal_boolConst, Option.map_some]
  rw [opInterp_of_not_mem (not_mem_factory_of_names (by decide +kernel))]
  rfl

end

end

-- A type constructor's carrier is `Carrier.head` over the extension, by definition.
example (n : String) (ss : List LSort) :
    Carrier (.tcons n ss) = Carrier.head Extension.carrier n (Carrier.args ss) := rfl

section

/-- The carriers of the datatypes declared before `Foo`: `Bar` alone. -/
private def barOnly : String → List Type → Type
  | "Bar", [] => Bool × Int
  | _, _ => Unit

/-- `barOnly`'s carriers are inhabited. -/
private theorem barOnly_nonempty : ∀ n Xs, (∀ X ∈ Xs, Nonempty X) → Nonempty (barOnly n Xs) := by
  intro n Xs _
  unfold barOnly
  split
  · exact ⟨(false, 0)⟩
  · exact ⟨()⟩

/-- The field type `Map a Bar`. -/
abbrev fooField : LMonoTy := .tcons "Map" [.ftvar "a", .tcons "Bar" []]

/-- `Foo a`, whose one field is `Map a Bar`, read with Core's clauses over `barOnly`. -/
local instance foo : Extension where
  carrier
    | "Foo", [A] => Carrier.mono barOnly (fun _ => A) fooField
    | n, Xs => barOnly n Xs
  nonempty n Xs h := by
    split
    · exact Carrier.mono_nonempty barOnly_nonempty (fun _ => h _ (by simp)) _
    · exact barOnly_nonempty _ _ h

example : Carrier (.tcons "Foo" [.int]) = (Int → Bool × Int) := rfl
example : Carrier (.tcons "Sequence" [.tcons "Foo" [.tcons "Bar" []]]) =
    List (Bool × Int → Bool × Int) := rfl

/-- An instance of the field type has the carrier of the field type at its variables' carriers. -/
example : Carrier (fooField.substTyVars fun _ => .int) =
    Carrier.mono Extension.carrier (fun _ => Int) fooField :=
  carrier_substTyVars _ _

end

/--
info: 'Core.FactoryInterpModel.consistent_of_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms consistent_of_agrees

/--
info: 'Core.FactoryInterpModel.carrier_substTyVars' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms carrier_substTyVars

end FactoryInterpExtensionTest
