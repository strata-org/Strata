/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Cortex.HeapExplicit

/-!
# The field writes `HeapExplicit` emits

`HeapExplicit` lowers a field write `o.f := e` to `$heap$obj := o`, the assertion of the
constraint of the field's declared type on `e`, and `$heap := Heap.write($heap, $heap$obj, C.f,
e)`. It declares no temporary for the value, so a write whose value has no default, such as a
value of a type variable or of a constrained type whose constraint no value meets, costs nothing
until it runs, and a write in a loop runs on every iteration. The new entry block declares only
the receiver temporary `$heap$obj`.
-/

namespace Cortex.HeapExplicitWritesTest

open Imperative Lambda Cortex

/-- A short description of a command: the kind, and the variable or the label. -/
meta def describe : IRCmd → String
  | .cmd (.init x _ .nondet _) => s!"init {x.name} := *"
  | .cmd (.init x _ (.det _) _) => s!"init {x.name}"
  | .cmd (.set x _ _) => s!"set {x.name}"
  | .cmd (.assert l _ _) => s!"assert {l}"
  | .cmd (.assume l _ _) => s!"assume {l}"
  | _ => "other"

/-- The write `o.f := o` of the field `f` of the class `C`. -/
meta def write : IRCmd := .writeField (mkFvar "o") ⟨"C", "f"⟩ (mkFvar "o") .empty

/-- `p(o : C)`, whose body runs `blocks` from the block `l`. -/
meta def proc (blocks : List (String × LBlock)) : Procedure :=
  { name := "p", inputs := [(⟨"o", ()⟩, .forAll [] (.tcons "C" []))], outputs := [],
    throws := none, body := some ⟨{ entry := "l", blocks }, [], false, []⟩ }

/-- The block `l` of one write, which ends. -/
meta def oneWrite : List (String × LBlock) :=
  [("l", { cmds := [write], transfer := .finish .empty })]

/-- The class `C` with one field `f` of type `t`. -/
meta def cls (t : LMonoTy) : CompositeDecl :=
  { name := "C", extending := [], fields := [{ name := "f", ty := .forAll [] t }] }

/-- The constrained type `C` over `Ref`, the class `C` after `ExposeRef`. -/
meta def refC : ConstrainedDecl :=
  { name := "C", base := .forAll [] Sem.refTy, binder := ⟨"x", ()⟩,
    constraint := .boolConst Core.coreLoc true }

/-- The commands of each block of the lowered `p`, the new entry block first, or the pass's
error, with the class `C` erasing to `Ref` as after `ExposeRef`. -/
meta def lowered (Γ : UnorderedProgram) : List (List String) :=
  match HeapExplicit.run { Γ with constrained := refC :: Γ.constrained } with
  | .ok Γ' => match (Γ'.procedures.find? (·.name == "p")).bind (·.body) with
    | some b => b.cfg.blocks.map fun (_, blk) => blk.cmds.map describe
    | none => [["no body"]]
  | .error e => [[e]]

-- A field of a type variable: the write has no value temporary to declare, and no constraint.
#guard lowered { composites := [cls (.ftvar "a")], procedures := [proc oneWrite] } ==
  [["init $heap$obj := *"], ["set $heap$obj", "set $heap"]]

/-- The constrained type `N` over itself, whose constraint no value meets. -/
meta def selfBased : ConstrainedDecl :=
  { name := "N", base := .forAll [] (.tcons "N" []), binder := ⟨"x", ()⟩,
    constraint := .boolConst Core.coreLoc false }

-- A field of the constrained type `N`: the write asserts `N`'s constraint on the value written,
-- and the entry block assumes nothing of `N`.
#guard lowered
    { composites := [cls (.tcons "N" [])], constrained := [selfBased],
      procedures := [proc oneWrite] } ==
  [["init $heap$obj := *"], ["set $heap$obj", "assert constraint_N", "set $heap"]]

/-- The block `l` of one write, which jumps back to itself or ends. -/
meta def loop : List (String × LBlock) :=
  [("l", { cmds := [write], transfer := .condGoto (mkFvar "b") "l" "end" .empty }),
   ("end", { cmds := [], transfer := .finish .empty })]

-- A write in a loop: the loop's block declares nothing, so it runs on every iteration.
#guard lowered { composites := [cls .int], procedures := [proc loop] } ==
  [["init $heap$obj := *"], ["set $heap$obj", "set $heap"], []]

end Cortex.HeapExplicitWritesTest
