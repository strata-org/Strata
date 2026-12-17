/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Cortex.HeapExplicit.HeapExplicit

/-!
# The object assumptions `HeapExplicit` emits

`HeapExplicit` emits, after a nondeterministic write of a variable of the object type
`$Composite`, a local, a parameter or a global, the assumption that its value is allocated in
`$heap`, and gives every procedure but an entry procedure the free preconditions that its object
inputs are allocated, and the free postconditions that its object outputs are allocated, that
`$heap` grows `old $heap`, and that `$heap` is closed.
-/

namespace Cortex.HeapExplicitAssumptionsTest

open Imperative Lambda Cortex

/-- The type of objects, `$Composite`. -/
meta def refT : Core.Expression.Ty := .forAll [] (.tcons "$Composite" [])

/-- The type `int`. -/
meta def intT : Core.Expression.Ty := .forAll [] .int

/-- A short description of a command: the kind, and the variable or the label. -/
meta def describe : IRCmd → String
  | .cmd (.init x _ .nondet _) => s!"init {x.name} := *"
  | .cmd (.init x _ (.det _) _) => s!"init {x.name}"
  | .cmd (.set x .nondet _) => s!"set {x.identOf.name} := *"
  | .cmd (.set x (.det _) _) => s!"set {x.identOf.name}"
  | .cmd (.assume l (.app _ (.app _ _ (.eq _ (.read _ (.var x) _) _)) _) _) =>
    s!"assume {l} {x.name}"
  | .cmd (.assume l (.app _ _ (.read _ (.var x) _)) _) => s!"assume {l} {x.name}"
  | .cmd (.assume l _ _) => s!"assume {l}"
  | _ => "other"

/-- A body of one block running `cmds`. -/
meta def oneBlock (cmds : List IRCmd) : Body :=
  ⟨{ entry := "l", blocks := [("l", { cmds, transfer := .finish .empty })] }, [], false, []⟩

/-- `p(a : $Composite) returns (r : $Composite)`: declares `x : $Composite` and `n : int` without
values, and gives `r` and `n` arbitrary values. -/
meta def havocs : Procedure :=
  { name := "p", inputs := [(⟨"a", ()⟩, refT)], outputs := [(⟨"r", ()⟩, refT)], throws := none,
    body := some (oneBlock [
      .cmd (.init ⟨"x", ()⟩ refT .nondet .empty), .cmd (.init ⟨"n", ()⟩ intT .nondet .empty),
      .cmd (.set (.var ⟨"r", ()⟩) .nondet .empty), .cmd (.set (.var ⟨"n", ()⟩) .nondet .empty)]) }

/-- `q(a : $Composite) returns (r : $Composite, k : int)`, without a body. -/
meta def abstractQ : Procedure :=
  { name := "q", inputs := [(⟨"a", ()⟩, refT)],
    outputs := [(⟨"r", ()⟩, refT), (⟨"k", ()⟩, intT)], throws := none, body := none,
    modifies := some [] }

/-- The output of the pass on the program of `havocs` and `abstractQ`. -/
meta def out : Except String UnorderedProgram :=
  HeapExplicit.run { composites := [], procedures := [havocs, abstractQ] }

/-- The commands of the lowered `p`, after the new entry block. -/
meta def havocsCmds : List String :=
  match out with
  | .ok Γ' => match (Γ'.procedures.find? (·.name == "p")).bind (·.body) with
    | some b => (b.cfg.blocks.drop 1).flatMap fun (_, blk) => blk.cmds.map describe
    | none => ["no body"]
  | .error e => [e]

-- An arbitrary value of `x : $Composite` and of the object output `r` is assumed
-- allocated; one of `n : int` is not.
#guard havocsCmds ==
  ["init x := *", "assume allocated x", "init n := *", "set r := *", "assume allocated r",
    "set n := *"]

/-- The labels of the postconditions of the procedure `n` in the output, and whether each is
free. -/
meta def ensuresOf (n : String) : List (String × Bool) :=
  match out with
  | .ok Γ' => ((Γ'.procedures.find? (·.name == n)).map fun q =>
      q.ensures.map fun e => (e.label, e.free)).getD []
  | .error _ => []

/-- Whether each precondition of the procedure `n` in the output is free. -/
meta def requiresOf (n : String) : List Bool :=
  match out with
  | .ok Γ' => ((Γ'.procedures.find? (·.name == n)).map fun q => q.requires.map (·.free)).getD []
  | .error _ => []

-- `q`'s object output `r` is allocated, `$heap` grows and is closed; `k : int`
-- gets nothing.
/-- info: [("Heap.safe_r", true), ("Heap.grows", true), ("Heap.closed", true)] -/
#guard_msgs in
#eval ensuresOf "q"

-- The procedure `p` with a body gets the same free postconditions for its object output.
/-- info: [("Heap.safe_r", true), ("Heap.grows", true), ("Heap.closed", true)] -/
#guard_msgs in
#eval ensuresOf "p"

/-- `q` with a postcondition of its own labelled `Heap.grows`. -/
meta def labelled : Procedure :=
  { abstractQ with name := "q2", ensures := [{ label := "Heap.grows", cond := tt }] }

-- The pass's postconditions take labels that `q2`'s own postconditions do not use.
#guard match HeapExplicit.run { composites := [], procedures := [labelled] } with
  | .ok Γ' => ((Γ'.procedures.find? (·.name == "q2")).map fun q =>
      q.ensures.map (·.label)) == some ["Heap.grows", "Heap.safe_r", "Heap.grows1", "Heap.closed"]
  | .error _ => false

-- Both get one free precondition, for their object input `a`.
#guard requiresOf "p" == [true] && requiresOf "q" == [true]

/-- `h()`: gives the globals `g : $Composite` and `m : int` arbitrary values. -/
meta def havocsGlobals : Procedure :=
  { name := "h", inputs := [], outputs := [], throws := none,
    body := some (oneBlock [.cmd (.set (.var ⟨"g", ()⟩) .nondet .empty),
      .cmd (.set (.var ⟨"m", ()⟩) .nondet .empty)]) }

/-- The program of `havocsGlobals`, with the globals `g : $Composite` and `m : int`. -/
meta def globalsProg : UnorderedProgram :=
  { composites := [], procedures := [havocsGlobals],
    globals := [(⟨"g", ()⟩, refT), (⟨"m", ()⟩, intT)] }

-- An arbitrary value of the global `g : $Composite` is assumed allocated; one of the global
-- `m : int` is not.
#guard match HeapExplicit.run globalsProg with
  | .ok Γ' => ((Γ'.procedures.find? (·.name == "h")).bind (·.body)).map (fun b =>
      (b.cfg.blocks.drop 1).flatMap fun (_, blk) => blk.cmds.map describe) ==
      some ["set g := *", "assume allocated g", "set m := *"]
  | .error _ => false

end Cortex.HeapExplicitAssumptionsTest
