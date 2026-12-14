/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataCortex.Implementation.Interpret
meta import StrataCortex.Tests.Util.TestCortex

/-!
# The interpreter's heap

The Cortex interpreter keeps its heap (`Cortex.HState`) in its monad state and runs each heap command as a function of
`Cortex.HState` applied to it. The functions first, then single heap commands run on a heap given by hand: a reference
to an address that no allocation gave is dangling, which no program can build, since the reference vocabulary is
internal.
-/

open Strata Cortex.Wire Cortex.TestCortex

namespace Cortex.HeapStateTest

meta def v : FieldRef := ⟨"Node", "v"⟩

meta def node : Obj := { type := tcon "Node", fields := fun r => if r = v then some (intLit 0) else none }

meta def cells : Obj := { type := arrayTy .int, fields := fun _ => none, elems := some #[intLit 0, intLit 0] }

-- Allocation takes the next address, and the field and element functions work on the object there.
#guard (({} : HState).alloc node).2 == 0
#guard ((({} : HState).alloc node).1.alloc node).2 == 1
#guard ((({} : HState).alloc node).1.readField? 0 v) == some (intLit 0)
#guard ((({} : HState).alloc node).1.readField? 1 v).isNone
#guard ((({} : HState).alloc node).1.readField? 0 ⟨"Node", "w"⟩).isNone
#guard (((({} : HState).alloc node).1.writeField? 0 v (intLit 3)).bind (·.readField? 0 v)) == some (intLit 3)
#guard ((({} : HState).alloc node).1.writeField? 1 v (intLit 3)).isNone
#guard (((({} : HState).alloc node).1.writeField? 0 ⟨"Node", "w"⟩ (intLit 3)).bind (·.readField? 0 ⟨"Node", "w"⟩)) ==
  some (intLit 3)
#guard ((({} : HState).alloc cells).1.length? 0) == some 2
#guard ((({} : HState).alloc node).1.length? 0).isNone
#guard ((({} : HState).alloc cells).1.readElem? 0 1) == some (intLit 0)
#guard ((({} : HState).alloc cells).1.readElem? 0 2).isNone
#guard ((({} : HState).alloc cells).1.readElem? 0 (-1)).isNone
#guard (((({} : HState).alloc cells).1.writeElem? 0 1 (intLit 5)).bind (·.readElem? 0 1)) == some (intLit 5)
#guard ((({} : HState).alloc cells).1.writeElem? 0 2 (intLit 5)).isNone

-- A reference is `$MkComposite(address, tag)`; `noObject` has a negative address, so none.
#guard refAddr? (compositeRef 7 "Node") == some 7
#guard refTag? (compositeRef 7 "Node") == some "Node"
#guard refTag? (compositeRef 7 "Array$int") == some "Array$int"
#guard (refAddr? noObject).isNone
#guard refAddrInt? noObject == some (-1)
#guard refTag? noObject == some noObjectTag

meta def nodeProgram : Wire.Program :=
  { composites := [{ name := "Node", extending := [], fields := [{ name := "v", ty := .int }] }], constrained := [],
    procedures := [entry "e" 1 [.init "x" (.named "Node") none (at_ 1), .init "t" .int none (at_ 1)]] }

/-- Run `c` on the heap `hs`, with `x` holding the reference `r` and `t` the integer 0, in the program of
`nodeProgram`: how it ended, and the value of `t` and of the field `v` of the object at address 7 after it. -/
meta def runOn (hs : HState) (r : Expr) (c : IRCmd) : IO Unit := do
  let m ← IO.ofExcept ((Cortex.wireToCortex nodeProgram).mapError (s!"{·}"))
  let m ← IO.ofExcept ((Cortex.Cleanup.run m).mapError (s!"{·}"))
  let p ← IO.ofExcept ((TypeCheck.run .source m).mapError (s!"{·}"))
  let F ← IO.ofExcept ((Interp.programFactory p).mapError (·.message))
  let σ := Interp.Store.empty.bindPositional [⟨"x", ()⟩, ⟨"t", ()⟩] [r, intLit 0]
  let (res, st) := (((Interp.extCmd p 1000 F σ c : Interp.HostM Interp.Store).run (Interp.HostCfg.ofProg p (Interp.defaultValue p))).run).run
    { hs }
  match res with
  | .error e => IO.println s!"stops: {cortexStopMessage e}"
  | .ok σ' =>
    IO.println s!"t = {(σ'.get ⟨"t", ()⟩).map (fun e => Std.format e)}, v = {((st.hs.readField? 7 v).map (fun e => Std.format e))}"

meta def at7 : HState := { heap := fun a => if a = 7 then some node else none, next := 8 }

meta def readV : IRCmd := .readField ⟨"t", ()⟩ (mkFvar "x") v .empty
meta def writeV : IRCmd := .writeField (mkFvar "x") v (intLit 4) .empty

/-- info: stops: dangling-reference: a reference to no object -/
#guard_msgs in
#eval runOn {} (compositeRef 7 "Node") readV

/-- info: stops: dangling-reference: a reference to no object -/
#guard_msgs in
#eval runOn {} (compositeRef 7 "Node") writeV

/-- info: stops: dangling-reference: a reference to no object -/
#guard_msgs in
#eval runOn at7 noObject readV

/--
info: t = (some 0), v = (some 0)
-/
#guard_msgs in
#eval runOn at7 (compositeRef 7 "Node") readV

/--
info: t = (some 0), v = (some 4)
-/
#guard_msgs in
#eval runOn at7 (compositeRef 7 "Node") writeV

/-- info: stops: the object has no field Node.w -/
#guard_msgs in
#eval runOn at7 (compositeRef 7 "Node") (.readField ⟨"t", ()⟩ (mkFvar "x") ⟨"Node", "w"⟩ .empty)

/-- info: stops: the object has no field Node.w -/
#guard_msgs in
#eval runOn at7 (compositeRef 7 "Node") (.writeField (mkFvar "x") ⟨"Node", "w"⟩ (intLit 4) .empty)

/-! A field that `Node` declares but that holds no value, as a field whose type has no default value
(`initialFields`) holds none after `new`: a read stops the run, and a write sets it. -/

meta def unsetAt7 : HState := { heap := fun a => if a = 7 then some { node with fields := fun _ => none } else none, next := 8 }

/--
info: stops: no-model: the field Node.v is read before it is written, and its type has no default value
-/
#guard_msgs in
#eval runOn unsetAt7 (compositeRef 7 "Node") readV

/--
info: t = (some 0), v = (some 4)
-/
#guard_msgs in
#eval runOn unsetAt7 (compositeRef 7 "Node") writeV

/-! A new object holds the default of each field that has one; a field whose type has none, such
as a type the program does not declare, holds no value. -/

/-- `prog` with the class `Holder`, whose field `p` has the type `Wrap`, which `prog` does not
declare, and whose field `i` is an `int`. -/
meta def withHolder (prog : UnorderedProgram) : UnorderedProgram :=
  { prog with composites := prog.composites ++
    [{ name := "Holder", extending := [], fields := [{ name := "p", ty := mono (tcon "Wrap") }, { name := "i", ty := mono .int }] }] }

/-- The program of `w`, after the cleanup. -/
meta def programOf (w : Wire.Program) : Option UnorderedProgram :=
  (Cortex.wireToCortex w).toOption.bind fun m => (Cortex.Cleanup.run m).toOption

#guard (programOf nodeProgram).any fun p => ((newObject (withHolder p) "Holder").fields ⟨"Holder", "p"⟩).isNone
#guard (programOf nodeProgram).any fun p =>
  (newObject (withHolder p) "Holder").fields ⟨"Holder", "i"⟩ == some (intLit 0)

end Cortex.HeapStateTest
