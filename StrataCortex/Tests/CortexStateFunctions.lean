/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import Strata.Languages.Cortex.TypeCheck

/-!
# Functions that read state: the checks of `TypeCheck.timeCheck` and the route's refusal

Each test builds a Cortex program with state-reading functions and pins the result of
`TypeCheck.timeCheck` on it: the body of a state-reading function reads only its inputs, the heap
and the globals it declares, which are globals of the program; no two functions share a name
(a function, a state-reading function `f` or its Core function `f$heap`); a call of `f` has as
many arguments as `f` has inputs and no program names `f$heap`. The route to Core refuses every
program with a state-reading function (`UnorderedProgram.timeBinderRefusal?`).
-/

open Cortex Lambda

/-- The result of a check, as `ok` or its message. -/
meta def msg (r : Except String Unit) : String :=
  match r with
  | .ok _ => "ok"
  | .error e => e

/-- The read of the variable `x` at the type `int`. -/
meta def rd (x : String) : Expr := .read Core.coreLoc (.var ⟨x, ()⟩) (some .int)

/-- The operator `o` applied to the arguments `as`. -/
meta def call (o : String) (as : List Expr) : Expr :=
  LExpr.mkApp Core.coreLoc (.op Core.coreLoc ⟨o, ()⟩ none) as

/-- The state-reading function `f` of the integer input `x`, reading the globals `gs`. -/
meta def sf (f : String) (body : Expr) (gs : List String := []) : StateFunc :=
  { name := f, inputs := [(⟨"x", ()⟩, .int)], output := .int,
    globals := gs.map fun g => (⟨g, ()⟩, .int), body }

/-- The program with the state-reading functions `fs`, the integer globals `gs` and no
procedures. -/
meta def prog (fs : List StateFunc) (gs : List String := []) : UnorderedProgram :=
  { composites := [], procedures := [], stateFunctions := fs,
    globals := gs.map fun g => (⟨g, ()⟩, .forAll [] .int) }

-- A body that reads its input and a declared global of the program.
#guard msg (TypeCheck.timeCheck (prog [sf "f" (call "Int.Add" [rd "x", rd "g"]) ["g"]] ["g"]))
  == "ok"

-- A body that reads a variable that is neither an input nor a declared global.
#guard msg (TypeCheck.timeCheck (prog [sf "f" (rd "y")]))
  == "function f: the body reads a variable that is not an input or a global it declares"

-- A declared global that is not a global of the program.
#guard msg (TypeCheck.timeCheck (prog [sf "f" (rd "x") ["g"]]))
  == "function f: a global it reads is not a global of the program at its type"

-- A declared global that is a global of the program at another type.
#guard msg (TypeCheck.timeCheck { prog [sf "f" (rd "x") ["g"]] with
    globals := [(⟨"g", ()⟩, .forAll [] .bool)] })
  == "function f: a global it reads is not a global of the program at its type"

-- Two state-reading functions with one name.
#guard msg (TypeCheck.timeCheck (prog [sf "f" (rd "x"), sf "f" (rd "x")]))
  == "two functions have the same name (a function, a state-reading function or its f$heap)"

-- A state-reading function named as the Core function of another.
#guard msg (TypeCheck.timeCheck (prog [sf "f" (rd "x"), sf "f$heap" (rd "x")]))
  == "two functions have the same name (a function, a state-reading function or its f$heap)"

-- A call of a state-reading function with the number of its inputs.
#guard msg (TypeCheck.timeCheck (prog [sf "f" (rd "x"), sf "g" (call "f" [rd "x"])])) == "ok"

-- A call of a state-reading function with too few arguments.
#guard msg (TypeCheck.timeCheck (prog [sf "f" (rd "x"), sf "g" (call "f" [])]))
  == "function g: a call of a state-reading function has the wrong number of arguments, or \
    names its function f$heap"

-- A body that names the Core function `f$heap` of a state-reading function.
#guard msg (TypeCheck.timeCheck (prog [sf "f" (rd "x"), sf "g" (call "f$heap" [rd "x"])]))
  == "function g: a call of a state-reading function has the wrong number of arguments, or \
    names its function f$heap"

-- A body with a time binder: typed through its elaboration, it has a node of type `T A`.
#guard msg (TypeCheck.timeCheck
    (prog [sf "f" (.read Core.coreLoc (.stateAt (rd "x") .entry) none)]))
  == "function f: the body has a time binder"

-- The route to Core refuses a program with a state-reading function, and accepts one without.
#guard (prog [sf "f" (rd "x")]).timeBinderRefusal?
  == some "the program has a state-reading function, which the route to Core does not lower"
#guard (prog []).timeBinderRefusal? == none

/-- The result of the type checker, as `ok` or its message. -/
meta def runMsg (p : UnorderedProgram) : String :=
  match TypeCheck.run .source p with
  | .ok _ => "ok"
  | .error e => e

-- The type checker refuses a state-reading function named as an operator of the context.
#guard runMsg (prog [sf "Int.Add" (rd "x")])
  == "function Int.Add: a function or an operator of the context has its name"

-- The type checker accepts a state-reading function whose body is typed at its output.
#guard runMsg (prog [sf "f" (call "Int.Add" [rd "x", rd "x"])]) == "ok"
