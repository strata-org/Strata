/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core.Monadic
import StrataTest.Languages.Core.Monadic.ExecTest
import Strata.Languages.Core.InterpreterEvalSound

/-! # Body-mode calls of opaque, abstract and polymorphic callees

In body mode a call of an opaque callee (a body marked opaque, or an abstract body) runs as the
callee's contract, as `EvalCmdExtE.call_abstract_sem` does: the body is not run, the output
formals are havocked, and every postcondition is assumed. A call of a polymorphic procedure runs
the procedure instantiated at the call's type arguments (`Calls.typeInstantiatedCallee`). The
tests run such calls with the executable runtime, and transfer a terminating run to the
reference relation (`run_relational`).
-/

namespace Core.Monadic.CallKinds.Test

open Core Core.Monadic Core.Monadic.Exec Core.Monadic.Exec.Test
open Imperative hiding CallMode
open Imperative.Monadic Strata.Semantics.Monadic

/-- The postcondition `y > x`. -/
def postGt : ListMap String (Check Expression) := [("post", chkE (bin intGtOp (fv "y") (fv "x")))]

/-- A callee whose body, marked opaque, writes `99` to its output, with postcondition `y > x`. -/
def pOpq : Program := { decls := [mkProc "c" (.structured [setS "y" (iC 99)] true) [] postGt] }

/-- A callee with no body and postcondition `y > x`. -/
def pAbs : Program := { decls := [mkProc "c" .abstract [] postGt] }

-- The opaque callee's body is not run: its output takes the havoc value `10`, which meets the
-- assumed postcondition.
#guard let r := runB pOpq (caller "c" 5) (orc (iC 10) false) (ns := ["r"])
  tag r == "normal" && intOf r "r" == some 10

-- The havoc value `0` violates the assumed postcondition `0 > 5`: the run is blocked at it.
#guard let r := runB pOpq (caller "c" 5) (orc (iC 0) false) (ns := ["r"])
  tag r == "blocked" && labels r == ["post"]

-- The abstract callee runs as its contract in the same way.
#guard let r := runB pAbs (caller "c" 5) (orc (iC 10) false) (ns := ["r"])
  tag r == "normal" && intOf r "r" == some 10

#guard tag (runB pAbs (caller "c" 5) (orc (iC 0) false) (ns := ["r"])) == "blocked"

-- A havoc value of another type than the output's value gives no write-back: the output keeps
-- its current value `0`, which violates the assumed postcondition `0 > 5`.
#guard let r := runB pAbs (caller "c" 5) (orc (bC true) false) (ns := ["r"])
  tag r == "blocked" && labels r == ["post"]

/-- A callee `c(x : int) returns (y : int, z : bool)` with the given body and no contract. -/
def pTwo (body : Procedure.Body) : Program :=
  let hdr : Procedure.Header :=
    { name := v "c", typeArgs := [], inputs := [(v "x", .int)],
      outputs := [(v "y", .int), (v "z", .bool)] }
  let proc : Procedure :=
    { header := hdr, spec := { preconditions := [], postconditions := [] }, body := body }
  { decls := [.proc proc .empty] }

/-- The call `r, b := c(5)`. -/
def callTwo : Statement :=
  Statement.call "c" none [.inArg (iC 5), .outArg (v "r"), .outArg (v "b")] #[]

/-- The start environment over `Core.Factory` binding `r` to `0` and `b` to `false`. -/
def ρTwo : REnv Expression ExecRuntime :=
  ⟨fun x => if x == v "r" then some (iC 0) else if x == v "b" then some (bC false) else none,
    Core.Factory⟩

/-- The Boolean value of variable `n` at the end of a finished run. -/
def boolOf (r : Res) (n : String) : Option Bool :=
  match r with
  | some (.ok o, _) => match o.env.store (v n) with
    | some (.const _ (.boolConst b)) => some b
    | _ => none
  | _ => none

-- Outputs of different types: the constant oracle `ω0` (`0`) has no type of the `bool` output's
-- value, so the havoc candidates give no write-back, and the outputs keep their current values.
-- An abstract callee and an opaque body run as in contract mode.
#guard [pTwo .abstract, pTwo (.structured [] true)].all fun p =>
  [run p .body "main" 1000 callTwo ρTwo ω0, run p .contract "main" 1000 callTwo ρTwo ω0].all
    fun r => tag r == "normal" && intOf r "r" == some 0 && boolOf r "b" == some Bool.false

/-- The polymorphic identity `id<a>(x : a) returns (y : a) { y := x }`. -/
def pId : Program :=
  let hdr : Procedure.Header :=
    { name := v "id", typeArgs := ["a"], inputs := [(v "x", .ftvar "a")],
      outputs := [(v "y", .ftvar "a")] }
  let proc : Procedure :=
    { header := hdr, spec := { preconditions := [], postconditions := [] },
      body := .structured [setS "y" (fv "x")] false }
  { decls := [.proc proc .empty] }

/-- The call `r := id<tys>(5)`. -/
def callId (tys : Option (List Expression.Ty)) : Statement :=
  Statement.call "id" tys [.inArg (iC 5), .outArg (v "r")] #[]

-- The call at type argument `int` runs `id` instantiated at `int`.
#guard let r := runB pId (callId (some [intTy])) (ns := ["r"])
  tag r == "normal" && intOf r "r" == some 5

-- The polymorphic `id` called without type arguments has no callee: the run is stuck.
#guard tag (runB pId (callId none) (ns := ["r"])) == "stuck"

/-- A terminating executable body-mode run of `r := c(5)` with the abstract callee `c` is matched
    by a terminating run of the reference relation, which runs the call as the callee's contract,
    to an environment agreeing with the executable one. -/
example (F : Expression.Factory) (hF : F.factory = Core.Factory) (ρ : Imperative.Env Expression)
    (hρ : EnvAgrees F (ρWith ["r"]) ρ) (ω : Oracle Expression ExecRuntime)
    (hwf : WellFormedSemanticEvalVar (P := Expression) ρ.factory)
    (ρe' : REnv Expression ExecRuntime) (se : MState Expression ExecRuntime)
    (hrun : run pAbs .body "main" 1000 (caller "c" 5) (ρWith ["r"]) ω =
      some (.ok (.normal ρe'), se)) :
    ∃ ρ' tr, CoreStepStarE pAbs.findProcByString? (.stmt (caller "c" 5) ρ) tr (.terminal ρ') ∧
      EnvAgrees F ρe' ρ' :=
  run_relational pAbs "main" 1000 F (boundedEvalSoundAt_coreFactory F hF) (caller "c" 5)
    (ρWith ["r"]) ρ hρ hwf ω ρe' se hrun

/-- A terminating executable body-mode run of `r := id<int>(5)` is matched by a terminating run
    of the reference relation, which runs `id` instantiated at `int`, to an environment agreeing
    with the executable one. -/
example (F : Expression.Factory) (hF : F.factory = Core.Factory) (ρ : Imperative.Env Expression)
    (hρ : EnvAgrees F (ρWith ["r"]) ρ) (ω : Oracle Expression ExecRuntime)
    (hwf : WellFormedSemanticEvalVar (P := Expression) ρ.factory)
    (ρe' : REnv Expression ExecRuntime) (se : MState Expression ExecRuntime)
    (hrun : run pId .body "main" 1000 (callId (some [intTy])) (ρWith ["r"]) ω =
      some (.ok (.normal ρe'), se)) :
    ∃ ρ' tr, CoreStepStarE pId.findProcByString? (.stmt (callId (some [intTy])) ρ) tr
      (.terminal ρ') ∧ EnvAgrees F ρe' ρ' :=
  run_relational pId "main" 1000 F (boundedEvalSoundAt_coreFactory F hF) (callId (some [intTy]))
    (ρWith ["r"]) ρ hρ hwf ω ρe' se hrun

end Core.Monadic.CallKinds.Test
