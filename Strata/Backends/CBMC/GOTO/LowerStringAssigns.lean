/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.GOTO.CoreToCProverGOTO
import Strata.Backends.CBMC.GOTO.InstToJson

/-! ## Assignments from CBMC's constant-propagated string built-ins

While simplification is on (its default), CBMC 6.11.0's symbolic execution
constant-propagates an assignment whose right-hand side is an application of
`cprover_string_concat_func`, `cprover_string_substring_func` or
`cprover_string_replace_func`, and that propagation assumes the refined-string
representation of JBMC's string solver: on the SMT-LIB-native operands Strata
emits it aborts (https://github.com/diffblue/cbmc/pull/9138). A right-hand side
that simplifies to such an application aborts the same way. String constants
whose non-ASCII UTF-8 bytes or raw `\u` prefix CBMC would reinterpret are
rejected before this pass.

`lowerStringAssigns` rewrites every instruction that would hand CBMC such an
assignment:

    ASSIGN x := e                 DECL   tmp
                                  ASSIGN tmp := nondet
                          ==>     ASSUME tmp == e
                                  ASSIGN x := tmp

and likewise `SET_RETURN_VALUE e` (which CBMC turns into an assignment to the
function's return value) into `SET_RETURN_VALUE tmp`, for every `e` that
applies one of the three built-ins anywhere. The rewrite is exact: `e` is a
pure expression of the state before the instruction and the built-ins are
total, so exactly one value of the fresh `tmp` satisfies the assumption. The
temporary keeps `e` reading the old value of `x` when `x` occurs in it. CBMC's
simplifier does not rewrite these built-ins (`simplify_function_application`
handles none of them), so no assignment hands them to the propagation, and
simplification stays on for the rest of the program. Call arguments need
nothing: CBMC assigns them to the parameters without the propagation.

A jump to a rewritten instruction lands on the first instruction of its
replacement. A program with no such instruction is returned unchanged.

`StrataTest/Backends/CBMC/strings/CBMC9138Probe.lean` emits the original
assignment shape without this pass. Its shell check fails deliberately when
CBMC gains diffblue/cbmc#9138, so this compatibility rewrite cannot silently
outlive the upstream limitation.
-/

namespace CProverGOTO

public section

/-- The string built-ins that CBMC 6.11.0 constant-propagates when one heads the
right-hand side of an assignment. -/
def cbmcConstPropStringBuiltins : List String :=
  ["cprover_string_concat_func", "cprover_string_substring_func",
   "cprover_string_replace_func"]

/-- Whether `e` applies one of `cbmcConstPropStringBuiltins`. -/
partial def Expr.appliesConstPropStringBuiltin (e : Expr) : Bool :=
  (match e.id with
   | .functionApplication n => cbmcConstPropStringBuiltins.contains n
   | _ => false)
  || e.operands.any Expr.appliesConstPropStringBuiltin

private def nondetOf (ty : Ty) (srcLoc : SourceLocation) : Expr :=
  { id := .side_effect .Nondet, type := ty, sourceLoc := srcLoc }

private def equal (a b : Expr) : Expr :=
  { id := .binary .Equal, type := .Boolean, operands := [a, b] }

/-- The replacement of one instruction, or `none` to keep it, with the
temporary the replacement declares. -/
private def lowerInstruction (pname base : String) (inst : Instruction) :
    Option (Array Instruction × String × Ty) :=
  let viaTemp (rhs : Expr) (finish : Expr → Instruction) :
      Array Instruction × String × Ty :=
    let tmp := Expr.symbol (mkLocalSymbol pname base) rhs.type
    (#[{ inst with type := .DECL, code := Code.decl tmp, guard := Expr.true, target := none },
       { inst with type := .ASSIGN, code := Code.assign tmp (nondetOf rhs.type inst.sourceLoc),
                   guard := Expr.true, target := none },
       { inst with type := .ASSUME, code := Code.skip, guard := equal tmp rhs, target := none },
       finish tmp], base, rhs.type)
  match inst.type, inst.code.operands with
  | .ASSIGN, [lhs, rhs] =>
    if !rhs.appliesConstPropStringBuiltin then none else
    some (viaTemp rhs fun tmp => { inst with code := Code.assign lhs tmp })
  | .SET_RETURN_VALUE, [rhs] =>
    if !rhs.appliesConstPropStringBuiltin then none else
    some (viaTemp rhs fun tmp => { inst with code := Code.set_return_value tmp })
  | _, _ => none

/-- Rewrite the assignments and returns of `program` (named `pname`) as the
module documentation describes. Each temporary is named `$strtmp<n>` with the
smallest `n` whose local name `pname::1::$strtmp<n>` is neither in `taken` nor
a symbol the program refers to. Returns the program and the temporaries it
declares (base name and type). -/
def lowerStringAssigns (pname : String) (program : Program) (taken : List String := []) :
    Program × List (String × Ty) := Id.run do
  let mut used : Std.HashSet String :=
    (taken ++ (collectSymbolRefs program).map (·.name)).foldl (·.insert ·) {}
  let mut next := 0
  let mut groups : Array (Array Instruction) := #[]
  let mut temps : List (String × Ty) := []
  let mut changed := false
  for inst in program.instructions do
    -- Advance past taken names; each step marks one more name used, so the
    -- search stops within `used.size + 1` steps.
    for _ in [0:used.size + 1] do
      if used.contains (mkLocalSymbol pname s!"$strtmp{next}") then next := next + 1
      else break
    let base := s!"$strtmp{next}"
    match lowerInstruction pname base inst with
    | some (repl, tmp) =>
      changed := true
      groups := groups.push repl
      temps := temps ++ [tmp]
      used := used.insert (mkLocalSymbol pname base)
    | none => groups := groups.push #[inst]
  if !changed then return (program, [])
  -- Renumber; a jump to an original instruction goes to its group's first.
  let mut locMap : Std.HashMap Nat Nat := {}
  let mut newInsts : Array Instruction := #[]
  for (inst, group) in program.instructions.zip groups do
    locMap := locMap.insert inst.locationNum newInsts.size
    for g in group do
      newInsts := newInsts.push { g with locationNum := newInsts.size }
  let patched := newInsts.map fun inst =>
    match inst.target with
    | some t => { inst with target := some (locMap.getD t t) }
    | none => inst
  return ({ program with instructions := patched }, temps)

end -- public section

end CProverGOTO

namespace CoreToGOTO

public section

/-- `CProverGOTO.lowerStringAssigns` on a context, registering the introduced
temporaries as locals. `pname` must be the program name later passed to
`Context.toJson`. The temporaries are fresh against the context's locals. -/
def CProverGOTO.Context.lowerStringAssigns (pname : String)
    (ctx : CProverGOTO.Context) : CProverGOTO.Context :=
  let (pgm, temps) := _root_.CProverGOTO.lowerStringAssigns pname ctx.program
    (taken := ctx.locals.map (_root_.CProverGOTO.mkLocalSymbol pname ·))
  { ctx with
    program := pgm
    locals := ctx.locals ++ temps.map (·.1)
    localTypes := temps.foldl (init := ctx.localTypes) fun m (k, v) => m.insert k v }

end -- public section

end CoreToGOTO
