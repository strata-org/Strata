/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.NameSets

/-! # Contract elimination

Contract elimination moves every procedure contract into code, keeping the program's meaning
and its call structure. A procedure `P` with a contract becomes two procedures without one:

* `P` itself, which keeps its name and header, so every call to it is unchanged. Its body runs a
  call to `P` as the call semantics does (`Imperative.Calls.preconditionEvents`): it asserts
  each non-free precondition, which checks it and then assumes it, assumes each free one, calls
  the implementation, then assumes every postcondition. An `old x` in a postcondition reads the entry value of the
  in-out parameter `x`, which `P`'s own call frame binds.
* The *implementation* `implName pfx P`, with `P`'s header under a fresh name. A body runs as a
  block labeled `""`, so `exit ""` returns from it; the implementation assumes every
  precondition, runs `P`'s body as the block `bodyLabel pfx P`, in which every return is an
  exit of the block (`Block.retarget`), then asserts each non-free postcondition and assumes
  each free one, as the call semantics does (`Imperative.Calls.postconditionEvents`).
  The implementation of a procedure with no body has no body either, and that of an opaque
  procedure is opaque.

Verifying the implementation checks `P`'s contract, and a call of `P` checks its preconditions
and relies on its postconditions, as before. Call elimination then replaces the call to the
implementation in `P` by a havoc of its outputs, and procedure inlining inlines `P` at its call
sites; neither has to deal with contracts.

Example:
```
procedure inc(x : int, out y : int)
spec { requires int.ge(x, 0); ensures int.gt(y, x); }
{ y := int.add(x, 1); }
```
becomes
```
procedure $__impl_inc(x : int, out y : int)
{ assume int.ge(x, 0); $__impl_body_inc: { y := int.add(x, 1); }
  check int.gt(y, x); assume int.gt(y, x); }
procedure inc(x : int, out y : int)
{ check int.ge(x, 0); assume int.ge(x, 0); call $__impl_inc(x, out y); assume int.gt(y, x); }
```

A procedure without a contract is kept as it is. So is a procedure with a contract in two cases,
and then it keeps its contract, which later phases must still handle: a control-flow graph body
(`impl` gives none), or in-out parameters that appear in different orders among its inputs and its
outputs, since no argument list then passes its parameters to a procedure of the same header
(`selfArgs` gives none). The generated names are drawn under `chosenPrefix p`, which no internal
name of the program starts with.

The design follows a proposal by Mikael Mayer and Stéphane Graham-Lengrand. -/

@[expose] public section

namespace Core.ContractElim

open Core Imperative

/-- The base of the prefix the implementations and their body labels are named under. -/
def implPrefix : String := "$__impl"

/-- The prefix contract elimination draws its names under in `p`: `implPrefix`, or its shortest
    extension by underscores that no internal name of `p` starts with (`Program.freshPrefix`). -/
def chosenPrefix (p : Program) : String := p.freshPrefix implPrefix

/-- The name of the implementation of the procedure `n`, under the prefix `pfx`. -/
def implName (pfx n : String) : String := s!"{pfx}_{n}"

/-- The label of the block that holds the body of `n` in its implementation. -/
def bodyLabel (pfx n : String) : String := s!"{pfx}_body_{n}"

/-- Each clause of `checks` as the call semantics emits it (`Calls.assertThenAssumeEvents`): a
    non-free clause is asserted, which checks it and then assumes it, and a free clause is
    assumed. -/
def checkCmds (checks : ListMap String Procedure.Check) : List Command :=
  checks.toList.map fun (label, check) =>
    if check.attr = .Default then .cmd (.assert label check.expr check.md)
    else .cmd (.assume label check.expr check.md)

/-- An assumption of each clause of `checks`, free or not (`Check.assumes`). -/
abbrev assumeCmds (checks : ListMap String Procedure.Check) : List Command :=
  Check.assumes checks

/-- `l` with the labels `""` and `L` swapped: the label `""` a procedure body runs under becomes
    `L`. `L` is fresh, so no block of a body has it; swapping rather than only renaming makes
    the relabeling one-to-one, so exits find the same blocks as before. -/
def retargetLabel (L l : String) : String := if l = "" then L else if l = L then "" else l

mutual
/-- `s` with the labels `""` and `L` of its blocks and exits swapped (`retargetLabel`): a return
    from the procedure, `exit ""`, becomes an exit of the block `L`. -/
def Stmt.retarget (L : String) (s : Statement) : Statement :=
  match s with
  | .cmd c => .cmd c
  | .block l ss md => .block (retargetLabel L l) (Block.retarget L ss) md
  | .ite g tss ess md => .ite g (Block.retarget L tss) (Block.retarget L ess) md
  | .loop g m inv body md => .loop g m inv (Block.retarget L body) md
  | .exit l md => .exit (retargetLabel L l) md

/-- `Stmt.retarget` on every statement of a block. -/
def Block.retarget (L : String) (ss : List Statement) : List Statement :=
  match ss with
  | [] => []
  | s :: rest => Stmt.retarget L s :: Block.retarget L rest
end

/-- `outs` split at the output named `x`: the outputs before it and those after it, or `none` when
    no output is named `x`. -/
def splitOut (x : CoreIdent) :
    List (CoreIdent × Lambda.LMonoTy) →
      Option (List (CoreIdent × Lambda.LMonoTy) × List (CoreIdent × Lambda.LMonoTy))
  | [] => none
  | o :: os =>
    if o.1 = x then some ([], os) else (splitOut x os).map fun (pre, post) => (o :: pre, post)

/-- The arguments of a call that passes the parameters of a procedure, inputs `ins` and outputs
    `outs`, to a procedure of the same header: each input-only parameter `x` as `x`, each in-out
    one as `inout x`, each output-only one as `out y`, in an order that lists the inputs and the
    outputs in their orders. `inNames` are the input names. `none` when the in-out parameters
    appear in different orders among the inputs and the outputs. -/
def selfArgs (inNames : List CoreIdent) :
    List (CoreIdent × Lambda.LMonoTy) → List (CoreIdent × Lambda.LMonoTy) →
      Option (List (CallArg Expression))
  | [], outs =>
    if outs.all (fun o => !inNames.contains o.1) then some (outs.map (.outArg ·.1)) else none
  | (x, ty) :: ins, outs =>
    match splitOut x outs with
    | some (pre, post) =>
      if pre.all (fun o => !inNames.contains o.1) then
        (selfArgs inNames ins post).map (pre.map (.outArg ·.1) ++ .inoutArg x :: ·)
      else none
    | none => (selfArgs inNames ins outs).map
      (.inArg (Lambda.LExpr.read (ExprSourceLoc.synthesized "transform") x (some ty)) :: ·)

/-- The arguments `selfArgs` gives for the parameters of `h`. -/
def headerArgs (h : Procedure.Header) : Option (List (CallArg Expression)) :=
  selfArgs h.inputs.keys h.inputs h.outputs

/-- The type arguments of a call, from a procedure with the header `h`, to a procedure with the
    same type parameters: each parameter of `h`, as a type. -/
def selfTyArgs (h : Procedure.Header) : Option (List Expression.Ty) :=
  some (h.typeArgs.map fun a => .forAll [] (.ftvar a))

/-- The implementation of `p`: `p`'s header under the name `implName pfx`, no specification,
    and the body that assumes the preconditions, runs `p`'s body in the block `bodyLabel pfx`,
    then checks the postconditions; no body for a procedure with none. `none` for a
    control-flow graph body. -/
def impl (pfx : String) (p : Procedure) : Option Procedure :=
  let n := p.header.name.name
  let header := { p.header with name := ⟨implName pfx n, ()⟩ }
  match p.body with
  | .structured ss o =>
    let L := bodyLabel pfx n
    let body := (assumeCmds p.spec.preconditions).map Stmt.cmd ++
      [.block L (Block.retarget L ss) #[]] ++ (checkCmds p.spec.postconditions).map Stmt.cmd
    some { header := header, spec := default, body := .structured body o }
  | .abstract => some { header := header, spec := default, body := .abstract }
  | .cfg .. => none

/-- `p` with its contract moved into its body: check and assume the preconditions, call the
    implementation with the arguments `args`, assume the postconditions. -/
def wrapper (pfx : String) (p : Procedure) (args : List (CallArg Expression)) : Procedure where
  header := p.header
  spec := default
  body := .structured ((checkCmds p.spec.preconditions ++
    [CmdExt.call (implName pfx p.header.name.name) (selfTyArgs p.header) args #[]] ++
    assumeCmds p.spec.postconditions).map Stmt.cmd) false

/-- The procedures a procedure `p` with a contract becomes: its implementation, then `p` with its
    contract moved into its body; `none`, keeping `p`, when it has no contract, a control-flow
    graph body, or no argument list passes its parameters (`headerArgs`). -/
def splitProc (pfx : String) (p : Procedure) : Option (Procedure × Procedure) :=
  if p.spec.preconditions.isEmpty && p.spec.postconditions.isEmpty then none else
  match impl pfx p, headerArgs p.header with
  | some q, some args => some (q, wrapper pfx p args)
  | _, _ => none

/-- The metadata of the implementation and of the procedure with its contract in its body.
    The implementation calls the procedure where the procedure calls itself, and the procedure is
    declared after it, so a self-recursive procedure outside any procedure block puts both in a
    block of their own, tagged with the implementation's name (`Procedure.blockField`). A
    procedure in a block keeps its tag, so both stay in that block. -/
def elimMd (pfx : String) (p : Procedure) (md : MetaData Expression) : MetaData Expression :=
  if (Decl.proc p md).procBlockTag?.isNone &&
      (Procedure.Body.calledProcedureNames p.body).contains p.header.name.name then
    (md.eraseAllElems Procedure.blockField).pushElem Procedure.blockField
      (.msg (implName pfx p.header.name.name))
  else md

/-- Marks, as `.switch true` in its declaration's metadata, a procedure to be inlined at
    every call. The mark is how a later phase knows which procedures to inline, without
    remembering which ones had a contract: contract elimination marks each procedure it wrote
    with its contract in its body, and not that procedure's implementation. The key is a
    variable no concrete syntax can write as a metadata key, so a program read from source
    carries no mark; a producer that builds a program may set it to ask for a procedure to be
    inlined, and contract elimination keeps it. What a pipeline must do with marked procedures
    is stated on `contractElim`. -/
@[match_pattern]
abbrev inlineField : MetaDataElem.Field Expression := .var ⟨"inline procedure", ()⟩

/-- Whether the declaration metadata `md` marks a procedure for inlining (`inlineField`). -/
def isMarkedInline (md : MetaData Expression) : Bool :=
  match md.findElem inlineField with
  | some { value := .switch Bool.true, .. } => Bool.true
  | _ => Bool.false

/-- Each procedure declaration of `decls` is replaced by its implementation and the procedure
    with its contract moved into its body (`splitProc`), the latter marked for inlining
    (`inlineField`) and the implementation not, when it has them; every other declaration is
    kept. -/
def elimDecls (pfx : String) : Decls → Decls
  | [] => []
  | .proc p md :: ds =>
    match splitProc pfx p with
    | some (q, w) => .proc q ((elimMd pfx p md).eraseAllElems inlineField) ::
        .proc w (((elimMd pfx p md).eraseAllElems inlineField).pushElem inlineField
          (.switch Bool.true)) :: elimDecls pfx ds
    | none => .proc p md :: elimDecls pfx ds
  | d :: ds => d :: elimDecls pfx ds

/-- Contract elimination on `p`, with the names drawn under `pfx`, by default `chosenPrefix p`.
    When `p` records the prefixes of its internal names, `pfx` is added to them, so the record
    keeps covering the generated names.

    The output is not meant to be verified as it is. Each procedure with its contract in its body
    checks its preconditions with nothing assumed, so verified on its own it fails; it is marked
    for inlining (`isMarkedInline`). No pass reads the mark yet: the inlining pass and the
    pipeline that runs both are later changes. That pipeline must:
    * inline every marked procedure at its calls; skipping a wrapper without inlining it would
      drop the precondition checks at its call sites;
    * skip verifying on its own only a marked procedure `P` that has an implementation
      `implName pfx P` (`$__impl_P` under the default prefix; match by `implName`, since the
      prefix is `chosenPrefix p`), which carries its body and checks its contract instead;
    * verify every other marked procedure, one a producer marked, on its own: its preconditions,
      if any, are assumed there, so it cannot fail spuriously;
    * keep the contract of a marked procedure that contract elimination left unsplit (a
      control-flow graph body, or in-out parameters in different orders).
    Inlining keeps the program's meaning, so under these rules a mark changes what is reported,
    not what is proved. -/
def contractElim (p : Program) (pfx : String := chosenPrefix p) : Program :=
  let q := { p with decls := elimDecls pfx p.decls }
  if p.usedIdentPrefixes.isSome then q.addIdentPrefixes [pfx] else q

/-- The conditions the correctness proof assumes of a procedure (`SourcePre`), checked by
    evaluation: monomorphic when the transform splits it, no control-flow graph body, distinct
    outputs, `old` names apart from the parameters, and a body that modifies no variable of its
    frame but its outputs. -/
def sourcePreProc (pfx : String) (q : Procedure) : Bool :=
  (!(splitProc pfx q).isSome || q.header.typeArgs.isEmpty) &&
  decide q.header.outputs.keys.Nodup &&
  q.header.inputs.keys.all (fun g =>
    !decide (CoreIdent.mkOld g.name ∈ q.header.inputs.keys ++ q.header.outputs.keys)) &&
  match q.body with
  | .structured ss _ => (Procedure.entryScope q).all fun x =>
      decide (x ∈ q.header.outputs.keys) ||
        !decide (x ∈ Block.modifiedVars (P := Expression) (C := Command) ss)
  | .cfg _ _ => Bool.false
  | .abstract => Bool.true

/-- The conditions the correctness proof assumes, checked on every procedure of `p`. -/
def sourcePreCheck (p : Program) : Bool :=
  p.decls.all fun | .proc q _ => sourcePreProc (chosenPrefix p) q | _ => Bool.true

end Core.ContractElim

end
