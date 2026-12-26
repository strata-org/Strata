/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LangDef
public import Strata.Languages.Cortex.LowerGlobals

/-! # Entry reads in postconditions and loop invariants, without time binders

On the route to Core, `LowerDispatch` refuses every contract and loop invariant with a time binder.
The erasure of a read of a variable `x` at `entry` (`x@entry`, the `old x` of the wire format and of
Laurel) is the read of the variable `old x` (`oldIdent x`), which the store of a postcondition binds
to the entry value of `x` for a global and for an input that is also an output (`entryOld`); it
binds an input that is not an output, under its own name, to its entry value. This pass rewrites a
postcondition with a time binder into one without, at `current` (`LocExpr.flatAt`): a read of a
variable `x` at `entry` becomes the read of `old x`, or of `x` for an input of `pins`, a read at
`current` the read of `x`, the innermost binder winning. The erasure of the rewritten condition is
the erasure of the condition with the `old` names of the inputs of `pins` renamed to the inputs
(`pinR`). A read at a custom label, or of a field or an element at `entry`, stays, and so does the
postcondition. So does a quantifier at `entry` whose binder ranges over values that the heap
determines (`Sem.guardObj`, `quantRange`), as its range reads the heap at `entry`.

A postcondition with a time binder is read in a store that binds the names of the time stamps
(`postEventsAt`), one without time binders in a store that does not. Read through `pinR`, the two
agree on every name that is no `old` name, on the `old` name of an input that is also an output
and of a global that a call passes (`callGlobals`) and the body, if any, does not declare, which
the store of an entry binds, and on the `old` name of an input of `pins`. A postcondition is
rewritten only when its erasure reads no other `old` name (`entryNamesOk`), in a program without
state-reading functions. A procedure keeps its postconditions when the rewrite would change the
globals its contract reads (`Procedure.contractReads`). Every other time binder stays, and the
route refuses it.

A loop invariant is rewritten the same way (`flatInv`), when its erasure reads the `old` name only
of in-out parameters and globals (`inOuts`): the inputs of the procedure that are also outputs,
and, unless it is an entry procedure, every global, minus the names its body declares. The read of
such a variable `x` at `entry` becomes the read of `old x`. Core binds `old x` in a body to the
entry value of an in-out parameter `x`; `LowerGlobals` passes a global that the procedure or its
callees write in and out, which makes it one, and reads `old g` of a global it does not pass out as
`g`, which keeps its entry value in the body. A run does not read loop invariants, so the rewrite
keeps every run.

## Key definitions

- `LocExpr.flatAt` / `Location.flatAt`: the rewrite of an expression.
- `pins`, `pinR`, `entryNamesOk`, `flatPost`, `flatProc`, `inOuts`, `flatInv`, `flatBody`,
  `flatAll`, `run`, `pass`.
-/

namespace Cortex.EntryReads

open Lambda Cortex.Sem

public section

mutual
/-- The expression `e` at the stamp `t` without time binders, when it has one: each read of a
variable `x` at `entry` or `current` is the read of `R (t.ident x)`, the innermost binder winning;
a read of a field or an element only at `current`; none for a read at a custom label or a read of
the heap at `entry`. A quantifier reads the heap at its stamp when its binder ranges over values
that the heap determines: the objects of a class or of an array type (`Sem.guardObj`), nullable
references and constrained types over a class (`quantRange`). It is rewritten at `current`, and at
another stamp only when its binder has no tags (`binderTags`) and its range at that stamp is its
range at `current`. -/
@[expose] def LocExpr.flatAt (Γ : UnorderedProgram) (R : Core.CoreIdent → Core.CoreIdent) :
    LocExpr → StateLabel → Option LocExpr
  | .const m c, _ => some (.const m c)
  | .op m o ty, _ => some (.op m o ty)
  | .bvar m i, _ => some (.bvar m i)
  | .read m l ty, t => Location.flatAt Γ R m ty l t
  | .abs m n ty e, t => (LocExpr.flatAt Γ R e t).map (.abs m n ty ·)
  | .quant m k n ty tr e, .current => do
    some (.quant m k n ty (← LocExpr.flatAt Γ R tr .current) (← LocExpr.flatAt Γ R e .current))
  | .quant m k n ty tr e, t =>
    if (binderTags Γ ty).isNone ∧ quantRange Γ ty t = quantRange Γ ty .current then do
      some (.quant m k n ty (← LocExpr.flatAt Γ R tr t) (← LocExpr.flatAt Γ R e t))
    else none
  | .app m f e, t => do some (.app m (← LocExpr.flatAt Γ R f t) (← LocExpr.flatAt Γ R e t))
  | .ite m c a b, t => do
    some (.ite m (← LocExpr.flatAt Γ R c t) (← LocExpr.flatAt Γ R a t) (← LocExpr.flatAt Γ R b t))
  | .eq m a b, t => do some (.eq m (← LocExpr.flatAt Γ R a t) (← LocExpr.flatAt Γ R b t))
/-- `LocExpr.flatAt` of the read of `l` with the metadata `m` and the annotation `ty`. -/
@[expose] def Location.flatAt (Γ : UnorderedProgram) (R : Core.CoreIdent → Core.CoreIdent)
    (m : Core.ExpressionMetadata) (ty : Option LMonoTy) : Location → StateLabel → Option LocExpr
  | .var x, .entry => some (.read m (.var (R (StateLabel.entry.ident x))) ty)
  | .var x, .current => some (.read m (.var (R x)) ty)
  | .field r f, .current => (LocExpr.flatAt Γ R r .current).map fun r' => .read m (.field r' f) ty
  | .elem a i, .current => do
    some (.read m (.elem (← LocExpr.flatAt Γ R a .current) (← LocExpr.flatAt Γ R i .current)) ty)
  | .stateAt e t', _ => LocExpr.flatAt Γ R e t'
  | _, _ => none
end

/-- The inputs of `p` that a rewritten postcondition reads at `entry` by their own names (`pinR`):
the inputs that are no outputs, no globals, no `old` names and not the heap variable, and whose
`old` name is no input and no name at a snapshot label. The store of a postcondition binds such an
input to its entry value (`entryOld`). -/
@[expose] def pins (Γ : UnorderedProgram) (p : Procedure) : List Core.Expression.Ident :=
  let ins := p.inputs.map Prod.fst
  ins.filter fun x => !(p.outputs.map Prod.fst).contains x &&
    !(Γ.globals.map Prod.fst).contains x && (oldOf? x).isNone && x != heapIdent &&
    !ins.contains (oldIdent x) && (labelOf? (oldIdent x)).isNone

/-- The renaming of a rewritten postcondition: the `old` name of a variable of `xs` is the
variable, every other name is kept. -/
@[expose] def pinR (xs : List Core.Expression.Ident) (y : Core.Expression.Ident) :
    Core.Expression.Ident :=
  match oldOf? y with
  | some x => if xs.contains x then x else y
  | none => y

/-- Every name that the term `e` reads is no `old` name, or the `old` name of an input of `pins`,
of an input of `p` that is also an output, or of a global of `Γ` that a call of `p` passes
(`callGlobals`) and that the body of `p`, if any, does not declare: the names on which the store of
a postcondition with time binders and the one without agree, read through `pinR`. -/
@[expose] def entryNamesOk (Γ : UnorderedProgram) (p : Procedure) (e : Core.Expression.Expr) :
    Bool :=
  (Imperative.HasFvars.getFvars (P := Core.Expression) e).all fun y =>
    match oldOf? y with
    | none => true
    | some x => (pins Γ p).contains x ||
      (p.inputs.map Prod.fst).contains x && (p.outputs.map Prod.fst).contains x ||
      (callGlobals Γ p).contains x && p.body.all fun b => !b.declared.contains x

/-- The postcondition `post` of `p` with its condition rewritten at `current`
(`LocExpr.flatAt` with `pinR`), when the program has no state-reading function, the condition has
a time binder, the rewrite gives one without, and the erasure of the condition reads only the
names `entryNamesOk` admits; `post` otherwise. -/
@[expose] def flatPost (Γ : UnorderedProgram) (p : Procedure) (post : Postcondition) :
    Postcondition :=
  if Γ.stateFunctions.isEmpty && !post.cond.timePure &&
      entryNamesOk Γ p (eraseExpr Γ post.cond) then
    match LocExpr.flatAt Γ (pinR (pins Γ p)) post.cond .current with
    | some e => { post with cond := e }
    | none => post
  else post

/-- `p` with its postconditions rewritten (`flatPost`), unless that changes the globals its
contract reads (`Procedure.contractReads`), which a call passes. -/
@[expose] def flatProc (Γ : UnorderedProgram) (p : Procedure) : Procedure :=
  let gs := Γ.globals.map (·.1.name)
  let p' := { p with ensures := p.ensures.map (flatPost Γ p) }
  if p'.contractReads gs == p.contractReads gs then p' else p

/-- The variables of `p` whose reads at `entry` a loop invariant of `p` may read as their `old`
names: the in-out parameters of `p` (its inputs that are also outputs) and the globals, except in
an entry procedure (`LowerGlobals.isEntry`), whose globals are locals of its body, minus the names
the body declares. Core binds `old x` in the body to the entry value of an in-out parameter `x`.
`LowerGlobals` passes a global that `p` or its callees write in and out, which makes it one, and
reads `old g` of a global it does not pass out as `g`, which keeps its entry value in the body. An
input that is no output, which `CopyAssignedInputs` may replace by a local copy in the body, has
no `old` name in Core, and neither does a name that the body declares. -/
def inOuts (Γ : UnorderedProgram) (p : Procedure) : List Core.Expression.Ident :=
  let gs := if LowerGlobals.isEntry p then [] else Γ.globals.map Prod.fst
  let ios := (p.inputs.map Prod.fst).filter (p.outputs.map Prod.fst).contains
  (ios ++ gs).filter fun x => p.body.all fun b => !b.declared.contains x

/-- The condition `e` of a loop invariant of `p` rewritten at `current` (`LocExpr.flatAt`, no
renaming), when the program has no state-reading function, `e` has a time binder, the rewrite gives
one without, and the erasure of `e` reads the `old` name only of variables of `inOuts`: a read of
such a variable `x` at `entry` becomes the read of the variable `old x`, as the wire format wrote
it before time binders: Core binds it in the body to the entry value of an in-out parameter `x`,
and `LowerGlobals` reads `old g` of a global it does not pass out as `g`. Every other
condition is kept, and the route refuses it. A run does not read loop invariants; Core checks
them. -/
@[expose] def flatInv (Γ : UnorderedProgram) (p : Procedure) (e : Expr) : Expr :=
  if Γ.stateFunctions.isEmpty && !e.timePure &&
      (Imperative.HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ e)).all (fun y =>
        match oldOf? y with
        | none => true
        | some x => (inOuts Γ p).contains x) then
    (LocExpr.flatAt Γ id e .current).getD e
  else e

/-- The body `b` of `p` with the conditions of its loop invariants rewritten (`flatInv`). -/
@[expose] def flatBody (Γ : UnorderedProgram) (p : Procedure) (b : Body) : Body :=
  { b with invariants := b.invariants.map fun inv =>
      { inv with invariants := inv.invariants.map fun (n, e) => (n, flatInv Γ p e) } }

/-- `p` with its postconditions rewritten (`flatProc`) and the loop invariants of its body
(`flatBody`). -/
@[expose] def flatAll (Γ : UnorderedProgram) (p : Procedure) : Procedure :=
  { flatProc Γ p with body := p.body.map (flatBody Γ p) }

/-- The program with each procedure rewritten (`flatAll`). -/
@[expose] def run (Γ : UnorderedProgram) : UnorderedProgram :=
  { Γ with procedures := Γ.procedures.map (flatAll Γ) }

/-- The pass of the route to Core that removes the time binders of postconditions over reads of
variables at `entry`, and of loop invariants over reads at `entry` of in-out parameters and
globals (`inOuts`, `run`): `LowerGlobals` reads `old g` of a global it does not pass out as `g`. -/
def pass : Pass := Pass.onUnordered "EntryReads" fun Γ => .ok (run Γ)

/-- `Γ` without the free postconditions that keep a time binder once rewritten (`flatPost`). A
free postcondition is only assumed, at a call that takes the contract, so a program without it
has more runs. The route to Core from Laurel drops them (`Cortex.toCortex`), as the route refuses
a time binder in a contract. -/
@[expose] def dropFreeTimed (Γ : UnorderedProgram) : UnorderedProgram :=
  { Γ with procedures := Γ.procedures.map fun p =>
      { p with ensures := p.ensures.filter fun post =>
        !post.free || (flatPost Γ p post).cond.timePure } }

/-- The procedure and the label of each free postcondition that `dropFreeTimed` drops. -/
def droppedFreeTimed (Γ : UnorderedProgram) : List (ProcName × String) :=
  Γ.procedures.flatMap fun p => (p.ensures.filter fun post =>
    post.free && !(flatPost Γ p post).cond.timePure).map (p.name, ·.label)

end -- public section

end Cortex.EntryReads
