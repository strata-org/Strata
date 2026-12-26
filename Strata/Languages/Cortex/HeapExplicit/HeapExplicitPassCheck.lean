/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LangDef

/-! # The check that the explicit heap reads erase as the reads they replace

`HeapExplicit.pass` rewrites the expressions of the output of `HeapExplicit.run`: each read of a
field or of an element becomes its explicit heap read, and each call of a state-reading function
becomes the call of its Core function. The relation reads an expression only through its erasure
(`eraseExpr`), so a run of the input is a run of the output when every command, guard and contract
the relation runs erases in the output as in the input. `ctxAgrees` checks this of two program
contexts, on the commands that the relation runs for each block of each procedure body
(`Fr.blockCmds`), with their constraint checks: base commands by their erasure, other commands
by their kind, their names and the erasure of their expressions. `frameAgrees` checks it of two
entry frames, and `heapFnTysStable` that the types of the Core functions of the state-reading
functions erase to themselves.

## Key definitions

- `cmdAgrees`, `transferAgrees`, `frAgrees`: commands, transfers and the blocks of frames.
- `procAgrees`, `ctxAgrees`: procedures and program contexts.
- `frameAgrees`: entry frames.
- `heapFnTysStable`: the types of the Core functions of the state-reading functions.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

/-- The base command writes only a variable. -/
@[expose] def varWrite : Cmd CortexExpression → Bool
  | .set l _ _ => (CortexExpression.toIdent? l).isSome
  | _ => true

/-- The expressions `es'` erase in `Γ₂` as the expressions `es` in `Γ`, one by one. -/
@[expose] def sameErase (Γ Γ₂ : UnorderedProgram) (es es' : List Expr) : Bool :=
  decide (es'.map (eraseExpr Γ₂) = es.map (eraseExpr Γ))

/-- The command `c'` of `Γ₂` runs as the command `c` of `Γ`: both are base commands that write
only variables and erase alike, or commands of the same kind, with the same names and types and
expressions that erase alike; and they have the same metadata. An `opaque` command, which has no
step, agrees with an `opaque` command. -/
@[expose] def cmdAgrees (Γ Γ₂ : UnorderedProgram) (c c' : IRCmd) : Bool :=
  decide (Sem.IRCmd.md c' = Sem.IRCmd.md c) && match c, c' with
  | .cmd b, .cmd b' => decide (eraseCmd Γ₂ b' = eraseCmd Γ b) && varWrite b && varWrite b'
  | .instanceOf x o t _, .instanceOf x' o' t' _ =>
    decide (x' = x) && decide (t' = t) && sameErase Γ Γ₂ [o] [o']
  | .call lhs q args _, .call lhs' q' args' _ =>
    decide (lhs' = lhs) && decide (q' = q) && sameErase Γ Γ₂ args args'
  | .virtualCall lhs o m args md, .virtualCall lhs' o' m' args' md' =>
    decide (lhs' = lhs) && decide (o' = o) && decide (m' = m) && sameErase Γ Γ₂ args args' &&
      decide ((callPreChecks Γ₂ (implName o m) args' md').map (eraseCmd Γ₂) =
        (callPreChecks Γ (implName o m) args md).map (eraseCmd Γ))
  | .throw e _, .throw e' _ => sameErase Γ Γ₂ [e] [e']
  | .snapshot l _, .snapshot l' _ => decide (l' = l)
  | _, _ => false

/-- The transfer `tr'` of `Γ₂` jumps as the transfer `tr` of `Γ`: to the same labels, on a guard
that erases alike. -/
@[expose] def transferAgrees (Γ Γ₂ : UnorderedProgram) :
    TransferCmd Label CortexExpression → TransferCmd Label CortexExpression → Bool
  | .goto c lt lf _, .goto c' lt' lf' _ => decide (lt' = lt) && decide (lf' = lf) &&
    decide (eraseRhs Γ₂ c' = eraseRhs Γ c)
  | .finish _, .finish _ => true
  | _, _ => false

/-- The lists `l` and `l'` have the same length and agree by `R` position by position. -/
@[expose] def listAgrees {α β : Type} (R : α → β → Bool) (l : List α) (l' : List β) : Bool :=
  decide (l.length = l'.length) && (l.zip l').all fun (a, b) => R a b

/-- The blocks of the frame `fr'` of `Γ₂` run as those of the frame `fr` of `Γ`, position by
position: the commands the relation runs for them (`Fr.blockCmds`) agree (`cmdAgrees`), and so do
their transfers (`transferAgrees`). -/
@[expose] def frAgrees (Γ Γ₂ : UnorderedProgram) (fr fr' : Fr) : Bool :=
  listAgrees (fun (lb : Label × LBlock) (lb' : Label × LBlock) =>
      listAgrees (cmdAgrees Γ Γ₂) (fr.blockCmds Γ lb.2) (fr'.blockCmds Γ₂ lb'.2) &&
        transferAgrees Γ Γ₂ lb.2.transfer lb'.2.transfer)
    fr.body.cfg.blocks fr'.body.cfg.blocks

/-- The procedure `p'` of `Γ₂` runs as the procedure `p` of `Γ` when called: a call passes the same
globals, its contract and the checks of its inputs erase alike, and a body of `p'` runs as the
body of `p` (`frAgrees`), entered in a store that binds the heap variable. -/
@[expose] def procAgrees (Γ Γ₂ : UnorderedProgram) (p p' : Procedure) : Bool :=
  decide (callGlobals Γ₂ p' = callGlobals Γ p) &&
    sameErase Γ Γ₂ (p.requires.map (·.cond)) (p'.requires.map (·.cond)) &&
    sameErase Γ Γ₂ (p.ensures.map (·.cond)) (p'.ensures.map (·.cond)) &&
    decide ((entryChecks Γ₂ p').map (eraseCmd Γ₂) = (entryChecks Γ p).map (eraseCmd Γ)) &&
    match p.body, p'.body with
    | some b, some b' =>
      frAgrees Γ Γ₂ (procFrame Γ p b) (procFrame Γ₂ p' b') && decide (heapIdent ∈ callGlobals Γ p)
    | _, _ => true

/-- The program context `Γ₂` runs as `Γ`: its procedures agree with those of `Γ` position by
position (`procAgrees`), it has the array types of `Γ` and its constraints, a read of each
constrained type assumes the same type (`Sem.readTy`), and the checked constraint of each
constrained type erases alike. -/
@[expose] def ctxAgrees (Γ Γ₂ : UnorderedProgram) : Bool :=
  listAgrees (procAgrees Γ Γ₂) Γ.procedures Γ₂.procedures &&
    decide (arrayTys Γ₂ = arrayTys Γ) &&
    decide (Γ₂.constrained.map (·.constraint) = Γ.constrained.map (·.constraint)) &&
    Γ.constrained.all fun k =>
      decide (readTy Γ₂ k.name = readTy Γ k.name) &&
      decide ((pred Γ₂.constrained k.name (mkFvar "$w") (checkedOnly := true)).map (eraseExpr Γ₂) =
        (pred Γ.constrained k.name (mkFvar "$w") (checkedOnly := true)).map (eraseExpr Γ))

/-- The entry frame `fr'` of `Γ₂` runs as the entry frame `fr` of `Γ`: its blocks agree
(`frAgrees`), so do the checks of the inputs of its procedure (`cmdAgrees`), it declares the
variables `fr` declares, and every variable it uses is declared by `fr`, used by `fr`, or among
`extra`. -/
@[expose] def frameAgrees (Γ Γ₂ : UnorderedProgram) (extra : List Core.Expression.Ident)
    (fr fr' : Frame) : Bool :=
  frAgrees Γ Γ₂ (fr.toFr Γ) (fr'.toFr Γ₂) &&
    listAgrees (cmdAgrees Γ Γ₂) ((entryChecks Γ (fr.procOf Γ)).map .cmd)
      ((entryChecks Γ₂ (fr'.procOf Γ₂)).map .cmd) &&
    decide (fr'.body.declared = fr.body.declared) &&
    fr'.body.used.all fun x => decide (x ∈ fr.body.declared ∨ x ∈ fr.body.used ∨ x ∈ extra)

/-- The type of the Core function of each state-reading function of `Γ` is its own erasure. -/
@[expose] def heapFnTysStable (Γ : UnorderedProgram) : Bool :=
  Γ.stateFunctions.all fun f => decide (eraseMono Γ (f.heapFnTy Γ) = f.heapFnTy Γ)

end -- public section

end Cortex.HeapExplicit
