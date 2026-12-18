/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.EvalContext

namespace Imperative
open Std (ToFormat Format format)

public section

--------------------------------------------------------------------

/--
Symbolic simulation for an Imperative Command.
-/
def Cmd.eval [BEq P.Ident] [EC : EvalContext P S] (σ : S) (c : Cmd P) : Cmd P × S :=
  match EC.lookupError σ with
  | some _ => (c, σ)
  | none =>
    match c with
    | .init x ty e md =>
      match EC.lookup σ x with
      | none =>
        match e with
        | .det expr =>
          let (expr, σ) := EC.preprocess σ c expr
          let expr := EC.eval σ expr
          let σ := EC.update σ x ty expr
          let c' := .init x ty (.det expr) md
          (c', σ)
        | .nondet =>
          -- Unconstrained initialization - generate a fresh value
          let (expr, σ) := EC.genFreeVar σ x ty
          let σ := EC.update σ x ty expr
          let c' := .init x ty .nondet md
          (c', σ)
      | some (xv, xty) => (c, EC.updateError σ (.InitVarExists (x, xty) xv))

    | .set loc e md =>
      match P.toIdent? loc with
      | none => (c, EC.updateError σ (.Misc "assignment to a location that is not a variable"))
      | some x =>
          match EC.lookup σ x with
          | none =>
            match e with
            | .det expr => (c, EC.updateError σ (.AssignVarNotExists x expr))
            | .nondet => (c, EC.updateError σ (.HavocVarNotExists x))
          | some (_xv, xty) =>
            match e with
            | .det expr =>
              let (expr, σ) := EC.preprocess σ c expr
              let expr := EC.eval σ expr
              let σ := EC.update σ x xty expr
              let c' := .set loc (.det expr) md
              (c', σ)
            | .nondet =>
              let (expr, σ) := EC.genFreeVar σ x xty
              let σ := EC.update σ x xty expr
              let c' := .set loc .nondet (md.pushElem (.var x) (.expr expr))
              (c', σ)

    | .assert label e md | .check label e md =>
      let (e, σ) := EC.preprocess σ c e
      let e := EC.eval σ e
      let assumptions := EC.getPathConditions σ
      -- The residual command keeps the kind of `c`: an assertion or a check-only assertion.
      let c' : Cmd P := match c with
        | .check .. => .check label e md
        | .assert .. | .assume .. | .cover .. | .init .. | .set .. => .assert label e md
      let propType := convertMetaDataPropertyType md
      match EC.denoteBool e with
      | some true => -- Proved via evaluation.
        (c', EC.deferObligation σ (ProofObligation.mk label propType assumptions e md))
      | some false =>
        if assumptions.isEmpty then
          (c', EC.updateError σ (.AssertFail label e md))
        else
          (c', EC.deferObligation σ (ProofObligation.mk label propType assumptions e md))
      | none =>
        (c', EC.deferObligation σ (ProofObligation.mk label propType assumptions e md))

    | .assume label e md =>
      let (e, σ) := EC.preprocess σ c e
      let e := EC.eval σ e
      let c' := .assume label e md
      match EC.denoteBool e with
      | some true => -- Satisified via evaluation.
        if EC.keepsTrueAssume label then (c', EC.addPathCondition σ [.assumption label e md])
        else (c', σ)
      | some false =>
        let σ := EC.addWarning σ (.AssumeFail label e)
        (c', EC.addPathCondition σ [.assumption label e md])
      | none =>
        (c', EC.addPathCondition σ [.assumption label e md])

    | .cover label e md =>
      let (e, σ) := EC.preprocess σ c e
      let e := EC.eval σ e
      let assumptions := EC.getPathConditions σ
      let c' := .cover label e md
      (c', EC.deferObligation σ (ProofObligation.mk label .cover assumptions e md))

/--
Symbolic simulation for Imperative's Commands.
-/
def Cmds.eval [BEq P.Ident] [EvalContext P S] (σ : S) (cs : Cmds P) : Cmds P × S :=
  match cs with
  | [] => ([], σ)
  | c :: crest =>
    let (c, σ) := Cmd.eval σ c
    let (crest, σ) := Cmds.eval σ crest
    (c :: crest, σ)

--------------------------------------------------------------------

def stuck {P S} [EC : EvalContext P S] (σ : S) (message : String) : S :=
  EC.updateError σ (.Misc message)

/-- The message for the condition of the statement `what` that did not reduce to a Boolean, with
    the context's `explanation` of it when there is one. -/
def unreducedMessage (what : String) (explanation : Option String) : String :=
  match explanation with
  | some why => s!"{what} condition did not reduce to bool: {why}"
  | none => s!"{what} condition did not reduce to bool"

/--
Concrete execution for an Imperative Command.

This currently has substantial overlap with `eval`,
but it is likely to diverge further in the future,
especially when we add an oracle to make choices for non-deterministic elements.
-/
def Cmd.run {P S} [BEq P.Ident] [EC : EvalContext P S] (σ : S) (c : Cmd P) : S :=
  match EC.lookupError σ with
  | some _ => σ
  | none =>
    match c with
    | .init x ty e _ =>
      match EC.lookup σ x with
      | none =>
        match e with
        | .det expr =>
          let (expr, σ) := EC.preprocess σ c expr
          let expr := EC.eval σ expr
          EC.update σ x ty expr
        | .nondet =>
          -- Unconstrained initialization - generate a fresh value
          -- Reading the value of this variable will cause execution to get stuck,
          -- but this still allows the common pattern of initializing a variable
          -- and then immediately overwriting it with a deterministic value.
          let (expr, σ) := EC.genFreeVar σ x ty
          EC.update σ x ty expr
      | some (xv, xty) => EC.updateError σ (.InitVarExists (x, xty) xv)

    | .set loc e _ =>
      match P.toIdent? loc with
      | none => EC.updateError σ (.Misc "assignment to a location that is not a variable")
      | some x =>
          match EC.lookup σ x with
          | none =>
            match e with
            | .det expr => EC.updateError σ (.AssignVarNotExists x expr)
            | .nondet => EC.updateError σ (.HavocVarNotExists x)
          | some (_xv, xty) =>
            match e with
            | .det expr =>
              let (expr, σ) := EC.preprocess σ c expr
              let expr := EC.eval σ expr
              EC.update σ x xty expr
            | .nondet =>
              -- See .init comment above
              let (expr, σ) := EC.genFreeVar σ x xty
              EC.update σ x xty expr

    | .assert label e md | .check label e md =>
      let (e, σ) := EC.preprocess σ c e
      let e := EC.eval σ e
      match EC.denoteBool e with
      | some true =>
        σ
      | some false =>
        -- A failed assertion normally halts execution (via the `error` field,
        -- which short-circuits the rest of `Cmd.run`). When the context opts
        -- into `continuePastAssert`, record the failure and keep going so that
        -- multiple independent assertion failures can be collected in one run.
        -- An assertion does not mutate the store, so continuing past it is
        -- sound for the remaining (assertion-independent) statements.
        --
        -- `md` travels with the failure so consumers can resolve its source
        -- location (and property summary) directly, instead of treating `label`
        -- as a key into a separately-built map.
        if EC.continuePastAssert σ then
          EC.recordAssertFailure σ label e md
        else
          EC.updateError σ (.AssertFail label e md)
      | none =>
        EC.updateError σ (.Misc (unreducedMessage s!"assert ({label})" (EC.explainUnreduced σ e)))

    | .assume label e _ =>
      -- When the context opts into `ignoreAssume`, treat the assume as a no-op
      -- (skip evaluation entirely). Assumes are verification scaffolding; a
      -- concrete driver checking assertions should not be derailed by a
      -- contract-inserted `assume false` on an infeasible-but-reached path.
      if EC.ignoreAssume σ then σ
      else
        let (e, σ) := EC.preprocess σ c e
        let e := EC.eval σ e
        match EC.denoteBool e with
        | some true =>
          σ
        | some false =>
          EC.updateError σ (.Misc f!"assume ({label}) condition is false")
        | none =>
          EC.updateError σ (.Misc (unreducedMessage s!"assume ({label})" (EC.explainUnreduced σ e)))

    | .cover _ _ _ =>
      -- In the future we can record when a cover is true
      -- and assert it was hit at least once later on
      EC.updateError σ (.Misc s!"cover is not yet supported")

/--
Concrete execution for Imperative's Commands.
-/
def Cmds.run [BEq P.Ident] [EvalContext P S] (σ : S) (cs : Cmds P) : S :=
  match cs with
  | [] => σ
  | c :: crest =>
    let σ := Cmd.run σ c
    Cmds.run σ crest

---------------------------------------------------------------------

end -- public section
end Imperative
