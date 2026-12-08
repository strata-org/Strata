/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import Strata.Languages.Core
public meta import Strata.Languages.Core.DDMTransform.Translate
public meta import StrataDDM.Elab
public meta import StrataDDM.BuiltinDialects.Init

/-! # Helpers of the tests that check Core's evaluator against cvc5

`StringEvalAgreementTest.lean` and `CoreEvalAgreementTest.lean` verify each lemma twice: once
in a form that Core's evaluator folds, and once in a form that only cvc5 can decide. This
module holds what the two share: `Case`, a lemma whose goal has placeholders for its
arguments; `verdicts`, which verifies a program and records which obligations reached the
solver; `compareForms`, which verifies the two forms of a list of lemmas and prints one line
per lemma; `comparison` and `who`, which make up those lines; and `agreementLine`, the line
both tests print for a lemma whose second form must reach the solver. -/

meta section

public section

namespace Core.EvalAgreementTestUtils

open Strata

/-- A lemma over arguments written as Core literals: `$i` in `goal` stands for the `i`-th
    argument. -/
structure Case where
  name : String
  goal : String
  args : List String

/-- `c.goal` with each `$i` replaced by `arg i`. -/
def Case.render (c : Case) (arg : Nat → String) : String :=
  (List.range c.args.length).reverse.foldl
    (fun g i => g.replace s!"${i}" (arg i)) c.goal

/-- Parse the text of a Core program. -/
def parseText (text : String) : IO Core.Program := do
  let dialects := StrataDDM.Elab.LoadedDialects.ofDialects! #[StrataDDM.initDialect, Strata.Core]
  let sp ← StrataDDM.Elab.parseStrataProgramFromDialect dialects "Core"
    (StrataDDM.Parser.stringInputContext ⟨"evalAgreement"⟩ text)
  pure (TransM.run Inhabited.default (translateProgram sp)).fst

/-- How a verdict reports an SMT encoding error. -/
private def encodingError : String := "🚨 SMT Encoding Error!"

/-- `outcome` with an SMT encoding error cut to its kind, so the expected output does not
    depend on the wording of the encoder's message. -/
private def verdictKind (outcome : String) : String :=
  if (outcome.splitOn encodingError).length > 1 then encodingError else outcome

/-- The verdict of `solver` on each obligation of `text`, and whether a query for it reached
    the solver, by label. The run leaves out contextual rewriting
    (`pipelineWithoutContextualRewrite`), so that every lemma reaches the solver. -/
def verdicts (text : String) (solver := "cvc5") : IO (List (String × String × Bool)) := do
  let reached ← IO.mkRef ([] : List String)
  let mk : Core.MkDischargeFn := fun options counter dir vars md label cache captured pctx =>
    fun as goal ctx sat val defs decls => do
      reached.modify (label :: ·)
      Core.mkDischargeFn options counter dir vars md label cache captured pctx
        as goal ctx sat val defs decls
  let options := { Core.VerifyOptions.quiet with solver }
  let pipeline ← IO.ofExcept (Strata.Core.pipelineWithoutContextualRewrite options)
  match ← (Strata.Core.verifyProgram (← parseText text) options (pipeline := some pipeline)
      (mkDischarge := mk)).toBaseIO with
  | .error e => throw (IO.userError s!"verification failed: {e}")
  | .ok results =>
    let reached ← reached.get
    return results.toList.map fun r =>
      let label := r.obligation.label
      (label, verdictKind r.formatOutcome, reached.contains label)

/-- How the two verdicts compare: nothing when they are equal, `DISAGREE` when both sides
    decided and differ, and `fail-closed` when the solver side is an
    encoding error, which refuses the lemma instead of deciding it. -/
def comparison (l p : String) : String :=
  if l == p then ""
  else if p == encodingError then
    " fail-closed"
  else " DISAGREE"

/-- Who reached a verdict: `cvc5` when a query reached the solver, `evaluator` otherwise. -/
def who (solver : Bool) : String := if solver then "cvc5" else "evaluator"

/-- Verify each case, named `name c`, as the procedures `left c` and `right c`, each list of
    procedures after `prelude`, and print the line `line` makes of the two verdicts, each
    with whether a query reached the solver. -/
def compareForms {α : Type} (name : α → String) (cases : List α) (left right : α → String)
    (line : α → String × Bool → String × Bool → IO String) (prelude : String := "") :
    IO Unit := do
  let onLeft ← verdicts (prelude ++ String.join (cases.map left))
  let onRight ← verdicts (prelude ++ String.join (cases.map right))
  for c in cases do
    match onLeft.lookup (name c), onRight.lookup (name c) with
    | some l, some r => IO.println (← line c l r)
    | _, _ => IO.println s!"{name c}: missing obligation"

/-- The line for the case named `name`: both verdicts, who reached each, and how they
    compare. Fails if the second form did not reach the solver: the pipeline would then have
    folded it with the assumed equalities, and the case would compare the evaluator with
    itself. -/
def agreementLine (name : String) : String × Bool → String × Bool → IO String
  | (l, ls), (p, ps) => do
    unless ps do
      throw (IO.userError s!"{name}: the parameter lemma did not reach the solver")
    pure s!"{name}: {who ls} {l}, {who ps} {p}{comparison l p}"

end Core.EvalAgreementTestUtils

end -- public section
end -- meta section
