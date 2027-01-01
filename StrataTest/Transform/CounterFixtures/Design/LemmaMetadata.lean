/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataTest.Transform.TestSupport
import Strata.Cli.VerifyOptions
import Strata.Languages.Core.Analysis.DeductiveVerification
import Strata.Transform.HeapLowering.ConcretePerField
import Strata.Languages.Core.DDMTransform.Grammar
import StrataDDM.Integration.Lean.HashCommands

/-! A standalone driver, not a fixture: unlike its `.core.st` neighbors it runs itself. The
`#eval` below executes at build time and tolerates the known deviation as an XFAIL;
`main` enforces the strict form. Both retire when the split keeps the key's type. -/

section
open Core Core.Heap Concrete Core.Specification.Analysis

private def client : StrataDDM.Program := #strata
program Core;
  const f : Field int;
  lemma [L]: false;
#end

-- The per-field split must keep each source lemma's label and metadata; the field key
-- planted here is the ID that matches a reported failure back to its source, so dropping
-- the key's type changes that ID.
private def checkLemmaMetadata (allowKnownFailure : Bool) : IO Unit := do
  let (parsed, errors) := translateEmbedded client
  unless errors.isEmpty do throw (IO.userError s!"{errors}")
  let installed ← IO.ofExcept ((elaborate parsed).mapError (·.message))
  let fieldName := genDeclName ["field", "f"]
  let key : Expr := .op heapLoc ⟨fieldName, ()⟩ (some fieldIdTy)
  let prog := { installed with decls := installed.decls.map fun d => match d with
    | .lemma l md => .lemma l (md.pushElem (.label "field") (.expr key))
    | _ => d }
  let (_, source) ← IO.ofExcept (StrataTest.TestSupport.phaseOn Strata.Core.passTypeCheck prog)
  let [("L", md)] := lemmaIds source.decls
    | throw (IO.userError "expected one source lemma L")
  unless md.contains { fld := .label "field", value := .expr key } do
    throw (IO.userError "the source lemma is missing its typed field key")
  let (_, target) ← IO.ofExcept (StrataTest.TestSupport.phaseOn Strata.Core.passPerFieldModel source)
  if decide (LemmaLabelsKept source.decls target.decls) then return
  let untypedKey : Expr := .op heapLoc ⟨fieldName, ()⟩ none
  let known := md.map fun e =>
    if e == { fld := .label "field", value := .expr key } then { e with value := .expr untypedKey } else e
  let sourceWithUntypedKey := source.decls.map fun d => match d with
    | .lemma l _ => .lemma l known
    | other => other
  if allowKnownFailure && lemmaIds target.decls == [("L", known)] &&
      decide (LemmaLabelsKept sourceWithUntypedKey target.decls) then
    IO.println "XFAIL LemmaMetadata: the per-field split dropped the field key's type"
    return
  throw (IO.userError s!"the split did not preserve the source obligation for L\n\
      source {repr (lemmaIds source.decls)}\ntarget {repr (lemmaIds target.decls)}")

#eval checkLemmaMetadata (allowKnownFailure := true)

def main : IO Unit := checkLemmaMetadata (allowKnownFailure := false)

end
