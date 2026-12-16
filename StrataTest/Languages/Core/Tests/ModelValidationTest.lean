/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.SMTEncoder
meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands
meta import StrataTest.Languages.Core.Tests.LiftWorkBudgetTestUtils

open Imperative.StmtLift hiding CexValidity

/-!
# Model Validation Tests (the VC check)

Unit tests for the standalone VC check that decides whether a solver model
satisfies an obligation's own path condition P and goal Q, evaluated at the
`LExpr` level (`Core.runVCCheck` / `Core.applyVCVerdict` /
`Core.runVCCheckForResult`), plus the per-value `value?` flag (`smtTermIsValue`).

These are pure (no solver): each test builds a lifted model and a
`ProofObligation` directly and asserts the resulting `CEValidationVerdict` and the
adjusted `SMT.Result`. The satisfying condition tested is:
- satisfiability check (claims `P ∧ Q` sat): satisfied iff P and Q both reduce
  to `true`;
- validity check (claims `P ∧ ¬Q` sat — a counterexample): satisfied iff P
  reduces to `true` and Q reduces to `false`.
-/

meta section

namespace Core.ModelValidationTest

local instance : Core.LiftWorkBudget := Core.testLiftWorkBudget
open Core _root_.Lambda Strata.SMT
open Imperative (PathConditionEntry ExprOrNondet ProofObligation)

---------------------------------------------------------------------
-- Builders
---------------------------------------------------------------------

/-- The Core factory the check evaluates against. -/
private def F : @Lambda.Factory CoreLParams := Core.Factory
/-- The check's default evaluation fuel. -/
private def fuel : Nat := Core.vcCheckDefaultFuel

/-- The identifier named `s`. -/
private def mkId (s : String) : Expression.Ident := ⟨s, ()⟩
/-- The free variable `s`, annotated `int`. -/
private def fv (s : String) : LExpr CoreLParams.mono := .fvar default (mkId s) (some .int)
/-- The integer literal `n`. -/
private def i (n : Int) : LExpr CoreLParams.mono := .intConst default n
/-- The equality `a == b`. -/
private def eqE (a b : LExpr CoreLParams.mono) : LExpr CoreLParams.mono := .eq default a b

/-- A lifted-model binding tagged as a value (`value? = true`). -/
private def valBind (s : String) (e : LExpr CoreLParams.mono)
    : Expression.Ident × LExpr CoreLParams.mono × Bool := (mkId s, e, true)
/-- A lifted-model binding whose source value was unliftable (`value? = false`);
    the VC check's valuation (`modelValuation`) leaves it unbound. -/
private def nonValBind (s : String) (e : LExpr CoreLParams.mono)
    : Expression.Ident × LExpr CoreLParams.mono × Bool := (mkId s, e, false)

/-- A `ProofObligation` with the given assumption exprs (as one `PathCondition`)
    and goal. -/
private def mkOb (assumptions : List (LExpr CoreLParams.mono))
    (goal : LExpr CoreLParams.mono) : ProofObligation Expression :=
  { label := "t", property := .assert,
    assumptions := [assumptions.map (fun e => .assumption "a" e #[])],
    obligation := goal, metadata := {} }

/-- A `ProofObligation` with structured assumption entries (to test `.varDecl`
    and `.distinct`). -/
private def mkObEntries (entries : List (PathConditionEntry Expression))
    (goal : LExpr CoreLParams.mono) : ProofObligation Expression :=
  { label := "t", property := .assert,
    assumptions := [entries], obligation := goal, metadata := {} }

---------------------------------------------------------------------
-- runVCCheck: genuine
---------------------------------------------------------------------

-- Validity check: goal `x == 42`, model x = 0 ⇒ P true (no assumptions), Q false
-- ⇒ counterexample confirmed genuine.
#guard runVCCheck F fuel [valBind "x" (i 0)] (mkOb [] (eqE (fv "x") (i 42)))
    (isValidityCheck := Bool.true)
  == .genuine

-- Satisfiability check: goal `x == 0`, model x = 0 ⇒ P true, Q true ⇒ genuine.
#guard runVCCheck F fuel [valBind "x" (i 0)] (mkOb [] (eqE (fv "x") (i 0)))
    (isValidityCheck := Bool.false)
  == .genuine

-- Genuine with a satisfied assumption: P = `x == 0`, goal `x == 42`, x = 0,
-- validity check ⇒ P true, Q false ⇒ genuine.
#guard runVCCheck F fuel [valBind "x" (i 0)]
  (mkOb [eqE (fv "x") (i 0)] (eqE (fv "x") (i 42)))
    (isValidityCheck := Bool.true) == .genuine

---------------------------------------------------------------------
-- runVCCheck: spurious
---------------------------------------------------------------------

-- Validity check claims `x == 42` violable, but model x = 42 makes the goal
-- TRUE, so ¬Q is false ⇒ the claimed counterexample is spurious.
#guard runVCCheck F fuel [valBind "x" (i 42)] (mkOb [] (eqE (fv "x") (i 42)))
    (isValidityCheck := Bool.true)
  == .spurious

-- Validity check with an assumption the model violates: P = `x == 1`, model
-- x = 0 ⇒ P false ⇒ spurious (the path itself is not taken by the model).
#guard runVCCheck F fuel [valBind "x" (i 0)]
  (mkOb [eqE (fv "x") (i 1)] (eqE (fv "x") (i 42)))
    (isValidityCheck := Bool.true) == .spurious

---------------------------------------------------------------------
-- runVCCheck: can't-validate
---------------------------------------------------------------------

-- A read the model does not assign is SELF-COMPLETED with a canonical value of the
-- variable's annotated type (`completeValuation`), because a solver model is partial:
-- it assigns only what the query constrained. So the goal `y == 42` evaluates (at the
-- default `y = 0`) to false and the counterexample is confirmed genuine. This cannot
-- invent a counterexample: validity is still decided by evaluating A and ¬Q under the
-- completed valuation, so a completion inconsistent with the model reduces the
-- assumptions to false (`spurious`) instead.
#guard runVCCheck F fuel [valBind "x" (i 0)] (mkOb [] (eqE (fv "y") (i 42)))
    (isValidityCheck := Bool.true)
  == .genuine

-- Same when the model *does* carry the binding but its value was unliftable
-- (`value? = false`): the binding is dropped, then self-completion supplies the
-- type default.
#guard runVCCheck F fuel [nonValBind "x" (i 0)] (mkOb [] (eqE (fv "x") (i 42)))
    (isValidityCheck := Bool.true)
  == .genuine

-- Self-completion only fills what it can type: an UNANNOTATED free variable has no
-- type to default from, so the read is still stuck and the verdict is can't-validate.
-- Obligations whose CSE temporaries read unannotated program constants are therefore
-- can't-validate.
#guard runVCCheck F fuel [valBind "x" (i 0)]
    (mkOb [] (eqE (.fvar default (mkId "z") none) (i 42))) (isValidityCheck := Bool.true)
  == .cantValidate "goal did not reduce to a boolean"

-- Quantified-P: an assumption `∀ q : int. q == q` does not reduce under
-- `LExpr.eval`, so P is stuck ⇒ can't-validate. The conjunct is NOT skipped or
-- assumed true.
/-- The quantified assumption `∀ q : int. q == q`. -/
private def forallQ : LExpr CoreLParams.mono :=
  LExpr.all default "q" (some .int) (eqE (.bvar default 0) (.bvar default 0))

#guard runVCCheck F fuel [valBind "x" (i 0)]
    (mkOb [forallQ] (eqE (fv "x") (i 42))) (isValidityCheck := Bool.true)
  == .cantValidate "path condition did not reduce to a boolean"

---------------------------------------------------------------------
-- distinct / varDecl path-condition entries
---------------------------------------------------------------------

-- `.distinct` violated: model x = 0, y = 0, assumption `distinct [x, y]` ⇒ P
-- false ⇒ spurious. Goal `x == 42` (would be a counterexample if P held).
#guard runVCCheck F fuel [valBind "x" (i 0), valBind "y" (i 0)]
  (mkObEntries [.distinct "d" [fv "x", fv "y"]] (eqE (fv "x") (i 42)))
    (isValidityCheck := Bool.true)
  == .spurious

-- `.distinct` holding over integer literals: model x = 0, y = 1 ⇒ P true; goal `x == 42` is
-- false ⇒ genuine.
#guard runVCCheck F fuel [valBind "x" (i 0), valBind "y" (i 1)]
  (mkObEntries [.distinct "d" [fv "x", fv "y"]] (eqE (fv "x") (i 42)))
    (isValidityCheck := Bool.true)
  == .genuine

/-- The type `Map int int`. -/
private def mapII : LMonoTy := .tcons "Map" [.int, .int]
/-- The function type `a → b`. -/
private def arr (a b : LMonoTy) : LMonoTy := .tcons "arrow" [a, b]
/-- The map of type `Map int int` that `mapConst(0)` is, updated at the keys of `kvs`, in
    order. -/
private def mapOf (kvs : List (Int × Int)) : LExpr CoreLParams.mono :=
  kvs.foldl (fun m (k, v) => LExpr.mkApp default
      (.op default ⟨"update", ()⟩ (some (arr mapII (arr .int (arr .int mapII))))) [m, i k, i v])
    (LExpr.mkApp default (.op default ⟨"mapConst", ()⟩ (some (arr .int mapII))) [i 0])

-- The two maps below evaluate to two different map constants, which are the same map.
#guard match evalBounded fuel F (fun _ => none) (mapOf [(1, 1), (2, 2)]),
    evalBounded fuel F (fun _ => none) (mapOf [(2, 2), (1, 1)]) with
  | some (.const _ c), some (.const _ d) => c != d
  | _, _ => false

-- `.distinct` over two maps that are the same map, built in different orders: the values are not
-- primitive literals, so the check does not decide the fact (it would read the two expressions
-- as two different values) and cannot validate.
#guard runVCCheck F fuel [valBind "x" (i 0)]
  (mkObEntries [.distinct "d" [mapOf [(1, 1), (2, 2)], mapOf [(2, 2), (1, 1)]]]
    (eqE (fv "x") (i 42)))
    (isValidityCheck := Bool.true)
  == .cantValidate "a distinct fact over a value other than a primitive literal"

-- `.varDecl (.det)` feeds the env: `z := 5`, goal `z == 5`, empty model,
-- satisfiability check ⇒ P true (varDecl is not a conjunct), Q true ⇒ genuine.
#guard runVCCheck F fuel []
    (mkObEntries [.varDecl (mkId "z") (Lambda.LTy.forAll [] Lambda.LMonoTy.int) (.det (i 5))]
      (eqE (fv "z") (i 5)))
    (isValidityCheck := Bool.false)
  == .genuine

---------------------------------------------------------------------
-- applyVCVerdict / runVCCheckForResult: demotion and promotion
---------------------------------------------------------------------

/-- The solver model `x = 0`. -/
private def modelXeq0 : Imperative.SMT.Model Expression.Ident := [(mkId "x", .prim (.int 0))]

private def rSat : Imperative.SMT.Result Expression.Ident := .sat modelXeq0
private def rUnkCand : Imperative.SMT.Result Expression.Ident := .unknown (some modelXeq0)
private def rUnsat : Imperative.SMT.Result Expression.Ident := .unsat

-- genuine keeps `.sat`.
#guard applyVCVerdict .genuine rSat == rSat
-- genuine PROMOTES a candidate `.unknown (some m)` → `.sat m`.
#guard applyVCVerdict .genuine rUnkCand == rSat
-- spurious DEMOTES `.sat m` → `.unknown (some m)`.
#guard applyVCVerdict .spurious rSat == rUnkCand
-- can't-validate DEMOTES `.sat m` → `.unknown (some m)`.
#guard applyVCVerdict (.cantValidate "r") rSat == rUnkCand
-- a spurious/can't-validate candidate STAYS `.unknown (some m)`.
#guard applyVCVerdict .spurious rUnkCand == rUnkCand
-- results with no model are unchanged.
#guard applyVCVerdict (.cantValidate "r") rUnsat == rUnsat

-- End-to-end via runVCCheckForResult: candidate-model PROMOTION. Validity check,
-- goal `x == 42`, candidate model x = 0 ⇒ genuine ⇒ `.unknown (some m)` → `.sat m`.
#guard (runVCCheckForResult F fuel (mkOb [] (eqE (fv "x") (i 42))) "vc.val"
          (isValidityCheck := Bool.true) rUnkCand (some [valBind "x" (i 0)])).adjusted == rSat

-- The type gate (`checkedModel`). The goal `x == 0` reads `x` at `int`; the model gives it
-- `true`, a value of the wrong type. The value loses its flag and `x` takes its type's
-- default, `0`, which satisfies the goal: the check reports `spurious`, and `.sat m` is
-- demoted to `.unknown (some m)`.
#guard (runVCCheckForResult F fuel (mkOb [] (eqE (fv "x") (i 0))) "vc.val"
          (isValidityCheck := Bool.true) rSat
          (some [valBind "x" (.boolConst default true)])).adjusted == rUnkCand
#guard match (runVCCheckForResult F fuel (mkOb [] (eqE (fv "x") (i 0))) "vc.val"
          (isValidityCheck := Bool.true) rSat
          (some [valBind "x" (.boolConst default true)])).checked with
  | some (m, v) => m.map (·.2.2) == [Bool.false] && v == .spurious
  | none => Bool.false
-- `SMT.Result.toValuation` reads the same gated model: its verdict is `spurious` too.
#guard (SMT.Result.toValuation rSat ∅ F fuel (mkOb [] (eqE (fv "x") (i 0)))
          (lifted := some [valBind "x" (.boolConst default true)])).2 == .spurious

-- runVCCheckForResult with no model (`.unsat`) is a no-op and logs nothing.
#guard (runVCCheckForResult F fuel (mkOb [] (eqE (fv "x") (i 42))) "vc.val"
          (isValidityCheck := Bool.true) rUnsat none).logEntry.isNone

-- The log entry records the verdict in its phase name.
#guard match (runVCCheckForResult F fuel (mkOb [] (eqE (fv "x") (i 42))) "vc.val"
          (isValidityCheck := Bool.true) rSat (some [valBind "x" (i 0)])).logEntry with
  | some e => e.phase == "vc.val: genuine"
  | none => Bool.false

--------------------------------------------------------------------
-- applyReconstructionVerdict: the third gate (source reproducibility)
--------------------------------------------------------------------

/-! The VC check above asks whether the solver's model falsifies the obligation's
own VC. This gate asks the stronger question whether the failure is *reproducible in
the source program*, and only a `Fail` outcome (a claimed top-level counterexample that
replay re-executed to the target assertion's failure) answers yes. These tests pin the
direction of each adjustment and what the gate leaves alone. -/

/-- A counterexample at the failing statement `assert t : false`, with an empty store
    and an empty oracle. -/
private def cexTrivial : Imperative.CexA Expression Command :=
  { cfg := Imperative.IConfig.stmt (.cmd (.cmd (.assert "t" Core.false #[])))
      (.ofStore (fun _ => none) Core.Factory)
    oracle := [] }

/-- A lone claim: the `Fail` shape. -/
private def claimOnly : BackLinkOutcome Expression Command := ⟨[], .confirmed cexTrivial 1⟩
/-- An unconfirmed slice alone. -/
private def sliceOnly : BackLinkOutcome Expression Command := ⟨[cexTrivial],
    .unconfirmed .notGenuine⟩
/-- An unconfirmed slice followed by a claim. -/
private def sliceThenClaim : BackLinkOutcome Expression Command :=
  ⟨[cexTrivial], .confirmed cexTrivial 1⟩

/-- An outcome with `.unsat` satisfiability and `.sat` validity (model `x = 0`). -/
private def oSatVal : VCOutcome :=
  { satisfiabilityProperty := .unsat, validityProperty := .sat modelXeq0 }
/-- An outcome with `.unsat` satisfiability and a candidate `.unknown` validity. -/
private def oUnkVal : VCOutcome :=
  { satisfiabilityProperty := .unsat, validityProperty := .unknown (some modelXeq0) }

-- A `Fail` outcome keeps `.sat` — the failure is demonstrated at the source.
#guard (applyReconstructionVerdict .assert claimOnly true oSatVal).validityProperty
  == rSat
-- A `Fail` outcome PROMOTES a candidate `.unknown (some m)` → `.sat m`: a witness
-- replayed at the source outranks whatever left an earlier gate unsure.
#guard (applyReconstructionVerdict .assert claimOnly true oUnkVal).validityProperty
  == rSat
-- A `Fail` outcome whose replay does not confirm the counterexample (it may violate a fact the
-- replay does not read, `liftConfirmsOf`) leaves the candidate `.unknown`, and demotes
-- a `.sat`.
#guard (applyReconstructionVerdict .assert claimOnly false oUnkVal).validityProperty
  == .unknown (some modelXeq0)
#guard (applyReconstructionVerdict .assert claimOnly false oSatVal).validityProperty
  == .unknown (some modelXeq0)
-- A `Fail` outcome the replay confirms, but whose lift gives a reason not to report it confirmed
-- (`VCResult.liftDemotion`), leaves the candidate `.unknown` and demotes a `.sat`.
#guard (applyReconstructionVerdict .assert claimOnly true oUnkVal (some "r")).validityProperty
  == .unknown (some modelXeq0)
#guard (applyReconstructionVerdict .assert claimOnly true oSatVal (some "r")).validityProperty
  == .unknown (some modelXeq0)

/-- A result whose lift gave a confirmed `Fail` outcome with a reason not to report it confirmed,
    with a `.sat` gated check. -/
private def demotedResult : VCResult :=
  { obligation := mkOb [] (eqE (fv "x") (i 42)), outcome := .ok oSatVal,
    reconstruction := .reconstructed claimOnly, liftConfirms := true,
    liftDemotion := some "r" }

-- The SARIF status of such a result reads the demotion (`VCResult.liftConfirmed`): its
-- counterexample is never reported genuine.
#guard (demotedResult.sourceCounterexampleProperties.map Prod.fst) == some "unknown"
-- Without the demotion the same result has a genuine counterexample.
#guard ({ demotedResult with liftDemotion := none }.sourceCounterexampleProperties.map Prod.fst)
  == some "genuine"

-- A non-`Fail` outcome DEMOTES `.sat m` → `.unknown (some m)`, keeping the model for display.
#guard (applyReconstructionVerdict .assert .empty true oSatVal).validityProperty
  == rUnkCand
#guard (applyReconstructionVerdict .assert sliceOnly true oSatVal).validityProperty
  == rUnkCand
#guard (applyReconstructionVerdict .assert sliceThenClaim true oSatVal).validityProperty
  == rUnkCand

-- For an assert the gate never touches the SATISFIABILITY property.
#guard (applyReconstructionVerdict .assert .empty true oSatVal).satisfiabilityProperty
  == rUnsat
#guard (applyReconstructionVerdict .assert claimOnly true oUnkVal).satisfiabilityProperty
  == rUnsat

-- A proved-valid obligation is never disturbed: `.unsat` validity stays `.unsat`,
-- even were a reconstruction outcome somehow present.
#guard (applyReconstructionVerdict .assert claimOnly true
          { satisfiabilityProperty := .unsat, validityProperty := .unsat }).validityProperty
  == rUnsat
#guard (applyReconstructionVerdict .assert .empty true
          { satisfiabilityProperty := .unsat, validityProperty := .unsat }).validityProperty
  == rUnsat

-- A modelless `.unknown none` cannot be promoted (there is no model to report).
#guard (applyReconstructionVerdict .assert claimOnly true
          { satisfiabilityProperty := .unsat, validityProperty := .unknown none }).validityProperty
  == (Imperative.SMT.Result.unknown none : Imperative.SMT.Result Expression.Ident)

-- Covers: the gate acts on the SATISFIABILITY property (a replayed witness reaches
-- the cover with its condition true, i.e. a model of `P ∧ Q`) and never on validity.
/-- A cover outcome with `.sat` satisfiability and a candidate `.unknown` validity. -/
private def oCoverSat : VCOutcome :=
  { satisfiabilityProperty := .sat modelXeq0, validityProperty := .unknown (some modelXeq0) }
/-- A cover outcome with a candidate `.unknown` satisfiability and `.sat` validity. -/
private def oCoverUnk : VCOutcome :=
  { satisfiabilityProperty := .unknown (some modelXeq0), validityProperty := .sat modelXeq0 }

-- A `Fail` outcome keeps a cover's `.sat` satisfiability …
#guard (applyReconstructionVerdict .cover claimOnly true oCoverSat).satisfiabilityProperty
  == rSat
-- … and promotes a candidate `.unknown (some m)` satisfiability to `.sat m`.
#guard (applyReconstructionVerdict .cover claimOnly true oCoverUnk).satisfiabilityProperty
  == rSat
-- … but not when the replay does not confirm it.
#guard (applyReconstructionVerdict .cover claimOnly false oCoverUnk).satisfiabilityProperty
  == .unknown (some modelXeq0)
-- A non-`Fail` outcome demotes a cover's `.sat` satisfiability to `.unknown (some m)`.
#guard (applyReconstructionVerdict .cover .empty true oCoverSat).satisfiabilityProperty
  == rUnkCand
#guard (applyReconstructionVerdict .cover sliceOnly true oCoverSat).satisfiabilityProperty
  == rUnkCand
#guard (applyReconstructionVerdict .cover sliceThenClaim true oCoverSat).satisfiabilityProperty
  == rUnkCand
-- A cover's validity is never touched: a `Fail` outcome does NOT promote validity
-- `.unknown (some m)` to `.sat` ("can be false" is not what a witness shows) …
#guard (applyReconstructionVerdict .cover claimOnly true oCoverSat).validityProperty
  == rUnkCand
-- … and a non-`Fail` outcome does not demote a cover's `.sat` validity.
#guard (applyReconstructionVerdict .cover .empty true oCoverUnk).validityProperty
  == rSat
-- A cover whose satisfiability is `.unsat` stays `.unsat`.
#guard (applyReconstructionVerdict .cover claimOnly true
          { satisfiabilityProperty := .unsat, validityProperty := .unsat }).satisfiabilityProperty
  == rUnsat

end Core.ModelValidationTest
