/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import StrataTest.Util.OutsideAlphabet
import StrataDDM.Integration.Lean.HashCommands

meta section
open StrataDDM (Program)

/-! ## Test: string literals are escaped before they are emitted into SMT-LIB

The companion to `SMTSymbolEscapingTest`, for the other half of what a Core program can
put into a script. A *name* that is not repaired supplies the surrounding command's
**structure**; a *literal* cannot — the only way out of a literal is a `"`, and SMT-LIB
spells an embedded one by doubling it. What a literal can do is denote a **different
string** than the program wrote, and that is enough: under an uninterpreted function, two
source strings that collapse into one SMT string make contradictory assumptions, the
negated goal comes back `unsat`, and a VC reads `unsat` as proved.

So these tests run a real solver and check a verdict, as the symbol tests do. A test on
the emitted text alone would not catch this: the point is that the solver is handed a
*decidable* question about the string the program actually wrote. Spellings are pinned
separately in `StrataTest.Languages.SMT.StringLitTests`.

Each obligation below is false, so anything other than `❌ fail` means a literal has been
read as a different string. The `assume`d equations are the mechanism: they are consistent
exactly when the literals they mention are distinct, which is what the escaping has to
preserve.
-/

namespace Strata

/-! ### A non-ASCII literal under an uninterpreted function

The literal must be *unfolded* to reach SMT at all, which is why it sits under `f`: a
comparison between two literals is decided before the solver ever sees it. -/
private def nonAsciiUnderUF : Program :=
#strata
program Core;
function f (s : string) : int;
procedure Test()
{
  assume [h]: f("héllo") == 6;
  assert [bad]: false;
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: bad
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify nonAsciiUnderUF

---------------------------------------------------------------------

/-! ### A literal whose own characters spell an SMT-LIB escape

The first literal contains the six characters `\ u { 4 1 }`. Escaping its backslash as
`\u{5c}` prevents the sequence from being interpreted as the code point `A`, so the two
assumptions remain consistent and the false obligation fails as expected. -/
private def backslashUEscape : Program :=
#strata
program Core;
function f (s : string) : int;
procedure Test()
{
  assume [h1]: f("\\u{41}") == 1;
  assume [h2]: f("A") == 2;
  assert [bad]: false;
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: bad
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify backslashUEscape

---------------------------------------------------------------------

/-! ### Distinct non-ASCII literals stay distinct

The injectivity the escaping has to supply, at the level where it matters. An escaping
that mapped every unemittable character to one replacement would pass the two tests above
and fail this one: `héllo` and `hallo` would become the same SMT string, the assumptions
would contradict, and the obligation would come back proved. -/
private def distinctNonAsciiLiterals : Program :=
#strata
program Core;
function f (s : string) : int;
procedure Test()
{
  assume [h1]: f("héllo") == 1;
  assume [h2]: f("hállo") == 2;
  assert [bad]: false;
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: bad
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify distinctNonAsciiLiterals

---------------------------------------------------------------------

/-! ### The same non-ASCII literal is the same string: an obligation that must be *proved*

The other direction, and the one a too-aggressive escaping would break. `❌ fail` and
`🚨 Crash` are both visible; an escaping that made two occurrences of one literal denote
different strings would instead cost a *valid* proof, and `unknown` is not proved. So one
test here has to come back `✅ pass`, for a reason the solver can only reach by seeing the
two literals as equal. -/
private def sameNonAsciiLiteralProves : Program :=
#strata
program Core;
function f (s : string) : int;
procedure Test()
{
  assume [h]: f("héllo") == 6;
  assert [good]: 6 == f("héllo");
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: good
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify sameNonAsciiLiteralProves

---------------------------------------------------------------------

/-! ### Characters beyond the BMP, and the string theory applied to one

An emoji is code point `0x1f600`, inside the `String` sort's alphabet and inside what five
hex digits can name, so it is representable and no surrogate pair is involved. -/
private def astralLiteral : Program :=
#strata
program Core;
function f (s : string) : int;
procedure Test()
{
  assume [h1]: f("😀") == 1;
  assume [h2]: f("x") == 2;
  assert [bad]: false;
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: bad
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify astralLiteral

---------------------------------------------------------------------

/-! ### An unencodable obligation fails only its own obligation

The SMT-LIB `String` alphabet ends at `0x2FFFF`, and no Core string goes beyond it: every front
end refuses a literal with a code point there (see `StringLiteralAlphabetTests`), so no
obligation holds one. What these tests check is that an obligation the SMT encoder refuses gets
its encoding result and the others their verdicts. `re.loop` takes its bounds as SMT-LIB
indices, so one whose bound is the variable `k` has no encoding (`literalIndexOps`): the first
procedure's obligation contains one, and verification continues to a separate procedure whose
ASCII-string obligation reaches the solver and passes. -/

private def unsupportedLiteralIsolated : Program :=
#strata
program Core;
function f (s : string) : int;
procedure Unsupported(k : int)
{
  assume [h]: str.in.re("ab", re.loop(re.allchar(), k, 2));
  assert [unsupported]: false;
};
procedure Unrelated()
{
  assume [safe]: f("safe") == 2;
  assert [unrelated]: f("safe") == 2;
};
#end

/--
info: Parse errors:
  4:26: U+E0001 is outside the SMT-LIB string alphabet, which stops below 0x30000
-/
#guard_msgs in
#eval do IO.print (← Core.Tests.outsideAlphabetParseErrors unsupportedLiteralIsolated)

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: unsupported
Property: assert
Result: 🚨 SMT Encoding Error! Natural numbers expected as indices for re.loop.
Original expression: re.loop(re.allchar(), k@0, 2)

Obligation: unrelated
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify unsupportedLiteralIsolated

---------------------------------------------------------------------

/-! ### A CSE-hoisted unencodable term still fails only its users

Repeating the unsupported subterm makes CSE extract it into a `$__cse`
definition. Symbolic evaluation places all obligations in one synthetic
procedure, so the definition is initially hoisted above both source
procedures' VC branches. Per-obligation dependency pruning must retain it for
the first VC while keeping it out of the unrelated VC's SMT query. -/
private def cseUnsupportedLiteralIsolated : Program :=
#strata
program Core;
function f (s : string) : int;
procedure Unsupported(k : int)
{
  assume [h1]: str.in.re("ab", re.loop(re.allchar(), k, 2));
  assume [h2]: str.in.re("ab", re.loop(re.allchar(), k, 2));
  assert [cse_unsupported]: false;
};
procedure Unrelated()
{
  assume [safe]: f("safe") == 2;
  assert [cse_unrelated]: f("safe") == 2;
};
#end

/--
info: Parse errors:
  4:27: U+E0001 is outside the SMT-LIB string alphabet, which stops below 0x30000
-/
#guard_msgs in
#eval do IO.print (← Core.Tests.outsideAlphabetParseErrors cseUnsupportedLiteralIsolated)

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: cse_unsupported
Property: assert
Result: 🚨 SMT Encoding Error! Natural numbers expected as indices for re.loop.
Original expression: re.loop(re.allchar(), k@0, 2)

Obligation: cse_unrelated
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify cseUnsupportedLiteralIsolated

/-! The pruning occurs before backend selection, so incremental and parallel
    discharge must observe the same per-obligation isolation. -/
/--
info:
Obligation: cse_unsupported
Property: assert
Result: 🚨 SMT Encoding Error! Natural numbers expected as indices for re.loop.
Original expression: re.loop(re.allchar(), k@0, 2)

Obligation: cse_unrelated
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify cseUnsupportedLiteralIsolated
  (options := { Core.VerifyOptions.quiet with incremental := true })

/--
info:
Obligation: cse_unsupported
Property: assert
Result: 🚨 SMT Encoding Error! Natural numbers expected as indices for re.loop.
Original expression: re.loop(re.allchar(), k@0, 2)

Obligation: cse_unrelated
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify cseUnsupportedLiteralIsolated
  (options := { Core.VerifyOptions.quiet with parallelWorkers := 2 })

/-! ### A string outside SMT-LIB's alphabet fails only its own obligation

Core spells the string `a`, U+E0001, `b`, which SMT-LIB's alphabet does not hold, as the
`cpString` literal `cp"a\u{e0001}b"`. Until the SMT encoder encodes `cpString` (stage 3) it
refuses every obligation with one. Repeating the literal makes CSE hoist it, and the unrelated
procedure's obligation leaves that definition out and passes, on every backend. -/
private def cpLiteralIsolated : Program :=
#strata
program Core;
function f (s : cpString) : int;
function g (s : string) : int;
procedure Unsupported()
{
  assume [h1]: f(cp"a\u{e0001}b") == 1;
  assume [h2]: f(cp"a\u{e0001}b") == 1;
  assert [cp_unsupported]: false;
};
procedure Unrelated()
{
  assume [safe]: g("safe") == 2;
  assert [cp_unrelated]: g("safe") == 2;
};
#end

/--
info:
Obligation: cp_unsupported
Property: assert
Result: 🚨 SMT Encoding Error! SMT encoding: the string type cpString has no SMT encoding yet; only SMT-LIB's strings (smtString) are encoded

Obligation: cp_unrelated
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify cpLiteralIsolated (options := Core.VerifyOptions.quiet)

/--
info:
Obligation: cp_unsupported
Property: assert
Result: 🚨 SMT Encoding Error! SMT encoding: the string type cpString has no SMT encoding yet; only SMT-LIB's strings (smtString) are encoded

Obligation: cp_unrelated
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify cpLiteralIsolated
  (options := { Core.VerifyOptions.quiet with incremental := true })

/--
info:
Obligation: cp_unsupported
Property: assert
Result: 🚨 SMT Encoding Error! SMT encoding: the string type cpString has no SMT encoding yet; only SMT-LIB's strings (smtString) are encoded

Obligation: cp_unrelated
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify cpLiteralIsolated
  (options := { Core.VerifyOptions.quiet with parallelWorkers := 2 })

---------------------------------------------------------------------

/-! ### Each obligation gets only the CSE definitions it uses

A CSE definition hoisted above every obligation is dropped from those that do
not use it, encodable or not: it could mention a function the obligation does
not, and so bring that function's axioms into its context. Each procedure below
contributes one CSE definition, and the inspection backend must see only that
one on each obligation. -/
private def encodableCSEDefinitionsArePruned : Program :=
#strata
program Core;
function f (s : string) : int;
procedure First()
{
  assume [a1]: f("alpha") == 1;
  assume [a2]: f("alpha") == 1;
  assert [first]: false;
};
procedure Second()
{
  assume [b1]: f("beta") == 2;
  assume [b2]: f("beta") == 2;
  assert [second]: false;
};
#end

private def reportCSEDefinitionCount : Core.MkDischargeFn :=
  fun _options _counter _tempDir _vars _md label _termCache _captured _pctx =>
    fun _assumptions _obligation _ctx _sat _valid varDefs _varDecls => do
      let count := (varDefs.filter fun d =>
        d.name.startsWith "$__cse.").length
      IO.println s!"{label}: {count} shared CSE definitions"
      return .ok (.unknown, .unknown, .init)

/--
info: first: 1 shared CSE definitions
second: 1 shared CSE definitions
---
info:
Obligation: first
Property: assert
Result: ❓ unknown

Obligation: second
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify encodableCSEDefinitionsArePruned
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic })
  (mkDischarge := reportCSEDefinitionCount)

/-! Under `CELMode.gating`, which reconstructs and replays each counterexample, the solver is
sent the same definitions. -/

/--
info: first: 1 shared CSE definitions
second: 1 shared CSE definitions
---
info:
Obligation: first
Property: assert
Result: ❓ unknown

Obligation: second
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify encodableCSEDefinitionsArePruned
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := .gating })
  (mkDischarge := reportCSEDefinitionCount)

/-! ### Similar-looking IO errors are not encoding results

Classification uses `SolverError.encoding`, not diagnostic text. This fake
backend deliberately throws an ordinary IO error whose text resembles an
encoding error; it must remain a fatal pipeline error. The run leaves out
contextual rewriting (`pipelineWithoutContextualRewrite`), which would prove the
goal before it reaches the backend. -/

private def similarLookingIOFailure : Core.MkDischargeFn :=
  fun _options _counter _tempDir _vars _md _label _termCache _captured _pctx =>
    fun _assumptions _obligation _ctx _sat _valid _varDefs _varDecls =>
      throw (IO.userError
        "SMT text encoding failed: this is an ordinary backend IO failure")

/--
error: SMT text encoding failed: this is an ordinary backend IO failure
-/
#guard_msgs in
#eval do
  Core.verify sameNonAsciiLiteralProves
    (options := Core.VerifyOptions.quiet)
    (pipeline := some (← IO.ofExcept (Core.pipelineWithoutContextualRewrite .quiet)))
    (mkDischarge := similarLookingIOFailure)

/-! ### The alphabet check looks inside collection literals

`StrLitsInAlphabet`, which the phase-correctness proofs assume of a program, checks the strings
in map and sequence literals as well as the top-level ones. -/

section
open Core.Specification.Analysis

/-- A code point outside SMT-LIB's string alphabet. -/
private def outside : String := String.singleton (Char.ofNat 0x10FFFF)

-- No Core string holds such a code point, so no literal, map or sequence literal included, has one.
#guard (Strata.SmtStr.ofString? outside).isNone
#guard (Strata.SmtStr.ofString? ("a" ++ outside)).isNone
#guard StrLitsInAlphabet
  (.const Core.valueLoc (.mapConst .string .string (.strConst .smt (Strata.SmtStr.ofString! "d")) #[(.strConst .smt (Strata.SmtStr.ofString! "k"), .strConst .smt (Strata.SmtStr.ofString! "v"))]))
end

end Strata
