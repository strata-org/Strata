/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-
Typing of the structured handler, rejection side: a `catch` clause's `when` guard is
an ordinary boolean expression, so a non-boolean guard is a type error reported
during resolution — the pipeline never reaches translation.

The well-typed cases, which also run through the interpreter, live in
`EndToEndTests/Execution/Exceptions/TryCatchThrow.lean`.
-/

-- Ill-typed: the `when` guard is an int, not a bool.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;

procedure badGuard()
  opaque
{
  try {
//^ warning: the `catch` clause(s) of this `try` can never fire
    check true
  } catch e when 5 {
//               ^ error: expected 'bool', got 'int'
    check true
  }
};
// current cortex-verify: fails Laurel resolution failed: [the `catch` clause(s) of this `try` can never fire: no exception type could be determined for the `try` body, so they are discarded and the body is verified as if no handler were present, expected 'bool', got 'int']
#end

-- A union guard whose operand is not boolean.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite ParseError {}
procedure badUnionGuard() opaque {
  try {
//^ warning: the `catch` clause(s) of this `try` can never fire
    check true
  } catch e when e is ParseError || 5 {
//                                  ^ error: expected 'bool', got 'int'
    check true
  }
};
// current cortex-verify: fails Laurel resolution failed: [the `catch` clause(s) of this `try` can never fire: no exception type could be determined for the `try` body, so they are discarded and the body is verified as if no handler were present, expected 'bool', got 'int']
#end
