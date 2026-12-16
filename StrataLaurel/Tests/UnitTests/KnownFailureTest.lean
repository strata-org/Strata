/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel

/-! # `// current <path>:` lines of the test harness

The lines record how a Cortex path does not yet do what a block expects. This is a test of the
harness, which has no single caller to observe it through: each case pins what the harness does
with one shape of line. The blocks that need a mismatch of Cortex with the annotations use a
program whose assertion passes where an annotation expects it to fail (`missing`), or fails where
no annotation expects it (`extra`), so that they do not depend on what Cortex does not support. -/

open StrataTest.Util
open Strata

meta def cortexInterpretOnly : MultiplePathTestOptions :=
  { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true,
    skipCortexInterpreter := false }

#guard_msgs in
#eval testLaurelExecution cortexInterpretOnly <|
#strata
program Laurel;
procedure main() entry opaque {
  assert true
//^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-interpret: missing L3 error: assertion does not hold
#end

#guard_msgs in
#eval testLaurelExecution cortexInterpretOnly <|
#strata
program Laurel;
procedure main() entry opaque {
  assert false
};
// current cortex-interpret: extra L3 error: assertion does not hold
#end

/--
error: [cortex-interpret] the recorded failures are not the failures of the path

Recorded but not occurring:
  extra L3 error: assertion does not hold

Occurring but not recorded:
  missing L3 error: assertion does not hold
-/
#guard_msgs in
#eval testLaurelExecution cortexInterpretOnly <|
#strata
program Laurel;
procedure main() entry opaque {
  assert true
//^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-interpret: extra L3 error: assertion does not hold
#end

#guard_msgs in
#eval testLaurelExecution cortexInterpretOnly <|
#strata
program Laurel;
procedure main() entry opaque {
  assert true;
//^^^^^^^^^^^ error: assertion does not hold
  assert false
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-interpret: missing L3 error: assertion does not hold
#end

/--
error: [cortex-interpret] the recorded failures are not the failures of the path

Recorded but not occurring:
  missing L5 error: assertion does not hold

Occurring but not recorded:
  missing L3 error: assertion does not hold
-/
#guard_msgs in
#eval testLaurelExecution cortexInterpretOnly <|
#strata
program Laurel;
procedure main() entry opaque {
  assert true;
//^^^^^^^^^^^ error: assertion does not hold
  assert false
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-interpret: missing L5 error: assertion does not hold
#end

#guard_msgs in
#eval testLaurelExecution cortexInterpretOnly <|
#strata
program Laurel;
procedure main() entry opaque {
  assert true;
//^^^^^^^^^^^ error: assertion does not hold
  assert true
//^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-interpret: missing L5 error: assertion does not hold
// current cortex-interpret: missing L3 error: assertion does not hold
#end

/--
error: [cortex-interpret] the recorded failures are not the failures of the path

Recorded but not occurring:
  missing L3 e

Occurring but not recorded:
  missing L3 error: assertion does not hold
-/
#guard_msgs in
#eval testLaurelExecution cortexInterpretOnly <|
#strata
program Laurel;
procedure main() entry opaque {
  assert true
//^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-interpret: missing L3 e
#end

/--
error: [cortex-interpret] the recorded failures are not the failures of the path

Occurring but not recorded:
  missing L5 error: assertion does not hold
-/
#guard_msgs in
#eval testLaurelExecution cortexInterpretOnly <|
#strata
program Laurel;
procedure main() entry opaque {
  assert true;
//^^^^^^^^^^^ error: assertion does not hold
  assert true
//^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-interpret: missing L3 error: assertion does not hold
#end

/-- error: [cortex-interpret] passes, but the block records `// current cortex-interpret:` lines. Remove them. -/
#guard_msgs in
#eval testLaurelExecution cortexInterpretOnly <|
#strata
program Laurel;
procedure main() entry opaque {
  assert true
};
// current cortex-interpret: extra L3 error: assertion does not hold
#end

#guard_msgs in
#eval testLaurelExecution { skipVerification := true } <|
#strata
program Laurel;
composite Box<T> { var v: T }
procedure main() entry opaque modifies * {
  var b: Box<int> := new Box<int>;
  assert true
};
// current cortex-interpret: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation]
#end

/--
error: [cortex-interpret] the recorded failures are not the failures of the path

Recorded but not occurring:
  fails Cortex does not support arrays

Occurring but not recorded:
  fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation]
-/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true } <|
#strata
program Laurel;
composite Box<T> { var v: T }
procedure main() entry opaque modifies * {
  var b: Box<int> := new Box<int>;
  assert true
};
// current cortex-interpret: fails Cortex does not support arrays
#end

/--
error: [cortex-interpret] the recorded failures are not the failures of the path

Recorded but not occurring:
  fails cortex-interpret:

Occurring but not recorded:
  fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation]
-/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true } <|
#strata
program Laurel;
composite Box<T> { var v: T }
procedure main() entry opaque modifies * {
  var b: Box<int> := new Box<int>;
  assert true
};
// current cortex-interpret: fails cortex-interpret:
#end

/--
error: [cortex-interpret] the recorded failures are not the failures of the path

Recorded but not occurring:
  fails Laurel to Cortex translation failed: [Cortex does not support generic composite types

Occurring but not recorded:
  fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation]
-/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true } <|
#strata
program Laurel;
composite Box<T> { var v: T }
procedure main() entry opaque modifies * {
  var b: Box<int> := new Box<int>;
  assert true
};
// current cortex-interpret: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types
#end

/--
error: [cortex-interpret] the recorded failures are not the failures of the path

Recorded but not occurring:
  missing L3 error: assertion 2 does not hold

Occurring but not recorded:
  missing L3 error: assertion 1 does not hold
-/
#guard_msgs in
#eval testLaurelExecution cortexInterpretOnly <|
#strata
program Laurel;
procedure main() entry opaque {
  assert true
//^^^^^^^^^^^ error: assertion 1 does not hold
};
// current cortex-interpret: missing L3 error: assertion 2 does not hold
#end

/-- error: known failure line names path 'interpret', expected one of [cortex-resolve, cortex-verify, cortex-interpret, cortex-cfg]: // current interpret: fails out of fuel -/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true } <|
#strata
program Laurel;
procedure main() entry opaque {
  assert true
};
// current interpret: fails out of fuel
#end

/-- error: known failure line has kind 'out', expected one of [missing, extra, fails]: // current cortex-interpret: out of fuel -/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true } <|
#strata
program Laurel;
procedure main() entry opaque {
  assert true
};
// current cortex-interpret: out of fuel
#end

/-- error: testLaurelExecution: the block records a `// current cortex-…` failure, but skips the Cortex interpreter path, so nothing checks it. Remove the line. -/
#guard_msgs in
#eval testLaurelExecution { skipCortexInterpreter := true } <|
#strata
program Laurel;
procedure main() entry opaque {
  assert true
};
// current cortex-interpret: fails Cortex does not support generic composite
#end

#guard_msgs in
#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var v: T }
procedure main() opaque modifies * {
  var b: Box<int> := new Box<int>;
  assert true
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types]
#end

/-- error: [cortex-verify] passes, but the block records `// current cortex-verify:` lines. Remove them. -/
#guard_msgs in
#eval testLaurelVerification <|
#strata
program Laurel;
procedure main() opaque {
  assert true
};
// current cortex-verify: fails Cortex does not support generic composite
#end

/-- error: testLaurelVerification: the block records a `// current cortex-…` failure of a path that only testLaurelExecution runs. Remove the line. -/
#guard_msgs in
#eval testLaurelVerification <|
#strata
program Laurel;
procedure main() opaque {
  assert true
};
// current cortex-interpret: fails Cortex does not support generic composite
#end

/-- error: testLaurelExecution: the block records a `// current cortex-verify:` failure, but sets skipVerification, so nothing checks it. Remove the line. -/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true } <|
#strata
program Laurel;
procedure main() entry opaque {
  assert true
};
// current cortex-verify: fails Cortex does not support generic composite
#end

#guard_msgs in
#eval testLaurelVerification (skipCortexVerification := true) <|
#strata
program Laurel;
composite Box<T> { var v: T }
procedure main() opaque modifies * {
  var b: Box<int> := new Box<int>;
  assert true
};
#end

/-- error: the block records a `// current cortex-verify:` failure, but skips the Cortex verification, so nothing checks it. Remove the line. -/
#guard_msgs in
#eval testLaurelVerification (skipCortexVerification := true) <|
#strata
program Laurel;
procedure main() opaque {
  assert true
};
// current cortex-verify: fails Cortex does not support generic composite
#end

#guard_msgs in
#eval testLaurelResolution <|
#strata
program Laurel;
procedure main() opaque {
  assert true
};
#end

/-- error: [cortex-resolve] passes, but the block records `// current cortex-resolve:` lines. Remove them. -/
#guard_msgs in
#eval testLaurelResolution <|
#strata
program Laurel;
procedure main() opaque {
  assert true
};
// current cortex-resolve: fails Cortex does not support generic composite
#end

/-- error: the block records a `// current cortex-resolve:` failure, but skips the Cortex resolution, so nothing checks it. Remove the line. -/
#guard_msgs in
#eval testLaurelResolution (skipCortexResolution := true) <|
#strata
program Laurel;
procedure main() opaque {
  assert true
};
// current cortex-resolve: fails Cortex does not support generic composite
#end

/-- error: testLaurelResolution: the block records a `// current cortex-…` failure of a path that only testLaurelExecution or testLaurelVerification runs. Remove the line. -/
#guard_msgs in
#eval testLaurelResolution <|
#strata
program Laurel;
procedure main() opaque {
  assert true
};
// current cortex-verify: fails Cortex does not support generic composite
#end

/-- error: testLaurelExecution: the block records a `// current cortex-resolve:` failure of a path that only testLaurelResolution runs. Remove the line. -/
#guard_msgs in
#eval testLaurelExecution {} <|
#strata
program Laurel;
procedure main() entry opaque {
  assert true
};
// current cortex-resolve: fails Cortex does not support generic composite
#end
