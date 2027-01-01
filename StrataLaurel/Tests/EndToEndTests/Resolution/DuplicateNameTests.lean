/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
/-
Tests that the resolution pass detects duplicate names in the same scope.
-/

meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! ## Duplicate static procedure names -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure foo() opaque { };
procedure foo() opaque { };
//        ^^^ error: Duplicate definition 'foo' is already defined in this scope
// current cortex-resolve: missing L3 error: Duplicate definition 'foo' is already defined in this scope
#end

/-! ## Duplicate type names -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Foo { }
composite Foo { }
//        ^^^ error: Duplicate definition 'Foo' is already defined in this scope
// current cortex-resolve: missing L3 error: Duplicate definition 'Foo' is already defined in this scope
#end

/-! ## Duplicate field names in a composite type -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Foo {
  var f: int
  var f: bool
//    ^ error: Duplicate definition 'Foo.f' is already defined in this scope
}
// current cortex-resolve: missing L4 error: Duplicate definition 'Foo.f' is already defined in this scope
#end

/-! ## Duplicate parameter names in a procedure -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure foo(x: int, x: bool) opaque { };
//                    ^ error: Duplicate definition 'x' is already defined in this scope
// current cortex-resolve: missing L2 error: Duplicate definition 'x' is already defined in this scope
// current cortex-resolve: extra L1 error: procedure foo: variable x is declared with the types int and bool
#end

/-! ## Duplicate instance procedure names in a composite type -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Foo {
  procedure bar() opaque { };
  procedure bar() opaque { };
//          ^^^ error: Duplicate definition 'Foo$bar' is already defined in this scope
}
// current cortex-resolve: missing L4 error: Duplicate definition 'Foo$bar' is already defined in this scope
#end

/-! ## Duplicate local variable names in the same block -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure foo() opaque {
  var x: int := 1;
  var x: int := 2
//    ^ error: Duplicate definition 'x' is already defined in this scope
};
// current cortex-resolve: missing L4 error: Duplicate definition 'x' is already defined in this scope
#end

/-! ## Procedure and type with the same name -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Foo { }
procedure Foo() opaque { };
//        ^^^ error: Duplicate definition 'Foo' is already defined in this scope
// current cortex-resolve: missing L3 error: Duplicate definition 'Foo' is already defined in this scope
#end

/-! ## Shadowing quantifier variables in nested scopes is OK (no error expected) -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure test() opaque {
  check forall(x: int) => forall(x: int) => x > 0
};
#end

/-! ## Shadowing in nested blocks is OK (no error expected) -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure foo() opaque {
  var x: int := 1;
  {
    var x: int := 2
  }
};
#end

/-! ## Duplicate constrained type names -/

#eval testLaurelResolution <|
#strata
program Laurel;
constrained nat = x: int where x >= 0 witness 0
constrained nat = x: int where x > 0 witness 1
//          ^^^ error: Duplicate definition 'nat' is already defined in this scope
// current cortex-resolve: missing L3 error: Duplicate definition 'nat' is already defined in this scope
#end

/-! ## Duplicate datatype names -/

#eval testLaurelResolution <|
#strata
program Laurel;
datatype Foo { A }
datatype Foo { B }
//       ^^^ error: Duplicate definition 'Foo' is already defined in this scope
// current cortex-resolve: missing L3 error: Duplicate definition 'Foo' is already defined in this scope
// current cortex-resolve: extra L1 error: datatype Foo is declared twice
#end

/-! ## Composite type and datatype with the same name -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Foo { }
datatype Foo { A }
//       ^^^ error: Duplicate definition 'Foo' is already defined in this scope
// current cortex-resolve: missing L3 error: Duplicate definition 'Foo' is already defined in this scope
// current cortex-resolve: extra L1 error: Cannot name datatype same as known type! type: Foo Type Arguments: [] Constructors: [Name: A Args: [] Tester: Foo..isA ]  KnownTypes' names: [arrow,  Sequence,  real,  string,  u32String,  u8String,  bitvec,  Foo,  $AnyComposite,  int,  LaurelResolutionErrorPlaceholder,  Float64IsNotSupportedYet,  LaurelUnit,  regex,  u16String,  TriggerGroup,  Set,  Triggers,  cpString,  $MapEntry,  bool,  NullableRef,  Map]
#end
