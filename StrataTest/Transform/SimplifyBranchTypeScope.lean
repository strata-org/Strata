/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import Strata.Languages.Core
meta import Strata.Languages.Core.Verifier
meta import Strata.Languages.Core.DDMTransform.Translate
public meta import Strata.Transform.Simplify
import StrataDDM.Integration.Lean.HashCommands

meta section

/-! # Simplify keeps a value inside the scope of the types it uses

A `type T;` declared in an arm of a branch is in scope only in that arm. Simplify's branch join
records, after the branch, the value of a variable on which the arms that can run agree, unless
the value's type annotations use a type an arm declares. Here the value
`MkBox(forall y : T :: true, 0)` uses `T`, so the join does not record it and the final assertion
keeps reading `x`.

Each test type checks the program, runs `runSimplify` on the checked program, prints the final
assertion of the simplified body, type checks the simplified program, and verifies the program. -/

namespace Core.Simplify.BranchTypeScope

open Strata

private def translateCore (p : StrataDDM.Program) : Core.Program :=
  (TransM.run Inhabited.default (translateProgram p)).fst

/-- The assertion that ends the structured body of procedure `p`. -/
private def lastAssert (prog : Core.Program) : String :=
  match prog.findProcByString? "p" with
  | some { body := .structured ss _, .. } =>
    match ss.getLast? with
    | some (.cmd (.cmd (.assert l e _))) => s!"assert [{l}]: {Std.format e}"
    | _ => "no final assertion"
  | _ => "no structured procedure p"

/-- Type check `p`, simplify it, print its final assertion as in `lastAssert`, and the type
    checker's verdict on the simplified program. -/
private def run (p : StrataDDM.Program) : IO Unit := do
  match Core.typeCheck .default (translateCore p) with
  | .error e => IO.println s!"input rejected: {e}"
  | .ok typed =>
    IO.println "input accepted"
    match Core.Transform.run typed Core.Simplify.runSimplify
        { Core.Transform.CoreTransformState.emp with factory := Core.Factory } with
    | .error e => IO.println s!"simplify failed: {e}"
    | .ok (_, out) =>
      IO.println (lastAssert out)
      match Core.typeCheck .default out with
      | .error e => IO.println s!"output rejected: {e}"
      | .ok _ => IO.println "output accepted"

/-! ## A guard folded to `true`: only the arm that declares `T` can run -/

private def constGuard :=
#strata
program Core;

datatype Box { MkBox(b : bool, n : int) };

procedure p (c : bool)
{
  var x : Box := MkBox(c, 0);
  if (true) {
    type T;
    x := MkBox(forall y : T :: true, 0);
  } else { }
  assert [a]: Box..b(x);
};
#end

/-- info: [Strata.Core] Type checking succeeded.

input accepted
assert [a]: Box..b(x)
[Strata.Core] Type checking succeeded.

output accepted -/
#guard_msgs in
#eval run constGuard

/--
error: MonomorphizeFunctions: procedure 'p' declares the type 'T' in its body; types declared in a
procedure body are not supported
-/
#guard_msgs (whitespace := lax) in
#eval Strata.Core.verify constGuard (options := .quiet)

/-! ## A symbolic guard: both arms declare `T` and agree on the value -/

private def agreeingArms :=
#strata
program Core;

datatype Box { MkBox(b : bool, n : int) };

procedure p (c : bool)
{
  var x : Box := MkBox(c, 0);
  if (c) {
    type T;
    x := MkBox(forall y : T :: true, 0);
  } else {
    type T;
    x := MkBox(forall y : T :: true, 0);
  }
  assert [a]: Box..b(x);
};
#end

/-- info: [Strata.Core] Type checking succeeded.

input accepted
assert [a]: Box..b(x)
[Strata.Core] Type checking succeeded.

output accepted -/
#guard_msgs in
#eval run agreeingArms

/--
error: MonomorphizeFunctions: procedure 'p' declares the type 'T' in its body; types declared in a
procedure body are not supported
-/
#guard_msgs (whitespace := lax) in
#eval Strata.Core.verify agreeingArms (options := .quiet)

/-! ## A sequence literal: `T` is the element sort of a constant -/

private def seqLiteral :=
#strata
program Core;

datatype Box { MkBox(b : bool, n : int) };

procedure p (c : bool)
{
  var x : Box := MkBox(c, 0);
  if (true) {
    type T;
    x := MkBox(Sequence.empty<T>() == Sequence.empty<T>(), 0);
  } else { }
  assert [a]: Box..b(x);
};
#end

/-- info: [Strata.Core] Type checking succeeded.

input accepted
assert [a]: true
[Strata.Core] Type checking succeeded.

output accepted -/
#guard_msgs in
#eval run seqLiteral

/--
error: MonomorphizeFunctions: procedure 'p' declares the type 'T' in its body; types declared in a
procedure body are not supported
-/
#guard_msgs (whitespace := lax) in
#eval Strata.Core.verify seqLiteral (options := .quiet)

/-! ## Map literals: `T` is only in the key sort of constants

`mapConst<T>(0)` and `mapConst<T>(1)` fold to map literals of key sort `T`. Their equality stays
undecided, because two total maps with different defaults are equal when `T` is empty, and `==`
carries no annotation. So the value recorded for `x` in the arm,
`MkBox(mapConst<T>(0) == mapConst<T>(1), 0)`, uses `T` only through the sorts of its constants.
Substituting it would shrink the assertion to an equality of two map literals at `T`, which the
type checker rejects after the branch. -/

private def mapLiterals :=
#strata
program Core;

datatype Box { MkBox(b : bool, n : int) };

procedure p (c : bool)
{
  var x : Box := MkBox(c, 0);
  if (true) {
    type T;
    var m0 : Map T int := mapConst<T>(0);
    var m1 : Map T int := mapConst<T>(1);
    x := MkBox(m0 == m1, 0);
  } else { }
  assert [a]: Box..b(x) && Box..n(x) == 0;
};
#end

/-- info: [Strata.Core] Type checking succeeded.

input accepted
assert [a]: Box..b(x) && Box..n(x) == 0
[Strata.Core] Type checking succeeded.

output accepted -/
#guard_msgs in
#eval run mapLiterals

/-! ## `usesTypes` reads the sorts carried by constants

A constant has no type annotation. Each constant below uses `T` in one sort it carries: the
element sort of a sequence literal, the key or value sort of a map literal, the argument sort of
a datatype value, or the sort of a datatype value nested as a map key, a map value or a sequence
element. -/

open Lambda in
private def T : LSort := .tcons "T" []

open Lambda in
/-- `MkW(..)`, a datatype value of sort `W` whose only argument has sort `T`, without its
    argument. -/
private def argAtT : LConst := .dataConst "MkW" [T] (.tcons "W" []) #[]

open Lambda in
/-- `MkT()`, a datatype value of sort `T`. -/
private def valAtT : LConst := .dataConst "MkT" [] T #[]

open Lambda in
private def usesT (c : LConst) : Bool :=
  usesTypes (Std.HashSet.ofList ["T"]) (.const default c)

#guard usesT (.sequenceConst T #[])
#guard usesT (.mapConst T .int (.intConst 0) #[])
#guard usesT (.mapConst .int T (.boolConst true) #[])
#guard usesT argAtT
#guard usesT (.mapConst .int .int (.intConst 0) #[(valAtT, .intConst 0)])
#guard usesT (.mapConst .int .int (.intConst 0) #[(.intConst 0, valAtT)])
#guard usesT (.mapConst .int .int valAtT #[])
#guard usesT (.sequenceConst .int #[valAtT])
#guard usesT (.dataConst "MkV" [.int] (.tcons "V" []) #[valAtT])
#guard !usesT (.mapConst .int .int (.intConst 0) #[(.intConst 1, .intConst 2)])
#guard !usesTypes (Std.HashSet.ofList ["U"]) (.const default (.sequenceConst T #[]))
#guard !usesTypes {} (.const default (.sequenceConst T #[]))

end Core.Simplify.BranchTypeScope

end
