/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Backends.CBMC.GOTO.CoreToGOTOPipeline
meta import StrataTest.Languages.Core.Tests.ReparseTestUtils

/-! # Opaque bodies in the GOTO export

`inlineCoreToGotoFiles` inlines an opaque callee as its contract, so it checks the callee's body
on its own in the GOTO `main`. A generic opaque body is checked once for each type at which it is
called: the generic `k`, called at `int`, is checked at `int`, so the GOTO program holds its
assertion `kbody`, which CBMC reports as a failure. -/

meta section

private def genericOpaquePgm : String :=
"program Core;

procedure k<a> (x : a)
opaque {
  assert [kbody]: false;
};
procedure main ()
{
  call k(0);
};
"

/-- The number of `ASSERT` instructions in the GOTO program that `inlineCoreToGotoFiles` writes
    for `text`, and whether one of them is labelled `label`. -/
private def gotoAsserts (text : String) (label : String) : IO (Nat × Bool) := do
  let p ← IO.ofExcept (← Strata.Test.CoreReparse.parseAndTranslate text)
  IO.FS.withTempDir fun dir => do
    let base := (dir / "out").toString
    match ← (Strata.inlineCoreToGotoFiles p base).toBaseIO with
    | .error e => throw (IO.userError e)
    | .ok () =>
      let g ← IO.FS.readFile s!"{base}.goto.json"
      return ((g.splitOn "\"ASSERT\"").length - 1, (g.splitOn label).length > 1)

-- The export prints the paths it writes, which name the temporary directory.
#guard_msgs (drop info) in
#eval do
  let r ← gotoAsserts genericOpaquePgm "kbody"
  unless r == (1, true) do throw (IO.userError s!"unexpected result {r}")

/-- A polymorphic function whose instance only an ascription at its own type parameter fixes:
    the export checks the program twice, and the second check still sees the ascription. -/
private def ascribedPolyPgm : String :=
"program Core;

function emp<T> () : Sequence T;
function sz<T> (s : Sequence T) : int;
function isEmp<a> (s : Sequence a) : bool {
  sz(s) == sz((emp() : Sequence a))
}
procedure main ()
{
  assert [e]: isEmp(Sequence.empty<int>());
};
"

#guard_msgs (drop info) in
#eval do
  let r ← gotoAsserts ascribedPolyPgm "e"
  unless r == (1, true) do throw (IO.userError s!"unexpected result {r}")

/-- A parameterless `main` with a contract is checked through a copy, like any other entry: the
    exported `main`, which also runs the check of the opaque `g`, carries no contract. -/
private def mainWithContractPgm : String :=
"program Core;

const c : int;

procedure g ()
opaque {
  assert [gbody]: false;
};
procedure main ()
spec {
  requires [mainpre]: c == 0;
} {
  call g();
};
"

/-- The symbol table that `inlineCoreToGotoFiles` writes for `text`. -/
private def gotoSymtab (text : String) : IO String := do
  let p ← IO.ofExcept (← Strata.Test.CoreReparse.parseAndTranslate text)
  IO.FS.withTempDir fun dir => do
    let base := (dir / "out").toString
    match ← (Strata.inlineCoreToGotoFiles p base).toBaseIO with
    | .error e => throw (IO.userError e)
    | .ok () => IO.FS.readFile s!"{base}.symtab.json"

#guard_msgs (drop info) in
#eval do
  let t ← gotoSymtab mainWithContractPgm
  if (t.splitOn "#spec_requires").length > 1 then
    throw (IO.userError "the exported main carries a contract")


/-- A transparent generic procedure whose recursive call is at a larger type (polymorphic
    recursion), with no opaque body anywhere: no body needs a per-instance check, so the export
    does not search the type instances, whose search would not terminate. The call to `c`, whose
    body is a CFG, then stops the export at inlining, before the recursion is inlined round
    after round; that error, not the instance search's, is the one the export reports. -/
private def polyRecursionPgm : String :=
"program Core;

procedure r<a> (x : a, b : bool)
{
  if (b) {
    var m : Map a int;
    call r(m, false);
  }
};
procedure c ()
cfg entry {
  entry: { return; }
};
procedure main ()
{
  call c();
  call r(1, true);
};
"

/-- info: cannot inline procedure with CFG body into structured code -/
#guard_msgs in
#eval do
  let p ← IO.ofExcept (← Strata.Test.CoreReparse.parseAndTranslate polyRecursionPgm)
  IO.FS.withTempDir fun dir => do
    match ← (Strata.inlineCoreToGotoFiles p (dir / "out").toString).toBaseIO with
    | .error e => IO.println e
    | .ok () => IO.println "exported"


/-- An opaque `c` whose body is a CFG, called from `main`: inlining folds a callee only into
    structured code, so the copy that checks `c`'s body is a GOTO function of its own,
    `c$checked`, which `main` calls and which asserts `c`'s postcondition `cpost` where it
    finishes. -/
private def opaqueCfgPgm : String :=
"program Core;

procedure c (out r : int)
spec {
  ensures [cpost]: r == 1;
} opaque cfg entry {
  entry: { r := 2; return; }
};
procedure main ()
{
  var x : int;
  call c(out x);
};
"

#guard_msgs (drop info) in
#eval do
  let p ← IO.ofExcept (← Strata.Test.CoreReparse.parseAndTranslate opaqueCfgPgm)
  IO.FS.withTempDir fun dir => do
    let base := (dir / "out").toString
    match ← (Strata.inlineCoreToGotoFiles p base).toBaseIO with
    | .error e => throw (IO.userError e)
    | .ok () =>
      let g : Lean.Json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile s!"{base}.goto.json"))
      let fns : List Lean.Json := match g.getObjValD "functions" with
        | Lean.Json.arr fs => fs.toList
        | _ => []
      let named (n : String) : Option Lean.Json :=
        fns.find? (·.getObjValD "name" == Lean.Json.str n)
      let some copy := named "c$checked" | throw (IO.userError "no function c$checked")
      unless ((toString copy).splitOn "cpost").length > 1 do
        throw (IO.userError "c$checked does not assert cpost")
      let some main := named "main" | throw (IO.userError "no function main")
      unless ((toString main).splitOn "c$checked").length > 1 do
        throw (IO.userError "main does not call c$checked")

/-- A parameterless entry named `__main__` that reaches no opaque body is exported as it is, as a
    parameterless `main` is: the GOTO program holds no check copy (`$checked`). -/
private def plainDunderMainPgm : String :=
"program Core;

procedure __main__ ()
{
  var x : int := 1;
  assert [xone]: x == 1;
};
"

#guard_msgs (drop info) in
#eval do
  let p ← IO.ofExcept (← Strata.Test.CoreReparse.parseAndTranslate plainDunderMainPgm)
  IO.FS.withTempDir fun dir => do
    let base := (dir / "out").toString
    match ← (Strata.inlineCoreToGotoFiles p base).toBaseIO with
    | .error e => throw (IO.userError e)
    | .ok () =>
      let g ← IO.FS.readFile s!"{base}.goto.json"
      let s ← IO.FS.readFile s!"{base}.symtab.json"
      unless (g.splitOn "$checked").length == 1 && (s.splitOn "$checked").length == 1 &&
          (g.splitOn "xone").length > 1 do
        throw (IO.userError "unexpected export of __main__")

/-- An opaque `g` whose body breaks its postcondition: the check of its body asserts the
    postcondition `gpost` after the body, so the GOTO program holds it (CBMC reports it as a
    failure), next to `main`'s own assertion. -/
private def brokenOpaquePostPgm : String :=
"program Core;

procedure g (out r : int)
spec {
  ensures [gpost]: r == 1;
} opaque {
  r := 2;
};
procedure main ()
{
  var x : int;
  call g(out x);
  assert [mainassert]: x == 1;
};
"

#guard_msgs (drop info) in
#eval do
  let r ← gotoAsserts brokenOpaquePostPgm "gpost"
  unless r == (2, true) do throw (IO.userError s!"unexpected result {r}")

/-- A `main` that reaches the opaque `helper`, called by a later `__main__`: the export's new
    `main` takes the old one's place, so `__main__` still calls an earlier procedure, and the
    GOTO program holds the check of `helper`'s postcondition `hpost`. -/
private def dunderMainCallsMainPgm : String :=
"program Core;

procedure helper (out r : int)
spec {
  ensures [hpost]: r == 1;
} opaque {
  r := 1;
};
procedure main ()
{
  var x : int;
  call helper(out x);
};
procedure __main__ ()
{
  call main();
};
"

#guard_msgs (drop info) in
#eval do
  let r ← gotoAsserts dunderMainCallsMainPgm "hpost"
  unless r == (1, true) do throw (IO.userError s!"unexpected result {r}")

/-- As `dunderMainCallsMainPgm`, with `main` in a procedure block whose later member `aux` the
    opaque `helper` calls: the copy of `helper` and its check join `main`'s block, so the copy
    may call `aux`, as `helper` does. -/
private def mainInBlockPgm : String :=
"program Core;

rec procedure main ()
{
  var x : int;
  call helper(out x);
}
procedure helper (out r : int)
spec {
  ensures [hpost]: r == 1;
} opaque {
  call aux(out r);
}
procedure aux (out r : int)
spec {
  ensures [auxpost]: r == 1;
} {
  r := 1;
};
procedure __main__ ()
{
  call main();
};
"

#guard_msgs (drop info) in
#eval do
  let r ← gotoAsserts mainInBlockPgm "hpost"
  unless r == (1, true) do throw (IO.userError s!"unexpected result {r}")

end
