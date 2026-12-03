/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Transform.StringsToSmt
import StrataDDM.Integration.Lean.HashCommands
meta import StrataTest.Transform.StringsToSmtTestUtil

meta section

/-!
# `stringsToSmt` and the partial sequence operations out of range

The factory axioms fix `Sequence.select`, `update`, `take` and `drop` (and their `!` variants) in
range only. The phase writes `Sequence cpString` as `Sequence string`, so at a carrier site, where
the element type holds a non-SMT string, it guards the operation by its range condition and reads
it out of range through a fallback it declares, one per operator and source sort
(`Strata.Transform.StringsToSmt`, "Partial sequence operations"). These tests:

* print the translation of each of the eight operations, on a sequence of `cpString` and on a
  sequence of sequences of `u8String`, with the fallbacks it declares;
* check soundness where two source sorts meet in one target sort: each of
  `Sequence.select!(Sequence.empty<cpString>(), 0)` and
  `Sequence.select!(Sequence.empty<smtString>(), 0)` is assumed to be a string, which no axiom
  fixes; the source has a model, so `assert false` must not pass. It does not with the guard, and
  passes with the guard removed (`unguard`) or with its bound off by one (`offByOne`,
  `i < length(s)` becoming `i <= length(s)`, which lets index `0` of the empty sequence through);
* check that a program with no sequence of a non-SMT string gets no guard and no fallback, and
  that a program declaring a name with the fallbacks' prefix is kept as it is.

In the default pipeline `monomorphizeFunctions` copies each factory function once per source
instantiation (`$__mono#Sequence.select!#cpString`, `$__mono#Sequence.select!#string`), and the
translation keeps the copies' names: the two source sorts' operations stay two functions over the
one target sort, and the soundness program does not prove `false` with or without the guard
(pinned last). The tests make the two sorts meet with a test phase after `stringsToSmt`
(`merged`) that renames each copy at a source instantiation to the copy at its translated one,
so that one function serves both, as in a model of the target that interprets each operation
once per target sort. The obligations are `unknown` rather than refuted: a program with a
carrier site has its counterexamples validated, and they are not decoded.
-/

namespace Strata.Test.StringsToSmtSeqRange

open Strata Lambda Strata.Test.StringsToSmtUtil

/-- The default pipeline. -/
private def dflt : List Core.PipelinePhase := withPhase

/-- The declarations of the program after `stringsToSmt` in the default pipeline. -/
private def showTranslated (p : StrataDDM.Program) : IO Unit :=
  match runUpTo dflt "stringsToSmt" (parse p) with
  | .ok out => IO.println (Core.formatProgram out).pretty
  | .error e => IO.println s!"error: {e}"

/-! ## The translation of each operation

On a `Sequence cpString` and on a `Sequence (Sequence u8String)`. The checked operations come
with the assertions of their preconditions (`precondElim`), and `seqTotalize` then writes them
as their total twins, so both variants are read through one guard and one fallback. The
fallbacks are declared first, one per operator and source sort, named after the operator, here
the copy `monomorphizeFunctions` made: `select!` is read through
`StringsToSmt.SeqOff.33#$__mono#Sequence.select!#cpString#cpString` at its two uses. -/

private def opsPgm : StrataDDM.Program :=
#strata
program Core;
procedure Ops(s : Sequence cpString, n : Sequence (Sequence u8String), x : cpString, i : int)
{
  assert [select]: Sequence.select(s, i) == x;
  assert [selectU]: Sequence.select!(s, i) == x;
  assert [selectU2]: Sequence.select!(s, int.add(i, 1)) == x;
  assert [update]: Sequence.length(Sequence.update(s, i, x)) == Sequence.length(s);
  assert [updateU]: Sequence.length(Sequence.update!(s, i, x)) == Sequence.length(s);
  assert [take]: Sequence.length(Sequence.take(s, i)) == i;
  assert [takeU]: Sequence.length(Sequence.take!(s, i)) == i;
  assert [drop]: Sequence.length(Sequence.drop(s, i)) == i;
  assert [dropU]: Sequence.length(Sequence.drop!(s, i)) == i;
  assert [nested]: Sequence.length(Sequence.select!(n, i)) == 0;
};
#end

/--
info: program Core;

function |StringsToSmt.SeqOff.33#$__mono#Sequence.select!#cpString#cpString| (s : Sequence smtString, i : int) : smtString;
function |StringsToSmt.SeqOff.33#$__mono#Sequence.update!#cpString#cpString| (s : Sequence smtString, i : int, x : smtString) : Sequence smtString;
function |StringsToSmt.SeqOff.31#$__mono#Sequence.take!#cpString#cpString| (s : Sequence smtString, i : int) : Sequence smtString;
function |StringsToSmt.SeqOff.31#$__mono#Sequence.drop!#cpString#cpString| (s : Sequence smtString, i : int) : Sequence smtString;
function |StringsToSmt.SeqOff.44#$__mono#Sequence.select!#Sequence#1#u8String#Sequence#1#u8String| (s : Sequence (Sequence smtString), i : int) : Sequence smtString;
procedure Ops ()
{
  assume [stringsToSmt_range_x@2_0]: str.in.re(x@2, re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(x@2), 2) == 0;
  assert [assert_select_calls_Sequence.select_0]: int.le(0, i@3) && int.lt(i@3, Sequence.length(s@0));
  assert [select]: (if int.le(0, i@3) && int.lt(i@3, Sequence.length(s@0)) then Sequence.select!(s@0, i@3) else |StringsToSmt.SeqOff.33#$__mono#Sequence.select!#cpString#cpString|(s@0, i@3)) == x@2;
  assert [selectU]: (if int.le(0, i@3) && int.lt(i@3, Sequence.length(s@0)) then Sequence.select!(s@0, i@3) else |StringsToSmt.SeqOff.33#$__mono#Sequence.select!#cpString#cpString|(s@0, i@3)) == x@2;
  assert [selectU2]: (if int.le(0, int.add(i@3, 1)) && int.lt(int.add(i@3, 1), Sequence.length(s@0)) then Sequence.select!(s@0, int.add(i@3, 1)) else |StringsToSmt.SeqOff.33#$__mono#Sequence.select!#cpString#cpString|(s@0, int.add(i@3, 1))) == x@2;
  assert [assert_update_calls_Sequence.update_0]: int.le(0, i@3) && int.lt(i@3, Sequence.length(s@0));
  assert [update]: Sequence.length(if int.le(0, i@3) && int.lt(i@3, Sequence.length(s@0)) then Sequence.update!(s@0, i@3, x@2) else |StringsToSmt.SeqOff.33#$__mono#Sequence.update!#cpString#cpString|(s@0, i@3, x@2)) == Sequence.length(s@0);
  assert [updateU]: Sequence.length(if int.le(0, i@3) && int.lt(i@3, Sequence.length(s@0)) then Sequence.update!(s@0, i@3, x@2) else |StringsToSmt.SeqOff.33#$__mono#Sequence.update!#cpString#cpString|(s@0, i@3, x@2)) == Sequence.length(s@0);
  assert [assert_take_calls_Sequence.take_0]: int.le(0, i@3) && int.le(i@3, Sequence.length(s@0));
  assert [take]: Sequence.length(if int.le(0, i@3) && int.le(i@3, Sequence.length(s@0)) then Sequence.take!(s@0, i@3) else |StringsToSmt.SeqOff.31#$__mono#Sequence.take!#cpString#cpString|(s@0, i@3)) == i@3;
  assert [takeU]: Sequence.length(if int.le(0, i@3) && int.le(i@3, Sequence.length(s@0)) then Sequence.take!(s@0, i@3) else |StringsToSmt.SeqOff.31#$__mono#Sequence.take!#cpString#cpString|(s@0, i@3)) == i@3;
  assert [assert_drop_calls_Sequence.drop_0]: int.le(0, i@3) && int.le(i@3, Sequence.length(s@0));
  assert [drop]: Sequence.length(if int.le(0, i@3) && int.le(i@3, Sequence.length(s@0)) then Sequence.drop!(s@0, i@3) else |StringsToSmt.SeqOff.31#$__mono#Sequence.drop!#cpString#cpString|(s@0, i@3)) == i@3;
  assert [dropU]: Sequence.length(if int.le(0, i@3) && int.le(i@3, Sequence.length(s@0)) then Sequence.drop!(s@0, i@3) else |StringsToSmt.SeqOff.31#$__mono#Sequence.drop!#cpString#cpString|(s@0, i@3)) == i@3;
  assert [nested]: Sequence.length(if int.le(0, i@3) && int.lt(i@3, Sequence.length(n@1)) then Sequence.select!(n@1, i@3) else |StringsToSmt.SeqOff.44#$__mono#Sequence.select!#Sequence#1#u8String#Sequence#1#u8String|(n@1, i@3)) == 0;
};
-/
#guard_msgs in
#eval showTranslated opsPgm

/-! ## Soundness: two source sorts in one target sort -/

/-- `e` with every operator name `n` written `g n`. -/
private def renameOps (g : String → String) : Core.Expression.Expr → Core.Expression.Expr
  | .op m o ty => .op m { o with name := g o.name } ty
  | .app m f a => .app m (renameOps g f) (renameOps g a)
  | .abs m n ty b => .abs m n ty (renameOps g b)
  | .quant m k n ty tr b => .quant m k n ty (renameOps g tr) (renameOps g b)
  | .ite m c t e => .ite m (renameOps g c) (renameOps g t) (renameOps g e)
  | .eq m a b => .eq m (renameOps g a) (renameOps g b)
  | e => e

/-- The operator at the head of an application spine. -/
private def headName? : Core.Expression.Expr → Option String
  | .app _ f _ => headName? f
  | .op _ o _ => some o.name
  | _ => none

/-- Whether `e` is an application of a fallback of the phase. -/
private def isFallback (e : Core.Expression.Expr) : Bool :=
  (headName? e).any (·.startsWith Core.StringsToSmt.seqOffPrefix)

/-- `e` with every guard `if inRange then op'(args') else d(args')` the phase wrote replaced by
    `op'(args')`: the translation without the guard. -/
private def unguard : Core.Expression.Expr → Core.Expression.Expr
  | .ite m c t e => if isFallback e then unguard t else .ite m (unguard c) (unguard t) (unguard e)
  | .app m f a => .app m (unguard f) (unguard a)
  | .abs m n ty b => .abs m n ty (unguard b)
  | .quant m k n ty tr b => .quant m k n ty (unguard tr) (unguard b)
  | .eq m a b => .eq m (unguard a) (unguard b)
  | e => e

/-- `e` with the range condition of every guard the phase wrote off by one: `i < length(s)`
    becomes `i <= length(s)`. -/
private def offByOne : Core.Expression.Expr → Core.Expression.Expr
  | .ite m c t e =>
    if isFallback e then
      .ite m (renameOps (fun n => if n == "Int.Lt" then "Int.Le" else n) c) t e
    else .ite m (offByOne c) (offByOne t) (offByOne e)
  | .app m f a => .app m (offByOne f) (offByOne a)
  | .abs m n ty b => .abs m n ty (offByOne b)
  | .quant m k n ty tr b => .quant m k n ty (offByOne tr) (offByOne b)
  | .eq m a b => .eq m (offByOne a) (offByOne b)
  | e => e

/-- The copy `monomorphizeFunctions` made of a `Sequence` operation at a source instantiation
    holding a non-SMT string, renamed to its copy at the translated instantiation
    (`$__mono#Sequence.select!#cpString` to `$__mono#Sequence.select!#string`): one function per
    target sort, as the target sort is one. -/
private def mergeName (n : String) : String :=
  match Core.NameMangling.demangleFuncName Core.NameMangling.monoPrefix n with
  | some (base, tys) =>
    if base.startsWith "Sequence." then
      let tys' := ["cpString", "u16String", "u8String", "u32String"].foldl
        (fun t c => t.replace c "string") tys
      Core.NameMangling.monoPrefix ++ Core.NameMangling.monoDelim ++ base ++
        Core.NameMangling.monoDelim ++ tys'
    else n
  | none => n

/-- A test phase that applies `f` to every expression of every structured procedure body. -/
private def bodyPhase (name : String) (f : Core.Expression.Expr → Core.Expression.Expr) :
    Core.PipelinePhase :=
  Core.modelPreservingPipelinePhase name
    (fun p => pure (true, { p with decls := p.decls.map fun d =>
      match d with
      | .proc q md =>
        match q.body with
        | .structured ss o =>
          .proc { q with body := .structured (Core.Statements.mapExprs f ss) o } md
        | _ => d
      | _ => d }))
    (preserves := Core.ProgramFactSet.all)

/-- The default pipeline with the phases `extra` right after `stringsToSmt`, which then is not
    last: these orders are validated as given (`exact`), to show what the guard does against a
    phase that rewrites the target, which the validator's repair would otherwise move before it. -/
private def after (extra : List Core.PipelinePhase) : List Core.PipelinePhase :=
  dflt.flatMap fun ph => if Core.phaseName ph == "stringsToSmt" then ph :: extra else [ph]

/-- The merged target sort: one `Sequence` function per target sort. -/
private def merged : Core.PipelinePhase := bodyPhase "mergeSeqCopies" (renameOps mergeName)

-- `select!` at index 0 of the empty sequence is fixed by no axiom, at either source sort. The
-- source has a model where the two values are `cp"a"` and `"b"`, so `contra` must not pass.
private def meetPgm : StrataDDM.Program :=
#strata
program Core;
procedure Meet()
{
  assume [cp]: Sequence.select!(Sequence.empty<cpString>(), 0) == cp"a";
  assume [smt]: Sequence.select!(Sequence.empty<smtString>(), 0) == "b";
  assert [contra]: false;
};
#end

/--
info: program Core;

function |StringsToSmt.SeqOff.33#$__mono#Sequence.select!#cpString#cpString| (s : Sequence smtString, i : int) : smtString;
procedure Meet ()
{
  assume [cp]: (if int.le(0, 0) && int.lt(0, Sequence.length(Sequence.empty<smtString>())) then Sequence.select!(Sequence.empty<smtString>(), 0) else |StringsToSmt.SeqOff.33#$__mono#Sequence.select!#cpString#cpString|(Sequence.empty<smtString>(), 0)) == "\0𐁡";
  assume [smt]: Sequence.select!(Sequence.empty<smtString>(), 0) == "b";
  assert [contra]: false;
};
-/
#guard_msgs in
#eval showTranslated meetPgm

-- With the guard, in the merged target sort.
/--
info: contra: ❓ unknown
-/
#guard_msgs in
#eval printVerdicts (parse meetPgm) (phases := some (after [merged])) (exact := true)

-- Without the guard, in the merged target sort.
/--
info: contra: ✅ pass
-/
#guard_msgs in
#eval printVerdicts (parse meetPgm) (phases := some (after [bodyPhase "unguard" unguard, merged])) (exact := true)

-- With the guard's bound off by one, in the merged target sort.
/--
info: contra: ✅ pass
-/
#guard_msgs in
#eval printVerdicts (parse meetPgm) (phases := some (after [bodyPhase "offByOne" offByOne, merged])) (exact := true)

-- In the default pipeline, with and without the guard. The phase names a copy at its translated
-- instance, so the copies at `cpString` and at `smtString` are one function in the target, as in
-- the merged sort above: without the guard, `contra` passes.
/--
info: contra: ❓ unknown
-/
#guard_msgs in
#eval printVerdicts (parse meetPgm) (phases := some dflt)
/--
info: contra: ✅ pass
-/
#guard_msgs in
#eval printVerdicts (parse meetPgm) (phases := some (after [bodyPhase "unguard" unguard])) (exact := true)

/-! ## No carrier sequence, no guard

A sequence of SMT-LIB strings and a `cpString` beside it: the operations on the sequence are
kept, and no fallback is declared. -/

private def plainPgm : StrataDDM.Program :=
#strata
program Core;
procedure Plain(t : Sequence smtString, q : Sequence int, x : cpString)
{
  assert [sel]: str.len(Sequence.select!(t, 0)) == cpstr.len(x);
  assert [take]: int.le(Sequence.length(Sequence.take!(q, 1)), 1);
};
#end

/--
info: program Core;

procedure Plain ()
{
  assume [stringsToSmt_range_x@2_0]: str.in.re(x@2, re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(x@2), 2) == 0;
  assert [sel]: str.len(Sequence.select!(t@0, 0)) == int.div(str.len(x@2), 2);
  assert [take]: int.le(Sequence.length(Sequence.take!(q@1, 1)), 1);
};
-/
#guard_msgs in
#eval showTranslated plainPgm

/-! A carrier `Sequence.select!` site that appears only in a control flow graph body gets its
fallback declared, as one in a structured body does. -/

private def cfgPgm : StrataDDM.Program :=
#strata
program Core;
procedure Graph(s : Sequence cpString)
cfg entry {
  entry: {
    assert [a]: int.le(0, cpstr.len(Sequence.select!(s, 0)));
    return;
  }
};
#end

-- The default order refuses a CFG body before the phase; `--vcgen usp` runs it on one.
/--
info: program Core;

function |StringsToSmt.SeqOff.33#$__mono#Sequence.select!#cpString#cpString| (s : Sequence smtString, i : int) : smtString;
procedure Graph ()
{
  var s@1 : (Sequence smtString);
  var $__vcA_0 : bool := true;
  if * {
    assume [||]: true;
    assume [||]: $__vcA_0;
    assert [a]: int.le(0, int.div(str.len(if int.le(0, 0) && int.lt(0, Sequence.length(s@1)) then Sequence.select!(s@1, 0) else |StringsToSmt.SeqOff.33#$__mono#Sequence.select!#cpString#cpString|(s@1, 0)), 2));
  }
};
-/
#guard_msgs in
#eval match runUpTo (withPhase { Core.VerifyOptions.quiet with vcgen := .usp })
    "stringsToSmt" (parse cfgPgm) with
  | .ok out => IO.println (Core.formatProgram out).pretty
  | .error e => IO.println s!"error: {e}"

/-! The metadata of a CFG block (a loop invariant, as `@[loopInvariant = (e)]`) is translated too,
and `onlySmtStrings` reads it. -/

private def cfgMdPgm : StrataDDM.Program :=
#strata
program Core;
procedure Graph(s : cpString)
cfg entry {
  @[loopInvariant = (int.le(0, cpstr.len(s)))]
  entry: {
    return;
  }
};
#end

#guard !(parse cfgMdPgm).onlySmtStrings
#guard match Core.StringsToSmt.stringsToSmtProgram (parse cfgMdPgm) with
  | .ok (_, out) => out.onlySmtStrings
  | .error _ => false

/-! ## The fallbacks' names are reserved -/

private def forgePgm : StrataDDM.Program :=
#strata
program Core;
function StringsToSmt.SeqOff.Sequence.select!.cpString (s : Sequence smtString, i : int) : smtString;
procedure Forge(s : Sequence cpString)
{
  assert [a]: int.le(0, cpstr.len(Sequence.select!(s, 0)));
};
#end

/--
info: program Core;

function StringsToSmt.SeqOff.Sequence.select!.cpString (s : Sequence smtString, i : int) : smtString;
procedure Forge ()
{
  assert [a]: int.le(0, cpstr.len(Sequence.select!(s@0, 0)));
};
-/
#guard_msgs in
#eval showTranslated forgePgm

-- A function a datatype generates is a name the program declares: a constructor named with the
-- prefix is kept as it is, and so is one named `StringsToSmt.CastU8Off`.
private def forgeCtorPgm : StrataDDM.Program :=
#strata
program Core;
datatype Forged () { StringsToSmt.SeqOff.C() };
procedure Forge(s : Sequence cpString)
{
  assert [a]: int.le(0, cpstr.len(Sequence.select!(s, 0)));
};
#end

/--
info: program Core;

datatype Forged {
  StringsToSmt.SeqOff.C()
};
procedure Forge ()
{
  assert [a]: int.le(0, cpstr.len(Sequence.select!(s@0, 0)));
};
-/
#guard_msgs in
#eval showTranslated forgeCtorPgm

private def forgeCastPgm : StrataDDM.Program :=
#strata
program Core;
datatype Forged () { StringsToSmt.CastU8Off() };
procedure Forge(s : Sequence cpString)
{
  assert [a]: int.le(0, cpstr.len(Sequence.select!(s, 0)));
};
#end

/--
info: program Core;

datatype Forged {
  StringsToSmt.CastU8Off()
};
procedure Forge ()
{
  assert [a]: int.le(0, cpstr.len(Sequence.select!(s@0, 0)));
};
-/
#guard_msgs in
#eval showTranslated forgeCastPgm

-- `StringsToSmt.FailClosed` is reserved in a program the phase translates. Here the program's
-- only non-SMT string is in the argument of a call of it, which the phase's check does not look
-- into (`Program.onlySmtStrings`): the phase leaves the program as it is, and the SMT encoder
-- refuses the name in every obligation that holds it (below).
private def forgeMarkerCpPgm : StrataDDM.Program :=
#strata
program Core;
function StringsToSmt.FailClosed (x : int) : int;
procedure Forge(s : cpString)
{
  assert [a]: int.le(0, StringsToSmt.FailClosed(cpstr.len(s)));
};
#end

/--
info: program Core;

function StringsToSmt.FailClosed (x : int) : int;
procedure Forge ()
{
  assert [a]: int.le(0, StringsToSmt.FailClosed(cpstr.len(s@0)));
};
-/
#guard_msgs in
#eval showTranslated forgeMarkerCpPgm

-- The encoder refuses the name even when a function of that name is in the factory it encodes
-- with (here the program's declaration puts it there) and the phase does not run: an
-- obligation that holds the marker fails closed in every order.
private def forgeMarkerPgm : StrataDDM.Program :=
#strata
program Core;
function StringsToSmt.FailClosed (x : int) : int;
procedure Forge(x : int)
{
  assert [pos]: int.lt(0, StringsToSmt.FailClosed(x));
};
#end

/--
info: pos: 🚨 SMT Encoding Error! SMT encoding: this obligation holds an expression stringsToSmt could not translate exactly into SMT-LIB strings (it is kept under StringsToSmt.FailClosed); the obligation fails closed
-/
#guard_msgs in
#eval printVerdicts (parse forgeMarkerPgm) .quiet (Core.corePipelinePhases .quiet)

-- A program using an undeclared operator with a reserved name is kept as it is too:
-- the fallback the phase adds at that name would have two meanings in the target.
private def tmU : ExprSourceLoc := ExprSourceLoc.synthesized "test"

/-- A procedure over a `cpString` asserting `f(s) == s`, `f` an undeclared operator. -/
private def useOpPgm (f : String) : Core.Program :=
  let cp : LMonoTy := .tcons "cpString" []
  let s : Core.Expression.Expr := .fvar tmU ⟨"s", ()⟩ (some cp)
  let app : Core.Expression.Expr := .app tmU (.op tmU ⟨f, ()⟩ (some (.arrow cp cp))) s
  { decls := [.proc { header := { name := ⟨"Use", ()⟩, typeArgs := [], inputs := [(⟨"s", ()⟩, cp)],
                                  outputs := [] },
                      spec := { preconditions := [], postconditions := [] },
                      body := .structured [Core.Statement.assert "a" (.eq tmU app s) #[]] false } #[]] }

/--
info: kept
kept
translated
-/
#guard_msgs in
#eval do
  for f in ["StringsToSmt.SeqOff.5#Forge#cpString", "StringsToSmt.CastU8Off", "Forge"] do
    IO.println (keptOrTranslated (useOpPgm f))

/-! ## A fallback per operator

The fallback is keyed by the operator's own name: the built-in `Sequence.select` and the copy
`$__mono#Sequence.select#cpString` that `monomorphizeFunctions` makes of it are two functions of
the source, read out of range freely each, and get two fallbacks. The phase runs here on two
functions, one over each, built directly. -/

/-- The metadata of the expressions built here. -/
private def tm : ExprSourceLoc := ExprSourceLoc.synthesized "test"

/-- A function of `s : Sequence cpString` and `i : int` whose body is `op(s, i)`. -/
private def selectWith (f op : String) : Core.Decl :=
  let seqTy : LMonoTy := .tcons "Sequence" [.tcons "cpString" []]
  .func { name := ⟨f, ()⟩, inputs := [(⟨"s", ()⟩, seqTy), (⟨"i", ()⟩, .int)],
          output := .tcons "cpString" [],
          body := some (LExpr.mkApp tm
            (.op tm ⟨op, ()⟩ (some (.arrow seqTy (.arrow .int (.tcons "cpString" [])))))
            [.fvar tm ⟨"s", ()⟩ (some seqTy), .fvar tm ⟨"i", ()⟩ (some .int)]) } #[]

/--
info: StringsToSmt.SeqOff.15#Sequence.select#cpString
StringsToSmt.SeqOff.32#$__mono#Sequence.select#cpString#cpString
-/
#guard_msgs in
#eval match Core.StringsToSmt.stringsToSmtProgram
    { decls := [selectWith "f" "Sequence.select", selectWith "g" "$__mono#Sequence.select#cpString"] } with
  | .ok (_, out) =>
    for d in out.decls do
      match d with
      | Core.Decl.func f _ =>
        if f.name.name.startsWith Core.StringsToSmt.seqOffPrefix then IO.println f.name.name
      | _ => pure ()
  | .error e => IO.println s!"error: {e}"

/-! ## The factory's copies

`monomorphizeFunctions` puts its copies of Core's `Sequence` and `Map` functions in the factory;
the phase translates those at a carrier, and adds the copy of `Sequence.length` a range guard
calls when the program never used it. -/

private def copiesPgm : StrataDDM.Program :=
#strata
program Core;
procedure Q(t : Sequence cpString, x : cpString, m : Map int cpString)
{
  assert [lenOnly]: int.le(0, Sequence.length(t));
  assert [mapUpd]: m[0 := x][0] == x;
  assert [selLen]: int.le(0, cpstr.len(Sequence.select!(t, 0)));
};
#end

/--
info: lenOnly: ✅ pass
mapUpd: ✅ pass
selLen: ✅ pass
-/
#guard_msgs in
#eval run copiesPgm

-- A nested sequence, read with `select!` only: the guard's copy of `Sequence.length` at
-- `Sequence u8String` is added, and the obligation is encoded. It does not hold; its
-- counterexample is validated, as for every program with a partial `Sequence` operation at a
-- carrier site, and so reported `unknown`. `append`'s copy is retyped with the others.
private def nestedCopiesPgm : StrataDDM.Program :=
#strata
program Core;
procedure N(n : Sequence (Sequence u8String), i : int, t : Sequence cpString, u : Sequence cpString)
{
  assert [nestedWrong]: Sequence.select!(n, i) == Sequence.select!(n, int.add(i, 1));
  assert [appendLen]: Sequence.length(Sequence.append(t, u)) == int.add(Sequence.length(t), Sequence.length(u));
};
#end

/--
info: nestedWrong: ❓ unknown
appendLen: ✅ pass
-/
#guard_msgs in
#eval run nestedCopiesPgm

-- Sequence and map literals at a carrier: the encoder writes them with the copies of
-- `Sequence.empty`, `Sequence.build` and `update` at the translated type.
private def literalsPgm : StrataDDM.Program :=
#strata
program Core;
procedure L(s : Sequence cpString, b : Sequence u8String, m : Map int cpString)
{
  assert [litEq]: s == Sequence.build(Sequence.empty<cpString>(), cp"a") ==> Sequence.length(s) == 1;
  assert [litEqU8]: b == Sequence.build(Sequence.empty<u8String>(), u8"a") ==> Sequence.length(b) == 1;
  assert [mapLit]: m == m[0 := cp"a"] ==> m[0] == cp"a";
};
#end

/--
info: litEq: ✅ pass
litEqU8: ✅ pass
mapLit: ✅ pass
-/
#guard_msgs in
#eval run literalsPgm

-- `update!` keeps the length at every index: its fallback carries the axiom.
private def updLenPgm : StrataDDM.Program :=
#strata
program Core;
procedure U(s : Sequence cpString, t : Sequence int, x : cpString, i : int, v : int)
{
  assert [updCp]: Sequence.length(Sequence.update!(s, i, x)) == Sequence.length(s);
  assert [updInt]: Sequence.length(Sequence.update!(t, i, v)) == Sequence.length(t);
};
#end

/--
info: updCp: ✅ pass
updInt: ✅ pass
-/
#guard_msgs in
#eval run updLenPgm

/-- The `Sequence.length` copies of the runtime factory after `stringsToSmt` in the default
    pipeline: each one's name, signature and the function it is marked as a copy of. -/
private def showLengthCopies (p : StrataDDM.Program) : IO Unit :=
  match runUpToState dflt "stringsToSmt" (parse p) with
  | .ok (_, st) =>
    for f in st.factory.toArray do
      if (Strata.DL.Util.FuncAttr.findMonoCopyOf f.attr) == some "Sequence.length" then
        IO.println s!"{f.name.name} : {Std.format (f.inputs.map (·.2))} → {Std.format f.output}"
  | .error e => IO.println s!"error: {e}"

-- Added: the program never calls `Sequence.length` at `cpString`, so the guard's copy is added,
-- marked as a copy of `Sequence.length`, at the translated element type and under its name.
/--
info: $__mono#Sequence.length#string : [(Sequence string)] → int
-/
#guard_msgs in
#eval showLengthCopies copiesPgm

private def lenUsedPgm : StrataDDM.Program :=
#strata
program Core;
procedure Q(t : Sequence cpString)
{
  assert [len]: int.le(0, Sequence.length(t));
  assert [sel]: int.le(0, cpstr.len(Sequence.select!(t, 0)));
};
#end

-- Reused: the program calls `Sequence.length` at `cpString`, so `monomorphizeFunctions` made the
-- copy; the phase retypes it and names it at the translated instance, keeping its mark, and adds
-- none.
/--
info: $__mono#Sequence.length#string : [(Sequence string)] → int
-/
#guard_msgs in
#eval showLengthCopies lenUsedPgm

/--
info: len: ✅ pass
sel: ✅ pass
-/
#guard_msgs in
#eval run lenUsedPgm

end Strata.Test.StringsToSmtSeqRange
