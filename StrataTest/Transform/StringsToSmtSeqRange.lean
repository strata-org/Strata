/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Transform.StringsToSmt
import Strata.Transform.StringsToSmtNames
import StrataDDM.Integration.Lean.HashCommands
meta import StrataTest.Transform.StringsToSmtTestUtil

meta section

/-!
# `stringsToSmt` and the partial sequence operations out of range

The factory axioms fix `Sequence.select`, `update`, `take` and `drop` (and their `!` variants) in
range only. The phase writes `Sequence cpString` as `Sequence string`, so at a carrier site, where
the element type holds a non-SMT string, it writes the operation as a guard it declares, which
tests the range condition and reads the operation out of range through a fallback, one guard and
one fallback per operator and source sort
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
  that a program declaring a name with the fallbacks' prefix is kept as it is;
* check that the guard of Core's polymorphic operator reads Core's `Sequence.length`, not the copy
  of `Sequence.length` of another source instance.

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
  check [select]: Sequence.select(s, i) == x;
  check [selectU]: Sequence.select!(s, i) == x;
  check [selectU2]: Sequence.select!(s, int.add(i, 1)) == x;
  check [update]: Sequence.length(Sequence.update(s, i, x)) == Sequence.length(s);
  check [updateU]: Sequence.length(Sequence.update!(s, i, x)) == Sequence.length(s);
  check [take]: Sequence.length(Sequence.take(s, i)) == i;
  check [takeU]: Sequence.length(Sequence.take!(s, i)) == i;
  check [drop]: Sequence.length(Sequence.drop(s, i)) == i;
  check [dropU]: Sequence.length(Sequence.drop!(s, i)) == i;
  check [nested]: Sequence.length(Sequence.select!(n, i)) == 0;
};
#end

/--
info: program Core;

function |StringsToSmt.SeqOff.33#$__mono#Sequence.select!#cpString#cpString| (s : Sequence smtString, i : int) : smtString;
function |StringsToSmt.SeqOff.in.33#$__mono#Sequence.select!#cpString#cpString| (s : Sequence smtString, i : int) : smtString {
  if int.le(0, i) && int.lt(i, Sequence.length(s)) then Sequence.select!(s, i) else |StringsToSmt.SeqOff.33#$__mono#Sequence.select!#cpString#cpString|(s, i)
}
function |StringsToSmt.SeqOff.33#$__mono#Sequence.update!#cpString#cpString| (s : Sequence smtString, i : int, x : smtString) : Sequence smtString;
function |StringsToSmt.SeqOff.in.33#$__mono#Sequence.update!#cpString#cpString| (s : Sequence smtString, i : int, x : smtString) : Sequence smtString {
  if int.le(0, i) && int.lt(i, Sequence.length(s)) then Sequence.update!(s, i, x) else |StringsToSmt.SeqOff.33#$__mono#Sequence.update!#cpString#cpString|(s, i, x)
}
function |StringsToSmt.SeqOff.31#$__mono#Sequence.take!#cpString#cpString| (s : Sequence smtString, i : int) : Sequence smtString;
function |StringsToSmt.SeqOff.in.31#$__mono#Sequence.take!#cpString#cpString| (s : Sequence smtString, i : int) : Sequence smtString {
  if int.le(0, i) && int.le(i, Sequence.length(s)) then Sequence.take!(s, i) else |StringsToSmt.SeqOff.31#$__mono#Sequence.take!#cpString#cpString|(s, i)
}
function |StringsToSmt.SeqOff.31#$__mono#Sequence.drop!#cpString#cpString| (s : Sequence smtString, i : int) : Sequence smtString;
function |StringsToSmt.SeqOff.in.31#$__mono#Sequence.drop!#cpString#cpString| (s : Sequence smtString, i : int) : Sequence smtString {
  if int.le(0, i) && int.le(i, Sequence.length(s)) then Sequence.drop!(s, i) else |StringsToSmt.SeqOff.31#$__mono#Sequence.drop!#cpString#cpString|(s, i)
}
function |StringsToSmt.SeqOff.44#$__mono#Sequence.select!#Sequence#1#u8String#Sequence#1#u8String| (s : Sequence (Sequence smtString), i : int) : Sequence smtString;
function |StringsToSmt.SeqOff.in.44#$__mono#Sequence.select!#Sequence#1#u8String#Sequence#1#u8String| (s : Sequence (Sequence smtString), i : int) : Sequence smtString {
  if int.le(0, i) && int.lt(i, Sequence.length(s)) then Sequence.select!(s, i) else |StringsToSmt.SeqOff.44#$__mono#Sequence.select!#Sequence#1#u8String#Sequence#1#u8String|(s, i)
}
function |StringsToSmt.In.I#Sequence#1#cpString| (x : Sequence smtString) : bool {
  forall i : int :: int.le(0, i) && int.lt(i, Sequence.length(x)) ==> str.in.re(Sequence.select(x, i), re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(Sequence.select(x, i)), 2) == 0
}
function |StringsToSmt.In.I#Sequence#1#u8String| (x : Sequence smtString) : bool {
  forall i : int :: int.le(0, i) && int.lt(i, Sequence.length(x)) ==> str.in.re(Sequence.select(x, i), re.*(re.range("\0", "ÿ")))
}
function |StringsToSmt.In.I#Sequence#1#Sequence#1#u8String| (x : Sequence (Sequence smtString)) : bool {
  forall i : int :: int.le(0, i) && int.lt(i, Sequence.length(x)) ==> |StringsToSmt.In.I#Sequence#1#u8String|(Sequence.select(x, i))
}
procedure Ops ()
{
  assume [stringsToSmt_range_s@0_0]: |StringsToSmt.In.I#Sequence#1#cpString|(s@0);
  assume [stringsToSmt_range_x@2_1]: str.in.re(x@2, re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(x@2), 2) == 0;
  assume [stringsToSmt_range_n@1_2]: |StringsToSmt.In.I#Sequence#1#Sequence#1#u8String|(n@1);
  check [assert_select_calls_Sequence.select_0]: int.le(0, i@3) && int.lt(i@3, Sequence.length(s@0));
  check [select]: |StringsToSmt.SeqOff.in.33#$__mono#Sequence.select!#cpString#cpString|(s@0, i@3) == x@2;
  check [selectU]: |StringsToSmt.SeqOff.in.33#$__mono#Sequence.select!#cpString#cpString|(s@0, i@3) == x@2;
  check [selectU2]: |StringsToSmt.SeqOff.in.33#$__mono#Sequence.select!#cpString#cpString|(s@0, int.add(i@3, 1)) == x@2;
  check [assert_update_calls_Sequence.update_0]: int.le(0, i@3) && int.lt(i@3, Sequence.length(s@0));
  check [update]: Sequence.length(|StringsToSmt.SeqOff.in.33#$__mono#Sequence.update!#cpString#cpString|(s@0, i@3, x@2)) == Sequence.length(s@0);
  check [updateU]: Sequence.length(|StringsToSmt.SeqOff.in.33#$__mono#Sequence.update!#cpString#cpString|(s@0, i@3, x@2)) == Sequence.length(s@0);
  check [assert_take_calls_Sequence.take_0]: int.le(0, i@3) && int.le(i@3, Sequence.length(s@0));
  check [take]: Sequence.length(|StringsToSmt.SeqOff.in.31#$__mono#Sequence.take!#cpString#cpString|(s@0, i@3)) == i@3;
  check [takeU]: Sequence.length(|StringsToSmt.SeqOff.in.31#$__mono#Sequence.take!#cpString#cpString|(s@0, i@3)) == i@3;
  check [assert_drop_calls_Sequence.drop_0]: int.le(0, i@3) && int.le(i@3, Sequence.length(s@0));
  check [drop]: Sequence.length(|StringsToSmt.SeqOff.in.31#$__mono#Sequence.drop!#cpString#cpString|(s@0, i@3)) == i@3;
  check [dropU]: Sequence.length(|StringsToSmt.SeqOff.in.31#$__mono#Sequence.drop!#cpString#cpString|(s@0, i@3)) == i@3;
  check [nested]: Sequence.length(|StringsToSmt.SeqOff.in.44#$__mono#Sequence.select!#Sequence#1#u8String#Sequence#1#u8String|(n@1, i@3)) == 0;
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
  (headName? e).any (·.startsWith (Core.StringsToSmt.seqOffPrefix Core.StringsToSmt.genRootBase))

/-- `e` with every guard body `if inRange then op'(args) else d(args)` the phase wrote replaced
    by `op'(args)`: the translation without the guard. -/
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

/-- A test phase that applies `f` to every expression of every structured procedure body and to
    the body of every function, the guards' among them. -/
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
      | .func fn md => .func { fn with body := fn.body.map f } md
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
  check [contra]: false;
};
#end

/--
info: program Core;

function |StringsToSmt.SeqOff.33#$__mono#Sequence.select!#cpString#cpString| (s : Sequence smtString, i : int) : smtString;
function |StringsToSmt.SeqOff.in.33#$__mono#Sequence.select!#cpString#cpString| (s : Sequence smtString, i : int) : smtString {
  if int.le(0, i) && int.lt(i, Sequence.length(s)) then Sequence.select!(s, i) else |StringsToSmt.SeqOff.33#$__mono#Sequence.select!#cpString#cpString|(s, i)
}
procedure Meet ()
{
  assume [cp]: |StringsToSmt.SeqOff.in.33#$__mono#Sequence.select!#cpString#cpString|(Sequence.empty<smtString>(), 0) == "\0𐁡";
  assume [smt]: Sequence.select!(Sequence.empty<smtString>(), 0) == "b";
  check [contra]: false;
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

-- In the default pipeline, with and without the guard. The copies at `cpString` and at
-- `smtString` keep their names, so they are two functions in the target, as in the source: even
-- without the guard, `contra` does not pass.
/--
info: contra: ❓ unknown
-/
#guard_msgs in
#eval printVerdicts (parse meetPgm) (phases := some dflt)
/--
info: contra: ❓ unknown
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
  check [sel]: str.len(Sequence.select!(t, 0)) == cpstr.len(x);
  check [take]: int.le(Sequence.length(Sequence.take!(q, 1)), 1);
};
#end

/--
info: program Core;

procedure Plain ()
{
  assume [stringsToSmt_range_x@2_0]: str.in.re(x@2, re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(x@2), 2) == 0;
  check [sel]: str.len(Sequence.select!(t@0, 0)) == int.div(str.len(x@2), 2);
  check [take]: int.le(Sequence.length(Sequence.take!(q@1, 1)), 1);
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
    check [a]: int.le(0, cpstr.len(Sequence.select!(s, 0)));
    return;
  }
};
#end

-- The default order refuses a CFG body before the phase; `--vcgen usp` runs it on one.
/--
info: program Core;

function |StringsToSmt.SeqOff.33#$__mono#Sequence.select!#cpString#cpString| (s : Sequence smtString, i : int) : smtString;
function |StringsToSmt.SeqOff.in.33#$__mono#Sequence.select!#cpString#cpString| (s : Sequence smtString, i : int) : smtString {
  if int.le(0, i) && int.lt(i, Sequence.length(s)) then Sequence.select!(s, i) else |StringsToSmt.SeqOff.33#$__mono#Sequence.select!#cpString#cpString|(s, i)
}
function |StringsToSmt.In.I#Sequence#1#cpString| (x : Sequence smtString) : bool {
  forall i : int :: int.le(0, i) && int.lt(i, Sequence.length(x)) ==> str.in.re(Sequence.select(x, i), re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(Sequence.select(x, i)), 2) == 0
}
procedure Graph ()
{
  var s@1 : (Sequence smtString);
  assume [stringsToSmt_range_s@1_0]: |StringsToSmt.In.I#Sequence#1#cpString|(s@1);
  var $__vcA_0 : bool := true;
  if * {
    assume [||]: true;
    assume [||]: $__vcA_0;
    check [a]: int.le(0, int.div(str.len(|StringsToSmt.SeqOff.in.33#$__mono#Sequence.select!#cpString#cpString|(s@1, 0)), 2));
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

/-! ## A program using the generated names is translated

A program that declares or uses a name starting with `StringsToSmt` is translated as any other:
the names the phase generates take the root `StringsToSmt_` instead (`genRoot`), away from the
program's. -/

private def forgePgm : StrataDDM.Program :=
#strata
program Core;
function StringsToSmt.SeqOff.Sequence.select!.cpString (s : Sequence smtString, i : int) : smtString;
procedure Forge(s : Sequence cpString)
{
  check [a]: int.le(0, cpstr.len(Sequence.select!(s, 0)));
};
#end

/--
info: program Core;

function |StringsToSmt_.SeqOff.33#$__mono#Sequence.select!#cpString#cpString| (s : Sequence smtString, i : int) : smtString;
function |StringsToSmt_.SeqOff.in.33#$__mono#Sequence.select!#cpString#cpString| (s : Sequence smtString, i : int) : smtString {
  if int.le(0, i) && int.lt(i, Sequence.length(s)) then Sequence.select!(s, i) else |StringsToSmt_.SeqOff.33#$__mono#Sequence.select!#cpString#cpString|(s, i)
}
function |StringsToSmt_.In.I#Sequence#1#cpString| (x : Sequence smtString) : bool {
  forall i : int :: int.le(0, i) && int.lt(i, Sequence.length(x)) ==> str.in.re(Sequence.select(x, i), re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(Sequence.select(x, i)), 2) == 0
}
function StringsToSmt.SeqOff.Sequence.select!.cpString (s : Sequence smtString, i : int) : smtString;
procedure Forge ()
{
  assume [stringsToSmt_range_s@0_0]: |StringsToSmt_.In.I#Sequence#1#cpString|(s@0);
  check [a]: int.le(0, int.div(str.len(|StringsToSmt_.SeqOff.in.33#$__mono#Sequence.select!#cpString#cpString|(s@0, 0)), 2));
};
-/
#guard_msgs in
#eval showTranslated forgePgm

-- A function a datatype generates is a name the program declares: with a constructor named with
-- the prefix, or one named `StringsToSmt.CastU8Off`, the root is padded too.
private def forgeCtorPgm : StrataDDM.Program :=
#strata
program Core;
datatype Forged () { StringsToSmt.SeqOff.C() };
procedure Forge(s : Sequence cpString)
{
  check [a]: int.le(0, cpstr.len(Sequence.select!(s, 0)));
};
#end

/--
info: program Core;

datatype Forged {
  StringsToSmt.SeqOff.C()
};
function |StringsToSmt_.SeqOff.33#$__mono#Sequence.select!#cpString#cpString| (s : Sequence smtString, i : int) : smtString;
function |StringsToSmt_.SeqOff.in.33#$__mono#Sequence.select!#cpString#cpString| (s : Sequence smtString, i : int) : smtString {
  if int.le(0, i) && int.lt(i, Sequence.length(s)) then Sequence.select!(s, i) else |StringsToSmt_.SeqOff.33#$__mono#Sequence.select!#cpString#cpString|(s, i)
}
function |StringsToSmt_.In.I#Sequence#1#cpString| (x : Sequence smtString) : bool {
  forall i : int :: int.le(0, i) && int.lt(i, Sequence.length(x)) ==> str.in.re(Sequence.select(x, i), re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(Sequence.select(x, i)), 2) == 0
}
procedure Forge ()
{
  assume [stringsToSmt_range_s@0_0]: |StringsToSmt_.In.I#Sequence#1#cpString|(s@0);
  check [a]: int.le(0, int.div(str.len(|StringsToSmt_.SeqOff.in.33#$__mono#Sequence.select!#cpString#cpString|(s@0, 0)), 2));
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
  check [a]: int.le(0, cpstr.len(Sequence.select!(s, 0)));
};
#end

/--
info: program Core;

datatype Forged {
  StringsToSmt.CastU8Off()
};
function |StringsToSmt_.SeqOff.33#$__mono#Sequence.select!#cpString#cpString| (s : Sequence smtString, i : int) : smtString;
function |StringsToSmt_.SeqOff.in.33#$__mono#Sequence.select!#cpString#cpString| (s : Sequence smtString, i : int) : smtString {
  if int.le(0, i) && int.lt(i, Sequence.length(s)) then Sequence.select!(s, i) else |StringsToSmt_.SeqOff.33#$__mono#Sequence.select!#cpString#cpString|(s, i)
}
function |StringsToSmt_.In.I#Sequence#1#cpString| (x : Sequence smtString) : bool {
  forall i : int :: int.le(0, i) && int.lt(i, Sequence.length(x)) ==> str.in.re(Sequence.select(x, i), re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(Sequence.select(x, i)), 2) == 0
}
procedure Forge ()
{
  assume [stringsToSmt_range_s@0_0]: |StringsToSmt_.In.I#Sequence#1#cpString|(s@0);
  check [a]: int.le(0, int.div(str.len(|StringsToSmt_.SeqOff.in.33#$__mono#Sequence.select!#cpString#cpString|(s@0, 0)), 2));
};
-/
#guard_msgs in
#eval showTranslated forgeCastPgm

-- The phase reserves no fixed name: a program function named `StringsToSmt.FailClosed` is a
-- function like any other, and the program is translated.
private def forgeMarkerCpPgm : StrataDDM.Program :=
#strata
program Core;
function StringsToSmt.FailClosed (x : int) : int;
procedure Forge(s : cpString)
{
  check [a]: int.le(0, StringsToSmt.FailClosed(cpstr.len(s)));
};
#end

/--
info: program Core;

function StringsToSmt.FailClosed (x : int) : int;
procedure Forge ()
{
  assume [stringsToSmt_range_s@0_0]: str.in.re(s@0, re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(s@0), 2) == 0;
  check [a]: int.le(0, StringsToSmt.FailClosed(int.div(str.len(s@0), 2)));
};
-/
#guard_msgs in
#eval showTranslated forgeMarkerCpPgm

-- Nor does the encoder: an obligation applying that function is decided, here a failure, since
-- the function is uninterpreted.
private def forgeMarkerPgm : StrataDDM.Program :=
#strata
program Core;
function StringsToSmt.FailClosed (x : int) : int;
procedure Forge(x : int)
{
  check [pos]: int.lt(0, StringsToSmt.FailClosed(x));
};
#end

/--
info: pos: ❌ fail
-/
#guard_msgs in
#eval printVerdicts (parse forgeMarkerPgm) .quiet (Core.corePipelinePhases .quiet)

-- The names the phase generates live under a root, `StringsToSmt`, away from the program's: a
-- term with no exact translation is read through `StringsToSmt.Abs.<k>`, and the `exists` over a
-- `Sequence cpString` here is guarded by the membership predicate `StringsToSmt.In.<…>`. A binder
-- named under the root moves it, so the binder hides no function of the phase: the assertion,
-- false of the binder `true` whatever the `exists` is, is not proved.
private def shadowPgm : StrataDDM.Program :=
#strata
program Core;
procedure Q(s : cpString)
{
  check [shadowFalse]: forall |StringsToSmt.Abs.0| : bool :: !|StringsToSmt.Abs.0| ||
    (exists q : Sequence cpString :: int.lt(Sequence.length(q), 0));
};
#end

/--
info: program Core;

function |StringsToSmt_.In.I#Sequence#1#cpString| (x : Sequence smtString) : bool {
  forall i : int :: int.le(0, i) && int.lt(i, Sequence.length(x)) ==> str.in.re(Sequence.select(x, i), re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(Sequence.select(x, i)), 2) == 0
}
procedure Q ()
{
  check [shadowFalse]: forall StringsToSmt.Abs.0 : bool :: !StringsToSmt.Abs.0 || (exists q : (Sequence smtString) :: |StringsToSmt_.In.I#Sequence#1#cpString|(q) && int.lt(Sequence.length(q), 0));
};
-/
#guard_msgs in
#eval showTranslated shadowPgm

/--
info: shadowFalse: ❓ unknown
-/
#guard_msgs in
#eval printVerdicts (parse shadowPgm) .quiet (Core.corePipelinePhases .quiet)

-- The same with a variable named under the root, and with a binder named under the padded root:
-- each moves the root once more.
private def shadowVarPgm : StrataDDM.Program :=
#strata
program Core;
procedure Q(s : cpString, |StringsToSmt.Abs.0| : bool)
{
  check [shadowVar]: !|StringsToSmt.Abs.0| ||
    (exists q : Sequence cpString :: int.lt(Sequence.length(q), 0));
  check [shadowPadded]: forall |StringsToSmt_.Abs.0| : bool :: !|StringsToSmt_.Abs.0| ||
    (exists q : Sequence cpString :: int.lt(Sequence.length(q), 0));
};
#end

/--
info: program Core;

function |StringsToSmt__.In.I#Sequence#1#cpString| (x : Sequence smtString) : bool {
  forall i : int :: int.le(0, i) && int.lt(i, Sequence.length(x)) ==> str.in.re(Sequence.select(x, i), re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(Sequence.select(x, i)), 2) == 0
}
procedure Q ()
{
  check [shadowVar]: !StringsToSmt.Abs.0@1 || (exists q : (Sequence smtString) :: |StringsToSmt__.In.I#Sequence#1#cpString|(q) && int.lt(Sequence.length(q), 0));
  check [shadowPadded]: forall StringsToSmt_.Abs.0 : bool :: !StringsToSmt_.Abs.0 || (exists q : (Sequence smtString) :: |StringsToSmt__.In.I#Sequence#1#cpString|(q) && int.lt(Sequence.length(q), 0));
};
-/
#guard_msgs in
#eval showTranslated shadowVarPgm

/--
info: shadowVar: ❓ unknown
shadowPadded: ❓ unknown
-/
#guard_msgs in
#eval printVerdicts (parse shadowVarPgm) .quiet (Core.corePipelinePhases .quiet)

-- A function's parameter is a variable of the query too: the SMT encoder writes it as a formal
-- of the function's `define-fun`, where it would hide a generated function of its name. The
-- parameter `StringsToSmt.Abs.0`, which the body does not read, moves the root of the
-- predicate the quantifier reads, so `kFalse`,
-- false since `1 ≠ 2` and every sequence has a length of at least 0, is not proved.
private def paramPgm : StrataDDM.Program :=
#strata
program Core;
function k(a : int, |StringsToSmt.Abs.0| : bool, b : int) : bool {
  a == b || !(forall m : Sequence u8String :: int.ge(Sequence.length(m), 0))
}
procedure P()
{
  check [kFalse]: k(1, false, 2);
};
#end

/--
info: program Core;

function |StringsToSmt_.In.I#Sequence#1#u8String| (x : Sequence smtString) : bool {
  forall i : int :: int.le(0, i) && int.lt(i, Sequence.length(x)) ==> str.in.re(Sequence.select(x, i), re.*(re.range("\0", "ÿ")))
}
function k (a : int, StringsToSmt.Abs.0 : bool, b : int) : bool {
  a == b || !(forall m : (Sequence smtString) :: |StringsToSmt_.In.I#Sequence#1#u8String|(m) ==> int.ge(Sequence.length(m), 0))
}
procedure P ()
{
  check [kFalse]: k(1, false, 2);
};
-/
#guard_msgs in
#eval showTranslated paramPgm

/--
info: kFalse: ❓ unknown
-/
#guard_msgs in
#eval printVerdicts (parse paramPgm) .quiet (Core.corePipelinePhases .quiet)

-- A term read through such a function is applied to its free variables and to the bound
-- variables it reads from outside it, at their translated types: `cpstr.to_int(s)` to `s`, and
-- `cpstr.to_int(t)` to the bound `t`, whose range constraint the quantifier keeps.
private def absArgsPgm : StrataDDM.Program :=
#strata
program Core;
procedure A(s : cpString, n : int)
{
  check [args]: forall t : cpString :: int.le(n, int.add(cpstr.to_int(s), cpstr.to_int(t)));
};
#end

/--
info: program Core;

function StringsToSmt.Abs.0 (x0 : smtString) : int;
function StringsToSmt.Abs.1 (x0 : smtString) : int;
procedure A ()
{
  assume [stringsToSmt_range_s@0_0]: str.in.re(s@0, re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(s@0), 2) == 0;
  check [args]: forall t : smtString :: str.in.re(t, re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(t), 2) == 0 ==> int.le(n@1, int.add(StringsToSmt.Abs.0(s@0), StringsToSmt.Abs.1(t)));
};
-/
#guard_msgs in
#eval showTranslated absArgsPgm

-- A program using an undeclared operator named with the prefix is translated too: the fallback
-- the phase adds takes the padded root, so the operator keeps its one meaning.
private def tmU : ExprSourceLoc := ExprSourceLoc.synthesized "test"

/-- A procedure over a `cpString` asserting `f(s) == s`, `f` an undeclared operator. -/
private def useOpPgm (f : String) : Core.Program :=
  let cp : LMonoTy := .tcons "cpString" []
  let s : Core.Expression.Expr := .read tmU ⟨"s", ()⟩ (some cp)
  let app : Core.Expression.Expr := .app tmU (.op tmU ⟨f, ()⟩ (some (.arrow cp cp))) s
  { decls := [.proc { header := { name := ⟨"Use", ()⟩, typeArgs := [], inputs := [(⟨"s", ()⟩, cp)],
                                  outputs := [] },
                      spec := { preconditions := [], postconditions := [] },
                      body := .structured [Core.Statement.check "a" (.eq tmU app s) #[]] false } #[]] }

/--
info: translated
translated
translated
-/
#guard_msgs in
#eval do
  for f in ["StringsToSmt.SeqOff.5#Forge#cpString", "StringsToSmt.CastU8Off", "Forge"] do
    IO.println (keptOrTranslated (useOpPgm f))

-- The SMT encoder writes variables and functions in one namespace, so the root avoids the
-- program's variables too: with a parameter named `StringsToSmt.SeqOff.v`, the guard and the
-- fallback the phase declares start with `StringsToSmt_`.
private def varNamedPgm : Core.Program :=
  let seqTy : LMonoTy := .tcons "Sequence" [.tcons "cpString" []]
  let v : Core.Expression.Expr := .read tmU ⟨"StringsToSmt.SeqOff.v", ()⟩ (some seqTy)
  let sel : Core.Expression.Expr := LExpr.mkApp tmU
    (.op tmU ⟨"Sequence.select!", ()⟩
      (some (.arrow seqTy (.arrow .int (.tcons "cpString" [])))))
    [v, .const tmU (.intConst 0)]
  let goal := Core.Statement.check "a" (.eq tmU sel sel) #[]
  { decls := [Core.Decl.proc
      { header := { name := ⟨"UseVar", ()⟩, typeArgs := [],
                    inputs := [(⟨"StringsToSmt.SeqOff.v", ()⟩, seqTy)], outputs := [] },
        spec := { preconditions := [], postconditions := [] },
        body := .structured [goal] false } #[]] }

/--
info: StringsToSmt_.SeqOff.16#Sequence.select!#cpString
StringsToSmt_.SeqOff.in.16#Sequence.select!#cpString
StringsToSmt_.In.I#Sequence#1#cpString
-/
#guard_msgs in
#eval match Core.StringsToSmt.stringsToSmtProgram varNamedPgm with
  | .ok (_, out) =>
    for d in out.decls do
      match d with
      | Core.Decl.func f _ => IO.println f.name.name
      | _ => pure ()
  | .error e => IO.println s!"error: {e}"

-- A function's parameter is in the same namespace too: with a parameter named
-- `StringsToSmt.CastU8Off`, the `CastU8Off` the phase declares starts with `StringsToSmt_`, so
-- the parameter does not shadow it in the function's `define-fun`.
private def paramNamedPgm : Core.Program :=
  let u16 : LMonoTy := .tcons "u16String" []
  let u8 : LMonoTy := .tcons "u8String" []
  let mTy : LMonoTy := .tcons "Map" [.string, .string]
  let x : Core.Expression.Expr := .read tmU ⟨"x", ()⟩ (some u16)
  let body : Core.Expression.Expr :=
    .app tmU (.op tmU ⟨"U16Str.CastU8", ()⟩ (some (.arrow u16 u8))) x
  let hc : Core.Function :=
    { name := ⟨"hc", ()⟩, inputs := [(⟨"StringsToSmt.CastU8Off", ()⟩, mTy), (⟨"x", ()⟩, u16)],
      output := u8, body := some body }
  { decls := [Core.Decl.func hc #[]] }

/--
info: StringsToSmt_.CastU8Off
hc
-/
#guard_msgs in
#eval match Core.StringsToSmt.stringsToSmtProgram paramNamedPgm with
  | .ok (_, out) =>
    for d in out.decls do
      match d with
      | Core.Decl.func f _ => IO.println f.name.name
      | _ => pure ()
  | .error e => IO.println s!"error: {e}"

/-! ## A fallback per operator

The fallback is keyed by the operator's own name: the built-in `Sequence.select` and the copy
`$__mono#Sequence.select#cpString` that `monomorphizeFunctions` makes of it are two functions of
the source, read out of range freely each, and get two fallbacks, each with its guard. The phase runs here on two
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
            [.read tm ⟨"s", ()⟩ (some seqTy), .read tm ⟨"i", ()⟩ (some .int)]) } #[]

/--
info: StringsToSmt.SeqOff.15#Sequence.select#cpString
StringsToSmt.SeqOff.in.15#Sequence.select#cpString
StringsToSmt.SeqOff.32#$__mono#Sequence.select#cpString#cpString
StringsToSmt.SeqOff.in.32#$__mono#Sequence.select#cpString#cpString
-/
#guard_msgs in
#eval match Core.StringsToSmt.stringsToSmtProgram
    { decls := [selectWith "f" "Sequence.select", selectWith "g" "$__mono#Sequence.select#cpString"] } with
  | .ok (_, out) =>
    for d in out.decls do
      match d with
      | Core.Decl.func f _ =>
        if f.name.name.startsWith (Core.StringsToSmt.seqOffPrefix Core.StringsToSmt.genRootBase) then IO.println f.name.name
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
  check [lenOnly]: int.le(0, Sequence.length(t));
  check [mapUpd]: m[0 := x][0] == x;
  check [selLen]: int.le(0, cpstr.len(Sequence.select!(t, 0)));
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
  check [nestedWrong]: Sequence.select!(n, i) == Sequence.select!(n, int.add(i, 1));
  check [appendLen]: Sequence.length(Sequence.append(t, u)) == int.add(Sequence.length(t), Sequence.length(u));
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
  check [litEq]: s == Sequence.build(Sequence.empty<cpString>(), cp"a") ==> Sequence.length(s) == 1;
  check [litEqU8]: b == Sequence.build(Sequence.empty<u8String>(), u8"a") ==> Sequence.length(b) == 1;
  check [mapLit]: m == m[0 := cp"a"] ==> m[0] == cp"a";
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
  check [updCp]: Sequence.length(Sequence.update!(s, i, x)) == Sequence.length(s);
  check [updInt]: Sequence.length(Sequence.update!(t, i, v)) == Sequence.length(t);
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
-- marked as a copy of `Sequence.length`, at the translated signature, under its name at the
-- source instance.
/--
info: $__mono#Sequence.length#cpString : [(Sequence string)] → int
-/
#guard_msgs in
#eval showLengthCopies copiesPgm

private def lenUsedPgm : StrataDDM.Program :=
#strata
program Core;
procedure Q(t : Sequence cpString)
{
  check [len]: int.le(0, Sequence.length(t));
  check [sel]: int.le(0, cpstr.len(Sequence.select!(t, 0)));
};
#end

-- Reused: the program calls `Sequence.length` at `cpString`, so `monomorphizeFunctions` made the
-- copy; the phase retypes it, keeping its name and its mark, and adds none.
/--
info: $__mono#Sequence.length#cpString : [(Sequence string)] → int
-/
#guard_msgs in
#eval showLengthCopies lenUsedPgm

/--
info: len: ✅ pass
sel: ✅ pass
-/
#guard_msgs in
#eval run lenUsedPgm

/-! ## Nested sites stay linear

A site is written as an application of its guard, each translated argument once, the range
condition and the two branches being in the guard's body. So `k` nested `Sequence.update!` calls
on a `Sequence cpString` translate to a term whose size grows linearly in `k`, where writing the
condition and both branches at each site would write the inner site three times per level. The
query the solver receives stays linear too, through the whole pipeline and either back end: the
guard reaches the encoder as a definition, and its body is not unfolded at each use. -/

/-- `Sequence a`. -/
private def seqOf (a : LMonoTy) : LMonoTy := .tcons "Sequence" [a]

/-- `Sequence.update!` applied `k` times to `s`, each time at the index `i` and the value `x`,
    on sequences of `a`. -/
private def nestedUpd (a : LMonoTy) : Nat → Core.Expression.Expr
  | 0 => .read tm ⟨"s", ()⟩ (some (seqOf a))
  | k + 1 =>
    LExpr.mkApp tm (.op tm ⟨"Sequence.update!", ()⟩
        (some (.arrow (seqOf a) (.arrow .int (.arrow a (seqOf a))))))
      [nestedUpd a k, .read tm ⟨"i", ()⟩ (some .int), .read tm ⟨"x", ()⟩ (some a)]

/-- `Sequence.length(e)`, on sequences of `a`. -/
private def lenOf (a : LMonoTy) (e : Core.Expression.Expr) : Core.Expression.Expr :=
  .app tm (.op tm ⟨"Sequence.length", ()⟩ (some (.arrow (seqOf a) .int))) e

/-- A procedure asserting that `k` nested updates keep the length of `s`. -/
private def nestedPgm (a : LMonoTy) (k : Nat) : Core.Program :=
  let header : Core.Procedure.Header :=
    { name := ⟨"Nested", ()⟩, typeArgs := [],
      inputs := [(⟨"s", ()⟩, seqOf a), (⟨"i", ()⟩, .int), (⟨"x", ()⟩, a)], outputs := [] }
  let goal := Core.Statement.check "nestedLen"
    (.eq tm (lenOf a (nestedUpd a k)) (lenOf a (nestedUpd a 0))) #[]
  { decls := [Core.Decl.proc { header, spec := { preconditions := [], postconditions := [] },
                               body := .structured [goal] false } #[]] }

/-- The number of nodes of an expression. -/
private def nodes : Core.Expression.Expr → Nat
  | .app _ f a | .eq _ f a => nodes f + nodes a + 1
  | .ite _ c t e => nodes c + nodes t + nodes e + 1
  | .abs _ _ _ b => nodes b + 1
  | .quant _ _ _ _ tr b => nodes tr + nodes b + 1
  | _ => 1

-- The size of the translated assertion at `k` nested updates: six nodes per update (the
-- application of the guard to the sequence, the index and the value), as in the source.
/--
info: 1: 13
2: 19
4: 31
8: 55
16: 103
-/
#guard_msgs in
#eval do
  for k in [1, 2, 4, 8, 16] do
    match Core.StringsToSmt.stringsToSmtProgram (nestedPgm (.tcons "cpString" []) k) with
    | .ok (_, out) =>
      for d in out.decls do
        match d with
        | Core.Decl.proc q _ =>
          for e in (Core.Decl.proc q #[]).allExprs do
            match e with
            | LExpr.eq .. => IO.println s!"{k}: {nodes e}"
            | _ => pure ()
        | _ => pure ()
    | .error e => IO.println s!"error: {e}"

/-- The verdicts of `nestedPgm a k` through the whole default pipeline, in the batch or the
    incremental back end, and whether the queries it sends the solver total fewer than `bound`
    bytes. -/
private def nestedQuery (a : LMonoTy) (k : Nat) (incremental : Bool) (bound : Nat) :
    IO Unit := do
  let dir ← IO.FS.createTempDir
  let opts := { Core.VerifyOptions.quiet with incremental, vcDirectory := some dir }
  let ls ← verdictLines (nestedPgm a k) opts
  let mut bytes := 0
  for f in (← dir.readDir) do
    bytes := bytes + (← IO.FS.readFile f.path).length
  IO.FS.removeDirAll dir
  IO.println s!"{ls}, under {bound} bytes: {decide (bytes < bound)}"

-- Forty-eight nested updates: the query stays under 8 KB, in either back end (it is about 4.9 KB,
-- about 14 bytes per update), and the obligation passes as over a `Sequence int`.
/--
info: [nestedLen: ✅ pass], under 8000 bytes: true
[nestedLen: ✅ pass], under 8000 bytes: true
[nestedLen: ✅ pass], under 8000 bytes: true
-/
#guard_msgs in
#eval do
  nestedQuery (.tcons "cpString" []) 48 false 8000
  nestedQuery (.tcons "cpString" []) 48 true 8000
  nestedQuery .int 48 false 8000

/-! ## The length a guard of Core's operator reads

After `monomorphizeFunctions` a site is a copy, whose guard reads the copy of `Sequence.length` at
the same source instance. A site that is Core's polymorphic operator itself (here made by a test
phase right after `monomorphizeFunctions`, `bareSelect`, which names the copy of `select!` at
`cpString` as Core's `Sequence.select!`) reads Core's polymorphic `Sequence.length`, and no copy
at the translated element type: `$__mono#Sequence.length#string` is the length of the
`smtString` instance, another function of the source. The SMT encoder declares a function at
its factory signature, and Core's `Sequence.length` has a type variable there, so each
obligation of such a program is an encoding error: it is not checked. -/

/-- The copy of `select!` at `cpString` named as Core's `Sequence.select!`. -/
private def bareName (n : String) : String :=
  match Core.NameMangling.demangleFuncNameAnyPrefix n with
  | some (b, tys) => if b == "Sequence.select!" && tys == "cpString" then b else n
  | none => n

/-- The default pipeline with the phases `extra` right after `monomorphizeFunctions`. -/
private def afterMono (extra : List Core.PipelinePhase) : List Core.PipelinePhase :=
  dflt.flatMap fun ph => if Core.phaseName ph == "monomorphizeFunctions" then ph :: extra else [ph]

/-- `afterMono` with `bareSelect`. -/
private def bare : List Core.PipelinePhase :=
  afterMono [bodyPhase "bareSelect" (renameOps bareName)]

/-- The operators named like a `Sequence.length` that the guards' bodies apply, as named. -/
private def guardLengths (p : StrataDDM.Program) : IO Unit :=
  match runUpTo bare "stringsToSmt" (parse p) with
  | .ok out =>
    for d in out.decls do
      match d with
      | .func f _ =>
        if f.name.name.startsWith
            (Core.StringsToSmt.seqGuardPrefix Core.StringsToSmt.genRootBase) then
          for e in f.body.toList do
            for o in e.getOps do
              if (o.name.splitOn "Sequence.length").length > 1 then
                IO.println s!"{f.name.name}: {o.name}"
      | _ => pure ()
  | .error e => IO.println s!"error: {e}"

-- The program uses `Sequence.length` at `smtString`, so `monomorphizeFunctions` makes
-- `$__mono#Sequence.length#string`; the guard of `select!` at `cpString` does not read it.
private def bareLenPgm : StrataDDM.Program :=
#strata
program Core;
procedure Bare(t : Sequence smtString)
{
  assume [cp]: Sequence.select!(Sequence.empty<cpString>(), 0) == cp"a";
  check [len]: int.le(0, Sequence.length(t));
};
#end

/--
info: StringsToSmt.SeqOff.in.16#Sequence.select!#cpString: Sequence.length
-/
#guard_msgs in
#eval guardLengths bareLenPgm

/--
info: len: 🚨 SMT Encoding Error! SMT encoding: unexpected type variable 'a' — the input to SMTEncoder should be fully monomorphic.
-/
#guard_msgs in
#eval printVerdicts (parse bareLenPgm) (phases := some bare) (exact := true)

-- A function named like the copy of `Sequence.length` at `string` says every sequence has length
-- 10. Read by the guard, it would put index 0 of the empty sequence in range, where `select!`
-- at `string` is `"b"`, and prove `false`; the guard reads Core's `Sequence.length` instead, and
-- `contra` is not checked.
private def lenNamedPgm : StrataDDM.Program :=
#strata
program Core;
function |$__mono#Sequence.length#string|(s : Sequence smtString) : int { 10 }
procedure Bare()
{
  assume [cp]: Sequence.select!(Sequence.empty<cpString>(), 0) == cp"a";
  assume [smt]: Sequence.select!(Sequence.empty<smtString>(), 0) == "b";
  check [contra]: false;
};
#end

/--
info: StringsToSmt.SeqOff.in.16#Sequence.select!#cpString: Sequence.length
-/
#guard_msgs in
#eval guardLengths lenNamedPgm

/--
info: contra: 🚨 SMT Encoding Error! SMT encoding: unexpected type variable 'a' — the input to SMTEncoder should be fully monomorphic.
-/
#guard_msgs in
#eval printVerdicts (parse lenNamedPgm) (phases := some bare) (exact := true)

/-! The names the phase generates read back in one way, with Lean's standard axioms only. -/

/--
info: 'Core.StringsToSmt.absName_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.StringsToSmt.absName_inj

/--
info: 'Core.StringsToSmt.absName_ne_seqOffName' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.StringsToSmt.absName_ne_seqOffName

/--
info: 'Core.StringsToSmt.absName_ne_seqGuardName' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.StringsToSmt.absName_ne_seqGuardName

/--
info: 'Core.StringsToSmt.genRoot_fresh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.StringsToSmt.genRoot_fresh

-- The numbering of the uninterpreted functions keeps its table consistent (`AbsTable.Ok`).
/--
info: 'Core.StringsToSmt.absNum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.StringsToSmt.absNum

end Strata.Test.StringsToSmtSeqRange
