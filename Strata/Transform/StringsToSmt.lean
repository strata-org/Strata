/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PipelinePhase
public import Strata.Languages.Core.OnlySmtStrings
public import Strata.DL.Str.PairEncoding
public import Strata.Languages.Core.NameMangling
public import Strata.Util.Name
public import Strata.Transform.MonomorphizeFunctions
import Strata.Languages.Core.CollectionOpIdent
import all Strata.DL.Imperative.Stmt

/-! # Writing every string as an SMT-LIB string (`stringsToSmt`)

Core has five string types: SMT-LIB's own (`smtString`), and the code-point, UTF-16, byte and
32-bit unit strings (`cpString`, `u16String`, `u8String`, `u32String`). The SMT encoder encodes
only the first. This Core-to-Core phase rewrites every value of the other four types into an
SMT-LIB string, with the encodings of `Strata.DL.Str.PairEncoding`. A term it cannot translate
exactly it reads through an uninterpreted function it declares, so its output stays well typed. A
function it cannot translate the translation (`stringsToSmtProgram`) declares with no body, or
keeps as it is, as it keeps any other declaration it cannot translate; the phase
(`stringsToSmtPipelinePhase`) fails the run on either (`untranslatedMsg`). A program with no such
string is returned unchanged.

## The encodings

* `u8String` and `u16String` keep their elements (`RangeCarrier`): a value is an SMT-LIB string
  whose elements are below `0x100` (resp. `0x10000`), the predicate `inU8` (resp. `inU16`),
  written `str.in.re(x, re.*(re.range("\u{0}", "\u{ff}")))`. Every operation is SMT-LIB's, but
  `from_code`, which is restricted to the carrier's elements.
* `cpString` and `u32String` write each element `u` as two characters (`PairCarrier`), a high
  one `u / base` and a low one `0x10000 + u % base`, with `base` `0x400` (resp. `0x10000`). A
  value is a sequence of pairs, the predicate `PAIRS(x)`:
  `str.in.re(x, re.*(re.++(re.range(hi), re.range(lo)))) && str.len(x) mod 2 = 0`. Length,
  `at`, `substr`, `indexof`, `to_code` and `from_code` read the encoding; `contains`,
  `prefixof`, `suffixof`, `replace`, `concat`, `=`, `<` and `<=` are SMT-LIB's.

Literals are encoded element by element (`StrOf.toSmtEnc`). The validity predicates that test each
element on its own (`ascii`, `latin1`, `in_smt`, `scalar`, `esc_only`, `no_astral_high`,
`fits_u16`, `fits_cp`) become a regex membership, through the regex translations of
`PairEncoding`. The widening of bytes to UTF-16 units is the identity on the encodings. The
checked restriction of UTF-16 units to bytes (`U16Str.CastU8`, precondition `latin1`) is
`ite(inU8(x), x, ite(inU8(o), o, ""))` with `o = StringsToSmt.CastU8Off(x)`: off its precondition
the source evaluator declines, so the source value there is any byte string, which the phase reads
through `StringsToSmt.CastU8Off : string -> string`, an uninterpreted function it declares in its
output (`castU8OffFunc`) when it uses it; the inner `inU8` keeps the value an encoding, so a
counterexample still decodes. A conversion or a predicate applied to a literal is evaluated, a
conversion with a precondition only on a literal that meets it (`evalLit?`): off it, the source
evaluator declines too, and the application is translated as one of a non-literal (`CastU8`) or
has no exact translation (the others).

## Where the range constraints go

Every encoded value satisfies its predicate. The phase states it where a value of a non-SMT
string type is introduced, by the kind of the binder:

* `forall x :: P` becomes `forall x :: C(x) ==> P'`, and `exists x :: P` becomes
  `exists x :: C(x) && P'` (a premise under `exists` would make any `P` true);
* a procedure input gets a free `requires C(x)`, a procedure output a free `ensures C(x)` (callers
  keep it) and a free `requires C(x)` (the value the body starts from);
* an `assume C(x)` follows each `init` of such a variable and each `havoc` of one, in structured
  and in CFG bodies;
* a lambda binder gets none: an expression is total, so the encoded lambda only has more
  arguments to be applied to;
* a free variable of a function's axiom (`Function.axioms`) gets it as a premise,
  `C(x) ==> ax'`, as a `forall` does;
* the body of a recursive function with a parameter of a non-SMT string type is guarded,
  `f'(x̄) = if C(x̄) then body'(x̄) else d(x̄)`, with `C(x̄)` the constraints of those parameters
  and `d` an uninterpreted function the phase declares before it (`StringsToSmt.RecOff.<f>`,
  made fresh): the equations a recursive function reaches the solver as (its per-constructor axioms, a
  `define-fun-rec`) range over every SMT-LIB string, and the source body, which terminates on the
  encodings, may have no solution outside them (`f(y) = f(y) + 1` where `C(y)` is false).

## Terms with no exact translation

A term the phase cannot translate exactly, of source type `T`, is written `f(v̄)`, with `f` an
uninterpreted function the phase declares first in its output (`abstractAt`, `absDecls`): `v̄`
are the term's free variables and the bound variables it reads from outside it (`absAtoms`), in
order of first occurrence, and `f` takes their translated types to the translation of `T`. The
function is `<root>.Abs.<k>` (`absName`, the root below), the `k`-th term and signature in the
order of first use: one term, metadata and source location included, at one signature is one
function, so its occurrences read as one value. Its parameters are `x0`, `x1`, …, and it has no
body and no axiom. Every source value of the term is
a value of `f` at the encodings of the variables, so a query that holds `f(v̄)` has a model
wherever the source does: an obligation it proves holds in the source. These terms are: `to_int`
and `from_int` of `cpString` and `u32String`, the predicates `no_pairing`, `wf_utf16` and
`wf_utf8`, every conversion between carriers applied to a non-literal other than the two above,
or to a literal off its precondition other than `CastU8`, a quantifier over a type holding a
non-SMT string other than the string types themselves (a map value, a sequence element), a
literal map or sequence holding one, an operation of such a carrier used as a value rather than
applied, and every comparison at a type where equality is not decided on the encodings (below),
and a partial `Sequence` operation over a type holding a non-SMT string (below) not fully
applied. A term whose variable carries no type, or is bound under an unannotated binder, cannot
be given a signature: what holds it is kept as it is (below). A term of a type holding a
function type, or one reading a variable of such a type, is kept as it is, its strings of other carriers with
it: no first-order function reads it, and the SMT encoder refuses each obligation holding it.
A model of an obligation that reads such a function gives it any value, so its counterexamples
are validated (below).

Equality is translated only at an `eqSafe` type: a string type, a type with no non-SMT string,
or a function, map or sequence built from those, a function or map from a type with no non-SMT
string only (so not a function or a map from a non-SMT string, nor a datatype instance holding
one), or a datatype the phase translates (below). The encoding fixes a function from a non-SMT string
only on the image of the encoding, so two source functions equal on every `cpString` may have
unequal encodings. The phase reads the type of an equality's operands off their annotations
(`annotTy?`, in the context of the binders' annotations) and reads the equality through an
uninterpreted function when that type is not `eqSafe` or not determined (`eqDecided`); likewise
for `Sequence.contains` on such elements and for `Map.split` and `Map.sepConj` on a heap type
that is not `eqSafe`, which compare cells with the default (`cmpUnsafe`), and a `distinct`
declaration of such values has each of them read through one (`distinctAbstracted`), which
validates the counterexamples of every obligation, of which it is an assumption.

What the translation cannot translate it keeps as it is, its strings of other carriers with it
(`trDecls`): in a procedure, a command or a clause (`trCmd`); a function, which it declares with
no body when its translated signature is first-order and its axioms translate (`bodilessDecl`),
and keeps as it is otherwise, with each command that applies it; any other declaration, with
every declaration that refers to it. The phase (`translateOrFail`) then fails the run when an
obligation may read such a declaration, or a function whose body it dropped (`untranslatedMsg`):
every procedure, lemma, axiom, `distinct` and function with axioms is read, and so is what those
apply or write, transitively (`reachedNames`). A declaration no obligation reads does not fail
the run: kept as it is, it is dropped (`pruneDecls`); translated, it stays, unread. Neither
removes a goal or an assumption. The phase cannot translate a datatype with
a field holding a non-SMT string at a type where equality is not decided on the encodings
(below), nor a set whose elements hold one, nor a map whose keys hold one at a type with no
membership predicate or range constraint (`DtCtx.keyOk`): a map's encoding is then not a function
of the map (updates and constant maps disagree on the keys outside the image); nor an abstract
type constructor applied to a type holding a non-SMT string (`T cpString`), or an instance of a
datatype whose parameter occurs in a function's argument, a map key or a set element: it would
be written over `string`, and nothing relates a value of such a type to its encoding (`trTcons`;
an instance such as `Opt cpString` is translated, `instDatatypes`); nor a recursive function
whose output type is not `eqSafe` (above) or one of whose parameters has a type holding a
non-SMT string without being a string type (`recFuncRefusal?`), and a function axiom with a free
variable of such a type (`axiomRefusal?`), as the SMT encoder refuses a function that returns a
function type; nor an instance of a datatype used at another instance with the same translation
(`Opt cpString` beside `Opt smtString`), which would share the datatype's selectors (`progCtx`).

## Datatypes

A datatype with a field holding a non-SMT string, directly or through another datatype
(`DtCtx.dts`, `Core.datatypesHolding`, the fixpoint the SMT encoder reads too), is written with
each field at its translated type (`MkNamed(name : cpString)` becomes
`MkNamed(name : smtString)`), when every field of every such datatype is `eqSafe`, counting those
datatypes as `eqSafe` (`DtCtx.eqDts`, the greatest such set, `eqDatatypes`). A value's encoding is
then its constructor applied to its fields' encodings, one to one, so equality of such values is
decided on the encodings, and its constructors, selectors and testers read the encodings of its
fields (`trDecl`). The translated members of the block are declared under new names
(`dtName`, `StringsToSmt.Dt.<n>`) in place of the source ones. An instance of a datatype at such
a type is written at the translated arguments (`Opt cpString` as `Opt smtString`,
`instDatatypes`) and keeps the datatype's own name, constructors, selectors and testers, so a
datatype used at two instances with one translation (`Opt cpString` and `Opt smtString`), both
written by declarations the run reads (every procedure, lemma, axiom, `distinct` and function
with axioms, and what those reach, `reachedNames`), has no instance translated (`progCtx`). A datatype with a field that is not
`eqSafe` (`cpString -> int`, or a datatype dropped from the set) has no translation, and the run
fails.

Each translated datatype whose fields are carriers, string-free, or such datatypes, each such
instance, and each sequence of such a type or map to one (keyed by a string-free type) gets a
membership predicate (`StringsToSmt.In.<n>`, `predDecls`, `instPredDecls`): it holds exactly of
the encodings of source values. A variable of such a type is assumed in it, as a carrier variable
is in its range, and a quantifier over it is guarded by it. A map keyed by a type with such a
predicate or a range is written at the translated key type, its equality read on the encoded keys
(`mapKeyEqTy?`). A variable of a type with no predicate (a map with a key that holds a non-SMT
string, a datatype of another kind) stands for any target value, so each obligation reading one
has its counterexamples validated (below), and a quantifier over one is read through an
uninterpreted function. A datatype value (`LConst.dataConst`) is written with its arguments
encoded, at the translated sorts (`trConst?`).

## Partial sequence operations

`Sequence c` is written `Sequence string`, for `c` a non-SMT string type, and so is a sequence of
such sequences: the sort of SMT-LIB strings' sequences too. The factory axioms of
`Sequence.select`, `update`, `take` and `drop` (and of their `!` variants) fix their value in
range only (`0 <= i < length(s)` for an index, `0 <= n <= length(s)` for a count), where the
source sorts' values out of range are free of each other, and of the target's own. At a carrier
site, where the sequence's element type holds a non-SMT string, `op(args)` is written
`g(args')` (`seqGuarded`), where the guard `g` is a function the phase declares first in its
output, with the body `if inRange(args) then op'(args) else d(args)` (`seqGuardFuncs`).
`inRange` is that range condition (`seqInRange`), and `d`, the fallback, an uninterpreted
function declared before `g`. Both are shared by the sites of one operator and source sort and
take all their arguments: `StringsToSmt.SeqOff.<operator>.<sort>` (`seqOffName`, e.g.
`StringsToSmt.SeqOff.16#Sequence.select!#cpString`) and `StringsToSmt.SeqOff.in.<operator>.<sort>`
(`seqGuardName`). A site writes each translated argument once, so a guard adds a constant number
of nodes, and `k` nested sites (`Sequence.update!(Sequence.update!(s, i, x), j, y)`) are linear in
`k`, where writing the condition and both branches at the site would repeat the inner site three
times at each level. Each is keyed by the
operator's own name: a copy `monomorphizeFunctions` made (`$__mono#Sequence.select#cpString`)
is another function of the source, whose values out of range are free of the built-in's, and gets
its own fallback and guard. In the target, `op'` is the operator itself, retyped, and
`length` the copy of `Sequence.length` at the same source instance for a copy, Core's
`Sequence.length` for Core's operator (`seqLengthName`).
A program with such a site has its counterexamples validated (below): the fallback's results get
no range constraint.

## Copies keep their names

A copy `monomorphizeFunctions` made keeps its name (`$__mono#Sequence.select#cpString`), in the
program and in the runtime factory (`stringsToSmtFactory`), with its types translated. Copies made
at two source instances with one translation (at `cpString` and at `smtString`) have one
signature in the target, but stay two functions, as they are in the source: two copies are
one function in the target only when they are one in the source. Before the translation, a
map or sequence literal holding a non-SMT string (one symbolic evaluation folds, say) is
written as the applications that build it, with the copies of the runtime factory at its
source instance, found by their mark as the SMT encoder finds a literal's builders
(`expandCarrierLits`): it is then read through the same functions as the program's own
applications at that instance.

## The names the phase generates

The names the phase declares, `StringsToSmt.CastU8Off`, the fallbacks of the partial `Sequence`
operations and of the recursive functions, the guards, and the functions of the terms with no
exact translation (`StringsToSmt.Abs.<k>`), start with a root chosen away from the
program's names (`genRoot`): `StringsToSmt`, padded with `_` until no name the program declares
or uses starts with it, a function its datatypes generate and its variables included (the SMT
encoder writes functions and variables in one namespace), as `monomorphizeFunctions` pads its
copies' prefix. A program using `StringsToSmt.SeqOff.f` or `StringsToSmt.CastU8Off` is thus
translated as any other, its generated names starting with `StringsToSmt_`. No name the phase
generates is fixed, and none is a function or a variable of the program, bound ones included: a
binder named `StringsToSmt.Abs.0` moves the root, so it hides no function of the phase.

## Soundness, completeness and models

An uninterpreted function with non-SMT string arguments or results (the fallbacks of the partial
sequence operations among them), and a lambda over such a string, get no range constraint: this
is sound, since it only adds models, and incomplete. A procedure's output read before it is
written gets the constraint through its free `requires`. Because a model may give an
uninterpreted function a result outside the image, an obligation whose query holds such a value
(an application of an uninterpreted function returning a non-SMT string, or of a function whose
definition applies one, a lambda over one, a variable of a type holding one other than a string
type, a partial sequence operation at a carrier site, or a term with no exact translation, read
through a function of the phase, `abstracts`), in its own expression, on its path or in the
program's axioms (`programUnconstrained`), carries the metadata flag
`stringsToSmt.unconstrained`, and the phase asks for its models to be validated
(`getValidation`), which demotes its counterexamples to `unknown`. Every other value of a
non-SMT string type in an obligation is an encoding, so its counterexamples are genuine; they are
reported in the encoding (a `cpString` as its SMT-LIB string of pairs), not decoded.

A closed term of literals is folded first, with the factory's concrete evaluators
(`foldLit?`), as symbolic evaluation would fold it.

No fast path is implemented: every `cpString` and `u32String` value is written as pairs, even
when it stays below `0x30000`.

The lemmas the translation rests on are in `Strata.DL.Str.PairEncodingProps`. -/

public section

namespace Core.StringsToSmt

open Lambda Imperative Strata.Str

/-- A Core expression. -/
abbrev Expr := Expression.Expr

/-- The label of the assumptions the phase adds, and the prefix of the specification clauses. -/
def rangeLabel : String := "stringsToSmt_range"

/-- The metadata flag of the assertions whose models may be spurious. -/
def unconstrainedFlag : String := "stringsToSmt.unconstrained"

/-- The metadata label of every check of a program the phase rewrote: its models hold the strings
    of other carriers as SMT-LIB strings. -/
def encodedFlag : String := "stringsToSmt.encoded"

/-- The root of the names the phase generates when the program has none starting with it. -/
def genRootBase : String := "StringsToSmt"

/-- The root of the names the phase generates for a program whose declarations, operators and
    variables are named `names`: `StringsToSmt`, padded with `_` until no name in `names` starts
    with it (`Strata.Name.freshPrefix`), as `monomorphizeFunctions` pads its copies' prefix. Every
    name the phase builds from it (`castU8OffName`, `seqOffName`, `seqGuardName`) then starts
    with it, so none is a name of the program, and a program using a name such as
    `StringsToSmt.CastU8Off` is translated as any other. -/
def genRoot (names : List String) : String := Strata.Name.freshPrefix names genRootBase

/-- The uninterpreted function the phase reads the checked restriction of UTF-16 units to bytes
    through, off its precondition (`U16Str.CastU8`, where the source evaluator declines), under the
    root `P` (`genRoot`): `StringsToSmt.CastU8Off` when the program has no name with the root. -/
def castU8OffName (P : String) : String := P ++ ".CastU8Off"

/-- The declaration of `StringsToSmt.CastU8Off : string -> string` (under the root `P`), which the
    phase adds to its output when it uses it. -/
def castU8OffFunc (P : String) : Function :=
  { name := ⟨castU8OffName P, ()⟩, inputs := [(⟨"x", ()⟩, .string)], output := .string }

/-- How the strings of a carrier are encoded. -/
inductive Enc where
  /-- SMT-LIB's own strings, unchanged. -/
  | smt
  /-- The identity, with a range constraint. -/
  | range (rc : RangeCarrier)
  /-- Two characters per element. -/
  | pair (pc : PairCarrier)

/-- The encoding of a carrier. -/
def encOf : Carrier → Enc
  | .smt => .smt
  | .bytes => .range .bytes
  | .units => .range .units
  | .codePoints => .pair .codePoints
  | .units32 => .pair .units32

/-- The carrier of a string type, if the type is one. -/
def carrierOfTy? : LMonoTy → Option Carrier
  | .tcons n [] => strCarrierOfTyName? n
  | _ => none

/-- The carrier of an operator prefix (`CpStr` in `CpStr.Length`). -/
def carrierOfPrefix? : String → Option Carrier
  | "CpStr" => some .codePoints
  | "U16Str" => some .units
  | "U8Str" => some .bytes
  | "U32Str" => some .units32
  | "Str" => some .smt
  | _ => none

/-! ## Types -/

/-- What the translation reads of the program's datatypes: those whose values hold a string of a
    carrier other than SMT-LIB's, directly or through another datatype (`Core.datatypesHolding`),
    those of them it translates, and their names in the target. The empty one, `{}`, is that of a
    program with no such datatype, where every test and renaming below is, by definition, the
    one of the phase without datatypes: every type is tested as `tyHasNonSmtStr` does
    (`DtCtx.holds_empty`). -/
structure DtCtx where
  /-- Whether the program has a datatype holding a non-SMT string. -/
  active : Bool := false
  /-- The datatypes that hold a non-SMT string. -/
  dts : Std.HashSet String := {}
  /-- The datatypes with type parameters whose instances at types holding a non-SMT string the
      phase translates (`instDatatypes`): `Opt cpString` is written `Opt string`. -/
  insts : Std.HashSet String := {}
  /-- The datatypes of `dts` the phase translates, those at which equality is decided on the
      encodings (`eqDatatypes`): each field of each constructor has an `eqSafe` type. -/
  eqDts : Std.HashSet String := {}
  /-- The membership predicate of each translated datatype that has one (`predDatatypes`), by
      its source name: the function `<root>.In.<name>` (`predName`), true exactly of the
      encodings of the datatype's values. -/
  preds : Std.HashMap String String := {}
  /-- The membership predicate of each instance of a datatype of `insts` that has one
      (`instPreds`), by the instance's tag (`Core.NameMangling.mangleTyArgs`): the function
      `<root>.In.I#<tag>`. -/
  instPreds : Std.HashMap String String := {}
  /-- The instances of `instPreds`, in order. -/
  instTys : List LMonoTy := []
  /-- The prefix of the copies `monomorphizeFunctions` made (`Core.NameMangling.copyPrefixOf?`). -/
  copyPfx : String := Core.NameMangling.monoPrefix
  /-- The name each translated datatype is declared under in the target (`dtName`), by its
      source name. -/
  tyRen : Std.HashMap String String := {}
  /-- The name each function a translated datatype generates (its constructors, testers,
      selectors and eliminator) has in the target, by its source name. -/
  opRen : Std.HashMap String String := {}

/-- What the translation reads of the program it translates: the root of the names it generates
    (`genRoot`), and its datatypes (`DtCtx`). -/
structure Ctx where
  /-- The root of the names the phase generates. -/
  root : String
  /-- The program's datatypes holding a non-SMT string. -/
  dt : DtCtx := {}

/-- The target name of the type constructor `n`: the translated datatype's name (`DtCtx.tyRen`), or
    `n` itself. -/
@[expose] def DtCtx.tyName (C : DtCtx) (n : String) : String :=
  if C.active then (C.tyRen.get? n).getD n else n

/-- The target name of the operator `o`: the translated datatype's function (`DtCtx.opRen`), or `o`
    itself. -/
@[expose] def DtCtx.opName (C : DtCtx) (o : CoreIdent) : CoreIdent :=
  if C.active then
    match C.opRen.get? o.name with
    | some n => ⟨n, ()⟩
    | none => o
  else o

/-- Whether a value of type `t` holds a non-SMT string: `t` mentions a non-SMT string type
    (`tyHasNonSmtStr`), or a datatype of `C.dts` (`Core.LMonoTy.holdsIn`). With no such
    datatype, it is `tyHasNonSmtStr` (`DtCtx.holds_empty`). -/
@[expose] def DtCtx.holds (C : DtCtx) (t : LMonoTy) : Bool :=
  if C.active then tyHasNonSmtStr t || LMonoTy.holdsIn (fun _ => false) C.dts t
  else tyHasNonSmtStr t


/-- The membership predicate of the type `t`, a translated datatype with one (`DtCtx.preds`). -/
@[expose] def DtCtx.pred? (C : DtCtx) (t : LMonoTy) : Option String :=
  if C.active then
    match t with
    | .tcons n [] => C.preds.get? n
    | .tcons _ (_ :: _) => C.instPreds.get? (Core.NameMangling.mangleTyArgs [t])
    | _ => none
  else none

/-- Whether the values of the type `t`, which holds a non-SMT string, are constrained to the
    encodings: a string type (its range constraint, `constraint?`) or a datatype with a membership
    predicate (`DtCtx.pred?`). -/
@[expose] def DtCtx.constrained (C : DtCtx) (t : LMonoTy) : Bool :=
  (carrierOfTy? t).isSome || (C.pred? t).isSome

/-- Whether a map keyed by `k`, which holds a non-SMT string, is translated (`trTy`): `k` is
    constrained to the encodings (`DtCtx.constrained`), so the map's equality can be read on the
    encodings of the keys only (`mapKeyEq?`). -/
@[expose] def DtCtx.keyOk (C : DtCtx) (k : LMonoTy) : Bool := C.active && C.constrained k

/-- Whether the type constructor `n` applied to `args` is refused for holding a non-SMT string
    (`trTcons`): one of `args` holds one (`DtCtx.holds`), and `n` is not a datatype whose
    instances the phase translates (`DtCtx.insts`). With no datatype holding a non-SMT string, it
    is `tysHaveNonSmtStr args`, by definition. -/
@[expose] def DtCtx.anyHolds (C : DtCtx) (n : String) (args : List LMonoTy) : Bool :=
  if C.active then !C.insts.contains n && args.any C.holds else tysHaveNonSmtStr args

/-- `trTy` of `.tcons n args` for a type constructor `n` other than a nullary one, `Map` and
    `Set`, given `r`, the translation of its arguments. Refused when `n` is not a function type
    or `Sequence` and an argument holds a non-SMT string: such a type (an `Option cpString`, an
    abstract `T cpString`) would be written over `string`, though nothing relates a value of it
    to its encoding, as for a map keyed by a non-SMT string. -/
def trTcons (C : DtCtx) (n : String) (args : List LMonoTy) (r : Except String (List LMonoTy)) :
    Except String LMonoTy :=
  if n != "arrow" && n != "Sequence" && C.anyHolds n args then
    .error s!"stringsToSmt: the type constructor {n} applied to {args} cannot be encoded: type \
      constructors other than functions, maps and sequences applied to a type holding a \
      non-SMT string are not supported"
  else
    match r with
    | .ok as => .ok (.tcons (C.tyName n) as)
    | .error e => .error e

mutual
/-- A type with every non-SMT string type written as `string`. Refused when a map's keys or a
    set's elements hold a non-SMT string, and when another type constructor than a function type
    or a sequence is applied to a type holding one (`trTcons`). -/
def trTy (C : DtCtx) : LMonoTy → Except String LMonoTy
  | .tcons n [] => if isNonSmtStrTyName n then .ok .string else .ok (.tcons (C.tyName n) [])
  | .tcons "Map" [k, v] =>
    if C.holds k then
      if C.keyOk k then do return .tcons "Map" [← trTy C k, ← trTy C v]
      else .error s!"stringsToSmt: a map whose keys have the type {k} cannot be encoded: maps \
        with keys holding a non-SMT string are supported only at a key type with a membership \
        predicate or a range constraint"
    else do return .tcons "Map" [k, ← trTy C v]
  | .tcons "Set" [a] =>
    if C.holds a then
      .error s!"stringsToSmt: a set whose elements have the type {a} cannot be encoded: sets \
        of values holding a non-SMT string are not supported"
    else .ok (.tcons "Set" [a])
  | .tcons n args => trTcons C n args (trTys C args)
  | t => .ok t
/-- `trTy` of each type. -/
def trTys (C : DtCtx) : List LMonoTy → Except String (List LMonoTy)
  | [] => .ok []
  | t :: ts => do return (← trTy C t) :: (← trTys C ts)
end

/-- `trTy` of an optional annotation. -/
def trTyOpt (C : DtCtx) : Option LMonoTy → Except String (Option LMonoTy)
  | none => .ok none
  | some t => do return some (← trTy C t)

/-! ## Building encoded expressions -/

section Build

/-! The expressions the encodings are written with, each at the metadata `m`: `app` (an
operator applied), `intLit`, `twice` (`2 * i`), `inRx` (`str.in.re(x, r)`) and `inBounds`
(`0 ≤ n ∧ n < b`) are what their names say; the others are documented below. -/

variable (m : ExprSourceLoc)

def app (f : Expr) (args : List Expr) : Expr := LExpr.mkApp m f args

def intLit (i : Int) : Expr := .const m (.intConst i)

/-- An SMT-LIB string literal of the code points `l`. -/
def smtLit (l : List Nat) : Except String Expr :=
  match StrOf.ofList? .smt l with
  | some s => .ok (.const m (.strConst .smt s))
  | none => .error s!"stringsToSmt: internal error: {l} is not an SMT-LIB string"

def twice (i : Expr) : Expr := app m intMulOp [intLit m 2, i]

/-- The regex `r` as a Core regex expression. -/
def rxToCore : Rx → Except String Expr
  | .none => .ok reNoneOp
  | .all => .ok reAllOp
  | .allChar => .ok reAllCharOp
  | .str t => do return app m strToRegexOp [← smtLit m t]
  | .range lo hi => do return app m reRangeOp [← smtLit m [lo], ← smtLit m [hi]]
  | .cat a b => do return app m reConcatOp [← rxToCore a, ← rxToCore b]
  | .union a b => do return app m reUnionOp [← rxToCore a, ← rxToCore b]
  | .inter a b => do return app m reInterOp [← rxToCore a, ← rxToCore b]
  | .star a => do return app m reStarOp [← rxToCore a]
  | .plus a => do return app m rePlusOp [← rxToCore a]
  | .opt a => do return app m reUnionOp [app m strToRegexOp [← smtLit m []], ← rxToCore a]
  | .comp a => do return app m reCompOp [← rxToCore a]
  | .diff a b => do return app m reInterOp [← rxToCore a, app m reCompOp [← rxToCore b]]
  | .loop a lo hi => do return app m reLoopOp [← rxToCore a, intLit m lo, intLit m hi]

def inRx (x : Expr) (r : Rx) : Except String Expr := do
  return app m strInRegexOp [x, ← rxToCore m r]

/-- The range constraint of an encoded value `x` of carrier `c`: `inU8`/`inU16` for bytes and
    units, `PAIRS` for code points and 32-bit units, none for SMT-LIB's strings. -/
def constraint? (c : Carrier) (x : Expr) : Except String (Option Expr) :=
  match encOf c with
  | .smt => .ok none
  | .range rc => do return some (← inRx m x (.star rc.anyElem))
  | .pair pc => do
    let inPairs ← inRx m x (.star pc.pairRx)
    let even := LExpr.eq m (app m intModOp [app m strLengthOp [x], intLit m 2]) (intLit m 0)
    return some (app m boolAndOp [inPairs, even])

def inBounds (n : Expr) (b : Nat) : Expr :=
  app m boolAndOp [app m intLeOp [intLit m 0, n], app m intLtOp [n, intLit m b]]

/-- The constraint of an encoded value `x` of source type `ty`: the range constraint of a string
    type (`constraint?`), or the membership predicate of a translated datatype applied to `x`
    (`DtCtx.pred?`); none for any other type. -/
def tyConstraint? (C : DtCtx) (ty : LMonoTy) (x : Expr) : Except String (Option Expr) :=
  match carrierOfTy? ty with
  | some c => constraint? m c x
  | none =>
    match C.pred? ty with
    | some p => do
      let t' ← trTy C ty
      return some (app m (.op m ⟨p, ()⟩ (some (.arrow t' .bool))) [x])
    | none => .ok none

end Build

/-! ## Operations -/

/-- The ranges of a validity predicate that tests each element on its own, by its name in the
    factory (`Ascii` in `CpStr.Ascii`). -/
def predRanges? : String → Option (List (Nat × Nat))
  | "Ascii" => some asciiRanges
  | "Latin1" => some latin1Ranges
  | "InSmt" => some inSmtRanges
  | "Scalar" => some scalarRanges
  | "EscOnly" => some escOnlyRanges
  | "NoAstralHigh" => some noAstralHighRanges
  | "FitsU16" => some fitsUnitsRanges
  | "FitsCp" => some fitsCodePointsRanges
  | _ => none

/-- A validity predicate, on a literal's list, by its name in the factory. -/
def predFn? : String → Option (List Nat → Bool)
  | "Ascii" => some ascii
  | "Latin1" => some latin1
  | "InSmt" => some inSmt
  | "Scalar" => some scalar
  | "EscOnly" => some escOnly
  | "NoAstralHigh" => some noAstralHigh
  | "FitsU16" => some fitsUnits
  | "FitsCp" => some fitsCodePoints
  | "NoPairing" => some noPairing
  | "WfUtf16" => some wfUtf16
  | "WfUtf8" => some wfUtf8
  | "WfUtf8Pass" => some wfUtf8Pass
  | _ => none

/-- A conversion between carriers or a validity predicate applied to a literal, evaluated: the
    function of `Strata.DL.Str.Convert` or `Strata.DL.Str.Predicates` the factory evaluates it
    with. A conversion with a precondition (`CpStr.CastSmt`, `U16Str.CastU8`, `U32Str.CastU16`,
    `U32Str.CastCp`, `CpStr.EncodeUtf8`, `CpStr.EncodeUtf8Esc`, `U8Str.DecodeUtf8`,
    `U8Str.DecodeUtf8Pass`) is evaluated
    only on a literal that meets it, as the factory's evaluator: off it the source value is not
    fixed. -/
def evalLit? (name : String) (c : LConst) : Option LConst :=
  match name, c with
  | "Str.WidenCp", .strConst .smt s => some (.strConst .codePoints (StrOf.smtToCp s))
  | "U8Str.WidenU16", .strConst .bytes s => some (.strConst .units (StrOf.bytesToUnits s))
  | "U16Str.WidenU32", .strConst .units s => some (.strConst .units32 (StrOf.unitsToUnits32 s))
  | "CpStr.WidenU32", .strConst .codePoints s => some (.strConst .units32 (StrOf.cpToUnits32 s))
  | "CpStr.CastSmt", .strConst .codePoints s =>
    if inSmt s.val then some (.strConst .smt (StrOf.cpToSmt s)) else none
  | "U16Str.CastU8", .strConst .units s =>
    if latin1 s.val then some (.strConst .bytes (StrOf.unitsToBytes s)) else none
  | "U32Str.CastU16", .strConst .units32 s =>
    if fitsUnits s.val then some (.strConst .units (StrOf.units32ToUnits s)) else none
  | "U32Str.CastCp", .strConst .units32 s =>
    if fitsCodePoints s.val then some (.strConst .codePoints (StrOf.units32ToCp s)) else none
  | "CpStr.EncodeUtf16", .strConst .codePoints s => some (.strConst .units (StrOf.encodeUtf16 s))
  | "U16Str.DecodeUtf16", .strConst .units s =>
    some (.strConst .codePoints (StrOf.decodeUtf16 s))
  | "CpStr.EncodeUtf8", .strConst .codePoints s =>
    if scalar s.val then some (.strConst .bytes (StrOf.encodeUtf8 s)) else none
  | "CpStr.EncodeUtf8Pass", .strConst .codePoints s =>
    some (.strConst .bytes (StrOf.encodeUtf8 s))
  | "CpStr.EncodeUtf8Esc", .strConst .codePoints s =>
    if escOnly s.val then some (.strConst .bytes (StrOf.encodeUtf8Esc s)) else none
  | "U8Str.DecodeUtf8", .strConst .bytes s =>
    if wfUtf8 s.val then some (.strConst .codePoints (StrOf.decodeUtf8 s)) else none
  | "U8Str.DecodeUtf8Pass", .strConst .bytes s =>
    if wfUtf8Pass s.val then some (.strConst .codePoints (StrOf.decodeUtf8Pass s)) else none
  | "U8Str.DecodeUtf8Esc", .strConst .bytes s =>
    some (.strConst .codePoints (StrOf.decodeUtf8Esc s))
  | n, .strConst d s =>
    match n.splitOn "." with
    | [pfx, op] =>
      if carrierOfPrefix? pfx == some d && d != .smt then
        (predFn? op).map fun f => .boolConst (f s.val)
      else none
    | _ => none
  | _, _ => none

/-- A sort, with every non-SMT string type written as `string` (`trTy`). -/
def trSort? (C : DtCtx) (srt : LSort) : Option LSort :=
  (trTy C srt.toMonoTy).toOption.bind LMonoTy.toSort?

/-- Whether the phase rewrites the constant `c`: it holds a non-SMT string, or has a type that
    holds one, a datatype of `C.dts` included (`DtCtx.holds`), so that its sorts are renamed. -/
@[expose] def constHolds (C : DtCtx) (c : LConst) : Bool :=
  if C.active then constHasNonSmtStr c || LMonoTy.holdsIn (fun _ => false) C.dts c.ty
  else constHasNonSmtStr c

/-- Whether the phase translates the values of sort `s`: the sort of a datatype it translates
    (`DtCtx.eqDts`). -/
@[expose] def DtCtx.translates (C : DtCtx) (s : LSort) : Bool :=
  C.active && match s with
    | .tcons d _ => C.eqDts.contains d || C.insts.contains d
    | _ => false

/-- A constant, encoded: a string literal of a carrier other than SMT-LIB's becomes the
    SMT-LIB string of its encoding, and a sequence literal, or a map literal whose keys hold no
    non-SMT string, the literal of the encodings of its elements, values and default, at the
    translated sort. The phase runs after the evaluator, which folds `Sequence.build` and
    `update` chains over literals into such literals. `none` for a datatype literal holding a
    non-SMT string, and for a map literal whose keys hold one, which `trTy` refuses too. -/
def trConst? (C : DtCtx) : LConst → Option LConst
  | .strConst .smt s => some (.strConst .smt s)
  | .strConst _ s => some (.strConst .smt s.toSmtEnc)
  | c@(.sequenceConst srt es) =>
    if !constHolds C c then some c else do
      let srt' ← trSort? C srt
      let es' ← es.attach.mapM fun ⟨e, _⟩ => trConst? C e
      return .sequenceConst srt' es'
  | c@(.mapConst ks vs d es) =>
    if !constHolds C c then some c
    else if C.holds ks.toMonoTy then none else do
      let vs' ← trSort? C vs
      let d' ← trConst? C d
      let es' ← es.attach.mapM fun ⟨(k, v), _⟩ => do return (k, ← trConst? C v)
      return .mapConst ks vs' d' es'
  | c@(.dataConst n as s es) =>
    -- A value of a datatype the phase translates is written at the target's names. A value of
    -- one that holds a non-SMT string but is not translated (one with a field at which equality
    -- is not decided on the encodings) has no translation: what holds it is kept as it is, as
    -- the datatype is (`trDecl`).
    if !C.translates s then (if constHolds C c then none else some c) else do
      let as' ← as.mapM (trSort? C)
      let s' ← trSort? C s
      let es' ← es.attach.mapM fun ⟨e, _⟩ => trConst? C e
      return .dataConst (C.opName ⟨n, ()⟩).name as' s' es'
  | c => if constHolds C c then none else some c
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | (have := Array.sizeOf_lt_of_mem ‹_›; omega)
    | omega
    | (have := Array.sizeOf_lt_of_mem ‹_›; simp_all; omega)

/-- An operation of carrier `c` (its name in the factory after the prefix, `Length` in
    `CpStr.Length`) applied to the encoded arguments `args`, encoded. `none` when it has no exact
    translation, so that the application is read through an uninterpreted function. -/
def trOp? (P : String) (m : ExprSourceLoc) (c : Carrier) (op : String) (args : List Expr) :
    Except String (Option Expr) := do
  let a := app m
  match encOf c, op, args with
  | .smt, _, _ => return none
  -- Operations that are SMT-LIB's on both encodings.
  | _, "Concat", [x, y] => return some (a strConcatOp [x, y])
  | _, "Contains", [x, y] => return some (a strContainsOp [x, y])
  | _, "PrefixOf", [x, y] => return some (a strPrefixOfOp [x, y])
  | _, "SuffixOf", [x, y] => return some (a strSuffixOfOp [x, y])
  | _, "Replace", [x, y, z] => return some (a strReplaceOp [x, y, z])
  | _, "Lt", [x, y] => return some (a strLtOp [x, y])
  | _, "Le", [x, y] => return some (a strLeOp [x, y])
  -- The identity encoding: SMT-LIB's operations, `from_code` restricted to the carrier.
  | .range _, "Length", [x] => return some (a strLengthOp [x])
  | .range _, "Substr", [x, i, n] => return some (a strSubstrOp [x, i, n])
  | .range _, "At", [x, i] => return some (a strAtOp [x, i])
  | .range _, "IndexOf", [x, y, i] => return some (a strIndexOfOp [x, y, i])
  | .range _, "ToCode", [x] => return some (a strToCodeOp [x])
  | .range rc, "FromCode", [n] =>
    return some (.ite m (inBounds m n rc.bound) (a strFromCodeOp [n]) (← smtLit m []))
  | .range _, "ToInt", [x] => return some (a strToIntOp [x])
  | .range _, "FromInt", [n] => return some (a strFromIntOp [n])
  -- The pair encoding.
  | .pair _, "Length", [x] => return some (a intDivOp [a strLengthOp [x], intLit m 2])
  | .pair _, "Substr", [x, i, n] => return some (a strSubstrOp [x, twice m i, twice m n])
  | .pair _, "At", [x, i] => return some (a strSubstrOp [x, twice m i, intLit m 2])
  | .pair _, "IndexOf", [x, y, i] =>
    let r := a strIndexOfOp [x, y, twice m i]
    return some (.ite m (a intLtOp [r, intLit m 0]) (intLit m (-1)) (a intDivOp [r, intLit m 2]))
  | .pair pc, "ToCode", [x] =>
    let hi := a strToCodeOp [a strAtOp [x, intLit m 0]]
    let lo := a strToCodeOp [a strAtOp [x, intLit m 1]]
    let v := a intSubOp [a intAddOp [a intMulOp [hi, intLit m pc.base], lo], intLit m loStart]
    return some (.ite m (LExpr.eq m (a strLengthOp [x]) (intLit m 2)) v (intLit m (-1)))
  | .pair pc, "FromCode", [n] =>
    let hi := a strFromCodeOp [a intDivOp [n, intLit m pc.base]]
    let lo := a strFromCodeOp [a intAddOp [intLit m loStart, a intModOp [n, intLit m pc.base]]]
    return some (.ite m (inBounds m n pc.bound) (a strConcatOp [hi, lo]) (← smtLit m []))
  -- Validity predicates that test each element on its own.
  | .range rc, p, [x] =>
    match predRanges? p with
    | some rs => return some (← inRx m x (rc.tr (.star (Rx.ofRanges rs))))
    | none =>
      -- The two conversions that are exact on the identity encodings. Off the precondition of
      -- `CastU8` the source evaluator declines and the source value is any byte string: it is
      -- read through `StringsToSmt.CastU8Off`, kept in the bytes' range.
      match c, p with
      | .bytes, "WidenU16" => return some x
      | .units, "CastU8" =>
        let o := app m (.op m ⟨castU8OffName P, ()⟩ (some (LMonoTy.arrow .string .string))) [x]
        return some (.ite m (← inRx m x (.star RangeCarrier.bytes.anyElem)) x
          (.ite m (← inRx m o (.star RangeCarrier.bytes.anyElem)) o (← smtLit m [])))
      | _, _ => return none
  | .pair pc, p, [x] =>
    match predRanges? p with
    | some rs => return some (← inRx m x (pc.tr (.star (Rx.ofRanges rs))))
    | none => return none
  | _, _, _ => return none

/-- A closed term built from literals by factory operations that have a concrete evaluator,
    evaluated by those evaluators, as symbolic evaluation would fold it. `none` when the term is
    not such a term or an evaluator declines (outside its precondition). -/
def foldLit? (e : Expression.Expr) : Option LConst := foldCall? e []
where
  /-- Fold `e` applied to arguments already folded to `cs`, walking the application spine of a
      call by structural recursion: `e` is a literal when `cs` is empty, and an operator with a
      concrete evaluator at the head of the spine otherwise. -/
  foldCall? : Expression.Expr → List LConst → Option LConst
    | .const _ c, [] => some c
    | .app _ f a, cs => do foldCall? f ((← foldCall? a []) :: cs)
    | .op m o ty, cs@(_ :: _) => do
      let f ← Core.Factory[o.name]?
      let ev ← f.concreteEval
      match ev m ty (cs.map (LExpr.const m)) with
      | some (.const _ c) => some c
      | _ => none
    | _, _ => none

/-- The number of arguments an operator of type `ty` takes. -/
def arity : LMonoTy → Nat
  | .tcons "arrow" [_, r] => arity r + 1
  | _ => 0

/-! ## Equality

The encoding fixes a value of a type holding a non-SMT string on the image of the encoding
only: a function from `cpString` is encoded by a function from SMT-LIB strings, whose values
outside the pairs nothing determines. Two source functions that agree on every `cpString` may
so have unequal encodings, and an equality between them, translated as an equality between
the encodings, may be false where the source one is true. Equality is translated only at the
types where it is decided on the encodings (`eqSafe`); elsewhere it has no exact translation. -/

/-- Whether equality is decided on the encodings at `t` without looking inside type arguments:
    `t` holds no non-SMT string, is a string type, or is a datatype the phase translates
    (`DtCtx.eqDts`) applied to types holding none. An instance of a datatype of `DtCtx.insts` is
    `eqSafe` when its arguments are such types (`DtCtx.eqTy`); one nested in another
    (`Opt (Opt cpString)`) is not, so equality there is read through an uninterpreted function. -/
@[expose] def DtCtx.leafSafe (C : DtCtx) (t : LMonoTy) : Bool :=
  !C.holds t || (carrierOfTy? t).isSome || match t with
    | .tcons n args => C.eqDts.contains n && !args.any C.holds
    | _ => false

/-- Whether `t` is a datatype the phase translates (`DtCtx.eqDts`) applied to types holding no
    non-SMT string, at which equality is decided on the encodings (`eqSafe`). -/
@[expose] def DtCtx.eqTy (C : DtCtx) (t : LMonoTy) : Bool :=
  C.active && match t with
    | .tcons n args =>
      (C.eqDts.contains n && !args.any C.holds) || (C.insts.contains n && args.all C.leafSafe)
    | _ => false

/-- The types at which equality of encodings is equality of values: the string types, the types
    with no non-SMT string, and functions, maps and sequences built from them, a function or a map
    from a type with no non-SMT string only. Such a function or map is fixed by its values at
    every argument, and its encoding by theirs; a function from a non-SMT string is not (the
    encoding fixes it on the image only). A datatype of `C.dt.eqDts`, applied to types holding no
    non-SMT string, is `eqSafe` too: its fields are, and a value is fixed by its constructor and
    its fields, its encoding by theirs. Any other type constructor applied to a type holding a
    non-SMT string (an instance `Opt cpString`, whose fields may hold its argument under a
    function) is not `eqSafe`. -/
def eqSafe (C : DtCtx) : LMonoTy → Bool
  | .tcons "arrow" [a, b] => !C.holds a && eqSafe C b
  | .tcons "Map" [k, v] => !C.holds k && eqSafe C v
  | .tcons "Sequence" [a] => eqSafe C a
  | t => if C.active then !C.holds t || (carrierOfTy? t).isSome || C.eqTy t
    else !C.holds t || (carrierOfTy? t).isSome

/-- The name a translated datatype, constructor or tester `n` is declared under in the target,
    under the root `P` (`genRoot`): `StringsToSmt.Dt.<n>`, so that it is no name of the program. -/
def dtName (P n : String) : String := P ++ ".Dt." ++ n

/-- The name of the membership predicate of the translated datatype `n` (`DtCtx.preds`), under
    the root `P` (`genRoot`): `StringsToSmt.In.<n>`. -/
def predName (P n : String) : String := P ++ ".In." ++ n

/-- The block `block` with its datatypes, constructors and testers named for the target
    (`dtName`); the selectors and eliminators it generates follow from those names. -/
def renameBlock (P : String) (block : List (LDatatype Unit)) : List (LDatatype Unit) :=
  block.map fun d =>
    { d with
      name := dtName P d.name
      constrs := d.constrs.map fun c =>
        { c with name := ⟨dtName P c.name.name, ()⟩, testerName := dtName P c.testerName }
      constrs_ne := by simp [d.constrs_ne] }

/-- The datatypes of `C.dts` at which equality is decided on the encodings: the greatest set `S`
    of them such that every field of every constructor of a datatype of `S` is `eqSafe` when the
    datatypes of `S` count as `eqSafe` (`DtCtx.eqDts`). It starts from `C.dts` and drops, round by
    round, each datatype with a field that is not; each round drops one or stops, so at most
    `ds.length + 1` rounds run, each over every field of every datatype: quadratic in the number
    of datatypes at worst, for a chain in which each round drops one. A datatype dropped (a field `cpString -> int`, or one of a datatype
    dropped) is not translated (`trDecl`). -/
def eqDatatypes (C : DtCtx) (ds : List (LDatatype Unit)) : Std.HashSet String :=
  go (ds.length + 1) C.dts
where
  go : Nat → Std.HashSet String → Std.HashSet String
  | 0, s => s
  | n + 1, s =>
    let ok (d : LDatatype Unit) := d.constrs.all fun c =>
      c.args.all fun (_, t) => eqSafe { C with eqDts := s } t
    let s' := ds.foldl (fun s' d => if s.contains d.name && ok d then s'.insert d.name else s') {}
    if s'.size == s.size then s else go n s'

/-- Whether one of the type variables `ps` occurs in `t`. -/
def mentionsAny (ps : List String) (t : LMonoTy) : Bool := ps.any t.freeVars.contains

mutual
/-- Whether the type parameters `ps` occur in the field type `t` only where an instance at
    types holding a non-SMT string is translated exactly: as the type itself, as a sequence's
    elements, a map's values or a function's result, or as an argument of a datatype of `S`; not
    in a function's argument, a map's keys or a set's elements. -/
def paramsCovariant (ps : List String) (S : Std.HashSet String) : LMonoTy → Bool
  | .tcons "arrow" [a, b] => !mentionsAny ps a && paramsCovariant ps S b
  | .tcons "Map" [k, v] => !mentionsAny ps k && paramsCovariant ps S v
  | .tcons "Sequence" [a] => paramsCovariant ps S a
  | t@(.tcons n args) => !mentionsAny ps t || (S.contains n && paramsCovariantAll ps S args)
  | _ => true
/-- `paramsCovariant` of each type. -/
def paramsCovariantAll (ps : List String) (S : Std.HashSet String) : List LMonoTy → Bool
  | [] => true
  | t :: ts => paramsCovariant ps S t && paramsCovariantAll ps S ts
end

/-- The datatypes with type parameters whose instances at types holding a non-SMT string the
    phase translates (`DtCtx.insts`): those holding no non-SMT string themselves (not in `dts`)
    whose parameters occur in their fields only where the instance is translated exactly
    (`paramsCovariant`), counting the set's own datatypes: the greatest such set, from every
    datatype with type parameters, each round dropping one or stopping. Such an instance's value
    is its constructor applied to its fields, the encoding of each a function of the encoding of
    the arguments, one to one, so `Opt cpString` is written `Opt string`. Each round checks every
    field of every datatype: quadratic in the number of datatypes at worst. -/
def instDatatypes (dts : Std.HashSet String) (ds : List (LDatatype Unit)) : Std.HashSet String :=
  go (ds.length + 1)
    (ds.foldl (fun s d => if !d.typeArgs.isEmpty && !dts.contains d.name then s.insert d.name
      else s) {})
where
  go : Nat → Std.HashSet String → Std.HashSet String
  | 0, s => s
  | n + 1, s =>
    let ok (d : LDatatype Unit) := d.constrs.all fun c =>
      c.args.all fun (_, t) => paramsCovariant d.typeArgs s t
    let s' := ds.foldl (fun s' d => if s.contains d.name && ok d then s'.insert d.name else s') {}
    if s'.size == s.size then s else go n s'

/-- The translated datatypes that get a membership predicate (`DtCtx.preds`): those with no type
    parameters each field of which is a string type, a type holding no non-SMT string, or a
    datatype of the set (the greatest such set, from the monomorphic datatypes of `C.eqDts`). The
    predicate is then exact: it holds of a target value exactly when the value encodes a source
    value. A datatype with another field holding a non-SMT string (a `Sequence cpString`, an
    instance `Opt cpString`) gets none, and neither does one with a field of such a datatype. -/
def predDatatypes (C : DtCtx) (ds : List (LDatatype Unit)) : Std.HashSet String :=
  go (ds.length + 1)
    (ds.foldl (fun s d => if d.typeArgs.isEmpty && C.eqDts.contains d.name then s.insert d.name
      else s) {})
where
  go : Nat → Std.HashSet String → Std.HashSet String
  | 0, s => s
  | n + 1, s =>
    let fieldOk (t : LMonoTy) : Bool :=
      (carrierOfTy? t).isSome || !C.holds t || match t with
        | .tcons d [] => s.contains d
        | _ => false
    let ok (d : LDatatype Unit) := d.constrs.all fun c => c.args.all fun (_, t) => fieldOk t
    let s' := ds.foldl (fun s' d => if s.contains d.name && ok d then s'.insert d.name else s') {}
    if s'.size == s.size then s else go n s'

/-- The key of the type name `n` in a set of names an obligation may read (`reachedNames`): type
    names are kept apart from the names of functions and other declarations, so that a function
    named like a type the translation writes (`string`, `int`, `regex`) is not read on that
    account. -/
def tyKey (n : String) : String := "\x00type " ++ n

/-- The context of a program whose datatypes are `ds`, under the root `root`: the datatypes that
    hold a non-SMT string (`Core.datatypesHolding`), and those of them the phase translates
    (`eqDatatypes`). -/
def Ctx.ofDatatypes (root : String) (blocks : List (List (LDatatype Unit)))
    (noInsts : List String := []) (reached : Option (Std.HashSet String) := none) : Ctx :=
  let ds := blocks.flatten
  let dts := Core.datatypesHolding LMonoTy.isNonSmtString ds
  let insts := (instDatatypes dts ds).filter fun n => !noInsts.contains n
  let D : DtCtx := { active := !dts.isEmpty || !insts.isEmpty, dts, insts }
  -- A block with a member that holds a non-SMT string and is not translated is kept as it is
  -- whole (`trDecl`), so none of its members is translated either; and a datatype such a kept
  -- one names in a field is not translated either, as the kept one reads it at its source name.
  -- That may drop others, to a fixpoint (at most one round per datatype).
  let fieldNames (d : LDatatype Unit) : List String :=
    d.constrs.flatMap fun c => c.args.flatMap fun (_, t) => (Lambda.getTypeConsArities t).map (·.1)
  let rec untranslatable : Nat → Std.HashSet String → Std.HashSet String
    | 0, e => e
    | k + 1, e =>
      let keptBlocks := blocks.filter fun block =>
        block.any fun d => D.dts.contains d.name && !e.contains d.name
      let kept := keptBlocks.flatten
      -- Only a kept block an obligation may read keeps the datatypes its members name
      -- untranslated; an unread one is dropped from the output (`pruneDecls`). A block is read,
      -- emitted and dropped whole, so one read member counts for all of them.
      let read := (keptBlocks.filter fun block =>
        reached.all fun r => block.any (r.contains <| tyKey ·.name)).flatten.flatMap fieldNames
      let bad := kept.map (·.name) ++ (ds.filter fun d => read.contains d.name).map (·.name)
      if bad.all (!e.contains ·) then e
      else untranslatable k (eqDatatypes.go D ds (ds.length + 1)
        (bad.foldl (fun e n => e.erase n) e))
  let D := { D with eqDts := untranslatable (ds.length + 1) (eqDatatypes D ds) }
  -- The datatypes the phase translates are declared again under new names, in place of the
  -- source ones; the other members of their blocks hold no non-SMT string, refer to none that
  -- does, and keep their names (`trDecl`).
  let D := blocks.foldl (init := D) fun D block =>
    let tr := block.filter fun d => D.eqDts.contains d.name
    if !tr.isEmpty then
      let block' := renameBlock root tr
      let ops := (MutualDatatype.generatedFuncNames tr).zip
        (MutualDatatype.generatedFuncNames block')
      { D with
        tyRen := (tr.zip block').foldl (fun m (d, d') => m.insert d.name d'.name) D.tyRen
        opRen := ops.foldl (fun m (o, o') => m.insert o o') D.opRen }
    else D
  let D := { D with preds := (predDatatypes D ds).fold (fun m n => m.insert n (predName root n)) {} }
  { root, dt := D }

/-- The type of an expression, read off its annotations, in a context of the types of the bound
    variables (innermost first). `none` when the annotations do not determine it. -/
def annotTy? (Δ : List LMonoTy) : Expr → Option LMonoTy
  | .const _ c => some c.ty
  | .op _ _ ty => ty
  | .read _ _ ty => ty
  | .bvar _ i => Δ[i]?
  | .abs _ _ (some t) b => (annotTy? (t :: Δ) b).map (LMonoTy.arrow t)
  | .abs _ _ none _ => none
  | .quant .. => some .bool
  | .app _ f _ =>
    match annotTy? Δ f with
    | some (.tcons "arrow" [_, b]) => some b
    | _ => none
  | .ite _ _ t _ => annotTy? Δ t
  | .eq .. => some .bool

/-- Whether an equality between `e1` and `e2`, in the context `Δ?` of the bound variables'
    types, is decided on the encodings: the type of its operands, read off the annotations of
    either (`annotTy?`), is `eqSafe`. `false` when the type is not determined, or when a binder
    in scope is not annotated (`Δ? = none`). -/
def eqDecided (C : DtCtx) (Δ? : Option (List LMonoTy)) (e1 e2 : Expr) : Bool :=
  match Δ? with
  | none => false
  | some Δ =>
    match annotTy? Δ e1 <|> annotTy? Δ e2 with
    | some t => eqSafe C t
    | none => false

/-- The key and value types of an equality between `e1` and `e2` (`eqDecided`'s reading of their
    type) at a map keyed by a constrained type holding a non-SMT string (`DtCtx.keyOk`) to an
    `eqSafe` type: the source maps are equal exactly when their encodings agree at every encoded
    key, so the equality is written as that. A pass is valid though a target map has entries at
    keys off the image: extend each source map with one fixed default there, and the translated
    formula means the source one in that target model. A solver model may make two maps differ
    only off the image, so a value holding such a map has no membership predicate, and its
    counterexamples are not reported. -/
@[expose] def mapKeyEqTy? (C : DtCtx) (Δ? : Option (List LMonoTy)) (e1 e2 : Expr) :
    Option (LMonoTy × LMonoTy) :=
  if C.active then
    match Δ? with
    | none => none
    | some Δ =>
      match annotTy? Δ e1 <|> annotTy? Δ e2 with
      | some (.tcons "Map" [k, v]) => if C.holds k && C.keyOk k && eqSafe C v then some (k, v)
        else none
      | _ => none
  else none

/-- Whether the operator `name`, at the annotation `ty`, compares values at a type where
    equality is not decided on the encodings: `Sequence.contains` on a sequence whose elements
    are not `eqSafe` (or whose type is not given). Likewise `Map.split` and `Map.sepConj` on a
    heap type that is not `eqSafe`, keys and values (or that is not given): both compare each
    cell with the default at the value type, and a target heap has cells at keys that encode no
    source key: a map keyed by a non-SMT string is not `eqSafe` (`Map cpString int`, even where
    `trTy` translates it, `DtCtx.keyOk`), so this case reads such a heap through an uninterpreted
    function. The type is the operator's own annotation, so an operator applied to fewer
    arguments, or passed as a value, is read the same way. The other operators of the factory that
    compare values compare map keys or set elements: a set of values holding a non-SMT string is
    refused (`trTy`), and map keys are compared at their encodings only where the key type has a
    membership predicate or range constraint (`mapKeyEqTy?`). Also `Map.sepImp` at a type holding a non-SMT string: it
    quantifies over every heap that splits off from its heap, and the translated one ranges over
    maps whose cells are not encodings, where the translated predicates say nothing, so the
    translation is not equivalent to the source. At an `eqSafe` heap type, `Map.split` and
    `Map.sepConj` are translated: a split of an encoded heap has cells that are cells of the heap
    or the encoded default, so encodings. -/
def cmpUnsafe (C : DtCtx) (name : String) (ty : Option LMonoTy) : Bool :=
  -- A copy `monomorphizeFunctions` made of an operation is read as the operation.
  let base := Core.NameMangling.demangledBaseNameAnyPrefix name
  (base == "Sequence.contains" &&
    !(match ty with
      | some (.tcons "arrow" [.tcons "Sequence" [a], _]) => eqSafe C a
      | _ => false)) ||
  ((base == "Map.split" || base == "Map.sepConj") &&
    !(match ty with
      | some (.tcons "arrow" [h@(.tcons "Map" _), _]) => eqSafe C h
      | _ => false)) ||
  (base == "Map.sepImp" && ty.all C.holds)

/-! ## Partial sequence operations at carrier sites

Guarded by their range condition, and read out of range through a fallback the phase declares
(the module documentation, "Partial sequence operations"). -/

/-- The range condition of a partial `Sequence` operation: an index (`select`, `update`) or a
    count (`take`, `drop`). -/
inductive SeqBound where
  /-- `0 <= i < length(s)`. -/
  | index
  /-- `0 <= n <= length(s)`. -/
  | count
  deriving DecidableEq, Repr

/-- The range condition of the `Sequence` operation `base` (a factory name, `Sequence.select`),
    if its axioms fix it in range only. -/
def seqBound? : String → Option SeqBound
  | "Sequence.select" | "Sequence.select!" | "Sequence.update" | "Sequence.update!" => some .index
  | "Sequence.take" | "Sequence.take!" | "Sequence.drop" | "Sequence.drop!" => some .count
  | _ => none

/-- The element type of the sequence an operator of type `ty` takes first. -/
def seqElemTy? : LMonoTy → Option LMonoTy
  | .tcons "arrow" [.tcons "Sequence" [a], _] => some a
  | _ => none

/-- The partial `Sequence` operation the operator `name` at the annotation `ty` is at a carrier
    site, with its factory name (`name` without the mangling of `monomorphizeFunctions`, under
    any prefix it can choose: `demangledBaseNameAnyPrefix`), its range condition and the element
    type: the element type holds a non-SMT string. -/
def seqSite? (C : DtCtx) (name : String) (ty : Option LMonoTy) : Option (String × SeqBound × LMonoTy) :=
  let base := Core.NameMangling.demangledBaseNameAnyPrefix name
  match seqBound? base, ty.bind seqElemTy? with
  | some b, some a => if C.holds a then some (base, b, a) else none
  | _, _ => none

/-- The prefix of the names of the functions the phase reads partial `Sequence` operations through
    out of range, under the root `P` (`genRoot`): `StringsToSmt.SeqOff.` when the program has no
    name with the root. -/
def seqOffPrefix (P : String) : String := P ++ ".SeqOff."

/-- A type, written as a name: its mangling by `monomorphizeFunctions`
    (`Core.NameMangling.mangleTyArgs`), `cpString` for `cpString` and `Map#2#int#u8String` for
    `Map int u8String`. Injective (`tyTag_inj`), so that two source sorts get two names. -/
def tyTag (a : LMonoTy) : String := Core.NameMangling.mangleTyArgs [a]

/-- The name of the function the phase reads the partial `Sequence` operator `name` on sequences
    of `a` through out of range: the prefix, the length of `name`, then `name` and `a`'s tag, each
    after `#` (`StringsToSmt.SeqOff.15#Sequence.select#cpString`). The length makes it read back
    in one way whatever `name` holds (`seqOffName_inj`). It is keyed by the operator's own name,
    the name of a copy `monomorphizeFunctions` made included
    (`StringsToSmt.SeqOff.32#$__mono#Sequence.select#cpString#cpString`), not by its factory
    name: the source reads each operator out of range freely, so the built-in and a copy get two
    fallbacks. -/
def seqOffName (P name : String) (a : LMonoTy) : String :=
  seqOffPrefix P ++ toString name.length ++ "#" ++ name ++ "#" ++ tyTag a

/-- The prefix of the names of the guards of the partial `Sequence` operations (`seqGuardName`).
    It extends `seqOffPrefix`, and a guard's name is never a fallback's: after `seqOffPrefix` a
    fallback's name has a digit, a guard's an `i`. -/
def seqGuardPrefix (P : String) : String := seqOffPrefix P ++ "in."

/-- The name of the guard of the partial `Sequence` operator `name` on sequences of `a`: the
    function a site of the operator is written as (`seqGuarded`), whose body tests the range
    condition and reads the fallback `seqOffName name a` out of range (`seqGuardFuncs`). Named as
    the fallback is, under `seqGuardPrefix` (`StringsToSmt.SeqOff.in.15#Sequence.select#cpString`),
    so that it reads back in one way (`seqGuardName_inj`). -/
def seqGuardName (P name : String) (a : LMonoTy) : String :=
  seqGuardPrefix P ++ toString name.length ++ "#" ++ name ++ "#" ++ tyTag a

/-- The name of the `Sequence.length` the range guard of the operator `name` on sequences of `a`
    (a source type) reads: when `name` is the name of a copy `monomorphizeFunctions` made, the
    copy of `Sequence.length` at the same source instance, under its prefix
    (`$__mono#Sequence.select#cpString` gives `$__mono#Sequence.length#cpString`, built by
    `copyName`), so that a guard reads the length the source's axioms of `name` read; the copy is
    added to the factory, at the translated signature, when missing (`stringsToSmtFactory`).
    Otherwise `name` is Core's polymorphic operator itself, and the guard reads Core's
    polymorphic `Sequence.length`, which the factory keeps: a copy of `Sequence.length` at the
    translated element type is the length of another source instance, whose values may differ. -/
def seqLengthName (name : String) (a : LMonoTy) : String :=
  match (Core.NameMangling.copyPrefixOf? name).filter
      fun pfx => (Core.NameMangling.demangleFuncName pfx name).isSome with
  | some pfx => Core.NameMangling.copyName pfx "Sequence.length" [a]
  | none => "Sequence.length"

/-- `inRange(s, i)` of the partial `Sequence` operation `name` on sequences of `a`, written on
    sequences of `a'` (the translation of `a`): `0 <= i && i < length(s)` for an index,
    `0 <= i && i <= length(s)` for a count, `length` named by `seqLengthName`. -/
def seqInRange (m : ExprSourceLoc) (name : String) (b : SeqBound) (a a' : LMonoTy) (s i : Expr) :
    Expr :=
  let len := app m (.op m ⟨seqLengthName name a, ()⟩
    (some (LMonoTy.arrow (.tcons "Sequence" [a']) .int))) [s]
  let upper := match b with
    | .index => intLtOp
    | .count => intLeOp
  app m boolAndOp [app m intLeOp [intLit m 0, i], app m upper [i, len]]

/-- A partial `Sequence` operation at a carrier site, applied to its translated arguments
    `args'` (the sequence first, then the index or count): the guard of `o` on sequences of `a`
    (`seqGuardName`, keyed by `o`'s own name) applied to `args'`, at the translated annotation
    `ty'`. Each argument is written once; the range condition and the two branches are in the
    guard's body (`seqGuardFunc`). -/
def seqGuarded (P : String) (m mo : ExprSourceLoc) (o : CoreIdent) (a : LMonoTy) (ty' : LMonoTy)
    (args' : List Expr) : Except String Expr := do
  match args' with
  | _ :: _ :: _ => return LExpr.mkApp m (.op mo ⟨seqGuardName P o.name a, ()⟩ (some ty')) args'
  | _ => .error s!"stringsToSmt: the operator {o.name} is applied to {args'.length} arguments"

/-- The parameter names of a fallback or a guard of a partial `Sequence` operation with `k`
    inputs: `s`, then `i` (the index, or the count of `take` and `drop`), then `x` for `update`. -/
def seqParamNames (k : Nat) : List String :=
  (["s", "i", "x"] ++ (List.range k).map (s!"x{·}")).take k

/-- The guard of the partial `Sequence` operation `o`, annotated `ty`, on sequences of `a`, with
    range condition `b` (`seqSite?`): the function `seqGuardName o.name a`, of the translated
    annotation, whose body is `if inRange(s, i) then op'(s, i, …) else d(s, i, …)`, with `op'` the
    operator itself, retyped, and `d` the fallback (`seqOffName`). `none` when the
    operator takes fewer than two arguments. -/
def seqGuardFunc (C : Ctx) (o : CoreIdent) (b : SeqBound) (a ty : LMonoTy) :
    Except String (Option Function) := do
  let ty' ← trTy C.dt ty
  let a' ← trTy C.dt a
  let tys := ty'.destructArrow
  let ins := tys.dropLast
  let m := ExprSourceLoc.synthesized "stringsToSmt"
  let params := (seqParamNames ins.length).zip ins
  let vars : List Expr := params.map fun (n, t) => .read m ⟨n, ()⟩ (some t)
  match vars with
  | s :: i :: _ =>
    let op' : Expr := .op m o (some ty')
    let d : Expr := .op m ⟨seqOffName C.root o.name a, ()⟩ (some ty')
    let body : Expr := .ite m (seqInRange m o.name b a a' s i) (LExpr.mkApp m op' vars)
      (LExpr.mkApp m d vars)
    return some { name := ⟨seqGuardName C.root o.name a, ()⟩,
                  inputs := params.map fun (n, t) => (⟨n, ()⟩, t),
                  output := tys.getLastD ty', body := some body }
  | _ => return none

/-! ## Expressions -/

/-- The name of the placeholder `trExprIn` writes a term with no exact translation under, under
    the root `P` (`genRoot`): `StringsToSmt.Abs`. The phase replaces every placeholder before it
    returns (`absResolve`), so no output holds it. -/
def absMark (P : String) : String := P ++ ".Abs"

/-- The name of the `k`-th uninterpreted function the phase declares for the terms with no exact
    translation, under the root `P`: `StringsToSmt.Abs.<k>`. Injective in `k` (`absName_inj`). -/
def absName (P : String) (k : Nat) : String := P ++ ".Abs." ++ toString k

/-- Whether the atoms `a` and `b` (variables, `absAtoms`) are one: bound variables of one index,
    or free variables of one name and annotation. -/
def sameAtom : Expr → Expr → Bool
  | .bvar _ i, .bvar _ j => i == j
  | .read _ x tx, .read _ y ty => x == y && tx == ty
  | _, _ => false

/-- The variables a term is read through: its free variables and its loose bound variables (a
    bound variable by its index outside the term), each once, in order of first occurrence. -/
def absAtoms (e : Expr) : List Expr :=
  (go 0 e).foldl (fun acc a => if acc.any (sameAtom a) then acc else acc ++ [a]) []
where
  /-- The variables of `e` under `d` binders, with duplicates. -/
  go (d : Nat) : Expr → List Expr
    | .bvar m i => if i < d then [] else [.bvar m (i - d)]
    | .read m x ty => [.read m x ty]
    | .abs _ _ _ b => go (d + 1) b
    | .quant _ _ _ _ tr b => go (d + 1) tr ++ go (d + 1) b
    | .app _ f a | .eq _ f a => go d f ++ go d a
    | .ite _ c t f => go d c ++ go d t ++ go d f
    | .const .. | .op .. => []

/-- `e`, of source type `ty`, with no exact translation, in the context `Δ?` of the bound
    variables' types: an application of an uninterpreted function to the translated variables
    of `e` (`absAtoms`), of the signature their translated types `→` the translated `ty`. It is
    written under the placeholder `absMark C.root`, applied to `e` itself and then to the variables;
    `absResolve` names the function after `e` and the signature. Refused when a variable of `e`
    carries no type, or is bound under an unannotated binder. When the type of `e` or of a
    variable of `e` holds a function type, at any depth (`LMonoTy.containsArrow`: a
    `Sequence (cpString -> bool)` too), the function would not be first-order, which the solvers do not decide: `e` is
    kept as it is, its strings of other carriers with it, so the SMT encoder refuses each
    obligation holding it, and refused if it holds none. -/
def abstractAt (C : Ctx) (Δ? : Option (List LMonoTy)) (m : ExprSourceLoc) (ty : LMonoTy)
    (e : Expr) : Except String Expr := do
  let tgt ← trTy C.dt ty
  let args ← (absAtoms e).mapM fun
    | .bvar m' i =>
      match Δ?.bind (·[i]?) with
      | some t => do pure ((.bvar m' i : Expr), ← trTy C.dt t)
      | none => throw "stringsToSmt: a term with no exact translation reads a bound variable of \
          no known type"
    | .read m' x (some t) => do
      let t' ← trTy C.dt t
      pure (.read m' x (some t'), t')
    | _ => throw "stringsToSmt: a term with no exact translation reads a variable of no type"
  if (tgt :: args.map (·.2)).any LMonoTy.containsArrow then
    if exprHasNonSmtStr e then return e
    throw "stringsToSmt: a term with no exact translation has a value or a variable of function \
      type"
  let sig := args.foldr (fun (_, t) acc => LMonoTy.arrow t acc) tgt
  return LExpr.mkApp m (.op m ⟨absMark C.root, ()⟩ (some (.arrow ty sig))) (e :: args.map (·.1))

/-- The context of the bound variables' types under one more binder, of annotation `ty`:
    `none` from an unannotated binder on. -/
def pushCtx (Δ? : Option (List LMonoTy)) (ty : Option LMonoTy) : Option (List LMonoTy) :=
  match Δ?, ty with
  | some Δ, some t => some (t :: Δ)
  | _, _ => none

mutual
/-- The trigger of a quantifier, given the source trigger `tr` and its translation `tr'`: `tr'`
    when the translation applies only operators `tr` already applies, so that each term keeps its
    shape and stays a usable pattern, and no trigger (`LExpr.noTrigger`) otherwise. A term the
    translation rewrites through an encoding (`cpstr.len(s)` becomes arithmetic over `str.len`),
    a site of a partial `Sequence` operation (its guard, an operator the source trigger does not
    apply), a conditional, or an application of a function the phase declares for a term with no
    exact translation (`abstractAt`) is not a pattern of the source. Triggers denote
    nothing, so dropping one costs completeness only. -/
def triggerOf (m : ExprSourceLoc) (tr : Expr) (tr' : Except String Expr) : Expr :=
  match tr' with
  | .ok t =>
    let srcOps := (LExpr.getOps tr).map (·.name)
    if (LExpr.getOps t).all (fun o => srcOps.contains o.name) && !hasIte t then t
    else LExpr.noTrigger m
  | .error _ => LExpr.noTrigger m
where
  /-- Whether `e` holds an `ite`. -/
  hasIte : Expr → Bool
  | .ite .. => true
  | .abs _ _ _ b => hasIte b
  | .quant _ _ _ _ t b => hasIte t || hasIte b
  | .app _ f a => hasIte f || hasIte a
  | .eq _ a b => hasIte a || hasIte b
  | _ => false

/-- An expression with every non-SMT string written as an SMT-LIB string, in a context `Δ?` of
    the types of the bound variables in scope (innermost first; `none` under an unannotated
    binder), which the equalities are typed in. -/
def trExprIn (C : Ctx) (Δ? : Option (List LMonoTy)) (e : Expression.Expr) :
    Except String Expression.Expr :=
  match e with
  | .const m c =>
    match trConst? C.dt c with
    | some c' => .ok (.const m c')
    | none => abstractAt C Δ? m c.ty e
  | .op m o ty =>
    if isNonSmtStrOpName o.name then
      -- An operation of a carrier, not applied: no exact translation.
      match ty with
      | some t => abstractAt C Δ? m t e
      | none => .error s!"stringsToSmt: the operator {o.name} carries no type"
    else if cmpUnsafe C.dt o.name ty then
      -- A comparison at a type where equality is not decided on the encodings.
      match ty with
      | some t => abstractAt C Δ? m t e
      | none => .error s!"stringsToSmt: the operator {o.name} carries no type"
    else if (seqSite? C.dt o.name ty).isSome then
      -- A partial `Sequence` operation at a carrier site, not applied: no guarded translation.
      match ty with
      | some t => abstractAt C Δ? m t e
      | none => .error s!"stringsToSmt: the operator {o.name} carries no type"
    else do return .op m (C.dt.opName o) (← trTyOpt C.dt ty)
  | .bvar m i => .ok (.bvar m i)
  | .read m n ty => do return .read m n (← trTyOpt C.dt ty)
  | .abs m n ty body => do
    let body' ← trExprIn C (pushCtx Δ? ty) body
    return .abs m n (← trTyOpt C.dt ty) body'
  | .quant m k n ty tr body => do
    let tr' := triggerOf m tr (trExprIn C (pushCtx Δ? ty) tr)
    let body' ← trExprIn C (pushCtx Δ? ty) body
    let ty' ← trTyOpt C.dt ty
    match ty with
    | some t =>
      match carrierOfTy? t with
      | some c =>
        match ← constraint? m c (.bvar m 0) with
        | some cst =>
          let body'' := match k with
            | .all => app m boolImpliesOp [cst, body']
            | .exist => app m boolAndOp [cst, body']
          return .quant m k n ty' tr' body''
        | none => return .quant m k n ty' tr' body'
      | none =>
        if C.dt.holds t then
          match C.dt.pred? t with
          | some _ =>
            -- A translated datatype with a membership predicate: guarded by it, as a string
            -- type is by its range constraint.
            match ← tyConstraint? m C.dt t (.bvar m 0) with
            | some cst =>
              let body'' := match k with
                | .all => app m boolImpliesOp [cst, body']
                | .exist => app m boolAndOp [cst, body']
              return .quant m k n ty' tr' body''
            | none => abstractAt C Δ? m .bool e
          | none =>
            -- A quantifier over a type holding a non-SMT string inside, with no membership
            -- predicate.
            abstractAt C Δ? m .bool e
        else return .quant m k n ty' tr' body'
    | none => .error "stringsToSmt: a quantifier carries no type"
  | .app m f a => do
    let a' ← trExprIn C Δ? a
    trAppIn C Δ? m f [(a, a')]
  | .ite m c t f => do return .ite m (← trExprIn C Δ? c) (← trExprIn C Δ? t) (← trExprIn C Δ? f)
  | .eq m e1 e2 => do
    let e1' ← trExprIn C Δ? e1
    let e2' ← trExprIn C Δ? e2
    -- An equality at a type where it is not decided on the encodings has no exact translation.
    if eqDecided C.dt Δ? e1 e2 then return .eq m e1' e2'
    else match mapKeyEqTy? C.dt Δ? e1 e2 with
      | some (k, v) =>
        -- Maps keyed by a constrained type: equal on the encodings of the keys.
        let τ := LMonoTy.tcons "Map" [k, v]
        let k' ← trTy C.dt k
        let τ' ← trTy C.dt τ
        let v' ← trTy C.dt v
        let selOp : Expr := .op m (C.dt.opName ⟨Core.NameMangling.copyName C.dt.copyPfx "select"
          [k, v], ()⟩) (some (.arrow τ' (.arrow k' v')))
        let key : Expr := .bvar m 0
        let sel (x : Expr) := app m selOp [LExpr.liftBVars 1 x, key]
        match ← tyConstraint? m C.dt k key with
        | some ck =>
          return LExpr.all m "key" (some k')
            (app m boolImpliesOp [ck, .eq m (sel e1') (sel e2')])
        | none => abstractAt C Δ? m .bool e
      | none => abstractAt C Δ? m .bool e
termination_by (sizeOf e, 0)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; omega)

/-- The application of `f` to the arguments `args` (each the source and its translation),
    translated: an operation of a non-SMT carrier by its rule (`trOp?`), a conversion or a
    predicate of a literal by evaluation (`evalLit?`), anything else argument by argument. -/
def trAppIn (C : Ctx) (Δ? : Option (List LMonoTy)) (m : ExprSourceLoc) (f : Expression.Expr)
    (args : List (Expression.Expr × Expression.Expr)) : Except String Expression.Expr :=
  match _hf : f with
  | .app m' g b => do
    let b' ← trExprIn C Δ? b
    trAppIn C Δ? m' g ((b, b') :: args)
  | .op mo o ty =>
    if isNonSmtStrOpName o.name then
      let src := LExpr.mkApp m (.op mo o ty) (args.map (·.1))
      match ty with
      | none => .error s!"stringsToSmt: the operator {o.name} carries no type"
      | some t =>
        let resTy := LMonoTy.arrowResult args.length t
        if args.length != arity t then abstractAt C Δ? m resTy src
        else
          let lit? : Option LConst := match foldLit? src with
            | some c => some c
            | none =>
              match args with
              | [(a, _)] => (foldLit? a).bind (evalLit? o.name)
              | _ => none
          match lit? with
          | some c' =>
            match trConst? C.dt c' with
            | some c'' => .ok (.const m c'')
            | none => abstractAt C Δ? m resTy src
          | none =>
            match o.name.splitOn "." with
            | [pfx, op] =>
              match carrierOfPrefix? pfx with
              | some c => do
                match ← trOp? C.root m c op (args.map (·.2)) with
                | some e' => return e'
                | none => abstractAt C Δ? m resTy src
              | none => abstractAt C Δ? m resTy src
            | _ => abstractAt C Δ? m resTy src
    else if cmpUnsafe C.dt o.name ty then
      -- A comparison at a type where equality is not decided on the encodings.
      let src := LExpr.mkApp m (.op mo o ty) (args.map (·.1))
      match ty with
      | some t => abstractAt C Δ? m (LMonoTy.arrowResult args.length t) src
      | none => .error s!"stringsToSmt: the operator {o.name} carries no type"
    else
      match seqSite? C.dt o.name ty, ty with
      | some (_, _, a), some t =>
        -- A partial `Sequence` operation at a carrier site: written as its guard when
        -- fully applied, with no exact translation otherwise.
        if args.length != arity t then
          abstractAt C Δ? m (LMonoTy.arrowResult args.length t)
            (LExpr.mkApp m (.op mo o ty) (args.map (·.1)))
        else do seqGuarded C.root m mo o a (← trTy C.dt t) (args.map (·.2))
      | _, _ => do
        return LExpr.mkApp m (.op mo (C.dt.opName o) (← trTyOpt C.dt ty)) (args.map (·.2))
  | _ => do
    let f' ← trExprIn C Δ? f
    return LExpr.mkApp m f' (args.map (·.2))
termination_by (sizeOf f, 1)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (subst_vars; apply Prod.Lex.right; omega)
end

/-- An expression with no bound variable in scope, translated (`trExprIn`). One in which an
    operator that builds triggers occurs outside a trigger (`triggerOpOutside`) has no
    translation: `TriggerGroup.addTrigger` is polymorphic and uninterpreted, so its instances at
    `cpString` and at `smtString` may differ in a model of the source, and the translation would
    give both one signature. Its callers keep such an expression as it is (`trExprOr`, `trDecls`),
    so the run fails (`untranslatedMsg`). -/
def trExpr (C : Ctx) (e : Expression.Expr) : Except String Expression.Expr :=
  if triggerOpOutside e then
    .error "stringsToSmt: an operator that builds triggers occurs outside a trigger"
  else trExprIn C (some []) e

/-! ## Statements -/

/-- The variables in scope and their source types. -/
abbrev Env := List (String × LMonoTy)

/-- The translation of statements: it numbers the `assume`s it adds, so that their labels are
    distinct. -/
abbrev TrM := StateT Nat (Except String)

/-- The range constraint of the variable `n`, of source type `ty`, as an `assume`, if it has
    one. -/
def assumeRange (C : DtCtx) (n : Expression.Ident) (ty : LMonoTy) (md : MetaData Expression) :
    TrM (List Command) := do
  let m : ExprSourceLoc := ExprSourceLoc.synthesized "stringsToSmt"
  if !C.constrained ty then return []
  match ← tyConstraint? m C ty (.read m n (some (← trTy C ty))) with
  | some cst =>
    let k ← modifyGet fun k => (k, k + 1)
    return [.cmd (.assume s!"{rangeLabel}_{n.name}_{k}" cst md)]
  | none => return []

/-- The metadata of a check of a program the phase rewrote: with the label
    `stringsToSmt.encoded`, and the flag `stringsToSmt.unconstrained` when its models may be
    spurious. -/
def flagMd (flag : Bool) (md : MetaData Expression) : MetaData Expression :=
  let md := md.push { fld := .label encodedFlag, value := .switch true }
  if flag then md.push { fld := .label unconstrainedFlag, value := .switch true } else md

/-- Whether the metadata carries the flag `stringsToSmt.unconstrained` (`flagMd`). -/
def mdUnconstrained (md : MetaData Expression) : Bool :=
  md.any fun e => match e.fld with
    | .label l => l == unconstrainedFlag
    | .var _ => false

/-- Whether a check of the translated procedure `q` carries the flag `stringsToSmt.unconstrained`:
    one of its contract's clauses, or an `assert`, `check` or `cover` of its body. -/
def flagsUnconstrained (q : Procedure) : Bool :=
  (q.spec.preconditions ++ q.spec.postconditions).any (mdUnconstrained ·.2.md) ||
    match q.body with
    | .structured ss _ => !Imperative.Block.allCmds (fun (c : Command) => match c with
        | .cmd (.assert _ _ md) | .cmd (.check _ _ md) | .cmd (.cover _ _ md) =>
          !mdUnconstrained md
        | _ => true) ss
    | _ => true

/-- What decides whether an obligation's models are validated (`programUnconstrained`): whether
    a declaration every obligation's query holds (an axiom) reaches a value the range
    constraints do not, and whether an expression does; and the functions kept as they are,
    whose readers are kept as they are too. -/
structure Unc where
  /-- An axiom, or another declaration every query holds, reaches such a value. -/
  global : Bool
  /-- The expression reaches such a value. -/
  reach : Expr → Bool
  /-- The functions kept as they are (`trDecls`). -/
  kept : Std.HashSet String := {}

/-- Whether `e` applies a function kept as it is (`Unc.kept`). -/
def Unc.readsKept (u : Unc) (e : Expr) : Bool :=
  !u.kept.isEmpty && (LExpr.getOps e).any (u.kept.contains ·.name)

/-- `e` translated (`trExpr`), or `e` itself when it has no translation or applies a function kept
    as it is: its strings of other carriers stay, so the SMT encoder refuses each obligation
    holding it, and only those. The Boolean is whether `e` is kept. -/
def trExprOr (C : Ctx) (u : Unc) (e : Expr) : Expr × Bool :=
  if u.readsKept e then (e, true)
  else match trExpr C e with
    | .ok e' => (e', false)
    | .error _ => (e, true)

/-- What the path to an obligation has put in its query that the range constraints do not
    reach: whether an `assume` on it does (`seen`), and the variables an `init` or an assignment
    on it defines from such a value, or declares at a type holding a non-SMT string other than a
    string type (`tainted`). A definition is always satisfiable, so it reaches an obligation's
    models only through the variables the obligation or a later assumption reads. -/
structure PathUnc where
  seen : Bool := false
  tainted : Std.HashSet String := {}

/-- Whether `e`, on the path `p`, reaches a value the range constraints do not: by itself
    (`u.reach`), or by reading a variable `p` taints. -/
def PathUnc.reach (u : Unc) (p : PathUnc) (e : Expr) : Bool :=
  u.reach e || (!p.tainted.isEmpty && (LExpr.freeVars e).any (p.tainted.contains ·.1.name))

/-- The path after the command `c`: an `assume` whose expression reaches such a value sets
    `seen`, and an `init` or an assignment taints its variable when its expression reaches one or
    its type holds a non-SMT string other than a string type. An `assert` or a `check` does not
    count: obligation extraction does not assume the assertions it passes. -/
def PathUnc.step (C : DtCtx) (u : Unc) (env : Env) (p : PathUnc) : Command → PathUnc
  | .cmd (.init n ty e _) =>
    let t := ty.toMonoTypeUnsafe
    if (C.holds t && !C.constrained t) ||
        (match e with | .det e => p.reach u e | .nondet => false) then
      { p with tainted := p.tainted.insert n.name }
    else p
  | .cmd (.set n e _) =>
    if (match env.lookup n.name with
        | some t => C.holds t && !C.constrained t
        | none => false) ||
        (match e with | .det e => p.reach u e | .nondet => false) then
      { p with tainted := p.tainted.insert n.name }
    else p
  | .cmd (.assume _ e _) => if p.reach u e then { p with seen := true } else p
  | .cmd (.assert ..) | .cmd (.check ..) | .cmd (.cover ..) => p
  | .call _ _ args _ =>
    if args.any (fun | .inArg e => p.reach u e | _ => false) then { p with seen := true } else p

/-- A command, translated, followed by the range constraint of what it introduces: an `init` or a
    `havoc` of a non-SMT string variable. Fails when an expression has no translation. -/
def trCmdExact (C : Ctx) (u : Unc) (path : PathUnc) (env : Env) (c : Command) :
    TrM (List Command × Env) := do
  -- An obligation's models are validated when a value the range constraints do not reach is
  -- in its query: through the program's axioms (`u.global`), an assumption on the path to it
  -- (`path.seen`), or its own expression, the variables it reads included.
  let flagOf (e : Expr) := u.global || path.seen || path.reach u e
  match c with
  | .cmd (.init n ty e md) =>
    let mty := ty.toMonoTypeUnsafe
    let ty' : Expression.Ty := .forAll [] (← trTy C.dt mty)
    let e' ← match e with
      | .det e => do pure (ExprOrNondet.det (← trExpr C e))
      | .nondet => pure .nondet
    return ([.cmd (.init n ty' e' md)] ++ (← assumeRange C.dt n mty md), (n.name, mty) :: env)
  | .cmd (.set n (.det e) md) => return ([.cmd (.set n (.det (← trExpr C e)) md)], env)
  | .cmd (.set n .nondet md) =>
    let extra ← match env.lookup n.name with
      | some ty => assumeRange C.dt n ty md
      | none => pure []
    return ([.cmd (.set n .nondet md)] ++ extra, env)
  | .cmd (.assert l e md) => return ([.cmd (.assert l (← trExpr C e) (flagMd (flagOf e) md))], env)
  | .cmd (.check l e md) => return ([.cmd (.check l (← trExpr C e) (flagMd (flagOf e) md))], env)
  | .cmd (.assume l e md) => return ([.cmd (.assume l (← trExpr C e) md)], env)
  | .cmd (.cover l e md) => return ([.cmd (.cover l (← trExpr C e) (flagMd (flagOf e) md))], env)
  | .call p tys args md =>
    let args' ← args.mapM fun
      | .inArg e => do pure (CallArg.inArg (← trExpr C e))
      | a => pure a
    let tys' ← tys.mapM fun ts => ts.mapM fun t => do
      pure (LTy.forAll [] (← trTy C.dt t.toMonoTypeUnsafe))
    return ([.call p tys' args' md], env)

/-- The expressions of a command. -/
def cmdExprs : Command → List Expr
  | .cmd (.init _ _ (.det e) _) | .cmd (.set _ (.det e) _) => [e]
  | .cmd (.assert _ e _) | .cmd (.check _ e _) | .cmd (.assume _ e _) | .cmd (.cover _ e _) =>
    [e]
  | .call _ _ args _ => CallArg.getInputExprs args
  | _ => []

/-- A command, translated (`trCmdExact`), or kept as it is when one of its expressions or types
    has no translation or it applies a function kept as it is (`Unc.readsKept`): its strings of
    other carriers stay, so an obligation reading it (an `assert`, a `check` or a `cover` kept,
    or one after an `assume` or a definition kept) fails the run (`untranslatedMsg`). A check
    kept carries the flag that its counterexamples are validated. -/
def trCmd (C : Ctx) (u : Unc) (path : PathUnc) (env : Env) (c : Command) :
    TrM (List Command × Env) := do
  let kept : List Command × Env :=
    match c with
    | .cmd (.init n ty _ _) => ([c], (n.name, ty.toMonoTypeUnsafe) :: env)
    | .cmd (.assert l e md) => ([.cmd (.assert l e (flagMd true md))], env)
    | .cmd (.check l e md) => ([.cmd (.check l e (flagMd true md))], env)
    | .cmd (.cover l e md) => ([.cmd (.cover l e (flagMd true md))], env)
    | _ => ([c], env)
  if (cmdExprs c).any u.readsKept then return kept
  try trCmdExact C u path env c catch _ => return kept

/-- A guard, translated, or kept as it is (`trExprOr`). -/
def trGuard (C : Ctx) (u : Unc) : ExprOrNondet Expression → ExprOrNondet Expression
  | .det e => .det (trExprOr C u e).1
  | .nondet => .nondet

mutual
/-- A statement, translated, the variables in scope after it, and the path after it
    (`PathUnc`). A nondeterministic choice's branches start from the path before it, and the
    statements after it continue from that path, as obligation extraction reads them; after a
    deterministic one, the path is either branch's (both, conservatively). -/
def trStmt (C : Ctx) (u : Unc) (path : PathUnc) (env : Env) (s : Statement) :
    TrM (List Statement × Env × PathUnc) :=
  match s with
  | .cmd c => do
    let (cs, env') ← trCmd C u path env c
    return (cs.map Stmt.cmd, env', path.step C.dt u env c)
  | .block l ss md => do
    let (ss', path') ← trBlock C u path env ss
    return ([.block l ss' md], env, path')
  | .ite g tss ess md => do
    let pathG := match g with
      | .det e => if path.reach u e then { path with seen := true } else path
      | .nondet => path
    let (tss', pathT) ← trBlock C u pathG env tss
    let (ess', pathE) ← trBlock C u pathG env ess
    let path' := match g with
      | .nondet => path
      | .det _ => { seen := pathT.seen || pathE.seen,
                    tainted := pathE.tainted.fold (init := pathT.tainted) fun t x => t.insert x }
    return ([.ite (trGuard C u g) tss' ess' md], env, path')
  | .loop g measure inv body md => do
    let inv' := inv.map fun (l, e) => (l, (trExprOr C u e).1)
    let measure' := measure.map fun e => (trExprOr C u e).1
    -- A loop's body is entered from any iteration: what it reaches, through a variable the path
    -- taints too, is on every path into it.
    let pathL := if (match g with | .det e => path.reach u e | .nondet => false) ||
        inv.any (path.reach u ·.2) || measure.any (path.reach u) ||
        (Statements.allExprs body).any (path.reach u)
      then { path with seen := true } else path
    let (body', pathB) ← trBlock C u pathL env body
    return ([.loop (trGuard C u g) measure' inv' body' md], env, pathB)
  | .exit l md => return ([.exit l md], env, path)
  termination_by Imperative.Stmt.sizeOf s

/-- A block, translated statement by statement, and the path after it (`trStmt`). -/
def trBlock (C : Ctx) (u : Unc) (path : PathUnc) (env : Env) (ss : List Statement) :
    TrM (List Statement × PathUnc) :=
  match ss with
  | [] => return ([], path)
  | s :: rest => do
    let (s', env', path') ← trStmt C u path env s
    let (rest', path'') ← trBlock C u path' env' rest
    return (s' ++ rest', path'')
  termination_by Imperative.Block.sizeOf ss
end

/-- The variables a command declares, with their source types. -/
def cmdDecls : Command → Env
  | .cmd (.init n ty _ _) => [(n.name, ty.toMonoTypeUnsafe)]
  | _ => []

/-- A CFG block's commands, translated. -/
def trCmds (C : Ctx) (u : Unc) (path : PathUnc) (env : Env) : List Command → TrM (List Command)
  | [] => return []
  | c :: cs => do
    let (c', env') ← trCmd C u path env c
    return c' ++ (← trCmds C u (path.step C.dt u env c) env' cs)

/-! ## Declarations -/

/-- A signature, translated. -/
def trSig (C : DtCtx) {I : Type} (sig : List (I × LMonoTy)) : Except String (List (I × LMonoTy)) :=
  sig.mapM fun (n, t) => do pure (n, ← trTy C t)

/-- The range constraints of the variables `vs` of a non-SMT string type, each on the variable at
    `string`. -/
def varConstraints (m : ExprSourceLoc) (vs : List (Expression.Ident × LMonoTy)) :
    Except String (List Expr) :=
  vs.filterMapM fun (n, ty) =>
    match carrierOfTy? ty with
    | some c => constraint? m c (.read m n (some .string))
    | none => pure none

/-- The free variables of `e` of a non-SMT string type, each once. -/
def carrierFvars (e : Expr) : List (Expression.Ident × LMonoTy) :=
  (LExpr.freeVars e).filterMap (fun (n, ty) => ty.bind fun t =>
    if (carrierOfTy? t).isSome then some (n, t) else none) |>.eraseDups

/-- `C₁ ==> … ==> Cₙ ==> e`. -/
def guardImp (m : ExprSourceLoc) (cs : List Expr) (e : Expr) : Expr :=
  cs.foldr (fun c acc => app m boolImpliesOp [c, acc]) e

/-- `C₁ && … && Cₙ`, `none` when there is no constraint. -/
def conj? (m : ExprSourceLoc) : List Expr → Option Expr
  | [] => none
  | c :: cs => some (cs.foldl (fun acc c' => app m boolAndOp [acc, c']) c)

/-- Why the phase refuses the axiom `ax` of the function `f`, if it does: `ax` has a free variable
    of a type that holds a non-SMT string without being a string type itself (a `Map int u8String`,
    a `Sequence cpString`). An axiom is guarded by the range constraints of its free variables of
    a string type only (`varConstraints`); such a variable has none, so the translated axiom would
    be stated of every value of the target type, those that encode no source value included, of
    which the source axiom says nothing. This mirrors the SMT encoder's refusal of a function that
    returns a function type: a declaration whose translation is not exact is refused, naming it
    and the type. -/
def axiomRefusal? (C : DtCtx) (f : Function) (ax : Expr) : Option String :=
  match (LExpr.freeVars ax).find? (fun (_, ty) =>
      ty.any fun t => C.holds t && (carrierOfTy? t).isNone) with
  | some (x, some t) =>
    some s!"stringsToSmt: an axiom of the function {f.name.name} has the free variable \
      {x.name} of type {Std.format t}, which holds a non-SMT string without being a string \
      type: axioms over such variables are not supported"
  | _ => none

/-- A function, translated: its signature and its expressions. Its inputs are lambda binders:
    they get no range constraint, but an axiom is guarded by the range constraints of its free
    variables of a non-SMT string type (`C(x) ==> ax'`); an axiom with a free variable of a type
    holding a non-SMT string other than a string type is refused (`axiomRefusal?`). When `off`
    names the fallback of a recursive function with parameters of a non-SMT string type, the
    translated body is guarded by their constraints, `if C(x̄) then body' else off(x̄)`, and the
    declaration of `off` (the translated signature, no body) is returned with it. -/
def trFuncOff (C : Ctx) (off : Option Expression.Ident) (f : Function) :
    Except String (Option Function × Function) := do
  let m : ExprSourceLoc := ExprSourceLoc.synthesized "stringsToSmt"
  let inputs ← trSig C.dt f.inputs
  let output ← trTy C.dt f.output
  let body ← f.body.mapM (trExpr C)
  let (offF, body) ← match off, body with
    | some d, some b => do
      match conj? m (← varConstraints m f.inputs) with
      | some g =>
        let dTy := inputs.foldr (fun (_, t) acc => LMonoTy.arrow t acc) output
        let dApp := LExpr.mkApp m (.op m d (some dTy)) (inputs.map fun (n, t) => .read m n (some t))
        pure (some ({ name := d, inputs := inputs, output := output } : Function),
          some (.ite m g b dApp))
      | none => pure (none, some b)
    | _, b => pure (none, b)
  let axioms ← f.axioms.mapM fun ax => do
    if let some msg := axiomRefusal? C.dt f ax then throw msg
    return guardImp m (← varConstraints m (carrierFvars ax)) (← trExpr C ax)
  return (offF, { f with
    inputs := inputs
    output := output
    body := body
    axioms := axioms
    preconditions := ← f.preconditions.mapM fun pc => do pure { pc with expr := ← trExpr C pc.expr }
    measure := ← f.measure.mapM (trExpr C) })

/-- A function, translated (`trFuncOff` with no fallback). -/
def trFunc (C : Ctx) (f : Function) : Except String Function := do
  return (← trFuncOff C none f).2

/-- The free specification clauses stating the range constraints of the parameters `sig`. -/
def rangeChecks (C : DtCtx) (pfx : String) (sig : List (Expression.Ident × LMonoTy)) :
    Except String (List (String × Procedure.Check)) := do
  let m : ExprSourceLoc := ExprSourceLoc.synthesized "stringsToSmt"
  let mut out := []
  for (n, ty) in sig do
    if !C.constrained ty then continue
    match ← tyConstraint? m C ty (.read m n (some (← trTy C ty))) with
    | some cst => out := out ++ [(s!"{rangeLabel}_{pfx}_{n.name}", { expr := cst, attr := .Free })]
    | none => pure ()
  return out

/-- The free variables of the statements `ss` that no `init` of `ss` declares and that are not
    among `params`, each once, with its type: those whose every occurrence is annotated, all with
    one type. A name with an unannotated occurrence or two annotations is left out, so that it
    gets no range constraint (an assumption fewer), rather than the constraint of a carrier it
    may not have, which could exclude a state the source reaches and hide a failing check. -/
def freeVarsOf (ss : Statements) (params : List String) :
    List (Expression.Ident × LMonoTy) :=
  let declared : Std.HashSet String :=
    .ofList ((Imperative.Block.initVars ss).map (·.name) ++ params)
  let occs := (Statements.allExprs ss).flatMap LExpr.freeVars
  -- Each name's type, `none` once an occurrence is unannotated or disagrees, and the names in
  -- order of first occurrence: one pass over the occurrences.
  let (tys, order) := occs.foldl
    (init := ((∅ : Std.HashMap String (Option LMonoTy)), ([] : List Expression.Ident)))
    fun (tys, order) (x, ty?) =>
      if declared.contains x.name then (tys, order)
      else match tys.get? x.name with
        | none => (tys.insert x.name ty?, x :: order)
        | some prev => (if prev == ty? then tys else tys.insert x.name none, order)
  order.reverse.filterMap fun x => (tys.get? x.name).bind id |>.map (x, ·)

/-- A procedure, translated: its signature, its contract with the range constraints of its
    parameters (free `requires` of the inputs and outputs, free `ensures` of the outputs), and its
    body. A procedure without a contract keeps an empty contract: the phase runs last, after the
    VC generators have emptied every contract (`noProcedureContracts`), and the back end reads
    none. A structured body then starts with the range constraints of the parameters as
    `assume`s; a control-flow graph, which the back end refuses (`noCFGBodies`), gets none.
    Every structured body also starts with the range constraints of its free variables that no
    `init` declares (`freeVarsOf`): after the VC generators, those are the variables of an
    obligation, the former parameters among them, and stand for any value of their type, whose
    encoding is in the image. The
    outputs' constraints at the end are dropped, as there is no caller left to assume them
    (`noCalls`): an assumption fewer, which only loses models. A command, a guard or a clause
    with no translation, or one that applies a function kept as it is, is kept as it is
    (`trCmd`, `trExprOr`); the procedure fails only when its signature has no translation. -/
def trProc (C : Ctx) (u : Unc) (q : Procedure) : Except String Procedure := do
  let ins := q.header.inputs
  let outs := q.header.outputs
  let env : Env := (ins ++ outs).map fun (n, t) => (n.name, t)
  -- Whether anything of the procedure reaches a value the range constraints do not: the flag of
  -- its contract's checks, and of the obligations of a CFG body, which are not followed path
  -- by path. A structured body's obligations get their own (`trBlock`).
  let flag := u.global || (Decl.proc q #[]).allExprs.any u.reach ||
    (ins ++ outs).any fun (_, t) => C.dt.holds t && !C.dt.constrained t
  -- The checks carry the flag that the program's counterexamples are validated, as an `assert`
  -- does: a postcondition is checked at the end of the body, and a precondition at a call. A
  -- clause with no translation is kept as it is (`trExprOr`).
  let clause (c : Procedure.Check) : Procedure.Check :=
    let (e, k) := trExprOr C u c.expr
    { c with expr := e, md := flagMd (flag || k) c.md }
  let pre := q.spec.preconditions.map fun (l, c) => (l, clause c)
  let post := q.spec.postconditions.map fun (l, c) => (l, clause c)
  let inBody := q.spec.preconditions.isEmpty && q.spec.postconditions.isEmpty
  let preRange ← if inBody then pure [] else rangeChecks C.dt "in" ins
  let outPre ← if inBody then pure [] else rangeChecks C.dt "out" outs
  let postRange ← if inBody then pure [] else rangeChecks C.dt "out" outs
  let body ← match q.body with
    | .structured ss o => do
      -- The free variables of the body, which no `init` declares: after the VC generators, the
      -- variables of an obligation, which stand for any value of their type.
      let frees := freeVarsOf ss ((ins ++ outs).map (·.1.name))
      let block : TrM (List Statement) := do
        let params : List (Expression.Ident × LMonoTy) := if inBody then ins ++ outs else []
        let entry ← (params ++ frees).flatMapM fun (n, t) => assumeRange C.dt n t .empty
        let env' := env ++ frees.map fun (n, t) => (n.name, t)
        -- A variable whose type holds a non-SMT string other than a string type has no range
        -- constraint, and is in a query only where an expression of its path mentions it
        -- (`exprUnconstrained`).
        return entry.map Stmt.cmd ++ (← trBlock C u {} env' ss).1
      pure (Procedure.Body.structured ((← block.run 0).1) o)
    | .cfg g o => do
      let env' := env ++ g.blocks.flatMap fun (_, blk) => blk.cmds.flatMap cmdDecls
      let blocks ← (g.blocks.mapM (m := TrM) fun (l, blk) => do
        let cmds ← trCmds C u { seen := flag } env' blk.cmds
        let transfer ← match blk.transfer with
          | .condGoto p lt lf md => do
            pure (Imperative.TransferCmd.condGoto (trExprOr C u p).1 lt lf md)
          | .nondetGoto lt lf md => pure (.nondetGoto lt lf md)
          | .finish md => pure (.finish md)
        -- The expressions of the block's metadata (a lowered loop invariant) too.
        let md ← blk.md.mapExprsM (m := Except String) fun e => pure (trExprOr C u e).1
        pure (l, { blk with md := md, cmds := cmds, transfer := transfer })).run' 0
      pure (Imperative.Body.cfg { g with blocks := blocks } o)
    | .abstract => pure .abstract
  return { q with
    header := { q.header with inputs := ← trSig C.dt ins, outputs := ← trSig C.dt outs }
    spec := { q.spec with preconditions := pre ++ preRange ++ outPre,
                          postconditions := post ++ postRange }
    body := body }

/-- Whether the body of the function `f`, recursive, is guarded (`trFuncOff`): it has a body and a
    parameter of a non-SMT string type. -/
def recGuarded (f : Function) : Bool :=
  f.body.isSome && f.inputs.any fun (_, t) => (carrierOfTy? t).isSome

/-- `base`, or `base_i` for the least `i` that makes it a name not in `taken`. -/
def freshName (taken : List String) (base : String) : String :=
  if !taken.contains base then base
  else ((List.range (taken.length + 1)).map (fun i => s!"{base}_{i}")).find? (!taken.contains ·)
    |>.getD base

/-- Why the phase refuses the recursive function `f` (`isRecursive`, or a member of a
    `recFuncBlock`), if it does: (a) its output type is not `eqSafe` (a function from a non-SMT
    string, `cpString -> int`, or a type built over one, `B -> (u8String -> C)`,
    `Box (cpString -> int)`), or (b) a parameter's type holds a non-SMT string without being a
    string type itself (a `Sequence cpString`, a `Map int u8String`). The equations a recursive
    function reaches the solver as (its per-constructor axioms, a `define-fun-rec`) range over
    every value of the target sorts. In (a), equality of the results is not decided on the
    encodings, so the equations do not fix the encoded function from the source one. In (b), the
    parameter has no range constraint to guard the body with (`recGuarded` guards the parameters
    of a string type only), so the equations would be stated at values that encode no source
    value, where the source body may have no solution. This mirrors the SMT encoder's refusal of
    a function that returns a function type: a declaration whose translation is not exact is
    refused, naming it and the type. -/
def recFuncRefusal? (C : DtCtx) (f : Function) : Option String :=
  if !eqSafe C f.output then
    some s!"stringsToSmt: the recursive function {f.name.name} returns {Std.format f.output}, a \
      type at which equality is not decided on the encodings: recursive functions with such \
      results are not supported"
  else
    match f.inputs.toList.find? (fun (_, t) => C.holds t && (carrierOfTy? t).isNone) with
    | some (x, t) =>
      some s!"stringsToSmt: the recursive function {f.name.name} has the parameter {x.name} of \
        type {Std.format t}, which holds a non-SMT string without being a string type: \
        recursive functions with such parameters are not supported"
    | none => none

/-- The prefix of the fallbacks of the guarded recursive functions (`trRecFuncs`), under the root
    `P` (`genRoot`), so that no program name starts with it. It shares no name with the fallbacks
    of the partial `Sequence` operations (`seqOffPrefix`) or with `castU8OffName`, whatever the
    function is named, so the phase never reads one of these as another. -/
def recOffPrefix (P : String) : String := P ++ ".RecOff."

/-- The recursive functions `fs`, translated, each guarded one preceded by the declaration of its
    fallback, named `StringsToSmt.RecOff.<f>` (`recOffPrefix`) away from the names in `taken` (the
    names the program declares, the operators it uses and its variables) and from each other. A
    function `recFuncRefusal?` refuses is a phase error naming it and the type. -/
def trRecFuncs (C : Ctx) (taken : List String) (fs : List Function) :
    Except String (List Function × List Function) := do
  let mut taken := taken
  let mut offs := []
  let mut out := []
  for f in fs do
    if let some msg := recFuncRefusal? C.dt f then throw msg
    let off ← if recGuarded f then
        let n := freshName taken (recOffPrefix C.root ++ f.name.name)
        taken := n :: taken
        pure (some (⟨n, ()⟩ : Expression.Ident))
      else pure none
    let (o, f') ← trFuncOff C off f
    offs := offs ++ o.toList
    out := out ++ [f']
  return (offs, out)

/-- Whether the phase reads the values of the declaration `distinct es` through uninterpreted
    functions (`trDecl`): there are two or more, and their type, read off their annotations
    (`annotTy?`), is not known to be `eqSafe`. -/
def distinctAbstracted (C : DtCtx) (es : List Expr) : Bool :=
  es.length ≥ 2 &&
    !(match es.findSome? (annotTy? []) with
      | some t => eqSafe C t
      | none => false)

/-- For each constructor of `ctors` and each selector of another constructor, the axiom that
    the selector's value at that constructor's value satisfies its field's constraint
    (`tyConstraint?`): `forall h t :: C(name(Cons(h, t)))`, `name(Nil()) ...`, with the
    constructor application as its trigger. In the source, a selector applied to a value of
    another constructor is an unspecified value of its field's type, so an encoding: every model
    of the source extends to one of these axioms. Named after the predicate `pn`, so that they are
    kept with it (`stringsToSmtProgramRefusing`). -/
def wrongCtorAxioms (m : ExprSourceLoc) (C : DtCtx) (pn : String) (t' : LMonoTy)
    (ctors : List (String × String × List (String × LMonoTy))) : Except String (List Axiom) := do
  let mut axs := []
  for (cn, _, fs) in ctors do
    let tys' ← fs.mapM fun (_, ft) => trTy C ft
    let k := fs.length
    let ctorTy := tys'.foldr (fun a acc => LMonoTy.arrow a acc) t'
    let fieldVars := (List.range k).map fun j => (.bvar m (k - 1 - j) : Expr)
    let ctorApp := app m (.op m ⟨cn, ()⟩ (some ctorTy)) fieldVars
    let mut cs := []
    for (cn', _, fs') in ctors do
      if cn' != cn then
        for (sn, ft) in fs' do
          let ft' ← trTy C ft
          let sel := app m (.op m ⟨sn, ()⟩ (some (.arrow t' ft'))) [ctorApp]
          if let some kc ← tyConstraint? m C ft sel then cs := cs ++ [kc]
    if let some body := conj? m cs then
      let ax : Expr := match tys'.reverse with
        | [] => body
        | ty :: rest =>
          rest.foldl (fun b ty => .quant m .all "" (some ty) (LExpr.noTrigger m) b)
            (.quant m .all "" (some ty) ctorApp body)
      axs := axs ++ [({ name := pn ++ "_other_" ++ cn, e := ax } : Axiom)]
  return axs

/-- The definition of the membership predicate `pn` of the type `t` (a source type; `t'` its
    translation), whose constructors are `ctors`: each its target name, its tester's, and its
    fields' selectors and source types. When `recursive` is false, a function with a body, read
    by testers and selectors: for `MkNamed(name : cpString) | Anon()`,
    `In.Named(x) = (isMkNamed(x) && C(name(x))) || isAnon(x)`, `C` the range constraint of
    `cpString` (`tyConstraint?`). Otherwise (a field of a datatype of the same recursive or mutual
    group) a function with no body, defined on every constructor by an axiom, with the
    constructor application as its trigger: `forall h t :: In.CpList(Cons(h, t)) == (C(h) &&
    In.CpList(t))`. Every value of a datatype is a constructor application, so the axioms define
    the predicate everywhere, and, the datatype being finite, as the least fixpoint: true exactly
    of the encodings of source values. This needs every constructor of `t` to have its axiom, and
    the predicates of a recursive or mutual group to be declared together, each defined here; an
    instance's predicate (`instPredDecls`) is built the same way, from the instance's constructors,
    with the predicate of the argument at the parameter's positions. A selector applied to a value
    of another constructor (`name(Anon())`) is a source value of its field's type, which the
    source leaves unspecified, so an axiom per constructor states its field's constraint of it
    (`wrongCtorAxioms`), outside the predicate's definition, which stays the least fixpoint. -/
def predDef (C : DtCtx) (pn : String) (t' : LMonoTy)
    (ctors : List (String × String × List (String × LMonoTy))) (recursive : Bool) :
    Except String (Function × List Axiom × List Axiom) := do
  let m : ExprSourceLoc := ExprSourceLoc.synthesized "stringsToSmt"
  let pred : Expr := .op m ⟨pn, ()⟩ (some (.arrow t' .bool))
  if !recursive then
    let x : Expr := .read m ⟨"x", ()⟩ (some t')
    let mut disj := []
    for (_, tn, fs) in ctors do
      let tester := app m (.op m ⟨tn, ()⟩ (some (.arrow t' .bool))) [x]
      let mut cs := []
      for (sn, ft) in fs do
        let ft' ← trTy C ft
        let sel := app m (.op m ⟨sn, ()⟩ (some (.arrow t' ft'))) [x]
        if let some k ← tyConstraint? m C ft sel then cs := cs ++ [k]
      disj := disj ++ [match conj? m cs with
        | some k => app m boolAndOp [tester, k]
        | none => tester]
    let body := match disj with
      | [] => (.const m (.boolConst false) : Expr)
      | e :: es => es.foldl (fun acc e' => app m boolOrOp [acc, e']) e
    return ({ name := ⟨pn, ()⟩, inputs := [(⟨"x", ()⟩, t')], output := .bool, body := some body },
      [], ← wrongCtorAxioms m C pn t' ctors)
  else
    let mut axs := []
    for (cn, _, fs) in ctors do
      let k := fs.length
      let tys' ← fs.mapM fun (_, ft) => trTy C ft
      let ctorTy := tys'.foldr (fun a acc => LMonoTy.arrow a acc) t'
      -- The `j`-th field is bound by the `(k - 1 - j)`-th binder from the inside.
      let fieldVars := (List.range k).map fun j => (.bvar m (k - 1 - j) : Expr)
      let ctorApp := app m (.op m ⟨cn, ()⟩ (some ctorTy)) fieldVars
      let lhs := app m pred [ctorApp]
      let mut cs := []
      for ((_, ft), y) in fs.zip fieldVars do
        if let some kc ← tyConstraint? m C ft y then cs := cs ++ [kc]
      let rhs := (conj? m cs).getD (.const m (.boolConst true))
      let eq := LExpr.eq m lhs rhs
      let ax : Expr := match tys'.reverse with
        | [] => eq
        | ty :: rest =>
          rest.foldl (fun body ty => .quant m .all "" (some ty) (LExpr.noTrigger m) body)
            (.quant m .all "" (some ty) lhs eq)
      axs := axs ++ [({ name := pn ++ "_" ++ cn, e := ax } : Axiom)]
    return ({ name := ⟨pn, ()⟩, inputs := [(⟨"x", ()⟩, t')], output := .bool },
      axs, ← wrongCtorAxioms m C pn t' ctors)

/-- The membership predicates of the translated datatypes of `block` that have one
    (`DtCtx.preds`), each defined by `predDef` at the target's names; by axioms when a field of the
    block is of a datatype of the block. -/
def predDecls (C : Ctx) (block : List (LDatatype Unit)) :
    Except String (List Function × List Axiom) := do
  let names := block.map (·.name)
  let recursive := block.any fun d => d.constrs.any fun c => c.args.any fun (_, t) =>
    match t with
    | .tcons n [] => names.contains n
    | _ => false
  let mut funcs := []
  let mut axs := []
  for d in block do
    let some pn := C.dt.preds.get? d.name | continue
    let t' ← trTy C.dt (.tcons d.name [])
    let ctors := d.constrs.map fun c =>
      ((C.dt.opName c.name).name, (C.dt.opName ⟨c.testerName, ()⟩).name,
        c.args.map fun (f, ft) => ((C.dt.opName ⟨destructorFuncName d f, ()⟩).name, ft))
    let (f, as, os) ← predDef C.dt pn t' ctors recursive
    funcs := funcs ++ [f]
    axs := axs ++ as ++ os
  return (funcs, axs)

/-- The membership predicates of the instances of `C.dt.instTys` (`DtCtx.instPreds`), defined by
    `predDef` at the datatype's own names (an instance's datatype is not renamed: its
    constructors, selectors and testers serve every instance, so a datatype used at two instances
    with one translation has none translated, `progCtx`), the field types at the instance; by axioms when a field is itself an instance with a predicate. `ds` are the
    program's datatypes. Each axiom comes with the name of the predicate it is about, and whether
    it is one on the selectors at other constructors' values (`wrongCtorAxioms`). -/
def instPredDecls (C : Ctx) (pfx : String) (ds : List (LDatatype Unit)) :
    Except String (List Function × List (String × Bool × Axiom)) := do
  let m : ExprSourceLoc := ExprSourceLoc.synthesized "stringsToSmt"
  let mut funcs := []
  let mut axs := []
  for t in C.dt.instTys do
    -- A container: every element (every value of a map) satisfies the element's constraint.
    if let some (pn, (lenOrNone, sel, ixTy, elemTy)) := (do
        let pn ← C.dt.pred? t
        match t with
        | .tcons "Sequence" [a] => some (pn, (some (seqTy a), (Core.NameMangling.copyName pfx
            "Sequence.select" [a]), LMonoTy.int, a))
        | .tcons "Map" [k, v] => some (pn, (none, Core.NameMangling.copyName pfx "select" [k, v],
            k, v))
        | _ => none) then
      let t' ← trTy C.dt t
      let ixTy' ← trTy C.dt ixTy
      let elemTy' ← trTy C.dt elemTy
      let x : Expr := .read m ⟨"x", ()⟩ (some t')
      let i : Expr := .bvar m 0
      let selOp : Expr := .op m (C.dt.opName ⟨sel, ()⟩)
        (some (.arrow t' (.arrow ixTy' elemTy')))
      let some k ← tyConstraint? m C.dt elemTy (app m selOp [x, i]) | continue
      let body ← match lenOrNone with
        | some _ => do
          let lenOp : Expr := .op m ⟨Core.NameMangling.copyName pfx "Sequence.length" [elemTy], ()⟩
            (some (.arrow t' .int))
          pure (app m boolImpliesOp [app m boolAndOp [app m intLeOp [intLit m 0, i],
            app m intLtOp [i, app m lenOp [x]]], k])
        | none => pure k
      let def' : Expr := LExpr.all m "i" (some ixTy') body
      let pf : Function :=
        { name := ⟨pn, ()⟩, inputs := [(⟨"x", ()⟩, t')], output := .bool, body := some def' }
      funcs := funcs ++ [pf]
      continue
    let .tcons n args := t | continue
    let some d := ds.find? (·.name == n) | continue
    let some pn := C.dt.pred? t | continue
    let t' ← trTy C.dt t
    let σ := Subst.ofZip d.typeArgs args
    let ctors := d.constrs.map fun c =>
      (c.name.name, c.testerName, c.args.map fun (f, ft) =>
        (destructorFuncName d f, LMonoTy.subst σ ft))
    let recursive := ctors.any fun (_, _, fs) => fs.any fun (_, ft) =>
      match ft with
      | .tcons _ (_ :: _) => (C.dt.pred? ft).isSome
      | _ => false
    let (f, as, os) ← predDef C.dt pn t' ctors recursive
    funcs := funcs ++ [f]
    axs := axs ++ as.map (pn, false, ·) ++ os.map (pn, true, ·)
  return (funcs, axs)

/-- A declaration, translated. A datatype with a field holding a non-SMT string is translated
    when equality is decided on the encodings at its fields (`DtCtx.eqDts`), and refused otherwise. -/
def trDecl (C : Ctx) (u : Unc) : Decl → Except String Decl
  | .type (.syn ts) md => do return .type (.syn { ts with type := ← trTy C.dt ts.type }) md
  | .type (.data block) md =>
    if block.any fun d => C.dt.dts.contains d.name && !C.dt.eqDts.contains d.name then
      .error s!"stringsToSmt: the datatype {block.map (·.name)} has a field holding a \
        non-SMT string at a type where equality is not decided on the encodings: such \
        datatypes are not supported"
    else if block.any fun d => C.dt.dts.contains d.name then do
      -- Each field is written at its translated type; the constructors, selectors and testers
      -- the datatype generates are read at the translated types too. The members holding no
      -- non-SMT string keep their names, in a block of their own `progDecl` declares first.
      let block' ← (renameBlock C.root (block.filter (C.dt.dts.contains ·.name))).mapM fun d => do
        let constrs ← d.constrs.mapM fun c => do
          return { c with args := ← c.args.mapM fun (x, t) => do return (x, ← trTy C.dt t) }
        if h : constrs.length != 0 then return { d with constrs := constrs, constrs_ne := h }
        else throw "stringsToSmt: internal error: a datatype lost its constructors"
      return .type (.data block') md
    else .ok (.type (.data block) md)
  | .type t md => .ok (.type t md)
  | .ax a md => do return .ax { a with e := ← trExpr C a.e } md
  | .lemma l md => do
    return .lemma { l with e := ← trExpr C l.e } (flagMd (u.global || u.reach l.e) md)
  | .distinct n es md => do
    -- `distinct` states the disequality of its expressions: at a type where equality is not
    -- decided on the encodings, each has no exact translation, and is read through an
    -- uninterpreted function, untranslated, so that nothing in it can refuse the program.
    if !distinctAbstracted C.dt es then return .distinct n (← es.mapM (trExpr C)) md
    else
      match es.findSome? (annotTy? []) with
      | some t =>
        return .distinct n (← es.mapM (abstractAt C (some []) (.synthesized "stringsToSmt") t)) md
      | none => throw "stringsToSmt: a distinct declaration of values of no known type"
  | .func f md => do return .func (← trFunc C f) md
  | .recFuncBlock fs md => do return .recFuncBlock (← fs.mapM (trFunc C)) md
  | .proc q md => do
    let q' ← trProc C u q
    -- A procedure with no non-SMT string whose checks the translation does not flag possibly
    -- unconstrained is kept as it is, without the flag `stringsToSmt.encoded`: its unit is then
    -- unchanged, so its counterexamples lift through the unchanged-unit link
    -- (`Core.stringsToSmtCexLink`), and a failure of its own is confirmed as on a program with
    -- only SMT-LIB strings.
    -- One that reads a datatype holding a non-SMT string, or an instance at one, is translated
    -- (its types, operators and range constraints change, though it mentions no string type).
    let d := Decl.proc q md
    let tys := d.writtenTypes ++ d.allExprs.flatMap fun e =>
      (LExpr.freeVars e).filterMap (·.2) ++ (LExpr.opAnnots e).map (·.2)
    let readsDt := ((d.allExprs.flatMap fun e => (LExpr.getOps e).map (·.name)) ++
        (tys.flatMap Lambda.getTypeConsArities).map (·.1)).any fun n =>
      C.dt.dts.contains n || C.dt.insts.contains n || C.dt.opRen.contains n
    if !declHasNonSmtStr d && !readsDt && !flagsUnconstrained q' then return .proc q md
    else return .proc q' md

/-! ## Spurious models -/

/-- Whether an expression has a lambda over a non-SMT string, a binder or a variable of a type
    holding one other than a string type, or a partial `Sequence` operation at a carrier site
    (read out of range through a fallback, `seqOffName`): a value the range constraints do not
    reach. A free variable in `bound` is not counted: a function's parameter, whose values are
    its callers' arguments. -/
def exprUnconstrained (C : DtCtx) (bound : List String := []) : Expr → Bool
  | .abs _ _ ty e => ty.any C.holds || exprUnconstrained C bound e
  | .quant _ _ _ ty tr e =>
    ty.any (fun t => C.holds t && !C.constrained t) ||
      exprUnconstrained C bound tr || exprUnconstrained C bound e
  | .read _ n ty =>
    !bound.contains n.name && ty.any (fun t => C.holds t && !C.constrained t)
  | .app _ f a => exprUnconstrained C bound f || exprUnconstrained C bound a
  | .ite _ c t e =>
    exprUnconstrained C bound c || exprUnconstrained C bound t || exprUnconstrained C bound e
  | .eq _ a b => exprUnconstrained C bound a || exprUnconstrained C bound b
  | .op _ o ty => (seqSite? C o.name ty).isSome
  | .const _ _ | .bvar _ _ => false

/-- Whether the translation of `e` (`trExpr`, under the root `C.root`) reads a term through an
    uninterpreted function (`abstractAt`): a term with no exact translation, whose value in a
    model is any value of its translated type. `false` when `e` is not translated. -/
def abstracts (C : Ctx) (e : Expr) : Bool :=
  match trExpr C e with
  | .ok e' => (LExpr.getOps e').any (·.name == absMark C.root)
  | .error _ => false

/-- An expression as a key, compared with its metadata (`LExpr.beq`) and hashed with the
    metadata of its root only (`LExpr.hashExpr`). -/
structure ExprKey where
  /-- A source expression of the program, untranslated. -/
  e : Expr

instance : BEq ExprKey := ⟨fun a b => a.e == b.e⟩
instance : Hashable ExprKey := ⟨fun k => mixHash (LExpr.hashExpr k.e) (hash k.e.metadata)⟩

/-- Whether a function is uninterpreted with a result holding a non-SMT string: its results get
    no range constraint. A function with a body is defined by its translated body, and the
    arguments of an application are encodings. -/
def funcUnconstrained (C : DtCtx) (f : Function) : Bool := f.body.isNone && C.holds f.output

/-- What decides whether an obligation's models are validated, for the program `p` (`Unc`). An
    expression reaches a value the range constraints do not when it has `exprUnconstrained`,
    when its translation reads a term through an uninterpreted function (`abstracts`), or when
    it applies a function that does: an uninterpreted one with a result holding a non-SMT string
    (`funcUnconstrained`), or one whose body or axioms reach such a value, its parameters
    excepted (their values are the arguments), found to a fixpoint over the program's
    functions. An obligation's query holds its path and the program's axioms and other global
    declarations, whose reaching sets `global`, as does a `distinct` whose values are read
    through uninterpreted functions (`distinctAbstracted`); a function's body is in a query only
    through the applications of it, which `reach` reads. Every other value of a non-SMT string
    type is an encoding: the variables and bound variables have their constraints, and the
    translated operations keep the image. The functions `bodiless` are declared with no body
    (`trDecls`), so they reach such a value too, and `kept` are the functions kept as they
    are. -/
def programUnconstrained (C : Ctx) (p : Program) (bodiless kept : Std.HashSet String := {}) :
    Unc :=
  let funcs := p.decls.flatMap fun
    | .func f _ => [f]
    | .recFuncBlock fs _ => fs
    | _ => []
  -- Each expression of the program is translated once to find whether it is read through an
  -- uninterpreted function; another expression is translated when asked.
  let absOf : Std.HashMap ExprKey Bool := p.decls.foldl (init := ∅) fun m d =>
    d.allExprs.foldl (init := m) fun m e =>
      if m.contains ⟨e⟩ then m else m.insert ⟨e⟩ (abstracts C e)
  let abs (e : Expr) : Bool := match absOf.get? ⟨e⟩ with
    | some b => b
    | none => abstracts C e
  -- Each function's definition is read once: whether it reaches such a value by itself, and the
  -- operators it applies.
  let defs := funcs.map fun f =>
    let ps := f.inputs.map (·.1.name)
    let es := f.body.toList ++ f.axioms
    (f.name.name, funcUnconstrained C.dt f || es.any (fun e => exprUnconstrained C.dt ps e || abs e),
      es.flatMap fun e => (LExpr.getOps e).map (·.name))
  let start : Std.HashSet String :=
    bodiless.fold (init := .ofList ((defs.filter (·.2.1)).map (·.1))) fun s n => s.insert n
  -- Each round adds the functions whose definitions apply one already found, and the search
  -- stops at the first round that adds none: at most one round per function.
  let round (bad : Std.HashSet String) : Std.HashSet String :=
    defs.foldl (init := bad) fun bad (n, _, ops) =>
      if !bad.contains n && ops.any bad.contains then bad.insert n else bad
  let rec fix : Nat → Std.HashSet String → Std.HashSet String
    | 0, bad => bad
    | n + 1, bad =>
      let bad' := round bad
      if bad'.size == bad.size then bad else fix n bad'
  let bad := fix (funcs.length + 1) start
  let reach (e : Expr) : Bool :=
    exprUnconstrained C.dt [] e || abs e || (LExpr.getOps e).any (bad.contains ·.name)
  let global := p.decls.any fun
    | .proc .. | .lemma .. | .func .. | .recFuncBlock .. => false
    | .distinct _ es _ => distinctAbstracted C.dt es || es.any reach
    | d => d.allExprs.any reach
  { global, reach, kept }

/-- The operator a fallback is named after (`seqOffName`): the name between the length and the
    sort. -/
def seqOffOperator? (P : String) (name : String) : Option String := do
  let rest := (name.drop (seqOffPrefix P).length).toString
  let (len, tail) := (rest.takeWhile Char.isDigit, rest.dropWhile Char.isDigit)
  let k ← len.toString.toNat?
  if !tail.startsWith "#" then none
  return ((tail.drop 1).take k).toString

/-- The axiom of the fallback `name` (at type `ty`) of an `update` or `update!`: the length of
    its result is the length of its sequence, `∀ s i x. length(d(s, i, x)) == length(s)`, as the
    factory's axiom states of `update` at every index, in range or not. Other fallbacks get none:
    the factory says nothing of the other operations out of range. `a` is the source element
    type, which names the length (`seqLengthName`). -/
def seqOffAxiom? (P : String) (name : String) (a ty : LMonoTy) : Option Expr := do
  let op ← seqOffOperator? P name
  let base := Core.NameMangling.demangledBaseNameAnyPrefix op
  if base != "Sequence.update" && base != "Sequence.update!" then none
  match ty.destructArrow with
  | [sTy@(.tcons "Sequence" [_]), iTy, xTy, _] =>
    let m := ExprSourceLoc.synthesized "stringsToSmt"
    let len : Expr := .op m ⟨seqLengthName op a, ()⟩ (some (LMonoTy.arrow sTy .int))
    let d : Expr := .op m ⟨name, ()⟩ (some ty)
    let lhs := app m len [app m d [.bvar m 2, .bvar m 1, .bvar m 0]]
    let body : Expr := .eq m lhs (app m len [.bvar m 2])
    some (.quant m .all "s" (some sTy) (LExpr.noTrigger m)
      (.quant m .all "i" (some iTy) (LExpr.noTrigger m)
        (.quant m .all "x" (some xTy) lhs body)))
  | _ => none

/-- The declaration of a fallback of a partial `Sequence` operation (`seqOffName`) at the
    annotation `ty`: an uninterpreted function of the operation's arguments (`seqParamNames`) to
    its result, on sequences of the source element type `a`. -/
def seqOffFunc (P : String) (name : String) (a ty : LMonoTy) : Function :=
  let tys := ty.destructArrow
  let ins := tys.dropLast
  { name := ⟨name, ()⟩,
    inputs := ((seqParamNames ins.length).zip ins).map fun (n, t) => (⟨n, ()⟩, t),
    output := tys.getLastD ty, axioms := (seqOffAxiom? P name a ty).toList }

/-- The fallbacks and guards of the partial `Sequence` operations the translated declarations
    `decls` use, given the source program `p`: for each guard they apply (`seqGuardName`), in the
    order of first use and each once, its fallback (`seqOffFunc`) and then the guard itself
    (`seqGuardFunc`), built from a site of the operator in `p` (`seqSite?`), whose translation
    applies it. -/
def seqGuardFuncs (C : Ctx) (p : Program) (decls : List Decl) :
    Except String (List Function) := do
  let sites : Std.HashMap String (CoreIdent × SeqBound × LMonoTy × LMonoTy) :=
    p.decls.foldl (init := {}) fun acc d =>
      d.allExprs.foldl (init := acc) fun acc e =>
        (LExpr.opAnnots e).foldl (init := acc) fun acc (o, ty) =>
          match seqSite? C.dt o.name (some ty) with
          | some (_, b, a) => acc.insert (seqGuardName C.root o.name a) (o, b, a, ty)
          | none => acc
  let uses := decls.flatMap fun d =>
    d.allExprs.flatMap fun e =>
      (LExpr.opAnnots e).filter (·.1.name.startsWith (seqGuardPrefix C.root))
  let first := (uses.foldl (fun (acc : List (CoreIdent × LMonoTy)) u =>
    if acc.any (·.1.name == u.1.name) then acc else u :: acc) []).reverse
  let fs ← first.mapM fun (g, ty') => do
    match sites[g.name]? with
    | some (o, b, a, ty) =>
      match ← seqGuardFunc C o b a ty with
      | some gf => pure [seqOffFunc C.root (seqOffName C.root o.name a) a ty', gf]
      | none => throw s!"stringsToSmt: the operator {o.name} takes fewer than two arguments"
    | none => throw s!"stringsToSmt: the guard {g.name} has no site in the source"
  return fs.flatten

/-- The placeholder at the head of the application `e` (`abstractAt`), if `e` is one applied to
    exactly its term and the term's variables: the term and the signature of the function it
    stands for, and the variables. -/
def absSite? (P : String) (e : Expr) : Option (Expr × LMonoTy × List Expr) :=
  go e []
where
  /-- `go f args` reads the application of `f` to `args`. -/
  go : Expr → List Expr → Option (Expr × LMonoTy × List Expr)
    | .app _ f a, args => go f (a :: args)
    | .op _ o (some (.tcons "arrow" [_, sig])), src :: args =>
      if o.name == absMark P && args.length == (absAtoms src).length then some (src, sig, args)
      else none
    | _, _ => none

/-- A term with no exact translation and the signature of its function, compared with the term's
    metadata (`LExpr.beq`) and hashed with the metadata of its root only (`LExpr.hashExpr`), so
    that occurrences of one term at many places, which differ only there, are hashed apart. -/
structure AbsKey where
  /-- The source term, untranslated. -/
  src : Expr
  /-- The translated types of the term's variables, then of the term, as one arrow type. -/
  sig : LMonoTy

instance : BEq AbsKey := ⟨fun a b => a.src == b.src && a.sig == b.sig⟩
instance : Hashable AbsKey :=
  ⟨fun k => mixHash (mixHash (LExpr.hashExpr k.src) (hash k.src.metadata)) (hash k.sig)⟩

instance : LawfulBEq AbsKey where
  eq_of_beq {a b} h := by
    rcases a with ⟨s₁, t₁⟩
    rcases b with ⟨s₂, t₂⟩
    obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
    simp only [AbsKey.mk.injEq]
    exact ⟨(Lambda.LExpr.beq_eq s₁ s₂).mp hs, eq_of_beq ht⟩
  rfl {a} := Bool.and_eq_true_iff.mpr ⟨(Lambda.LExpr.beq_eq a.src a.src).mpr rfl, beq_self_eq_true _⟩

/-- The uninterpreted functions of the terms with no exact translation, as one traversal of the
    declarations numbers them (`absNum`). -/
structure AbsTable where
  /-- The number of each term and signature met. -/
  index : Std.HashMap AbsKey Nat := {}
  /-- The term and signature of each number, in the order of first use. -/
  keys : Array AbsKey := #[]
  /-- Each number written at a site, with the site's term and signature. -/
  written : List (Nat × AbsKey) := []

/-- **The numbering is consistent**: each number of `index` is that of its term and signature in
    `keys`, and so is each number written at a site. So the function a site applies
    (`absName`, its number) is declared at the site's own term and signature (`absDecls`), and
    two sites of different terms or signatures apply different functions. -/
def AbsTable.Ok (t : AbsTable) : Prop :=
  (∀ (k : AbsKey) (n : Nat), t.index[k]? = some n → t.keys[n]? = some k) ∧
    ∀ p ∈ t.written, t.keys[p.1]? = some p.2

/-- The empty table is consistent. -/
private theorem AbsTable.ok_empty : AbsTable.Ok {} :=
  ⟨fun _ _ h => by simp at h, fun _ h => by simp at h⟩

/-- The traversal that numbers the terms with no exact translation: its state is a consistent
    table (`AbsTable.Ok`), so every state it reaches is one. -/
abbrev AbsM := StateM { t : AbsTable // t.Ok }

/-- The number of the term and signature `k`: the one `index` holds, or the next one, which `k`
    then gets, in both cases written with `k`. -/
def absNum (k : AbsKey) : AbsM Nat := fun ⟨t, h⟩ =>
  match hk : t.index[k]? with
  | some n => (n, ⟨{ t with written := (n, k) :: t.written }, h.1, by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h.1 k n hk
      · exact h.2 p hp⟩)
  | none =>
    (t.keys.size, ⟨{ index := t.index.insert k t.keys.size, keys := t.keys.push k,
                     written := (t.keys.size, k) :: t.written }, by
      have keep : ∀ (n : Nat) (k' : AbsKey), t.keys[n]? = some k' →
          (t.keys.push k)[n]? = some k' := by
        intro n k' hn
        have : n < t.keys.size := (Array.getElem?_eq_some_iff.mp hn).1
        rw [Array.getElem?_push]; simp only [show n ≠ t.keys.size by omega, ite_false]
        exact hn
      refine ⟨fun k' n hn => ?_, fun p hp => ?_⟩
      · rw [Std.HashMap.getElem?_insert] at hn
        split at hn
        · rename_i hkk
          cases Option.some.inj hn
          rw [← eq_of_beq hkk]
          simp
        · exact keep n k' (h.1 k' n hn)
      · rcases List.mem_cons.mp hp with rfl | hp
        · simp
        · exact keep p.1 p.2 (h.2 p hp)⟩)

/-- `e` with each placeholder (`absSite?`) replaced by the uninterpreted function it stands for,
    applied to its variables: the function its term and signature are numbered (`absNum`). One
    term at one signature is one function, so the sites of a term read it as one value of its
    variables. -/
def absResolve (P : String) : Expr → AbsM Expr
  | .app m f a => do
    match absSite? P (.app m f a) with
    | some (src, sig, args) =>
      let k ← absNum ⟨src, sig⟩
      return LExpr.mkApp m (.op m ⟨absName P k, ()⟩ (some sig)) args
    | none => return .app m (← absResolve P f) (← absResolve P a)
  | .abs m n ty b => do return .abs m n ty (← absResolve P b)
  | .quant m k n ty tr b => do return .quant m k n ty (← absResolve P tr) (← absResolve P b)
  | .ite m c t f => do
    return .ite m (← absResolve P c) (← absResolve P t) (← absResolve P f)
  | .eq m a b => do return .eq m (← absResolve P a) (← absResolve P b)
  | e => pure e

/-- `e` with each placeholder (`absSite?`) replaced by an application of the placeholder to the
    term's variables only, without the term: what `absResolve` writes there but for the
    function's name. -/
def absStrip (P : String) : Expr → Expr
  | .app m f a =>
    match absSite? P (.app m f a) with
    | some (_, sig, args) => LExpr.mkApp m (.op m ⟨absMark P, ()⟩ (some sig)) args
    | none => .app m (absStrip P f) (absStrip P a)
  | .abs m n ty b => .abs m n ty (absStrip P b)
  | .quant m k n ty tr b => .quant m k n ty (absStrip P tr) (absStrip P b)
  | .ite m c t f => .ite m (absStrip P c) (absStrip P t) (absStrip P f)
  | .eq m a b => .eq m (absStrip P a) (absStrip P b)
  | e => e

/-- `g` applied to every expression of a declaration, in a monad, in the order of
    `Decl.mapExprs`: a procedure's contract, then its body (a structured body's statements, a
    control-flow graph's commands, block metadata and guards), and a function's body, axioms,
    preconditions and measure. -/
def declMapExprsM {M : Type → Type} [Monad M] (g : Expr → M Expr) : Decl → M Decl
  | .proc q md => do
    let check := fun ((l, c) : CoreLabel × Procedure.Check) => do
      pure (l, { c with expr := ← g c.expr })
    let pre ← q.spec.preconditions.mapM check
    let post ← q.spec.postconditions.mapM check
    let body ← match q.body with
      | .structured ss o => do pure (Procedure.Body.structured (← Statements.mapExprsM g ss) o)
      | .cfg cfg o => do
        let blocks ← cfg.blocks.mapM fun (l, blk) => do
          let cmds ← blk.cmds.mapM (Command.mapExprM g)
          let bmd ← blk.md.mapExprsM g
          let transfer ← match blk.transfer with
            | .goto (.det e) lt lf tmd => do
              pure (Imperative.TransferCmd.goto (.det (← g e)) lt lf tmd)
            | t => pure t
          pure (l, { blk with cmds := cmds, md := bmd, transfer := transfer })
        pure (Imperative.Body.cfg { cfg with blocks := blocks } o)
      | .abstract => pure .abstract
    pure (.proc { q with spec := { q.spec with preconditions := pre, postconditions := post },
                         body := body } md)
  | .func f md => do return .func (← funcMapExprsM f) md
  | .recFuncBlock fs md => do return .recFuncBlock (← fs.mapM funcMapExprsM) md
  | .ax a md => do return .ax { a with e := ← g a.e } md
  | .lemma l md => do return .lemma { l with e := ← g l.e } md
  | .distinct n es md => do return .distinct n (← es.mapM g) md
  | .type t md => pure (.type t md)
where
  /-- `g` applied to a function's body, axioms, preconditions and measure. -/
  funcMapExprsM (f : Function) : M Function := do
    return { f with
      body := ← f.body.mapM g
      axioms := ← f.axioms.mapM g
      preconditions := ← f.preconditions.mapM fun p => do pure { p with expr := ← g p.expr }
      measure := ← f.measure.mapM g }

/-- The declaration of the `k`-th uninterpreted function of the terms with no exact translation
    (`absName`), of signature `sig`: one parameter `x<i>` per argument of `sig`, no body and no
    axiom. -/
def absFunc (P : String) (k : Nat) (sig : LMonoTy) : Function :=
  let tys := sig.destructArrow
  { name := ⟨absName P k, ()⟩,
    inputs := tys.dropLast.zipIdx.map fun (t, i) => (⟨s!"x{i}", ()⟩, t),
    output := tys.getLastD sig }

/-- The declarations `ds`, translated, with every placeholder replaced (`absResolve`), and the
    declarations of the uninterpreted functions they apply (`absFunc`), one per term and
    signature, numbered in the order of first use. The numbering and the replacement are one
    traversal, so every site gets a number, and the table it ends with is consistent
    (`AbsTable.Ok`): the `n`-th function is declared at the term and signature of every site that
    applies it. Refused if a placeholder is left (one not applied to its term and variables). -/
def absDecls (C : Ctx) (ds : List Decl) : Except String (List Decl × List Function) := do
  let (ds', ⟨t, _⟩) := (ds.mapM (declMapExprsM (absResolve C.root))).run ⟨{}, AbsTable.ok_empty⟩
  if ds'.any fun d => d.allExprs.any fun e => (LExpr.getOps e).any (·.name == absMark C.root) then
    throw "stringsToSmt: a placeholder of a term with no exact translation is left"
  return (ds', t.keys.toList.zipIdx.map fun (k, n) => absFunc C.root n k.sig)

/-- The translation of one declaration of the program (`stringsToSmtProgram`'s step): a recursive
    function (`isRecursive`) or a recursive block by `trRecFuncs`, a guarded function preceded by
    the declaration of its fallback, and any other declaration by `trDecl`. `C` holds the root of the
    names the phase generates (`genRoot`). `names` are the names the program declares, the
    functions its datatypes generate included (`Decl.funcNames`), the operators it uses and its
    variables, which the fallbacks' names avoid, and `u` decides whether its counterexamples are
    validated (`programUnconstrained`). A function whose translation still holds a string of
    another carrier, a term of a function type kept as it is (`abstractAt`), is refused
    (`trDecls` then declares it with no body): the SMT encoder reads a function's definition
    through its formals and would not refuse it, so its callers would reach the solver, which
    does not decide such a term. -/
def progDecl (C : Ctx) (names : List String) (u : Unc) (d : Decl) :
    Except String (List Decl) := do
  let ds ← match d with
    | .func f md =>
      if f.isRecursive then
        let (offs, fs') ← trRecFuncs C names [f]
        pure (offs.map (Decl.func · md) ++ fs'.map (Decl.func · md))
      else pure [← trDecl C u d]
    | .recFuncBlock fs md =>
      let (offs, fs') ← trRecFuncs C names fs
      pure (offs.map (Decl.func · md) ++ [.recFuncBlock fs' md])
    | .type (.data block) md =>
      -- The members holding no non-SMT string first, then the translated ones (`trDecl`).
      if block.any fun d => C.dt.eqDts.contains d.name then
        let (fs, as) ← predDecls C (block.filter fun d => C.dt.dts.contains d.name)
        let rest := block.filter fun d => !C.dt.dts.contains d.name
        let kept : List Decl := if rest.isEmpty then [] else [.type (.data rest) md]
        pure (kept ++ [← trDecl C u d] ++ fs.map (Decl.func · #[]) ++ as.map (Decl.ax · #[]))
      else pure [← trDecl C u d]
    | _ => pure [← trDecl C u d]
  -- The placeholders still hold their source terms; read each without it (`absStrip`).
  if ds.any fun d => match Decl.mapExprs (absStrip C.root) d with
      | .func f _ => funcHasNonSmtStr f
      | .recFuncBlock fs _ => fs.any funcHasNonSmtStr
      | _ => false then
    throw "stringsToSmt: a function keeps a term of a function type, which no first-order \
      function reads"
  return ds

/-- The names a declaration refers to: the operators of its expressions and the type
    constructors of the types it writes. -/
def declRefs (d : Decl) : List String :=
  (d.allExprs.flatMap fun e => (LExpr.getOps e).map (·.name)) ++
    (d.writtenTypes.flatMap Lambda.getTypeConsArities).map (·.1)

/-- The functions of a declaration of functions, each declared with no body (`trDecls`): its
    translation (`progDecl`) with no body or measure, its axioms and preconditions kept, when
    that translation exists, applies no function of `kept`, and has a first-order signature (no
    function type in it, `LMonoTy.containsArrow`); `none` otherwise. Its values are then any
    values its axioms allow, so an obligation that reads it holds wherever it holds for every
    such function, the source's among them, and its counterexamples are validated
    (`programUnconstrained`'s `bodiless`). -/
def bodilessDecl (C : Ctx) (names : List String) (u : Unc) (kept : Std.HashSet String) :
    Decl → Option (List Decl)
  | .func f md => go [f] md
  | .recFuncBlock fs md => go fs md
  | _ => none
where
  /-- The functions `fs`, each declared with no body. -/
  go (fs : List Function) (md : MetaData Expression) : Option (List Decl) := do
    let ds := fs.map fun f => Decl.func { f with body := none, isRecursive := false,
                                                 measure := none } md
    if ds.any fun d => (declRefs d).any kept.contains then none
    let ds' := (← ds.mapM fun d => (progDecl C names u d).toOption).flatten
    if ds'.any fun
        | .func g _ => (g.output :: g.inputs.map (·.2)).any LMonoTy.containsArrow
        | _ => true then none
    return ds'

/-- The declarations, each translated (`progDecl`), or else handled as follows, so that the SMT
    encoder refuses only the obligations that read what has no translation, while every other
    obligation gets its verdict.

    * A function with no translation, or one that applies a function kept as it is, is declared
      with no body when its translated signature is first-order and its axioms translate
      (`bodilessDecl`): every obligation
      that reads it, directly or through other functions, has its counterexamples validated
      (`programUnconstrained`'s `bodiless`). Otherwise it is kept as it is, and each command or
      clause of a procedure that applies it is kept as it is (`Unc.kept`, `trCmd`).
    * A procedure has each of its commands and clauses with no translation kept as it is
      (`trCmd`, `trExprOr`); it is kept as it is when its signature has no translation.
    * Any other declaration is kept as it is when it has no translation, and so is every
      declaration other than a function or a procedure that refers to a declaration kept as it is
      (`declRefs`), and every function or procedure that refers to one that is not a function.

    What is kept as it is keeps its strings of other carriers, so the SMT encoder refuses each
    obligation holding it (an encoding error for that obligation), as on a program the phase does
    not run on. The functions are handled first, as their declarations do not depend on the
    procedures, then the procedures and lemmas, under `mkU bodiless kept` (`programUnconstrained`).
    `taken` are the names the fallbacks avoid. -/
def trDecls (C : Ctx) (mkU : Std.HashSet String → Std.HashSet String → Unc)
    (taken : List String) (ds : List Decl) : List Decl :=
  let isLate : Decl → Bool := fun | .proc .. | .lemma .. => true | _ => false
  -- The declarations other than procedures and lemmas read no flag: `trDecl` reads `u` only for
  -- a procedure or a lemma, which are translated after, under `mkU bodiless kept`.
  let u0 : Unc := { global := false, reach := fun _ => false }
  -- The declarations but the procedures and lemmas, in order; `none` stands for one of those.
  let (chunks, taken, keptF, keptO, bodiless) := ds.foldl
    (init := (([] : List (Option (List Decl))), taken, (∅ : Std.HashSet String),
      (∅ : Std.HashSet String), (∅ : Std.HashSet String)))
    fun (chunks, taken, keptF, keptO, bodiless) d =>
      if isLate d then (none :: chunks, taken, keptF, keptO, bodiless) else
      let own := (d.names ++ d.funcNames).map (·.name)
      let refs := declRefs d
      let isFunc := match d with | .func .. | .recFuncBlock .. => true | _ => false
      let r : Except String _ :=
        if refs.any keptO.contains || refs.any keptF.contains then .error ""
        else progDecl C taken u0 d
      match r with
      | .ok ds' => (some ds' :: chunks, ds'.flatMap (·.names.map (·.name)) ++ taken, keptF, keptO,
          bodiless)
      | .error _ =>
        if !isFunc then (some [d] :: chunks, own ++ taken, keptF, own.foldl (·.insert ·) keptO,
          bodiless)
        else match (if refs.any keptO.contains then none
            else bodilessDecl C taken u0 keptF d) with
          | some ds' => (some ds' :: chunks, own ++ taken, keptF, keptO,
              own.foldl (·.insert ·) bodiless)
          | none =>
            (some [d] :: chunks, own ++ taken, own.foldl (·.insert ·) keptF, keptO, bodiless)
  let u := mkU bodiless keptF
  let late (d : Decl) : List Decl :=
    let refs := declRefs d
    let refused := refs.any keptO.contains ||
      (match d with | .lemma .. => refs.any keptF.contains | _ => false)
    match (if refused then .error "" else progDecl C taken u d : Except String _) with
    | .ok ds' => ds'
    | .error _ => [d]
  (ds.zip chunks.reverse).flatMap fun (d, c) => c.getD (late d)

/-- The names of the program `p` the names the phase generates avoid: those it declares, with the
    functions its datatypes generate, the operators it uses, declared or not, and its variables. -/
def progNames (p : Program) : List String :=
  let names := p.decls.flatMap fun d => (d.names ++ d.funcNames).map (·.name)
  let ops := p.decls.flatMap fun d =>
    d.allExprs.flatMap fun e =>
      (LExpr.getOps e).map (·.name)
  -- The variables the program names, as monomorphization collects them
  -- (`MonomorphizeFunctions.varNames`: free and bound variables, procedure and function
  -- parameters, the variables a body defines or modifies outside nested scopes), and the
  -- variables defined in nested scopes too.
  let vars := MonomorphizeFunctions.varNames p ++ p.decls.flatMap fun d =>
    (Imperative.Block.definedVars (P := Expression) d.statements false).map
      fun (x : Expression.Ident) => x.name
  names ++ ops ++ vars

/-- The types the program `p` writes: in its declarations' signatures (`Decl.writtenTypes`) and
    in the annotations of its expressions, the binders' included. -/
def progTypes (p : Program) : List LMonoTy :=
  let rec exprTys : Expr → List LMonoTy
    | .abs _ _ ty b => ty.toList ++ exprTys b
    | .quant _ _ _ ty tr b => ty.toList ++ exprTys tr ++ exprTys b
    | .app _ f a | .eq _ f a => exprTys f ++ exprTys a
    | .ite _ c t f => exprTys c ++ exprTys t ++ exprTys f
    | .op _ _ ty | .read _ _ ty => ty.toList
    | .const _ c => [c.ty]
    | .bvar _ _ => []
  p.decls.flatMap fun d => d.writtenTypes ++ d.allExprs.flatMap exprTys

/-- Whether `t` is a sequence of a type holding a non-SMT string, or a map, keyed by a type with
    none, to such a type: a container whose elements get a membership predicate when theirs
    have one (`instPredTys`). -/
def isSeqMapOf (C : DtCtx) : LMonoTy → Bool
  | .tcons "Sequence" [a] => C.holds a
  | .tcons "Map" [k, v] => !C.holds k && C.holds v
  | _ => false

/-- The subterms of `t` (itself included) that are instances of a datatype of `C.insts` at types
    holding a non-SMT string (`Opt cpString` in `Map int (Opt cpString)`). -/
def instSubterms (C : DtCtx) : LMonoTy → List LMonoTy
  | t@(.tcons n args) =>
    (if (C.insts.contains n && args.any C.holds) || isSeqMapOf C t then [t] else []) ++
      args.attach.flatMap fun ⟨a, _⟩ => instSubterms C a
  | _ => []
termination_by t => sizeOf t
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem ‹_›
  omega

/-- The field types of the constructors of the datatype `d` at the type arguments `args`. -/
def instFieldTys (d : LDatatype Unit) (args : List LMonoTy) : List LMonoTy :=
  d.constrs.flatMap fun c => c.args.map fun (_, t) => LMonoTy.subst (Subst.ofZip d.typeArgs args) t

/-- The instances of the program's datatypes of `C.insts` that get a membership predicate
    (`DtCtx.instPreds`): the instances it writes, closed under the instances their fields have,
    then the greatest set of them each field of which is a string type, a type holding no non-SMT
    string, a translated datatype with a predicate (`DtCtx.preds`), or an instance of the set. The
    predicate is then exact, as for a translated datatype (`predDatatypes`). -/
def instPredTys (C : DtCtx) (ds : List (LDatatype Unit)) (tys : List LMonoTy) : List LMonoTy :=
  let find (n : String) := ds.find? (·.name == n)
  let fields (t : LMonoTy) : List LMonoTy := match t with
    | .tcons "Sequence" [a] => [a]
    | .tcons "Map" [_, v] => [v]
    | .tcons n args => match find n with
      | some d => instFieldTys d args
      | none => []
    | _ => []
  -- The instances, closed under their fields' instances: each round adds those of the last.
  let rec close : Nat → List LMonoTy → List LMonoTy → List LMonoTy
    | 0, acc, _ => acc
    | n + 1, acc, new =>
      let more := (new.flatMap fields).flatMap (instSubterms C) |>.filter (!acc.contains ·)
      if more.isEmpty then acc else close n (acc ++ more.eraseDups) more.eraseDups
  let start := (tys.flatMap (instSubterms C)).eraseDups
  let all := close (start.length * (ds.length + 1) + 1) start start
  let rec keep : Nat → List LMonoTy → List LMonoTy
    | 0, s => s
    | n + 1, s =>
      let fieldOk (t : LMonoTy) : Bool :=
        (carrierOfTy? t).isSome || !C.holds t || (C.pred? t).isSome || s.contains t
      let s' := s.filter fun t => (fields t).all fieldOk
      if s'.length == s.length then s else keep n s'
  keep (all.length + 1) all

/-- Whether the declaration `d` is one every obligation may read, or one with obligations of its
    own: anything but a function with no axioms, a block of such functions, or a type
    declaration. Those are read only through the names they declare (`reachedNames`). A
    function's axioms are assumptions of every obligation, and may constrain other names (or be
    contradictory), so a function with axioms is a root. -/
@[expose] def isRootDecl : Decl → Bool
  | .func f _ => !f.axioms.isEmpty
  | .recFuncBlock fs _ => fs.any (!·.axioms.isEmpty)
  | .type .. => false
  | _ => true

/-- The keys of the names the declaration `d` declares (`reachedNames`): its type names
    (`tyKey`) for a type declaration, its other names and its functions' as they are. -/
def declKeys (d : Decl) : List String :=
  (match d with
   | .type .. => d.names.map (tyKey ·.name)
   | _ => d.names.map (·.name)) ++ d.funcNames.map (·.name)

/-- The names the declaration `d` refers to: its operators, and the type constructors (`tyKey`)
    of the types it writes and of every annotation of its expressions (`progTypes`). -/
def declUses (d : Decl) : List String :=
  (d.allExprs.flatMap fun e => (LExpr.getOps e).map (·.name)) ++
    ((progTypes { decls := [d] }).flatMap Lambda.getTypeConsArities).map (tyKey ·.1)

/-- The names an obligation of `ds` may read: those the roots use (`isRootDecl`, `declUses`), and
    those a declaration declaring such a name uses, to a fixpoint. An obligation reads its goal
    and everything assumed for it, every axiom, `distinct` and assumption, and the functions and
    types those apply, so a declaration that declares none of these names is read by none. A
    worklist: each round adds the names found, and moves the declarations declaring one of them
    out of those not yet reached, adding the names they use. A round after the first either stops
    (no name to add) or follows one that reached a declaration, so `ds.length + 2` rounds reach
    the fixpoint, never a truncation of it (which would drop a declaration an obligation reads). -/
def reachedNames (ds : List Decl) : Std.HashSet String :=
  let declared := declKeys
  let rec go : Nat → Std.HashSet String → List Decl → List String → Std.HashSet String
    | 0, r, _, _ => r
    | k + 1, r, rest, todo =>
      if todo.isEmpty then r else
      let r := todo.foldl (·.insert ·) r
      let (now, rest) := rest.partition fun d => (declared d).any r.contains
      go k r rest ((now.flatMap declUses).filter (!r.contains ·))
  go (ds.length + 2) {} (ds.filter (!isRootDecl ·)) ((ds.filter isRootDecl).flatMap declUses)

/-- Whether an obligation of `ds` may read `d`: a root, or a declaration of a name it reads
    (`reachedNames`, `names`). -/
def isReached (names : Std.HashSet String) (d : Decl) : Bool :=
  isRootDecl d || (declKeys d).any names.contains

/-- The context the phase translates the program `p` in: the root of the names it generates, away
    from every name of `p` (`genRoot`; the SMT encoder writes functions and variables in one
    namespace), and the datatypes of `p` that hold a non-SMT string (`Ctx.ofDatatypes`). -/
def progCtx (p : Program) : Ctx :=
  let blocks := p.decls.filterMap fun
    | .type (.data block) _ => some block
    | _ => none
  let root := genRoot (progNames p)
  let reach := reachedNames p.decls
  let C0 := Ctx.ofDatatypes root blocks (reached := some reach)
  let tys := progTypes p
  -- The types of the declarations an obligation may read (`reachedNames`): an instance clash in
  -- a declaration none reads is ignored, as no obligation reads it. The translation's reach can
  -- exceed this one only through the phase's own definitional axioms (of the instance
  -- predicates and of the fallbacks of sequence updates), which constrain only symbols the phase
  -- generates; an axiom of the phase on a shared symbol must be kept only for a predicate this
  -- reach uses.
  let readTys := progTypes { p with decls := p.decls.filter (isReached reach) }
  -- Two instances of a datatype at source types with one translation (`Opt cpString` and
  -- `Opt smtString`, both `Opt smtString`) would share its constructors, selectors and testers,
  -- where in the source each instance has its own: a selector applied to the wrong constructor
  -- would give one value at both. Such a datatype has no instance translated, and the run fails
  -- when an obligation reads one (`untranslatedMsg`).
  let rec subterms : LMonoTy → List LMonoTy
    | t@(.tcons _ args) => t :: args.attach.flatMap fun ⟨a, _⟩ => subterms a
    | t => [t]
  -- Each string type written as `smtString`: the translation of a type, up to the renaming of
  -- datatypes, computed without the context (`trTy` refuses some types until the predicates are
  -- known, and a refused type must still be compared).
  let rec erase : LMonoTy → LMonoTy
    | t@(.tcons n args) =>
      if Core.LMonoTy.isNonSmtString t then LMonoTy.string
      else .tcons n (args.attach.map fun ⟨a, _⟩ => erase a)
    | t => t
  -- The types read, closed under the field types of the instances among them, as the instances
  -- with a predicate are (`instPredTys`): a read `W cpString` with a field `Opt a` reads
  -- `Opt cpString` through its predicate.
  let dsAll := blocks.flatten
  let fieldTys : LMonoTy → List LMonoTy
    | .tcons n args => match dsAll.find? (·.name == n) with
      | some d => instFieldTys d args
      | none => []
    | _ => []
  let rec closeTys : Nat → List LMonoTy → List LMonoTy → List LMonoTy
    | 0, acc, _ => acc
    | k + 1, acc, new =>
      let more := ((new.flatMap fieldTys).flatMap subterms).eraseDups.filter (!acc.contains ·)
      if more.isEmpty then acc else closeTys k (acc ++ more) more
  let start := (readTys.flatMap subterms).eraseDups
  -- Fuel from every type of the program, at least `instPredTys`': the closure of the types read
  -- is within that of all types, so it is never cut short of the instances with a predicate.
  let allSub := (tys.flatMap subterms).eraseDups
  let readAll := closeTys ((allSub.length + 1) * (dsAll.length + 1) + 1) start start
  let instUses := readAll.filterMap fun
    | t@(.tcons n _) => if C0.dt.insts.contains n then some (n, t, erase t) else none
    | _ => none
  let merged := (instUses.filter fun (n, t, t') =>
    instUses.any fun (n', u, u') => n' == n && u != t && u' == t').map (·.1)
  let C := if merged.isEmpty then C0 else Ctx.ofDatatypes root blocks merged.eraseDups (some reach)
  -- A container of a type holding a non-SMT string, or a map keyed by one, needs the context
  -- even with no such datatype: its membership predicate, its keys' equality.
  let C := { C with dt := { C.dt with active := C.dt.active || tys.any fun t =>
    !(instSubterms C.dt t).isEmpty || mapKeyed t } }
  let insts := instPredTys C.dt blocks.flatten tys
  let pfx := ((p.decls.flatMap fun d => d.allExprs.flatMap fun e =>
      (LExpr.getOps e).map (·.name)).findSome? Core.NameMangling.copyPrefixOf?).getD
        Core.NameMangling.monoPrefix
  { C with
    dt := { C.dt with
      copyPfx := pfx
      instPreds := insts.foldl (fun m t =>
        let tag := Core.NameMangling.mangleTyArgs [t]
        m.insert tag (C.root ++ ".In.I#" ++ tag)) {}
      instTys := insts } }
where
  /-- Whether `t` mentions a map keyed by a type holding a non-SMT string. -/
  mapKeyed : LMonoTy → Bool
    | .tcons "Map" [k, v] => tyHasNonSmtStr k || mapKeyed k || mapKeyed v
    | .tcons _ args => args.attach.any fun ⟨a, _⟩ => mapKeyed a
    | _ => false

/-- `ds` with `gen` inserted before its declaration at index `k` (at its end when `k` is past it). -/
def spliceAt (ds gen : List Decl) (k : Nat) : List Decl := ds.take k ++ gen ++ ds.drop k

/-- **The phase**: the program unchanged when it has no non-SMT string (`Program.onlySmtStrings`),
    every declaration translated otherwise (`trDecls`), but for those kept as they are, with the
    names it generates under a root away from the program's (`genRoot`), and the terms with no
    exact translation read through uninterpreted functions it declares (`absDecls`). A program
    whose translation cannot be completed (`stringsToSmtProgramRefusing` fails) is kept as it
    is. The Boolean is whether it changed. -/
def stringsToSmtProgram (p : Program) : Except String (Bool × Program) :=
  match stringsToSmtProgramRefusing p with
  | .ok r => .ok r
  | .error _ => .ok (false, p)
where
  /-- The phase, refusing a program whose fallbacks and guards cannot be declared
      (`seqGuardFuncs`) or one of whose placeholders is left (`absDecls`). -/
  stringsToSmtProgramRefusing (p : Program) : Except String (Bool × Program) :=
  if p.onlySmtStrings then .ok (false, p)
  else do
    let names := progNames p
    let C := progCtx p
    -- The fallbacks of the recursive functions avoid the operators the program uses as well as
    -- the names it declares (an undeclared operator is allowed: `opsResolved` is not required),
    -- and the names of the declarations translated so far, the fallbacks of earlier recursive
    -- declarations included.
    let decls := trDecls C (fun o k => programUnconstrained C p o k) names p.decls
    -- The terms with no exact translation are read through uninterpreted functions, declared
    -- first.
    let (decls, absFs) ← absDecls C decls
    -- `StringsToSmt.CastU8Off` is declared, first, when the translation uses it.
    let usesOff := decls.any fun d =>
      d.allExprs.any fun e =>
        (LExpr.getOps e).any (·.name == castU8OffName C.root)
    let decls := if usesOff then .func (castU8OffFunc C.root) #[] :: decls else decls
    -- The fallbacks and guards of the partial `Sequence` operations at carrier sites are
    -- declared, first, in the order of their first use.
    let seqOffs ← seqGuardFuncs C p decls
    -- The membership predicates of the instances, declared after the datatypes.
    let (ifs, ias) ← instPredDecls C C.dt.copyPfx (p.decls.flatMap fun
      | .type (.data block) _ => block
      | _ => [])
    -- Only the predicates the translation reads, directly or through other predicates.
    let opsOf (es : List Expr) : List String := es.flatMap fun e => (LExpr.getOps e).map (·.name)
    let predOps := ifs.map fun f => (f.name.name, opsOf (f.body.toList ++
      (ias.filter (·.1 == f.name.name)).map (·.2.2.e)))
    let rec reach : Nat → List String → List String
      | 0, s => s
      | k + 1, s =>
        let s' := (predOps.filter fun (n, _) => !s.contains n &&
          predOps.any fun (n', ops) => s.contains n' && ops.contains n).map (·.1)
        if s'.isEmpty then s else reach k (s ++ s')
    let direct := (predOps.map (·.1)).filter (opsOf (decls.flatMap (·.allExprs))).contains
    let used := reach (ifs.length + 1) direct
    let ifs := ifs.filter (used.contains ·.name.name)
    -- Each predicate after those its body calls (predicates defined by axioms call none in a body).
    let rec order : Nat → List Function → List Function → List Function
      | 0, done, rest => done ++ rest
      | k + 1, done, rest =>
        let ready := rest.filter fun f => (opsOf f.body.toList).all fun o =>
          !rest.any (·.name.name == o) || o == f.name.name
        if ready.isEmpty then done ++ rest
        else order k (done ++ ready) (rest.filter fun f => !ready.any (·.name == f.name))
    let ifs := order (ifs.length + 1) [] ifs
    -- An instance's selectors are shared by every source instance with the same translation
    -- (`Opt cpString` and `Opt smtString`), so the axioms on them (`wrongCtorAxioms`) are kept
    -- only for the predicates the declarations an obligation may read use: their instances are
    -- the ones `progCtx` checks for such a clash.
    let reachedDecls := decls.filter (isReached (reachedNames decls))
    let usedR := reach (ifs.length + 1)
      ((predOps.map (·.1)).filter (opsOf (reachedDecls.flatMap (·.allExprs))).contains)
    let ias := (ias.filter fun (n, other, _) => used.contains n && (!other || usedR.contains n)).map
      (·.2.2)
    -- The generated functions come after the program's types and the datatypes' predicates
    -- (`predDecls`), which their signatures and bodies use, and before the first declaration
    -- that applies one of them.
    let isPred (d : Decl) := d.names.any fun n => n.name.startsWith (C.root ++ ".In.")
    let lastTy := decls.zipIdx.foldl (fun acc (d, i) => match d with
      | .type .. => i + 1
      | d => if isPred d then i + 1 else acc) 0
    let genNames := (absFs ++ seqOffs).map (·.name.name)
    let firstUse := (decls.zipIdx.find? fun (d, _) =>
      (d.allExprs.flatMap fun e => (LExpr.getOps e).map (·.name)).any genNames.contains).map (·.2)
    let pos := match firstUse with
      | some i => min i lastTy
      | none => lastTy
    let decls := spliceAt (spliceAt decls (ifs.map (Decl.func · #[]) ++ ias.map (Decl.ax · #[]))
      lastTy) ((absFs ++ seqOffs).map (Decl.func · #[])) pos
    return (true, { p with decls := decls })

/-- Whether the factory entry `f` is a copy `monomorphizeFunctions` made of a polymorphic
    function at a type holding a non-SMT string (`$__mono#Sequence.length#cpString`). -/
def isCarrierCopy (C : DtCtx) (f : Function) : Bool :=
  (Strata.DL.Util.FuncAttr.findMonoCopyOf f.attr).isSome &&
    (C.holds f.output || f.inputs.any (C.holds ·.2) || f.axioms.any exprHasNonSmtStr)

/-- The copy named `n` at the target type `ty`: the polymorphic function of Core's factory that
    `n` is a copy of (`Sequence.length` for `$__mono#Sequence.length#string`), instantiated at
    `ty`, with its axioms restated on the copy and marked as its copy. -/
def baseCopy (n : String) (ty : LMonoTy) : Option (Lambda.LFunc CoreLParams) := do
  let (b, _) ← Core.NameMangling.demangleFuncNameAnyPrefix n
  let base ← Core.Factory[b]?
  let sig := base.inputs.foldr (fun (_, t) acc => LMonoTy.arrow t acc) base.output
  let σ ← LMonoTy.matchSubst sig ty
  let args := base.typeArgs.map fun a => LMonoTy.subst σ (.ftvar a)
  let f := Lambda.LFuncDefined.applyTypeSubst base.toFunc
    (Strata.Util.HMaps.ofScopes [base.typeArgs.zip args])
  let toCopy := Strata.Util.HMap.ofList [(⟨b, ()⟩, fun ty =>
    (.op (ExprSourceLoc.synthesized "stringsToSmt") ⟨n, ()⟩ ty : Expression.Expr))]
  return { toFunc := { f with name := ⟨n, ()⟩, typeArgs := [],
                              axioms := f.axioms.map (·.substOps toCopy),
                              attr := f.attr.push (.monoCopyOf b) },
           concreteEval := base.concreteEval }

/-- The copy of `Sequence.length` named `n`, on sequences of `a'` (a target type) (`baseCopy`). -/
def lengthCopy (n : String) (a' : LMonoTy) : Option (Lambda.LFunc CoreLParams) :=
  baseCopy n (.arrow (.tcons "Sequence" [a']) .int)

/-- `e` with every type annotation retyped by `trTy`. -/
def retypeExpr (C : DtCtx) : Expr → Except String Expr
  | .const m c =>
    match trConst? C c with
    | some c' => .ok (.const m c')
    | none => .error s!"stringsToSmt: a factory copy holds a constant of type {Std.format c.ty}"
  | .op m o ty => do return .op m (C.opName o) (← trTyOpt C ty)
  | .bvar m i => .ok (.bvar m i)
  | .read m n ty => do return .read m n (← trTyOpt C ty)
  | .abs m n ty body => do return .abs m n (← trTyOpt C ty) (← retypeExpr C body)
  | .quant m k n ty tr body => do
    return .quant m k n (← trTyOpt C ty) (← retypeExpr C tr) (← retypeExpr C body)
  | .app m f a => do return .app m (← retypeExpr C f) (← retypeExpr C a)
  | .ite m c t f => do return .ite m (← retypeExpr C c) (← retypeExpr C t) (← retypeExpr C f)
  | .eq m e1 e2 => do return .eq m (← retypeExpr C e1) (← retypeExpr C e2)

/-- A factory copy, retyped (`retypeExpr`): its signature and its expressions, under its own
    name. -/
def retypeFunc (C : DtCtx) (f : Function) : Except String Function := do
  return { f with
    inputs := ← trSig C f.inputs
    output := ← trTy C f.output
    body := ← f.body.mapM (retypeExpr C)
    axioms := ← f.axioms.mapM (retypeExpr C)
    preconditions := ← f.preconditions.mapM fun pc => do pure { pc with expr := ← retypeExpr C pc.expr }
    measure := ← f.measure.mapM (retypeExpr C) }

/-- The runtime factory after the phase translated the program `p'` (its output).
    `monomorphizeFunctions` puts its copies of Core's polymorphic functions in the factory, not in
    the program. A copy at a type holding a non-SMT string is that function under a substitution
    `σ` of its type parameters; it is retyped (`retypeFunc`), which gives the function under
    `trTy ∘ σ`, since `trTy` is applied through the type constructors and Core's polymorphic
    functions name no non-SMT string type. The axioms of a polymorphic function hold at every
    instance, so the retyped copy's hold in the target; its operators keep the names of the
    copies they call, which are retyped too, and its concrete evaluator, which does not look
    inside the elements, is kept. A retyped copy keeps its name, as the program's calls to it
    do, so that copies made at two source instances with one translation (at `cpString` and at
    `smtString`) stay two functions. A copy the program applies that neither the factory nor the
    program has is added at the translated signature (`baseCopy`): the copy of `Sequence.length`
    at a source instance that a range guard of a partial `Sequence` operation calls
    (`seqLengthName`), the copies of `select` the membership predicates read, and the builders of
    a literal the program never applies at its instance (`litBuilders`). A guard of Core's polymorphic operator calls Core's `Sequence.length`,
    which the factory has. -/
def stringsToSmtFactory (C : DtCtx) (fac : @Lambda.Factory CoreLParams) (p' : Program) :
    Except String (@Lambda.Factory CoreLParams) := do
  let fs ← fac.toArray.mapM fun lf => do
    if isCarrierCopy C lf.toFunc then
      -- A copy at a type the phase refuses (a map keyed by a non-SMT string) is applied only by
      -- what the phase keeps as it is, and is kept as it is too.
      match retypeFunc C lf.toFunc with
      | .ok f => return { lf with toFunc := f }
      | .error _ => return lf
    else return lf
  let declared := p'.decls.flatMap fun d => (d.names ++ d.funcNames).map (·.name)
  let missing := p'.opOccurrences.foldl (init := ([] : List (String × LMonoTy)))
    fun acc (n, ty) =>
      if (Core.NameMangling.demangleFuncNameAnyPrefix n).any
            (fun (b, _) => (Core.Factory[b]?).any (!·.typeArgs.isEmpty)) &&
          !fs.any (·.name.name == n) && !acc.any (·.1 == n) then (n, ty) :: acc
      else acc
  let added ← missing.reverse.mapM fun (n, ty) =>
    if declared.contains n then
      throw s!"stringsToSmt: the program declares {n}, the name of a copy the phase reads"
    else match baseCopy n ty with
    | some lf => pure lf
    | none => throw s!"stringsToSmt: Core's factory has no function to copy as {n}"
  return Lambda.FactoryG.ofArray (fs ++ added.toArray)

/-- The instance of the polymorphic function `o` of Core's factory at the annotation `ty`: its
    type arguments, read off its signature (`LMonoTy.matchSubst`). `none` when `o` is not such a
    function or `ty` is not an instance of its signature. -/
def instTys? (o : String) (ty : LMonoTy) : Option (List LMonoTy) := do
  let f ← Core.Factory[o]?
  if f.typeArgs.isEmpty then none
  let sig := f.inputs.foldr (fun (_, t) acc => LMonoTy.arrow t acc) f.output
  let σ ← LMonoTy.matchSubst sig ty
  return f.typeArgs.map fun a => LMonoTy.subst σ (.ftvar a)

/-- `e`, the expression of a collection literal (`Core.litToOpExpr`), with each polymorphic
    operator named as the function of `fac` that implements it at its instance
    (`Core.collectionOpIdent`: the copy marked as its copy, under the copies' own prefix). A
    polymorphic operator with no copy at its instance in `fac` is named as that copy would be,
    under the prefix `pfx`, and `stringsToSmtFactory` adds it: the base operator, once its
    annotation is translated, would be the one a literal at the translated instance is written
    with. -/
def litBuilders (pfx : String) (fac : @Lambda.Factory CoreLParams) : Expr → Expr
  | .op m o (some ty) =>
    .op m ((instTys? o.name ty).elim o fun tys =>
      match Core.collectionOpIdent fac o.name tys with
      | .ok n => n
      | .error _ => ⟨Core.NameMangling.copyName pfx o.name tys, ()⟩) (some ty)
  | .app m f a => .app m (litBuilders pfx fac f) (litBuilders pfx fac a)
  | e => e

/-- `e` with every map or sequence literal that holds a non-SMT string and has a translation
    (`trConst?`) written as the applications that build it (`Core.litToOpExpr`), each operator
    the function of `fac` the SMT encoder would write the literal with (`litBuilders`). The SMT
    encoder writes a literal as these applications at the literal's type; once the phase writes
    `Sequence cpString` as `Sequence string`, it would pick the functions at `string`, which are
    other functions than the copies the program applies at `cpString`. -/
def expandCarrierLits (C : DtCtx) (fac : @Lambda.Factory CoreLParams) : Expr → Expr
  | e@(.const _ c) =>
    match c with
    | .sequenceConst .. | .mapConst .. =>
      if constHolds C c && (trConst? C c).isSome then litBuilders C.copyPfx fac (Core.litToOpExpr c)
      else e
    | _ => e
  | .abs m n ty b => .abs m n ty (expandCarrierLits C fac b)
  | .quant m k n ty tr b => .quant m k n ty (expandCarrierLits C fac tr) (expandCarrierLits C fac b)
  | .app m f a => .app m (expandCarrierLits C fac f) (expandCarrierLits C fac a)
  | .ite m c t f =>
    .ite m (expandCarrierLits C fac c) (expandCarrierLits C fac t) (expandCarrierLits C fac f)
  | .eq m a b => .eq m (expandCarrierLits C fac a) (expandCarrierLits C fac b)
  | e => e

end Core.StringsToSmt

namespace Core

namespace StringsToSmt

/-- The error a run of the phase on `p` fails with when an obligation of its output `p'` may read
    (`isReached`) a declaration holding a string of a carrier other than SMT-LIB's, one the
    phase could not translate and kept as it is (`trDecls`), or a function `p` defines that `p'`
    declares with no body (`bodilessDecl`): the names of those declarations; `none` when there
    is none. -/
def untranslatedMsg (p p' : Program) (names : Std.HashSet String := reachedNames p'.decls) :
    Option String :=
  let funcs (q : Program) : List Function := q.decls.flatMap fun
    | .func f _ => [f]
    | .recFuncBlock fs _ => fs
    | _ => []
  let noBody : Std.HashSet String :=
    .ofList ((funcs p').filter (·.body.isNone) |>.map (·.name.name))
  let bodiless := (funcs p).filterMap fun f =>
    if f.body.isSome && names.contains f.name.name && noBody.contains f.name.name then
      some f.name.name else none
  let kept := (p'.decls.filter fun d => isReached names d && declHasNonSmtStr d).map fun d =>
    match d.names with
    | [] => "an unnamed declaration"
    | ns => ", ".intercalate (ns.map (·.name))
  match kept ++ bodiless with
  | [] => none
  | names =>
    some s!"stringsToSmt: these declarations hold, or read, a value of a string type other than \
      SMT-LIB's that the phase cannot translate: {"; ".intercalate names}"

/-- `ds` without the declarations it keeps as they are (`declHasNonSmtStr`) that no obligation
    may read (`isReached`), and without the unread declarations that refer to a dropped one
    (`declUses`), to a fixpoint, so that no declaration names one that is gone. Every root is
    reached, so every procedure and lemma stays. -/
def pruneDecls (ds : List Decl) (names : Std.HashSet String := reachedNames ds)
    (gone0 : Std.HashSet String := {}) : List Decl :=
  let declared := declKeys
  let rec go : Nat → Std.HashSet String → List Decl → List Decl
    | 0, _, ds => ds
    | k + 1, gone, ds =>
      let (drop, keep) := ds.partition fun d => !isReached names d &&
        (declHasNonSmtStr d || (declUses d).any gone.contains)
      if drop.isEmpty then ds else go k (gone.insertMany (drop.flatMap declared)) keep
  go (ds.length + 1) gone0 ds

/-- The translation the phase runs (`stringsToSmtPipelinePhase`): `stringsToSmtProgram`'s, failing
    where it would keep the program as it is (`stringsToSmtProgramRefusing` fails), or where an
    obligation may read a declaration it keeps as it is or a function whose body it drops
    (`untranslatedMsg`). The declarations kept as they are that no obligation reads are dropped
    (`pruneDecls`): none is an assumption of a goal, so each goal holds in the output exactly
    where it held. -/
def translateOrFail (p : Program) : Except String (Bool × Program) := do
  let (changed, p') ← stringsToSmtProgram.stringsToSmtProgramRefusing p
  -- With nothing kept as it is and no body dropped, there is nothing to refuse or drop.
  let funcs (q : Program) : List Function := q.decls.flatMap fun
    | .func f _ => [f]
    | .recFuncBlock fs _ => fs
    | _ => []
  let noBody : Std.HashSet String :=
    .ofList ((funcs p').filter (·.body.isNone) |>.map (·.name.name))
  let lostBody := (funcs p).any fun f => f.body.isSome && noBody.contains f.name.name
  -- The source names of the datatypes and functions the translation renamed: a declaration kept
  -- as it is that names one is dropped when no obligation reads it.
  let ren := (progCtx p).dt
  let gone : Std.HashSet String := (ren.tyRen.toList.map (tyKey ·.1) ++ ren.opRen.toList.map (·.1)).foldl
    (·.insert ·) {}
  if !lostBody && !p'.decls.any declHasNonSmtStr &&
      !p'.decls.any (fun d => (declUses d).any gone.contains) then return (changed, p')
  let names := reachedNames p'.decls
  match untranslatedMsg p p' names with
  | some msg => throw msg
  | none =>
    let ds := pruneDecls p'.decls names gone
    return (changed || ds.length != p'.decls.length, { p' with decls := ds })

end StringsToSmt

/-- The `stringsToSmt` pipeline phase (`Core.StringsToSmt.stringsToSmtProgram`). It runs last in
    every default order (`Core.coreLinkedPhases`, `Strata.Core.withStringsToSmt`), after the
    phases whose facts it requires (each fact's docstring says what the phase reads from it). A
    program it cannot translate fails the run (`untranslatedMsg`, a refusal of
    `stringsToSmtProgramRefusing` or of the factory, `stringsToSmtFactory`), so every obligation
    the solver reads holds only SMT-LIB strings.
    It requires `noCFGBodies`, which every VC generator establishes before the phase (`symExec`
    for the CFG bodies it accepts, under `--vcgen symexec`): it may drop a trigger (`triggerOf`),
    and in a CFG body a condition can read a variable that is not yet defined on its path, only
    inside a trigger, so that it would evaluate in the target only. In a structured body every
    variable in scope is defined.

    What it keeps: it changes no statement shape, adding `assume`s after `init`s and `havoc`s,
    which keeps every fact about statement shapes it lists as preserved (a CFG body keeps its
    blocks' labels and transfers, so `noCFGCycles` too); it adds specification clauses only to a
    procedure that has a contract (`trProc`), so it keeps `noProcedureContracts`; it adds no
    lambda (`noLambdas`); and it adds monomorphic functions: `StringsToSmt.CastU8Off`, the
    fallbacks and the functions of the terms with no exact translation (`absFunc`),
    uninterpreted, and the guards, whose bodies read only their parameters, annotated, with no
    lambda, trigger or type variable (`seqGuardFunc`). Each application of a function of a term
    with no exact translation is annotated with that function's signature. It writes a
    function's inputs and the annotations of its body and axioms with one translation of types
    (`trTy`), which writes each string type as `string` and keeps every other type constructor
    with as many arguments, so the bodies stay closed and ground and the types well kinded. The
    claims are declared, not proved (`PipelinePhase.unproved` keeps its default, every fact).
    A check of a program it rewrote has a model in the encodings: one that may reach a value the
    range constraints do not is unknown (`Core.StringsToSmt.unconstrainedFlag`,
    `ModelValidation.unknownFinal`), and no phase before this one may promote any of them
    (`ModelValidation.demoteOnly`). -/
@[expose] def stringsToSmtPipelinePhase : PipelinePhase where
  -- The names it introduces start with the root `genRoot` picks (`StringsToSmt`, padded with
  -- `_` away from the program's names), or are `$__mono` copy names under the prefix
  -- `monomorphizeFunctions` recorded, so it introduces no `$__` prefix the recorded ones miss.
  maintainsIdentPrefixes := true
  transform p := do
    if p.onlySmtStrings then return (false, p)
    let fac := (← get).factory
    -- The program's context, built once for the literals and the factory.
    let D := (StringsToSmt.progCtx p).dt
    match StringsToSmt.translateOrFail (p.mapExprs (StringsToSmt.expandCarrierLits D fac)) with
    | .ok (changed, p') =>
      let st ← get
      match StringsToSmt.stringsToSmtFactory D st.factory p' with
      | .ok fac =>
        set { st with factory := fac }
        return (changed, p')
      | .error msg => throw (Strata.Message.fromString msg)
    | .error msg => throw (Strata.Message.fromString msg)
  phase.name := "stringsToSmt"
  -- Each check of its output is a check of its input with the flags `flagMd` adds: with those
  -- erased, it is the check of the input, so its results are reported under it.
  phase.origin := some fun a =>
    let added : Imperative.MetaDataElem Expression → Bool := fun e => match e.fld with
      | .label l => l == StringsToSmt.encodedFlag || l == StringsToSmt.unconstrainedFlag
      | .var _ => false
    if a.md.any added then .of ⟨a.label, a.md.filter (!added ·)⟩ else .same
  phase.getValidation obligation :=
    let has (l : String) := obligation.metadata.any fun e =>
      (match e.fld with
       | .label l' => l' == l
       | _ => false)
    -- The model of a check of a program the phase rewrote holds the strings of other carriers as
    -- SMT-LIB strings, which nothing decodes, so no phase before this one may read it as its own
    -- to promote it. One that may be spurious is unknown, whatever those phases make of it.
    if has StringsToSmt.unconstrainedFlag then .unknownFinal
    else if has StringsToSmt.encodedFlag then .demoteOnly
    else .modelPreserving
  requires := factSet![.noCFGBodies, .noPolymorphicFunctions, .typeAnnotated,
                       .closedFunctionBodies, .groundFunctionBodies, .typesWellKindedAtDeclared,
                       .opsCoreOrMonotyped, .triggerOpsInTriggers]
  establishes := factSet![]
  -- `noAssertOnlyCheckAssume` is declared, not proved: the phase rewrites the condition of each
  -- assertion, keeping its kind.
  preserves := factSet![.wellFormedCalls, .noCFGBodies, .noCalls, .noLoops, .noLoopInvariants,
                        .noLoopMeasures, .uniqueInits, .loopBodyNoInits, .staticSingleAssignment,
                        .noBetaRedexes, .noLambdas, .noPrecondsFromFuncs, .noNondetGuards,
                        .hasObligationForm, .noProcedureContracts, .noPolymorphicProcedures,
                        .noPolymorphicFunctions, .typeAnnotated, .noInits, .treeForm,
                        .exitsCovered, .armsHaveObligations, .noCFGCycles, .closedFunctionBodies,
                        .groundFunctionBodies, .typesWellKinded, .typesWellKindedAtDeclared,
                        .triggerOpsInTriggers, .noAssertOnlyCheckAssume]

end Core

end -- public section
