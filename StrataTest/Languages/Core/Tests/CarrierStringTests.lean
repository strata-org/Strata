/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.InterpreterEval
meta import Strata.Languages.Core.DDMTransform.ASTtoCST
meta import Strata.Languages.Core.DDMTransform.Translate
meta import StrataTest.Languages.Core.Tests.ReparseTestUtils
meta import StrataDDM.Ion
import StrataDDM.Integration.Lean.HashCommands

meta section

/-!
# The string types of the carriers other than SMT-LIB's

Core has one string type per carrier: `smtString` (SMT-LIB's strings, also written `string`),
`cpString` (code points below `0x110000`), `u16String` (UTF-16 units), `u8String` (bytes) and
`u32String` (32-bit units). This file checks, for the four types other than `smtString`:

* that their literals (`cp"…"`, `u16"…"`, `u8"…"`, `u32"…"`) parse, translate, format and parse
  again unchanged, and survive Ion;
* that each generated function (`CpStr.Length`, …, `U32Str.FromInt`) evaluates on literals to
  the value of the list function of `Strata.Str` it stands for, on edge cases: empty strings,
  the largest element of the carrier, lone surrogates, a surrogate pair, digits, and indexes and
  code points out of range;
* that every generated function, the validity predicates and the conversions included, has its
  surface syntax, and that each predicate and conversion evaluates to its Lean definition (a
  conversion only under its precondition);
* that a program over `cpString` and `u16String` type-checks, that the types do not mix, that a
  conversion's precondition is an obligation, and that the SMT encoder refuses an obligation over
  `cpString` (no encoding before stage 3) while the other obligations of the program get their
  verdicts.
-/

namespace Strata.Test.CarrierStrings

open Strata Lambda

/-! ## Literals -/

/-- Translate `p`, format it, parse and translate the text again, and print the text when the
    second translation formats the same. -/
private def roundtrip (p : StrataDDM.Program) : IO Unit := do
  let (ast1, errs1) := TransM.run Inhabited.default (translateProgram p)
  unless errs1.isEmpty do
    IO.println s!"FAIL: translation errors: {errs1}"
    return
  let text := (Core.formatProgram ast1).pretty
  match ← CoreReparse.parseAndTranslate text with
  | .error msg => IO.println s!"FAIL: {msg}"
  | .ok ast2 =>
    if (Core.formatProgram ast2).pretty == text then IO.println text
    else IO.println s!"FAIL: the second format differs from the first:\n{text}"

private def literals : StrataDDM.Program :=
#strata
program Core;
function f(s : cpString) : int;
function g(s : u16String) : int;
function h(s : u8String) : int;
function k(s : u32String) : int;
function e(s : string, t : smtString) : int;
procedure P()
{
  check [cp]: f(cp"a😀\u{d800}") == f(cp"\x{10ffff}\u{30000}");
  check [u16]: g(u16"a😀\u{d800}") == g(u16"\x{ffff}\x{d83d}");
  check [u8]: h(u8"café") == h(u8"\x{ff}\x{80}");
  check [u32]: k(u32"\x{ffffffff}😀") == k(u32"\u{d800}");
  check [smt]: e("a", "\u{2ffff}") == 0;
};
#end

-- Each literal keeps its carrier and its elements: the `u16` pair prints as the code point it
-- encodes, the `u8` bytes of `é` as `é`, and a `u32` unit above `0x10FFFF` or a surrogate as
-- `\x{…}`. The type `string` prints as `smtString`.
/--
info: program Core;

function f (s : cpString) : int;
function g (s : u16String) : int;
function h (s : u8String) : int;
function k (s : u32String) : int;
function e (s : smtString, t : smtString) : int;
procedure P ()
{
  check [cp]: f(cp"a😀\u{d800}") == f(cp"\u{10ffff}\u{30000}");
  check [u16]: g(u16"a😀\u{d800}") == g(u16"\u{ffff}\u{d83d}");
  check [u8]: h(u8"café") == h(u8"\x{ff}\x{80}");
  check [u32]: k(u32"\x{ffffffff}😀") == k(u32"\x{d800}");
  check [smt]: e("a", "\u{2ffff}") == 0;
};
-/
#guard_msgs in
#eval roundtrip literals

-- The program survives Ion, and translates to the same Core program.
/-- info: true -/
#guard_msgs in
#eval do
  match StrataDDM.Program.fromIon literals.dialects literals.dialect literals.toIon with
  | .error e => IO.println e
  | .ok p =>
    let fmt (q : StrataDDM.Program) :=
      (Core.formatProgram (TransM.run Inhabited.default (translateProgram q)).fst).pretty
    IO.println (p == literals && fmt p == fmt literals)

/-- The elements of the string constants of `p`, in order, with their carriers. -/
private def stringConsts (p : StrataDDM.Program) : List (String × List Nat) :=
  let (ast, _) := TransM.run Inhabited.default (translateProgram p)
  ast.decls.flatMap fun d => (Core.Statements.allExprs d.statements).flatMap fun e =>
    e.getConsts.filterMap fun
      | .strConst c s => some (strTyName c, s.val)
      | _ => none

-- The values the literals translate to: `u16"😀"` is the units of the pair, `u8"é"` its UTF-8
-- bytes, and `cp"😀"` and `u32"😀"` the one code point.
/--
info: [("cpString", [97, 128512, 55296]), ("cpString", [1114111, 196608]), ("u16String", [97, 55357, 56832, 55296]),
  ("u16String", [65535, 55357]), ("u8String", [99, 97, 102, 195, 169]), ("u8String", [255, 128]),
  ("u32String", [4294967295, 128512]), ("u32String", [55296]), ("string", [97]), ("string", [196607])]
-/
#guard_msgs in
#eval stringConsts literals

/-! ## The generated functions agree with the list functions -/

/-- A value of an argument or result of a string function. -/
inductive V where
  | s (l : List Nat)
  | i (n : Int)
  | b (x : Bool)
  deriving BEq, Repr

/-- `v` as Lean writes the list, the integer or the Boolean. -/
private def V.show : V → String
  | .s l => toString l
  | .i n => toString n
  | .b x => toString x

/-- The Core literal of `v` at carrier `c`, if `v` is a string of `c` or a number. -/
private def lit (c : Str.Carrier) : V → Option Core.Expression.Expr
  | .s l => (Str.StrOf.ofList? c l).map fun s => .const Core.valueLoc (.strConst c s)
  | .i n => some (.intConst Core.valueLoc n)
  | .b x => some (.boolConst Core.valueLoc x)

/-- The value of a literal result at carrier `c`. -/
private def unlit (c : Str.Carrier) : Core.Expression.Expr → Option V
  | .const _ (.strConst d s) => if d = c then some (.s s.val) else none
  | .const _ (.intConst n) => some (.i n)
  | .const _ (.boolConst x) => some (.b x)
  | _ => none

/-- The list function of `Strata.Str` that the operation `op` of carrier `c` stands for, applied
    to `args`. -/
private def model (c : Str.Carrier) (op : String) (args : List V) : Option V :=
  match op, args with
  | "Length", [.s a] => some (.i (Str.len a))
  | "Concat", [.s a, .s b] => some (.s (Str.concat a b))
  | "Substr", [.s a, .i x, .i n] => some (.s (Str.substr a x n))
  | "At", [.s a, .i x] => some (.s (Str.charAt a x))
  | "IndexOf", [.s a, .s b, .i x] => some (.i (Str.indexOf a b x))
  | "Contains", [.s a, .s b] => some (.b (Str.contains a b))
  | "PrefixOf", [.s a, .s b] => some (.b (Str.prefixOf a b))
  | "SuffixOf", [.s a, .s b] => some (.b (Str.suffixOf a b))
  | "Replace", [.s a, .s b, .s d] => some (.s (Str.replace a b d))
  | "Lt", [.s a, .s b] => some (.b (Str.lt a b))
  | "Le", [.s a, .s b] => some (.b (Str.le a b))
  | "ToCode", [.s a] => some (.i (Str.toCode a))
  | "FromCode", [.i n] => some (.s (Str.fromCode c n))
  | "ToInt", [.s a] => some (.i (Str.toInt a))
  | "FromInt", [.i n] => some (.s (Str.fromInt n))
  | _, _ => none

/-- The edge-case strings of carrier `c`: the empty string, short ones, the largest element, a
    lone surrogate (for the carriers that hold one), a surrogate pair, and digits. -/
private def strings (c : Str.Carrier) : List V :=
  let top := c.bound - 1
  [.s [], .s [0x61], .s [0x61, 0x62, 0x61], .s [top], .s [0x62, top]] ++
  (if c.bound > 0xDFFF then [.s [0xD800], .s [0xD83D, 0xDE00]] else []) ++
  [.s [0x31, 0x30], .s [0x30, 0x30, 0x37]]

/-- The edge-case integers of carrier `c`: negative, small, past the end of the strings, and the
    largest element of `c` and the first number past it. -/
private def ints (c : Str.Carrier) : List V :=
  [.i (-1), .i 0, .i 1, .i 2, .i 4, .i (c.bound - 1), .i c.bound]

/-- The argument lists of operation `op` at carrier `c`. -/
private def argLists (c : Str.Carrier) (op : String) : List (List V) :=
  let ss := strings c
  let is := ints c
  match op with
  | "Length" | "ToCode" | "ToInt" => ss.map ([·])
  | "FromCode" | "FromInt" => is.map ([·])
  | "At" => ss.flatMap fun a => is.map fun x => [a, x]
  | "Substr" => ss.flatMap fun a => is.flatMap fun x => is.map fun n => [a, x, n]
  | "IndexOf" => ss.flatMap fun a => ss.flatMap fun b => is.map fun x => [a, b, x]
  | "Replace" => ss.flatMap fun a => ss.flatMap fun b => ss.map fun d => [a, b, d]
  | _ => ss.flatMap fun a => ss.map fun b => [a, b]

/-- The factory name of operation `op` at carrier `c`. -/
private def factoryName (c : Str.Carrier) (op : String) : String :=
  let pfx := match c with
    | .codePoints => "CpStr" | .units => "U16Str" | .bytes => "U8Str" | .units32 => "U32Str"
    | .smt => "Str"
  s!"{pfx}.{op}"

/-- Evaluate operation `op` of carrier `c` on `args` with the function's concrete evaluator in
    `Core.Factory`, as the verifier and the interpreters do on literals. -/
private def evalOp (c : Str.Carrier) (op : String) (args : List V) : Option V := do
  let f ← Core.Factory.get? (factoryName c op)
  let ev ← f.concreteEval
  let es ← args.mapM (lit c)
  unlit c (← ev Core.valueLoc none es)

private def ops : List String :=
  ["Length", "Concat", "Substr", "At", "IndexOf", "Contains", "PrefixOf", "SuffixOf", "Replace",
    "Lt", "Le", "ToCode", "FromCode", "ToInt", "FromInt"]

/-- For each carrier, the number of argument lists on which every operation's evaluator agrees
    with the list function, or the first disagreement. -/
private def agreement : IO Unit := do
  for c in [Str.Carrier.codePoints, .units, .bytes, .units32] do
    let mut n := 0
    let mut bad : Option String := none
    for op in ops do
      for args in argLists c op do
        let got := evalOp c op args
        let want := model c op args
        if got.isNone || got != want then
          if bad.isNone then
            bad := some s!"{factoryName c op} {repr args}: got {repr got}, expected {repr want}"
        else n := n + 1
    match bad with
    | some msg => IO.println s!"{strTyName c}: FAIL {msg}"
    | none => IO.println s!"{strTyName c}: agree on {n} argument lists"

/--
info: cpString: agree on 2327 argument lists
u16String: agree on 2327 argument lists
u8String: agree on 1407 argument lists
u32String: agree on 2327 argument lists
-/
#guard_msgs in
#eval agreement

-- A few values, as the list functions give them: lengths count the carrier's elements, so the
-- pair `[0xD83D, 0xDE00]` has length 2 as `u16String` and as `cpString`, where it is two lone
-- surrogates; `from_code` is empty past the carrier; `at` past the end is empty.
/--
info: [some "2", some "2", some "[]", some "[255]", some "[]", some "7", some "true"]
-/
#guard_msgs in
#eval [evalOp .units "Length" [.s [0xD83D, 0xDE00]], evalOp .codePoints "Length" [.s [0xD83D, 0xDE00]],
  evalOp .bytes "FromCode" [.i 0x100], evalOp .bytes "FromCode" [.i 0xFF],
  evalOp .units32 "At" [.s [1, 2], .i 2], evalOp .codePoints "ToInt" [.s [0x30, 0x30, 0x37]],
  evalOp .units "Lt" [.s [0xD83D], .s [0xFFFF]]].map (·.map V.show)

/-! ## Every generated function has its surface syntax

Each carrier's operations are written `cpstr.len`, `u16str.concat`, … (the carrier's surface prefix
and the operation's surface name of `Core.StrCarrierSpecs` and `Core.StrOpSpecs`, the table the
factory functions are generated from), and so are the validity predicates and the conversions
(`str.scalar`, `cpstr.encode_utf8`, …, from `Core.StrExtraSpecs`). A program that calls every one
of them parses, translates each call to its factory function, type-checks, and formats back to
the same text. -/

/-- The parameter of the type of the carrier whose Lean prefix is `p`. -/
private def param (p : String) : String × String :=
  match p with
  | "str" => ("e", "smtString") | "cpStr" => ("a", "cpString") | "u16Str" => ("b", "u16String")
  | "u8Str" => ("c", "u8String") | _ => ("d", "u32String")

/-- A call of operation `op` of carrier `cs`, on the parameter `v` of its string type and the
    integer parameter `i`, in an assertion that type-checks. -/
private def call (cs : Core.StrCarrierSpec) (v : String) (op : Core.StrOpSpec) : String :=
  let f := s!"{cs.surfacePrefix}.{op.surface}"
  match op.surface with
  | "len" | "to_code" | "to_int" => s!"{f}({v}) == i"
  | "concat" => s!"{f}({v}, {v}) == {v}"
  | "substr" => s!"{f}({v}, i, i) == {v}"
  | "at" => s!"{f}({v}, i) == {v}"
  | "indexof" => s!"{f}({v}, {v}, i) == i"
  | "replace" => s!"{f}({v}, {v}, {v}) == {v}"
  | "from_code" | "from_int" => s!"{f}(i) == {v}"
  | _ => s!"{f}({v}, {v})"

/-- A call of the predicate or conversion `spec`, in an assertion that type-checks. -/
private def callExtra (spec : Core.StrExtraSpec) : String :=
  let f := s!"{(Core.strCarrierSpec! spec.carrier).surfacePrefix}.{spec.surface}"
  let v := (param spec.carrier).1
  match spec.kind with
  | .pred _ => s!"{f}({v})"
  | .conv _ dst _ => s!"{f}({v}) == {(param dst).1}"

/-- The text of a procedure calling every operation of every carrier other than `smt`, then every
    predicate and conversion. -/
private def everyOpText : String := Id.run do
  let params := ", ".intercalate (["str", "cpStr", "u16Str", "u8Str", "u32Str"].map fun p =>
    s!"{(param p).1} : {(param p).2}")
  let mut body := ""
  for cs in Core.StrCarrierSpecs do
    for op in Core.StrOpSpecs do
      body := body ++ s!"  check [{cs.surfacePrefix}_{op.surface}]: \
        {call cs (param cs.leanPrefix).1 op};\n"
  for spec in Core.StrExtraSpecs do
    body := body ++ s!"  check [{spec.carrier}_{spec.surface}]: {callExtra spec};\n"
  return s!"program Core;\n\nprocedure P ({params}, i : int)\n\{\n{body}};\n"

/-- The names of the operators `p` applies. -/
private def opNames (p : Core.Program) : List String :=
  p.decls.flatMap fun d =>
    (Core.Statements.allExprs d.statements).flatMap fun e => e.getOps.map (·.name)

/-- info: ok: 101 calls, each of a different generated function, and the same text formatted -/
#guard_msgs in
#eval show IO Unit from do
  match ← CoreReparse.parseAndTranslate everyOpText with
  | .error msg => IO.println s!"FAIL: {msg}"
  | .ok prog =>
    let generated := (Core.StrCarrierSpecs.toList.flatMap fun cs =>
      Core.StrOpSpecs.toList.map fun op => s!"{cs.factoryPrefix}.{op.opName}") ++
      Core.StrExtraSpecs.toList.map (·.factoryName)
    let called := (opNames prog).filter (generated.contains ·)
    unless called == generated do
      IO.println s!"FAIL: the calls translate to {called}"
      return
    match Core.typeCheck .quiet prog with
    | .error _ => IO.println "FAIL: the program does not type-check"
    | .ok _ =>
      let text := (Core.formatProgram prog).pretty
      match ← CoreReparse.parseAndTranslate text with
      | .error msg => IO.println s!"FAIL: {msg}"
      | .ok prog2 =>
        if (Core.formatProgram prog2).pretty == text then
          IO.println s!"ok: {called.length} calls, each of a different generated function, \
            and the same text formatted"
        else IO.println s!"FAIL: the formatted program reads back differently:\n{text}"

/-! ## The predicates and conversions agree with their Lean definitions

Each predicate's evaluator gives the list predicate of `Strata.Str` on its argument. Each
conversion's evaluator gives the list conversion of `Strata.Str` when the conversion's
precondition holds, and folds nothing otherwise (the call stays, with its precondition an
obligation). -/

/-- The carrier whose Lean prefix is `p`. -/
private def carrierOf (p : String) : Str.Carrier :=
  match p with
  | "str" => .smt | "cpStr" => .codePoints | "u16Str" => .units | "u8Str" => .bytes
  | _ => .units32

/-- The list function `spec` stands for, and its precondition: the value the evaluator must
    give, and whether it must give one. -/
private def modelExtra (spec : Core.StrExtraSpec) (l : List Nat) : Option V × Bool :=
  match spec.opName with
  | "Scalar" => (some (.b (Str.scalar l)), true)
  | "InSmt" => (some (.b (Str.inSmt l)), true)
  | "EscOnly" => (some (.b (Str.escOnly l)), true)
  | "Ascii" => (some (.b (Str.ascii l)), true)
  | "Latin1" => (some (.b (Str.latin1 l)), true)
  | "NoAstralHigh" => (some (.b (Str.noAstralHigh l)), true)
  | "NoPairing" => (some (.b (Str.noPairing l)), true)
  | "WfUtf16" => (some (.b (Str.wfUtf16 l)), true)
  | "WfUtf8" => (some (.b (Str.wfUtf8 l)), true)
  | "WfUtf8Pass" => (some (.b (Str.wfUtf8Pass l)), true)
  | "FitsU16" => (some (.b (Str.fitsUnits l)), true)
  | "FitsCp" => (some (.b (Str.fitsCodePoints l)), true)
  | "WidenCp" | "WidenU16" | "WidenU32" => (some (.s l), true)
  | "CastSmt" => (some (.s l), Str.inSmt l)
  | "CastU8" => (some (.s l), Str.latin1 l)
  | "CastU16" => (some (.s l), Str.fitsUnits l)
  | "CastCp" => (some (.s l), Str.fitsCodePoints l)
  | "EncodeUtf16" => (some (.s (Str.encodeUtf16 l)), true)
  | "DecodeUtf16" => (some (.s (Str.decodeUtf16 l)), true)
  | "EncodeUtf8" => (some (.s (Str.encodeUtf8 l)), Str.scalar l)
  | "EncodeUtf8Pass" => (some (.s (Str.encodeUtf8 l)), true)
  | "EncodeUtf8Esc" => (some (.s (Str.encodeUtf8Esc l)), Str.escOnly l)
  | "DecodeUtf8" => (some (.s (Str.decodeUtf8 l)), Str.wfUtf8 l)
  | "DecodeUtf8Pass" => (some (.s (Str.decodeUtf8Pass l)), Str.wfUtf8Pass l)
  | "DecodeUtf8Esc" => (some (.s (Str.decodeUtf8Esc l)), true)
  | _ => (none, true)

/-- The edge-case strings of the carrier whose Lean prefix is `p`, for the predicates and
    conversions: those of `strings`, and the ones a conversion treats specially. -/
private def extraStrings (p : String) : List (List Nat) :=
  let c := carrierOf p
  ((strings c).filterMap fun | .s l => some l | _ => none) ++
  match p with
  | "str" => [[0xDC80], [0xD83D, 0xDE00], [0x2FFFF]]
  | "cpStr" => [[0x30000], [0x10FFFF], [0xDC80, 0xDCFF], [0xDC7F], [0xE9], [0x1F600],
      [0xD83D, 0xDE00], [0xDE00, 0xD83D], [0xD880]]
  | "u16Str" => [[0xD83D, 0xDE00], [0xDE00, 0xD83D], [0xFF], [0x100], [0xD880, 0xDC00]]
  | "u8Str" => [[0xC3, 0xA9], [0xED, 0xA0, 0x80], [0xED, 0xA0, 0xBD, 0xED, 0xB8, 0x80],
      [0xF0, 0x9F, 0x98, 0x80], [0xC0, 0xAF], [0xE2, 0x82, 0x61], [0xFF, 0xFE]]
  | _ => [[0x10FFFF], [0x110000], [0xFFFF], [0x10000], [0xFFFFFFFF], [0x2FFFF], [0x30000]]

/-- Evaluate the predicate or conversion `spec` on `l` with its concrete evaluator in
    `Core.Factory`. -/
private def evalExtra (spec : Core.StrExtraSpec) (l : List Nat) : Option V := do
  let f ← Core.Factory.get? spec.factoryName
  let ev ← f.concreteEval
  let src := carrierOf spec.carrier
  let arg ← lit src (.s l)
  let dst := match spec.kind with | .conv _ d _ => carrierOf d | .pred _ => src
  unlit dst (← ev Core.valueLoc none [arg])

/-- The number of predicate and conversion calls on which the evaluator agrees with the Lean
    definitions, or the first disagreement. -/
private def extraAgreement : IO Unit := do
  let mut n := 0
  for spec in Core.StrExtraSpecs do
    for l in extraStrings spec.carrier do
      let got := evalExtra spec l
      let (want, defined) := modelExtra spec l
      let ok := if defined then got.isSome && got == want else got.isNone
      if ok then n := n + 1
      else
        IO.println s!"FAIL {spec.factoryName} {l}: got {repr got}, expected {repr want} \
          (precondition {defined})"
        return
  IO.println s!"agree on {n} calls"

/-- info: agree on 630 calls -/
#guard_msgs in
#eval extraAgreement

-- A few values, as Python gives them: `é😀` is six UTF-8 bytes; the two lone surrogates
-- `[0xD83D, 0xDE00]` are six bytes under `surrogatepass`, while `😀` is four; the encoded
-- surrogate `ED A0 80` decodes under `surrogatepass` and escapes byte by byte under
-- `surrogateescape`; the UTF-16 units of `😀` decode to it; and strict UTF-8 does not fold on a
-- lone surrogate, which its precondition `scalar` excludes.
/--
info: [some "[195, 169, 240, 159, 152, 128]", some "[237, 160, 189, 237, 184, 128]", some "[240, 159, 152, 128]",
  some "[55296]", some "[56557, 56480, 56448]", some "[128512]", none]
-/
#guard_msgs in
#eval
  let conv (c op dst : String) := evalExtra ⟨c, op, "", .conv .anonymous dst none⟩
  [conv "cpStr" "EncodeUtf8" "u8Str" [0xE9, 0x1F600],
    conv "cpStr" "EncodeUtf8Pass" "u8Str" [0xD83D, 0xDE00],
    conv "cpStr" "EncodeUtf8" "u8Str" [0x1F600],
    conv "u8Str" "DecodeUtf8Pass" "cpStr" [0xED, 0xA0, 0x80],
    conv "u8Str" "DecodeUtf8Esc" "cpStr" [0xED, 0xA0, 0x80],
    conv "u16Str" "DecodeUtf16" "cpStr" [0xD83D, 0xDE00],
    conv "cpStr" "EncodeUtf8" "u8Str" [0xD800]].map (·.map V.show)

/-! ## Programs over the new types -/

private def program : StrataDDM.Program :=
#strata
program Core;
function f(s : cpString) : int;
procedure Q(s : cpString, t : u16String, out n : int)
spec {
  ensures [lenSum]: int.ge(n, 2);
}
{
  n := int.add(cpstr.len(cpstr.concat(s, cp"é😀")), u16str.len(t));
};
procedure Lits()
{
  check [evaluated]: cpstr.len(cp"a😀\u{e0001}") == 3 && u16str.len(u16"a😀") == 3;
  assume [h]: f(cp"a\u{e0001}b") == 1;
  check [overCp]: f(cp"a\u{e0001}b") == 1;
};
procedure Conversions()
{
  check [utf8Len]: u8str.len(cpstr.encode_utf8(cp"é😀")) == 6;
  check [roundTrip]: cpstr.cast_smt(str.widen_cp("a\u{d800}")) == "a\u{d800}";
  check [outside]: cpstr.cast_smt(cp"\u{30000}") == "";
  check [passSurrogate]: u8str.decode_utf8_pass(u8"\x{ed}\x{a0}\x{80}") == cp"\u{d800}";
  check [passBad]: u8str.decode_utf8_pass(u8"\x{ff}") == cp"\u{fffd}";
};
procedure Unrelated()
{
  check [plain]: str.len("ab") == 2;
};
#end

-- The program type-checks: the operations of each carrier take and give that carrier's strings.
/--
info: [Strata.Core] Type checking succeeded.

type checked
-/
#guard_msgs in
#eval match Strata.typeCheck Inhabited.default program with
  | .ok _ => IO.println "type checked"
  | .error e => IO.println (toString e.message)

private def mixed : StrataDDM.Program :=
#strata
program Core;
procedure M(t : u16String)
{
  check [mixed]: cpstr.len(t) == 0;
};
#end

-- The types do not mix: `cpstr.len` of a `u16String` is a type error.
/--
info: Procedure 'M': Impossible to unify (arrow cpString int) with (arrow u16String _).
First mismatch: cpString with u16String.
-/
#guard_msgs in
#eval match Strata.typeCheck Inhabited.default mixed with
  | .ok _ => IO.println "type checked"
  | .error e => IO.println (toString e.message)

-- `evaluated` is decided by evaluating the functions on their literals, and `overCp`, equal to
-- the assumption `h` before it on its path, without a solver. `lenSum` (over the parameters
-- `s : cpString` and `t : u16String`) has values of those types in its obligation, which
-- `stringsToSmt` writes as SMT-LIB strings: it passes, and so does `plain`. In `Conversions`, each call
-- of a conversion with a precondition (`cpstr.encode_utf8` needs `scalar`, `cpstr.cast_smt`
-- needs `in_smt`, `u8str.decode_utf8_pass` needs `wf_utf8_pass`) gets the obligation
-- `…_calls_…`: those of `utf8Len`, `roundTrip` and `passSurrogate` (the bytes of U+D800, which
-- `surrogatepass` reads) hold and the assertions are evaluated. U+30000 is not in SMT-LIB's
-- alphabet, and `0xFF` starts no UTF-8 sequence, where CPython's `surrogatepass` raises, so the
-- preconditions of `outside` and `passBad` fail, and each call, which the evaluator does not
-- fold outside its precondition, leaves the conversion in the assertion. Neither does
-- `stringsToSmt`, which reads the call through an uninterpreted function: both are unknown.
/--
info:

Obligation assert_outside_calls_CpStr.CastSmt_0: failed!

Result obtained during evaluation.


Obligation assert_passBad_calls_U8Str.DecodeUtf8Pass_0: failed!

Result obtained during evaluation.
---
info:
Obligation: lenSum
Property: assert
Result: ✅ pass

Obligation: evaluated
Property: assert
Result: ✅ pass

Obligation: overCp
Property: assert
Result: ✅ pass

Obligation: assert_utf8Len_calls_CpStr.EncodeUtf8_0
Property: assert
Result: ✅ pass

Obligation: utf8Len
Property: assert
Result: ✅ pass

Obligation: assert_roundTrip_calls_CpStr.CastSmt_0
Property: assert
Result: ✅ pass

Obligation: roundTrip
Property: assert
Result: ✅ pass

Obligation: assert_outside_calls_CpStr.CastSmt_0
Property: assert
Result: ❌ fail

Obligation: outside
Property: assert
Result: ❓ unknown

Obligation: assert_passSurrogate_calls_U8Str.DecodeUtf8Pass_0
Property: assert
Result: ✅ pass

Obligation: passSurrogate
Property: assert
Result: ✅ pass

Obligation: assert_passBad_calls_U8Str.DecodeUtf8Pass_0
Property: assert
Result: ❌ fail

Obligation: passBad
Property: assert
Result: ❓ unknown

Obligation: plain
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify program (options := Core.VerifyOptions.quiet)

private def predicates : StrataDDM.Program :=
#strata
program Core;
procedure P(s : string)
{
  assume [h]: str.ascii(s);
  check [asciiLatin1]: str.latin1(s);
};
procedure C(s : string)
{
  assume [hc]: str.ascii(s);
  cover [nonLatin]: str.len(s) == 1 && !str.latin1(s);
  cover [nonAscii]: str.len(s) == 1 && str.at(s, 0) == "\u{ff}";
};
procedure Unrelated()
{
  check [plain]: str.len("ab") == 2;
};
#end

-- The validity predicates have no SMT encoding yet, over SMT-LIB's strings too: an obligation
-- that applies one to a value that is not a literal gets an encoding error, and the program's
-- other obligations their verdicts. `asciiLatin1` holds and the two covers are unreachable, since
-- every ASCII string is Latin-1, so no verdict but an error is sound until they are encoded.
/--
info:
Obligation: asciiLatin1
Property: assert
Result: 🚨 SMT Encoding Error! SMT encoding: the string function Str.Latin1 has no SMT encoding yet

Obligation: nonLatin
Property: cover
Result: 🚨 SMT Encoding Error! SMT encoding: the string function Str.Latin1 has no SMT encoding yet

Obligation: nonAscii
Property: cover
Result: 🚨 SMT Encoding Error! SMT encoding: the string function Str.Ascii has no SMT encoding yet

Obligation: plain
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify predicates (options := Core.VerifyOptions.quiet)

private def boxed : StrataDDM.Program :=
#strata
program Core;
datatype Box () { MkBox(v : cpString) };
datatype Pair () { MkPair(a : Box, n : int) };
procedure Two(a : Box, b : Box)
{
  check [boxEq]: a == b;
};
procedure Nested(p : Pair, q : Pair)
{
  check [nestedEq]: p == q;
};
procedure Unrelated()
{
  check [plain]: str.len("ab") == 2;
};
#end

-- A datatype holding a string of another carrier, directly (`Box`) or through another datatype
-- (`Pair`), is translated by `stringsToSmt`, its fields written as SMT-LIB strings: its
-- obligations are decided, and a variable of it is constrained by its membership predicate, so
-- a counterexample is one of source values and reported.
/--
info:
Obligation: boxEq
Property: assert
Result: ❌ fail

Obligation: nestedEq
Property: assert
Result: ❌ fail

Obligation: plain
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify boxed (options := Core.VerifyOptions.quiet)

private def mutualBoxed : StrataDDM.Program :=
#strata
program Core;
datatype Tree { Leaf(n : int), Node(kids : Forest) }
datatype Forest { FNil(), FCons(head : Tree, tail : Forest, tag : cpString) };
datatype IntList { INil(), ICons(hd : int, tl : IntList) };
procedure Trees(t : Tree, u : Tree)
{
  check [treeEq]: t == u;
};
procedure Ints(l : IntList, m : IntList)
{
  assume [same]: l == m;
  check [intsEq]: m == l;
};
#end

-- `Tree` holds a `cpString` only through `Forest`, declared after it in the same mutual block,
-- so it is read as holding one too; a recursive datatype with no such string, `IntList`, is
-- encoded as it is.
/--
info:
Obligation: treeEq
Property: assert
Result: ❓ unknown

Obligation: intsEq
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify mutualBoxed (options := Core.VerifyOptions.quiet)

private def boxedGraph : StrataDDM.Program :=
#strata
program Core;
datatype Box () { MkBox(v : cpString) };
datatype SList () { SNil(), SCons(h : Box, t : SList) };
datatype Table () { MkTable(m : Map int Box) };
datatype Opt (a : Type) { None(), Some(v : a) };
procedure Recursive(a : SList, b : SList)
{
  check [listEq]: a == b;
};
procedure ThroughMap(t : Table, u : Table)
{
  check [tableEq]: t == u;
};
procedure ThroughArg(o : Opt Box, p : Opt Box)
{
  check [optBoxEq]: o == p;
};
procedure Clean(o : Opt int, p : Opt int)
{
  assume [same]: o == p;
  check [optIntEq]: p == o;
};
#end

-- A datatype holds a string of another carrier through a recursive field (`SList`), through
-- the argument of a type constructor in a field (`Table`), or through a type argument
-- (`Opt Box`), and each obligation over it is decided: `SList` and `Table` are translated, and so
-- is the instance `Opt Box` of the generic `Opt`, at the translated `Box`; an instance without such
-- a string (`Opt int`) is encoded as it is.
/--
info:
Obligation: listEq
Property: assert
Result: ❓ unknown

Obligation: tableEq
Property: assert
Result: ❓ unknown

Obligation: optBoxEq
Property: assert
Result: ❓ unknown

Obligation: optIntEq
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify boxedGraph (options := Core.VerifyOptions.quiet)

private def keptBoxed : StrataDDM.Program :=
#strata
program Core;
datatype Box () { MkBox(v : cpString, f : cpString -> int) };
datatype Pair () { MkPair(a : Box, n : int) };
datatype Tree { Leaf(n : int), Node(kids : Forest) }
datatype Forest { FNil(), FCons(head : Tree, tail : Forest, tag : Box) };
procedure Two(a : Box, b : Box)
{
  check [boxEq]: a == b;
};
procedure Nested(p : Pair, q : Pair)
{
  check [nestedEq]: p == q;
};
procedure Trees(t : Tree, u : Tree)
{
  check [treeEq]: t == u;
};
#end

-- A datatype `stringsToSmt` keeps as it is (`Box`, whose field `cpString -> int` is one at which
-- equality is not decided on the encodings) fails the run: no obligation, those over `Pair` or
-- `Tree` (through `Forest`, declared after it in the same mutual block) included, gets a
-- verdict.
/--
error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: Box
-/
#guard_msgs in
#eval Core.verify keptBoxed (options := Core.VerifyOptions.quiet)

-- A nondeterministic slot of each string type gets that type's empty string as its default in
-- the Core interpreter, as `string` does.
#guard [Strata.Str.Carrier.smt, .codePoints, .units, .bytes, .units32].all fun c =>
  Core.defaultCanonicalValue (Lambda.LMonoTy.strOf c) ==
    some (.strConstOf default c (Strata.Str.StrOf.empty c))

end Strata.Test.CarrierStrings

end
