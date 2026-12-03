/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.GOTO.Expr
import Strata.Languages.Core.CoreOp
import Strata.Languages.Core.Factory
public import Strata.DL.Lambda.LExprT

public section
namespace Lambda

/-! # Lambda-to-GOTO expression and type translation

## Known limitations

### Type mapping (`LMonoTy.toGotoType`)
The following types are not yet handled (will return an error):
- `.arrow` — function types
- `.tvar` — type variables
- `.forAll` — polymorphic types

### Expression mapping (`LExprT.toGotoExpr`, `LExpr.toGotoExprCtx`)
The following `LExpr` constructors are not yet handled:
- **`.abs`** — lambda abstractions

The following expression forms are only handled in `toGotoExprCtx` (used for
Core mono-typed expressions) but not in `toGotoExpr` (used for type-inferred
expressions):
- **`.bvar`** — bound variables (de Bruijn indices)
- **`.quant`** — quantified expressions
- **`.ite`** — conditional expressions

### Operator mapping (`fnToGotoID`)
The following Core operators fall through to the `functionApplication` catch-all,
producing uninterpreted function calls in the GOTO output. CBMC may or may not
handle these correctly.

**Integer**: (none — all integer operators are now handled)
**Real**: (none — all real operators are now handled)
**String**: `Str.Lt`, `Str.Le`, `Str.ToCode`, `Str.FromCode`, `Str.FromInt`, `Str.ToInt`
  (CBMC 6.11 has no SMT-LIB built-in for them; see `cbmcUninterpretedStringOps`)
**Bitvector**: `Bv{8,16,32,64}.Extract_{hi}_{lo}` maps to GOTO `extractbits`; the
  lower bit index is parsed from the operator name and emitted as a constant operand.
**Map**: `Map.const`
**Regex**: (none — all regular-expression operators map to CBMC 6.11 built-ins)

### Temporarily rejected string operators
`Str.Contains` and `Str.IndexOf` are rejected by the CBMC 6.11 translation
because their native built-ins abort stock CBMC 6.11.0's simplifier on native
string operands. The rejection is tracked by the capability probe for
https://github.com/diffblue/cbmc/pull/9133. `Str.At(s, i)` remains supported as
`substring(s, i, 1)`, which is SMT-LIB's definition of `str.at` and agrees with
Core's evaluator out of range.

### String constant restrictions
A string constant containing a lone surrogate, a non-ASCII code point or a
backslash followed by `u` is a translation error. CBMC 6.11's text
representation cannot hold a lone surrogate, and its SMT2 printer changes the meaning of the
other forms by printing each non-ASCII UTF-8 byte as one SMT-LIB code point
and reading a raw `\u` prefix as an escape. The string types other than
SMT-LIB's (`cpString`, `u16String`, `u8String`, `u32String`), their constants,
and the string validity predicates and conversions are also translation errors.

### Operand restrictions
`Re.Loop(r, lo, hi)` translates only when `lo` and `hi` are natural-number
literals no greater than `2^32 - 1` in the translated expression; any other
bound is a translation error (see `reLoopBoundsOk`).
-/
open Std (ToFormat Format format)
-------------------------------------------------------------------------------

/-- The error for a string type whose carrier has no GOTO representation. -/
def strCarrierTypeError (carrier : Strata.Str.Carrier) : Format :=
  f!"[toGotoType] the string type {strTyName carrier} is not supported; only SMT-LIB's strings are"

def LMonoTy.toGotoType (ty : LMonoTy) : Except Format CProverGOTO.Ty :=
  match ty with
  | .bitvec n => .ok (CProverGOTO.Ty.UnsignedBV n)
  | .int => .ok .Integer
  | .bool => .ok .Boolean
  | .string => .ok .String
  -- Only SMT-LIB's strings have a GOTO type so far; a value of another string type is refused, as
  -- the SMT encoder refuses it, rather than sent to CBMC as an opaque struct.
  | .cpString => .error (strCarrierTypeError .codePoints)
  | .u16String => .error (strCarrierTypeError .units)
  | .u8String => .error (strCarrierTypeError .bytes)
  | .u32String => .error (strCarrierTypeError .units32)
  | .real => .ok .Real
  | .tcons "regex" [] => .ok .Regex
  | .tcons "Map" [_, vty] => do
    let elemTy ← toGotoType vty
    .ok (CProverGOTO.Ty.Array elemTy)
  | .tcons "arrow" _ => .error f!"[toGotoType] Function types not supported in GOTO translation"
  | .tcons name _ => .ok (CProverGOTO.Ty.StructTag name)
  | _ => .error f!"[toGotoType] Not yet implemented: {ty}"

/-- Whether `error` is the `toGotoType` refusal of a string carrier type. -/
def isStrCarrierTypeError (error : Format) : Bool :=
  let message := toString error
  [Strata.Str.Carrier.codePoints, .units, .bytes, .units32].any fun carrier =>
    message == toString (strCarrierTypeError carrier)

/-- Whether `error` is exactly the string-carrier refusal from translating one
of `types`, optionally preceded by one of the wrappers in `prefixes`. Other
`toGotoType` failures never match. Re-running `toGotoType` mirrors nested
translation order, such as `Map` translating its value type before reporting
that type's error. -/
def gotoTypeErrorMatches (types : List LMonoTy) (prefixes : List String)
    (error : Format) : Bool :=
  let message := toString error
  types.any fun ty =>
    match ty.toGotoType with
    | .ok _ => false
    | .error expected =>
      isStrCarrierTypeError expected &&
        prefixes.any fun wrapper => message == wrapper ++ toString expected

/-- The types `LExpr.toGotoExprCtx` translates with `toGotoType` in `e`:
constant types, variable annotations, quantifier binders, and operator
annotations, whose result type is the one translated when the operator is
applied. -/
def gotoExprTypes {T : LExprParams} (e : LExpr T.mono) : List LMonoTy :=
  let annotations := exprAnnotTys e
  annotations ++ annotations.map (·.destructArrow.getLast!) ++
    (LExpr.getConsts e).map (·.ty)

/-- Whether CBMC's SMT2 backend cannot encode a quantifier over `ty`. -/
def LMonoTy.isUnsupportedQuantifierBinder (ty : LMonoTy) : Bool :=
  match ty.toGotoType with
  | .ok ty => ty.isUnsupportedQuantifierBinder
  | .error _ => false

/-- Human-readable name of a quantifier kind in CBMC translation errors. -/
def quantifierKindName : QuantifierKind → String
  | .all => "universal"
  | .exist => "existential"

/-- The error for a quantifier binder type CBMC's SMT2 backend cannot encode. -/
def unsupportedQuantifierBinderError (kind : QuantifierKind) (ty : String) : Format :=
  f!"{quantifierKindName kind} quantifier binder type {ty} cannot be encoded by CBMC's SMT2 backend"

/-- Find a universal quantifier whose binder type CBMC's SMT2 backend cannot
encode. Quantifier triggers are ignored because the GOTO translation does not
emit them. -/
partial def LExpr.findUnsupportedUniversalQuantifierBinder? {TBase : LExprParams} :
    LExpr TBase.mono → Option LMonoTy
  | .quant _ .all _ (some ty) _ body =>
    if ty.isUnsupportedQuantifierBinder then some ty
    else body.findUnsupportedUniversalQuantifierBinder?
  | .quant _ _ _ _ _ body => body.findUnsupportedUniversalQuantifierBinder?
  | .abs _ _ _ body => body.findUnsupportedUniversalQuantifierBinder?
  | .app _ fn arg =>
    fn.findUnsupportedUniversalQuantifierBinder?.orElse
      (fun _ => arg.findUnsupportedUniversalQuantifierBinder?)
  | .ite _ c t e =>
    c.findUnsupportedUniversalQuantifierBinder?.orElse fun _ =>
      t.findUnsupportedUniversalQuantifierBinder?.orElse fun _ =>
        e.findUnsupportedUniversalQuantifierBinder?
  | .eq _ lhs rhs =>
    lhs.findUnsupportedUniversalQuantifierBinder?.orElse
      (fun _ => rhs.findUnsupportedUniversalQuantifierBinder?)
  | _ => none

/-- Whether `e` contains a universal quantifier whose binder type CBMC's SMT2
backend cannot encode. -/
def LExpr.hasUnsupportedQuantifierTypes {TBase : LExprParams}
    (e : LExpr TBase.mono) : Bool :=
  e.findUnsupportedUniversalQuantifierBinder?.isSome

/-- Find an existential quantifier whose binder type CBMC's SMT2 backend
cannot encode. Quantifier triggers are ignored because the GOTO translation
does not emit them. -/
partial def LExpr.findUnsupportedExistentialQuantifierBinder? {TBase : LExprParams} :
    LExpr TBase.mono → Option LMonoTy
  | .quant _ .exist _ (some ty) _ body =>
    if ty.isUnsupportedQuantifierBinder then some ty
    else body.findUnsupportedExistentialQuantifierBinder?
  | .quant _ _ _ _ _ body => body.findUnsupportedExistentialQuantifierBinder?
  | .abs _ _ _ body => body.findUnsupportedExistentialQuantifierBinder?
  | .app _ fn arg =>
    fn.findUnsupportedExistentialQuantifierBinder?.orElse
      (fun _ => arg.findUnsupportedExistentialQuantifierBinder?)
  | .ite _ c t e =>
    c.findUnsupportedExistentialQuantifierBinder?.orElse fun _ =>
      t.findUnsupportedExistentialQuantifierBinder?.orElse fun _ =>
        e.findUnsupportedExistentialQuantifierBinder?
  | .eq _ lhs rhs =>
    lhs.findUnsupportedExistentialQuantifierBinder?.orElse
      (fun _ => rhs.findUnsupportedExistentialQuantifierBinder?)
  | _ => none

def LExprT.getGotoType {T : LExprParamsT} (e : LExprT T) :
    Except Format CProverGOTO.Ty := do
  let ty := LExpr.toLMonoTy e
  ty.toGotoType


/-- The error for `Str.Contains`, whose CBMC 6.11.0 built-in aborts during simplification. -/
def strContainsError : Format :=
  "Str.Contains cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's \
  simplifier (https://github.com/diffblue/cbmc/pull/9133)"

/-- The error for `Str.IndexOf`, whose CBMC 6.11.0 built-in aborts during simplification. -/
def strIndexOfError : Format :=
  "Str.IndexOf cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's \
  simplifier (https://github.com/diffblue/cbmc/pull/9133)"

/-- The error for a validity predicate or a conversion of strings, which has no GOTO meaning
yet, over SMT-LIB's strings too. -/
def strExtraError (fn : String) : Format :=
  f!"[fnToGotoID] the string function {fn} is not supported"

/-- The error for a string of a carrier other than SMT-LIB's, which has no GOTO type. -/
def strCarrierError (c : Strata.Str.Carrier) : Format :=
  f!"[toGotoExpr] the string type {strTyName c} is not supported; only SMT-LIB's strings are"

/-- The error for a string constant that CBMC's text representation cannot hold. -/
def strLoneSurrogateError : Format :=
  "[toGotoExpr] a string with a lone surrogate (U+D800-U+DFFF) is not supported: \
    CBMC's strings are text"

private def hasBackslashU : List Nat → Bool
  | 0x5c :: 0x75 :: _ => true
  | _ :: rest => hasBackslashU rest
  | [] => false

/-- The error for an SMT-LIB string constant whose meaning CBMC 6.11's SMT2 printer changes.
CBMC prints a non-ASCII UTF-8 byte as one SMT-LIB code point and copies a raw `\u` prefix as
an escape, so either form could make CBMC prove a property false in Core. -/
def cbmcStringConstantError? (s : Strata.SmtStr) : Option Format :=
  if s.cps.any (fun n => 0x80 ≤ n) then
    some "string constants with non-ASCII code points are not supported by the CBMC 6.11 \
      translation because CBMC changes their SMT-LIB meaning"
  else if hasBackslashU s.cps then
    some "string constants containing a backslash followed by 'u' are not supported by the \
      CBMC 6.11 translation because CBMC reads them as SMT-LIB escapes"
  else none

def fnToGotoID (fn : String) : Except Format CProverGOTO.Expr.Identifier :=
  open Core in
  match CoreOp.ofString fn with
  -- Bitvector operations
  | .bv ⟨_, .Add⟩ | .bv ⟨_, .SafeAdd⟩ | .bv ⟨_, .SafeUAdd⟩ => .ok (.multiary .Plus)
  | .bv ⟨_, .Sub⟩ | .bv ⟨_, .SafeSub⟩ | .bv ⟨_, .SafeUSub⟩ => .ok (.binary .Minus)
  | .bv ⟨_, .Mul⟩ | .bv ⟨_, .SafeMul⟩ | .bv ⟨_, .SafeUMul⟩ => .ok (.multiary .Mult)
  | .bv ⟨_, .Neg⟩ | .bv ⟨_, .SafeNeg⟩ | .bv ⟨_, .SafeUNeg⟩ => .ok (.unary .UnaryMinus)
  | .bv ⟨_, .UDiv⟩ | .bv ⟨_, .SDiv⟩ | .bv ⟨_, .SafeSDiv⟩ => .ok (.binary .Div)
  | .bv ⟨_, .UMod⟩ | .bv ⟨_, .SMod⟩ | .bv ⟨_, .SafeSMod⟩ => .ok (.binary .Mod)
  | .bv ⟨_, .Not⟩ => .ok (.unary .Bitnot)
  | .bv ⟨_, .And⟩ => .ok (.binary .Bitand)
  | .bv ⟨_, .Or⟩ => .ok (.binary .Bitor)
  | .bv ⟨_, .Xor⟩ => .ok (.binary .Bitxor)
  | .bv ⟨_, .Shl⟩ => .ok (.binary .Shl)
  | .bv ⟨_, .UShr⟩ => .ok (.binary .Lshr)
  | .bv ⟨_, .SShr⟩ => .ok (.binary .Ashr)
  | .bv ⟨_, .Concat⟩ => .ok (.binary .Concatenation)
  | .bv ⟨_, .ULt⟩ | .bv ⟨_, .SLt⟩ => .ok (.binary .Lt)
  | .bv ⟨_, .ULe⟩ | .bv ⟨_, .SLe⟩ => .ok (.binary .Le)
  | .bv ⟨_, .UGt⟩ | .bv ⟨_, .SGt⟩ => .ok (.binary .Gt)
  | .bv ⟨_, .UGe⟩ | .bv ⟨_, .SGe⟩ => .ok (.binary .Ge)
  | .bvExtract .. => .ok (.binary .Extractbits)
  -- Overflow predicates
  | .bv ⟨_, .SAddOverflow⟩ | .bv ⟨_, .UAddOverflow⟩ => .ok (.binary .PlusOverflow)
  | .bv ⟨_, .SSubOverflow⟩ | .bv ⟨_, .USubOverflow⟩ => .ok (.binary .MinusOverflow)
  | .bv ⟨_, .SMulOverflow⟩ | .bv ⟨_, .UMulOverflow⟩ => .ok (.binary .MultOverflow)
  | .bv ⟨_, .SNegOverflow⟩ | .bv ⟨_, .UNegOverflow⟩ => .ok (.unary .UnaryMinusOverflow)
  | .bv ⟨_, .SDivOverflow⟩ => .ok (.functionApplication "SDivOverflow")
  -- Integer arithmetic
  | .numeric ⟨.int, .Add⟩ => .ok (.multiary .Plus)
  | .numeric ⟨.int, .Sub⟩ => .ok (.binary .Minus)
  | .numeric ⟨.int, .Mul⟩ => .ok (.multiary .Mult)
  | .numeric ⟨.int, .DivT⟩ | .numeric ⟨.int, .SafeDivT⟩ => .ok (.binary .Div)
  | .numeric ⟨.int, .ModT⟩ | .numeric ⟨.int, .SafeModT⟩ => .ok (.binary .Mod)
  | .numeric ⟨.int, .Div⟩ | .numeric ⟨.int, .SafeDiv⟩ =>
    .ok (.functionApplication "Int.EuclideanDiv")
  | .numeric ⟨.int, .Mod⟩ | .numeric ⟨.int, .SafeMod⟩ =>
    .ok (.functionApplication "Int.EuclideanMod")
  | .numeric ⟨.int, .Neg⟩ => .ok (.unary .UnaryMinus)
  | .numeric ⟨.int, .Lt⟩ => .ok (.binary .Lt)
  | .numeric ⟨.int, .Le⟩ => .ok (.binary .Le)
  | .numeric ⟨.int, .Gt⟩ => .ok (.binary .Gt)
  | .numeric ⟨.int, .Ge⟩ => .ok (.binary .Ge)
  -- Boolean operations
  | .bool .And => .ok (.multiary .And)
  | .bool .Or => .ok (.multiary .Or)
  | .bool .Not => .ok (.unary .Not)
  | .bool .Implies => .ok (.binary .Implies)
  | .bool .Equiv => .ok (.binary .Equal)
  -- Real arithmetic
  | .numeric ⟨.real, .Add⟩ => .ok (.multiary .Plus)
  | .numeric ⟨.real, .Sub⟩ => .ok (.binary .Minus)
  | .numeric ⟨.real, .Mul⟩ => .ok (.multiary .Mult)
  | .numeric ⟨.real, .Div⟩ => .ok (.binary .Div)
  | .numeric ⟨.real, .Neg⟩ => .ok (.unary .UnaryMinus)
  | .numeric ⟨.real, .Lt⟩ => .ok (.binary .Lt)
  | .numeric ⟨.real, .Le⟩ => .ok (.binary .Le)
  | .numeric ⟨.real, .Gt⟩ => .ok (.binary .Gt)
  | .numeric ⟨.real, .Ge⟩ => .ok (.binary .Ge)
  -- CBMC 6.11 SMT-LIB-native string operations
  | .str .Length => .ok (.functionApplication "cprover_string_length_func")
  | .str .Concat => .ok (.functionApplication "cprover_string_concat_func")
  | .str .Substr => .ok (.functionApplication "cprover_string_substring_func")
  | .str .ToRegEx => .ok (.functionApplication "cprover_string_to_regex_func")
  | .str .InRegEx => .ok (.functionApplication "cprover_string_in_regex_func")
  | .str .PrefixOf => .ok (.functionApplication "cprover_string_is_prefix_func")
  | .str .SuffixOf => .ok (.functionApplication "cprover_string_is_suffix_func")
  | .str .Replace => .ok (.functionApplication "cprover_string_replace_func")
  | .str .IndexOf => .error strIndexOfError
  | .str .Contains => .error strContainsError
  | .str .At =>
    .error f!"[fnToGotoID] {fn} is translated only as a binary application"
  -- CBMC 6.11 SMT-LIB-native regular-expression operations
  | .re .All => .ok (.functionApplication "cprover_regex_all_func")
  | .re .AllChar => .ok (.functionApplication "cprover_regex_allchar_func")
  | .re .Range => .ok (.functionApplication "cprover_regex_range_func")
  | .re .Concat => .ok (.functionApplication "cprover_regex_concat_func")
  | .re .Star => .ok (.functionApplication "cprover_regex_star_func")
  | .re .Plus => .ok (.functionApplication "cprover_regex_plus_func")
  | .re .Loop => .ok (.functionApplication "cprover_regex_loop_func")
  | .re .Union => .ok (.functionApplication "cprover_regex_union_func")
  | .re .Inter => .ok (.functionApplication "cprover_regex_inter_func")
  | .re .Comp => .ok (.functionApplication "cprover_regex_comp_func")
  | .re .None => .ok (.functionApplication "cprover_regex_none_func")
  -- Map/array operations
  | .map .Select => .ok (.binary .Index)
  | .map .Update => .ok (.ternary .«with»)
  | .map .Const => .ok (.unary .ArrayOf)
  -- Everything else (strings, regex, sequences, user-defined, etc.)
  | _ =>
    -- A validity predicate or a conversion of strings has no GOTO meaning yet, over SMT-LIB's
    -- strings too (`str.ascii(s)`), so it is refused, as the SMT encoder refuses it, rather than
    -- sent to CBMC as an undefined function.
    if Core.strExtraFuncNames.contains fn then .error (strExtraError fn)
    -- The separation-logic map functions are defined by axioms over `fun` arguments, which
    -- CBMC would not receive: refused rather than sent as unconstrained functions.
    else if fn == "Map.split" || fn == "Map.sepConj" || fn == "Map.sepImp" then
      .error f!"[fnToGotoID] {fn} is not supported by the GOTO backend: separation-logic \
        contracts are proved in Lean"
    else .ok (.functionApplication fn)

/-- The GOTO encoding of the binary string operator `Str.At` as a function
of the translated operands, or `none` for any other operator. -/
def strBinaryToGoto (fn : String) :
    Option (CProverGOTO.Expr → CProverGOTO.Expr → CProverGOTO.Expr) :=
  open CProverGOTO in
  open Core in
  match CoreOp.ofString fn with
  | .str .At => some fun s i =>
    { id := .functionApplication "cprover_string_substring_func", type := .String,
      operands := [s, i, Expr.constant "1" .Integer] }
  | _ => none

/-- The largest `Re.Loop` bound accepted by Z3 4.12.6's indexed
`re.loop` parser. -/
private def maxReLoopBound : Int := 4294967295

/-- Whether `e` is a natural-number literal accepted as an indexed `re.loop`
parameter by the configured solver. -/
private def isReLoopBoundLiteral {T : LExprParamsT} : LExpr T → Bool
  | .const _ (.intConst n) => 0 ≤ n && n ≤ maxReLoopBound
  | _ => false

/-- Whether `fn` names `Str.Contains`. -/
private def isStrContains (fn : String) : Bool :=
  open Core in
  match CoreOp.ofString fn with
  | .str .Contains => true
  | _ => false

/-- Whether `fn` names `Str.IndexOf`. -/
private def isStrIndexOf (fn : String) : Bool :=
  open Core in
  match CoreOp.ofString fn with
  | .str .IndexOf => true
  | _ => false

/-- Whether `fn` names `Re.Loop`. -/
private def isReLoop (fn : String) : Bool :=
  open Core in
  match CoreOp.ofString fn with
  | .re .Loop => true
  | _ => false

/-- Whether an application of `fn` to the bounds `lo` and `hi` can be emitted.
`Re.Loop` maps to `cprover_regex_loop_func`, which CBMC's SMT2 back-end lowers
to the indexed SMT-LIB operator `((_ re.loop lo hi) r)`. It reads both bounds as
numerals and aborts on a bound that symbolic execution has not reduced to a
constant. Z3 4.12.6 also rejects an indexed parameter above `2^32 - 1`. Whether
a symbolic bound becomes constant depends on the rest of the program, so only
literal bounds in the solver's accepted range are emitted. (Core's SMT encoder
also accepts a bound that partial evaluation reduces to a literal, for example
the argument of an inlined function; the GOTO translation does no partial
evaluation.) -/
private def reLoopBoundsOk {T : LExprParamsT} (fn : String) (lo hi : LExpr T) : Bool :=
  !isReLoop fn || (isReLoopBoundLiteral lo && isReLoopBoundLiteral hi)

/-- A short rendering of a `Re.Loop` bound for an error message. -/
private def boundText {T : LExprParamsT} : LExpr T → String
  | .const _ c => toString c
  | .fvar _ x _ => x.name
  | .app _ (.op _ f _) _ | .app _ (.app _ (.op _ f _) _) _ => s!"{f.name}(...)"
  | _ => "a non-literal expression"

/-- The error for `old` applied to a compound expression. Contract
instrumentation may snapshot variables, but the route does not accept newly
generated assignments for arbitrary compound operands. -/
def oldOperandError : Format :=
  "old: expected a variable"

/-- The stable part of the error for a `Re.Loop` application whose bounds
are not natural-number literals accepted by the configured solver. -/
private def reLoopBoundsErrorPrefix : String :=
  s!"Re.Loop bounds must be natural-number literals no greater than {maxReLoopBound} to translate to CBMC"

/-- The error for `e` after `reLoopBoundsErrorPrefix`, including its bounds. -/
def reLoopBoundsError {T : LExprParamsT} (e : LExpr T) : Format :=
  match e with
  | .app _ (.app _ (.app _ _ _) lo) hi =>
    f!"{reLoopBoundsErrorPrefix}, got {boundText lo} and {boundText hi}"
  | _ => reLoopBoundsErrorPrefix

/-- Implementation of `LExpr.findCbmcRejected?`; keep the policy argument
first internally so recursive calls cannot silently fall back to the default. -/
private def LExpr.findCbmcRejectedAux? {TBase : LExprParams}
    (allowUnsupportedUniversal : Bool) :
    LExpr TBase.mono → Option (LExpr TBase.mono × Format)
  | e@(.app _ (.app _ (.op _ fn _) lhs) rhs) =>
    if Core.strExtraFuncNames.contains fn.name then some (e, strExtraError fn.name)
    else if isStrContains fn.name then some (e, strContainsError)
    else if fn.name == "old" then
      findCbmcRejectedAux? allowUnsupportedUniversal rhs <|>
        match rhs with
        | .fvar _ v _ =>
          if v.name.startsWith Core.CoreIdent.oldStr then some (e, oldOperandError)
          else none
        | .bvar .. => none
        | _ => some (e, oldOperandError)
    else findCbmcRejectedAux? allowUnsupportedUniversal lhs <|>
      findCbmcRejectedAux? allowUnsupportedUniversal rhs
  | e@(.app _ (.app _ (.app _ (.op _ fn _) r) lo) hi) =>
    if isStrIndexOf fn.name then some (e, strIndexOfError)
    else if reLoopBoundsOk fn.name lo hi then
      findCbmcRejectedAux? allowUnsupportedUniversal r <|>
        findCbmcRejectedAux? allowUnsupportedUniversal lo <|>
        findCbmcRejectedAux? allowUnsupportedUniversal hi
    else some (e, reLoopBoundsError e)
  | e@(.op _ fn _) =>
    if Core.strExtraFuncNames.contains fn.name then some (e, strExtraError fn.name)
    else if isStrContains fn.name then some (e, strContainsError)
    else if isStrIndexOf fn.name then some (e, strIndexOfError)
    else none
  | .app _ f a =>
    findCbmcRejectedAux? allowUnsupportedUniversal f <|>
      findCbmcRejectedAux? allowUnsupportedUniversal a
  | .abs _ _ _ b => findCbmcRejectedAux? allowUnsupportedUniversal b
  | e@(.quant _ kind _ (some ty) _ b) =>
    if ty.isUnsupportedQuantifierBinder then
      match kind with
      | .all =>
        if allowUnsupportedUniversal then
          findCbmcRejectedAux? allowUnsupportedUniversal b
        else some (e, unsupportedQuantifierBinderError kind (toString (Std.format ty)))
      | .exist => some (e, unsupportedQuantifierBinderError kind (toString (Std.format ty)))
    else findCbmcRejectedAux? allowUnsupportedUniversal b
  | .quant _ _ _ _ _ b => findCbmcRejectedAux? allowUnsupportedUniversal b
  | .ite _ c t f =>
    findCbmcRejectedAux? allowUnsupportedUniversal c <|>
      findCbmcRejectedAux? allowUnsupportedUniversal t <|>
      findCbmcRejectedAux? allowUnsupportedUniversal f
  | .eq _ a b =>
    findCbmcRejectedAux? allowUnsupportedUniversal a <|>
      findCbmcRejectedAux? allowUnsupportedUniversal b
  | e@(.const _ (.strConst .smt s)) =>
    if (Strata.SmtStr.toString? s).isNone then some (e, strLoneSurrogateError)
    else (cbmcStringConstantError? s).map fun err => (e, err)
  | e@(.const _ (.strConst c _)) => some (e, strCarrierError c)
  | .const .. | .bvar .. | .fvar .. => none

/-- The first subexpression of `e` that the expression translations reject
for CBMC, with the error they give. `allowUnsupportedUniversal` ignores only
unsupported universal binders while continuing to inspect their bodies. -/
def LExpr.findCbmcRejected? {TBase : LExprParams}
    (e : LExpr TBase.mono) (allowUnsupportedUniversal : Bool := false) :
    Option (LExpr TBase.mono × Format) :=
  e.findCbmcRejectedAux? allowUnsupportedUniversal

/-- Parse the lower bit index from a BV Extract operator. -/
def parseBvExtractLo (fn : String) : Option Nat :=
  open Core in
  match CoreOp.ofString fn with
  | .bvExtract _ _ lo => some lo
  | _ => none

/-- Check if a function name is a signed bitvector operation.
    Signed ops need operands cast to signedbv so CBMC interprets them correctly. -/
private def isSignedBvOp (fn : String) : Bool :=
  open Core in
  match CoreOp.ofString fn with
  | .bv ⟨_, kind⟩ => kind.isSigned
  | _ => false

/-- Build SDivOverflow(x, y) = (x == INT_MIN) && (y == -1) for signed bitvectors. -/
private def mkSDivOverflow (x y : CProverGOTO.Expr) : CProverGOTO.Expr :=
  open CProverGOTO in
  open CProverGOTO.Ty in
  let bvTy := x.type
  let width := match bvTy.id with
    | .bitVector (.signedbv n) | .bitVector (.unsignedbv n) => n | _ => 32
  let intMinVal := (2 ^ (width - 1)).repr
  let intMin := Expr.constant intMinVal bvTy
  let negOneVal := (2 ^ width - 1).repr
  let negOne := Expr.constant negOneVal bvTy
  let xIsMin : Expr := { id := .binary .Equal, type := .Boolean, operands := [x, intMin] }
  let yIsNegOne : Expr := { id := .binary .Equal, type := .Boolean, operands := [y, negOne] }
  { id := .multiary .And, type := .Boolean, operands := [xIsMin, yIsNegOne] }

/-- Build Euclidean division from truncating division:
    ediv(a, b) = tdiv(a, b) + ite(tmod(a, b) < 0, ite(b > 0, -1, 1), 0) -/
private def mkEuclideanDiv (a b : CProverGOTO.Expr) : CProverGOTO.Expr :=
  open CProverGOTO in
  let zero := Expr.constant "0" .Integer
  let one := Expr.constant "1" .Integer
  let neg1 := Expr.neg one
  let tdiv := Expr.div a b
  let tmod := Expr.mod a b
  let modNeg : Expr := { id := .binary .Lt, type := .Boolean, operands := [tmod, zero] }
  let bPos : Expr := { id := .binary .Gt, type := .Boolean, operands := [b, zero] }
  let adjust : Expr := { id := .ternary .ite, type := .Integer, operands := [bPos, neg1, one] }
  let correction : Expr := { id := .ternary .ite, type := .Integer, operands := [modNeg, adjust, zero] }
  { id := .multiary .Plus, type := .Integer, operands := [tdiv, correction] }

/-- Build Euclidean modulo from truncating modulo:
    emod(a, b) = tmod(a, b) + ite(tmod(a, b) < 0, ite(b > 0, b, -b), 0) -/
private def mkEuclideanMod (a b : CProverGOTO.Expr) : CProverGOTO.Expr :=
  open CProverGOTO in
  let zero := Expr.constant "0" .Integer
  let tmod := Expr.mod a b
  let modNeg : Expr := { id := .binary .Lt, type := .Boolean, operands := [tmod, zero] }
  let bPos : Expr := { id := .binary .Gt, type := .Boolean, operands := [b, zero] }
  let absB : Expr := { id := .ternary .ite, type := .Integer, operands := [bPos, b, Expr.neg b] }
  let correction : Expr := { id := .ternary .ite, type := .Integer, operands := [modNeg, absB, zero] }
  { id := .multiary .Plus, type := .Integer, operands := [tmod, correction] }

/-- Map a Core free-variable name to a GOTO expression. Core names the value of
`old(x)` in postconditions `"old <x>"` (a space-separated sentinel that cannot
clash with a real identifier). Emit those as a canonical `history_exprt`
(`ID_old`) over the base symbol, so CBMC/cprover's contract instrumentation
binds the pre-state value (`old::x`) rather than leaving an unbound `old <x>`
symbol (which is not in the namespace and yields a wrong/unsound result). -/
def oldAwareSymbol (name : String) (gty : CProverGOTO.Ty) : CProverGOTO.Expr :=
  if name.startsWith "old " then
    { id := .unary .Old, type := gty,
      operands := [CProverGOTO.Expr.symbol (name.drop 4).toString gty] }
  else
    CProverGOTO.Expr.symbol name gty

/-- The GOTO constant of `c` at type `gty`. Refuse string values whose meaning CBMC 6.11
changes, including lone surrogates that CBMC's text representation cannot hold. -/
def constantToGoto (c : LConst) (gty : CProverGOTO.Ty) : Except Format CProverGOTO.Expr :=
  match c with
  | .strConst .smt str =>
    if (Strata.SmtStr.toString? str).isNone then
      .error strLoneSurrogateError
    else if let some err := cbmcStringConstantError? str then
      .error err
    else .ok (.constant (toString c) gty)
  -- Only SMT-LIB's strings have a GOTO type (`LMonoTy.toGotoType`).
  | .strConst k _ => .error (strCarrierError k)
  | _ => .ok (.constant (toString c) gty)

def LExprT.toGotoExpr {TBase: LExprParamsT} [ToString TBase.base.IDMeta] (e : LExprT TBase) :
    Except Format CProverGOTO.Expr :=
  open CProverGOTO in
  do match e with
  -- Constants
  | .const m c =>
    let gty ← m.type.toGotoType
    constantToGoto c gty
  -- Variables
  | .fvar m v _ =>
    let gty ← m.type.toGotoType
    return (oldAwareSymbol (toString v) gty)
  -- Ternary Functions
  | .app m (.app _ (.app _ (.op _ fn _) e1) e2) e3 =>
    if !reLoopBoundsOk (toString fn) e2 e3 then throw (reLoopBoundsError e)
    let op ← fnToGotoID (toString fn)
    let gty ← m.type.toGotoType
    let e1g ← toGotoExpr e1
    let e2g ← toGotoExpr e2
    let e3g ← toGotoExpr e3
    return { id := op, type := gty, operands := [e1g, e2g, e3g] }
  -- Binary Functions
  | .app m (.app _ (.op _ fn _) e1) e2 =>
    let fnStr := toString fn
    if let some enc := strBinaryToGoto fnStr then
      return enc (← toGotoExpr e1) (← toGotoExpr e2)
    let op ← fnToGotoID fnStr
    let gty ← m.type.toGotoType
    let mut e1g ← toGotoExpr e1
    let mut e2g ← toGotoExpr e2
    -- Euclidean div/mod: expand sentinel into compound expression
    if op == .functionApplication "Int.EuclideanDiv" then return mkEuclideanDiv e1g e2g
    if op == .functionApplication "Int.EuclideanMod" then return mkEuclideanMod e1g e2g
    if op == .functionApplication "SDivOverflow" then return mkSDivOverflow e1g e2g
    -- Signed BV ops: cast operands to signedbv
    if isSignedBvOp fnStr then
      e1g := e1g.toSigned
      e2g := e2g.toSigned
    return { id := op, type := gty, operands := [e1g, e2g] }
  -- Unary Functions
  | .app m (.op _ fn _) e1 =>
    let fnStr := toString fn
    -- BV Extract: unary in Core, binary (src, index) in GOTO
    if let some lo := parseBvExtractLo fnStr then
      let gty ← m.type.toGotoType
      let e1g ← toGotoExpr e1
      let idxExpr := Expr.constant (toString lo) (.Integer)
      return { id := .binary .Extractbits, type := gty, operands := [e1g, idxExpr] }
    else
      let op ← fnToGotoID fnStr
      let gty ← m.type.toGotoType
      let e1g ← toGotoExpr e1
      return { id := op, type := gty, operands := [e1g] }
  -- Nullary Functions (e.g., datatype constructors with no arguments)
  | .op m fn _ =>
    let op ← fnToGotoID (toString fn)
    let gty ← m.type.toGotoType
    return { id := op, type := gty, operands := [] }
  -- Equality
  | .eq _ e1 e2 =>
    let e1g ← toGotoExpr e1
    let e2g ← toGotoExpr e2
    return { id := .binary .Equal, type := .Boolean, operands := [e1g, e2g] }
  -- Quaternary Functions (4 arguments)
  | .app m (.app _ (.app _ (.app _ (.op _ fn _) e1) e2) e3) e4 =>
    let op ← fnToGotoID (toString fn)
    let gty ← m.type.toGotoType
    let e1g ← toGotoExpr e1
    let e2g ← toGotoExpr e2
    let e3g ← toGotoExpr e3
    let e4g ← toGotoExpr e4
    return { id := op, type := gty, operands := [e1g, e2g, e3g, e4g] }
  -- Quinary Functions (5 arguments)
  | .app m (.app _ (.app _ (.app _ (.app _ (.op _ fn _) e1) e2) e3) e4) e5 =>
    let op ← fnToGotoID (toString fn)
    let gty ← m.type.toGotoType
    let e1g ← toGotoExpr e1
    let e2g ← toGotoExpr e2
    let e3g ← toGotoExpr e3
    let e4g ← toGotoExpr e4
    let e5g ← toGotoExpr e5
    return { id := op, type := gty, operands := [e1g, e2g, e3g, e4g, e5g] }
  -- Senary Functions (6 arguments)
  | .app m (.app _ (.app _ (.app _ (.app _ (.app _ (.op _ fn _) e1) e2) e3) e4) e5) e6 =>
    let op ← fnToGotoID (toString fn)
    let gty ← m.type.toGotoType
    let e1g ← toGotoExpr e1
    let e2g ← toGotoExpr e2
    let e3g ← toGotoExpr e3
    let e4g ← toGotoExpr e4
    let e5g ← toGotoExpr e5
    let e6g ← toGotoExpr e6
    return { id := op, type := gty, operands := [e1g, e2g, e3g, e4g, e5g, e6g] }
  | _ => .error f!"[toGotoExpr] Not yet implemented: {e}"

/--
Mapping `LExpr` to GOTO expressions (for LMonoTy-typed expressions).
Accepts a bound variable context for de Bruijn indices (innermost binding first).
-/
def LExpr.toGotoExprCtx {TBase: LExprParams} [ToString $ LExpr TBase.mono]
    (bvars : List (String × CProverGOTO.Ty)) (e : LExpr TBase.mono) :
    Except Format CProverGOTO.Expr :=
  open CProverGOTO in
  do match e with
  -- Constants
  | .const _ c  =>
    let gty ← c.ty.toGotoType
    constantToGoto c gty
  -- Variables
  | .fvar _ v (some ty) =>
    let gty ← ty.toGotoType
    return (oldAwareSymbol (toString v) gty)
  -- Bound variables (de Bruijn index)
  | .bvar _ n =>
    match bvars[n]? with
    | some (name, ty) => return (Expr.symbol name ty)
    | none => .error f!"[toGotoExprCtx] Unbound variable index {n}"
  -- Ternary Functions (must come before Binary to match longest pattern first)
  | .app _ (.app _ (.app _ (.op _ fn (some ty)) e1) e2) e3 =>
    if !reLoopBoundsOk (toString fn) e2 e3 then throw (reLoopBoundsError e)
    let op ← fnToGotoID (toString fn)
    let retty := ty.destructArrow.getLast!
    let gty ← retty.toGotoType
    let e1g ← toGotoExprCtx bvars e1
    let e2g ← toGotoExprCtx bvars e2
    let e3g ← toGotoExprCtx bvars e3
    return { id := op, type := gty, operands := [e1g, e2g, e3g] }
  -- Binary Functions
  | .app _ (.app _ (.op _ fn (some ty)) e1) e2 =>
    let fnStr := toString fn
    -- old(expr): polymorphic, first arg is type, second is the actual expression
    if fnStr == "old" then
      let retty := ty.destructArrow.getLast!
      let gty ← retty.toGotoType
      let e2g ← toGotoExprCtx bvars e2
      match e2g.id with
      | .nullary (.symbol _) =>
        return { id := .unary .Old, type := gty, operands := [e2g] }
      | _ => throw oldOperandError
    else
    if let some enc := strBinaryToGoto fnStr then
      return enc (← toGotoExprCtx bvars e1) (← toGotoExprCtx bvars e2)
    let op ← fnToGotoID fnStr
    let retty := ty.destructArrow.getLast!
    let gty ← retty.toGotoType
    let mut e1g ← toGotoExprCtx bvars e1
    let mut e2g ← toGotoExprCtx bvars e2
    -- Euclidean div/mod: expand sentinel into compound expression
    if op == .functionApplication "Int.EuclideanDiv" then return mkEuclideanDiv e1g e2g
    if op == .functionApplication "Int.EuclideanMod" then return mkEuclideanMod e1g e2g
    if op == .functionApplication "SDivOverflow" then return mkSDivOverflow e1g e2g
    -- Signed BV ops: cast operands to signedbv
    if isSignedBvOp fnStr then
      e1g := e1g.toSigned
      e2g := e2g.toSigned
    return { id := op, type := gty, operands := [e1g, e2g] }
  -- Unary Functions
  | .app _ (.op _ fn (some ty)) e1 =>
    let fnStr := toString fn
    -- BV Extract: unary in Core, binary (src, index) in GOTO
    if let some lo := parseBvExtractLo fnStr then
      let retty := ty.destructArrow.getLast!
      let gty ← retty.toGotoType
      let e1g ← toGotoExprCtx bvars e1
      let idxExpr := Expr.constant (toString lo) (.Integer)
      return { id := .binary .Extractbits, type := gty, operands := [e1g, idxExpr] }
    else
      let op ← fnToGotoID fnStr
      let retty := ty.destructArrow.getLast!
      let gty ← retty.toGotoType
      let e1g ← toGotoExprCtx bvars e1
      return { id := op, type := gty, operands := [e1g] }
  -- Nullary Functions (e.g., datatype constructors with no arguments)
  | .op _ fn (some ty) =>
    let op ← fnToGotoID (toString fn)
    let gty ← ty.toGotoType
    return { id := op, type := gty, operands := [] }
  -- Equality
  | .eq _ e1 e2 =>
    let e1g ← toGotoExprCtx bvars e1
    let e2g ← toGotoExprCtx bvars e2
    return { id := .binary .Equal, type := .Boolean, operands := [e1g, e2g] }
  -- Quantifiers
  | .quant _ kind _name (some ty) _trigger body =>
    if ty.isUnsupportedQuantifierBinder then
      throw (unsupportedQuantifierBinderError kind (toString (Std.format ty)))
    let gty ← ty.toGotoType
    let qname := s!"__quant_var_{bvars.length}"
    let boundVar := Expr.symbol qname gty
    let bodyG ← toGotoExprCtx ((qname, gty) :: bvars) body
    let qop := match kind with
      | .all => Expr.Identifier.binary .Forall
      | .exist => Expr.Identifier.binary .Exists
    return { id := qop, type := .Boolean, operands := [boundVar, bodyG] }
  -- Conditionals
  | .ite _ c t e =>
    let cg ← toGotoExprCtx bvars c
    let tg ← toGotoExprCtx bvars t
    let eg ← toGotoExprCtx bvars e
    return (Expr.ite cg tg eg)
  -- N-ary Functions (4+ arguments) — handles function applications with more
  -- than 3 arguments that aren't caught by the ternary/binary/unary cases.
  -- Pattern: .app _ (.app _ (.app _ (.app _ (.op _ fn ty) e1) e2) e3) e4
  | .app _ (.app _ (.app _ (.app _ (.op _ fn (some ty)) e1) e2) e3) e4 =>
    let op ← fnToGotoID (toString fn)
    let retty := ty.destructArrow.getLast!
    let gty ← retty.toGotoType
    let e1g ← toGotoExprCtx bvars e1
    let e2g ← toGotoExprCtx bvars e2
    let e3g ← toGotoExprCtx bvars e3
    let e4g ← toGotoExprCtx bvars e4
    return { id := op, type := gty, operands := [e1g, e2g, e3g, e4g] }
  -- Quinary (5 arguments)
  | .app _ (.app _ (.app _ (.app _ (.app _ (.op _ fn (some ty)) e1) e2) e3) e4) e5 =>
    let op ← fnToGotoID (toString fn)
    let retty := ty.destructArrow.getLast!
    let gty ← retty.toGotoType
    let e1g ← toGotoExprCtx bvars e1
    let e2g ← toGotoExprCtx bvars e2
    let e3g ← toGotoExprCtx bvars e3
    let e4g ← toGotoExprCtx bvars e4
    let e5g ← toGotoExprCtx bvars e5
    return { id := op, type := gty, operands := [e1g, e2g, e3g, e4g, e5g] }
  -- Senary (6 arguments)
  | .app _ (.app _ (.app _ (.app _ (.app _ (.app _ (.op _ fn (some ty)) e1) e2) e3) e4) e5) e6 =>
    let op ← fnToGotoID (toString fn)
    let retty := ty.destructArrow.getLast!
    let gty ← retty.toGotoType
    let e1g ← toGotoExprCtx bvars e1
    let e2g ← toGotoExprCtx bvars e2
    let e3g ← toGotoExprCtx bvars e3
    let e4g ← toGotoExprCtx bvars e4
    let e5g ← toGotoExprCtx bvars e5
    let e6g ← toGotoExprCtx bvars e6
    return { id := op, type := gty, operands := [e1g, e2g, e3g, e4g, e5g, e6g] }
  | _ => .error f!"[toGotoExprCtx] Not yet implemented: {toString e}"

/--
Mapping `LExpr` to GOTO expressions (for LMonoTy-typed expressions).
-/
def LExpr.toGotoExpr {TBase: LExprParams} [ToString $ LExpr TBase.mono] (e : LExpr TBase.mono) :
    Except Format CProverGOTO.Expr :=
  toGotoExprCtx [] e

end Lambda
