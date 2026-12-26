/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/- NOTE: This grammar is the source of truth for Core.st syntax. If you change
   keywords, operators, types, or built-in functions here, regenerate the
   editor syntax files by running:
     lake env lean --run editors/GenSyntax.lean all
-/
module

public import Strata.Init
public import StrataDDM.HNF
public import StrataDDM.Integration.Lean.OfAstM
import StrataDDM.Integration.Lean -- shake: keep

---------------------------------------------------------------------
public section
namespace Strata

---------------------------------------------------------------------
---------------------------------------------------------------------

-- Sequence operations and lambda/application syntax increase the grammar size enough
-- to require a higher recursion limit.
set_option maxRecDepth 20000

/- DDM support for parsing and pretty-printing Strata Core -/

#dialect
dialect Core;

// Core runs its own type inference (`LExpr.resolve`), so DDM's type checker
// is skipped here. Implicit type-parameter slots are left as placeholders for
// `resolve` to fill from the arguments.
dialect_option typecheck off;

// ═══════════════════════════════════════════════════════════════════
// TYPES & BINDING
// ═══════════════════════════════════════════════════════════════════

// ---- Metadata annotations: @[key, key = value, ...] ----
category MetadataAnnValue;
op mdAnnValStr (s : Str) : MetadataAnnValue => s;
op mdAnnValExpr (e : Expr) : MetadataAnnValue => "(" e ")";

category MetadataAnnKey;
op mdAnnKeyBare (name : Ident) : MetadataAnnKey => name;
op mdAnnKeyPrefixed (dialect : Ident, name : Ident) : MetadataAnnKey =>
  dialect "." name;

category MetadataAnnEntry;
op mdAnnFlag (key : MetadataAnnKey) : MetadataAnnEntry => key;
op mdAnnKV (key : MetadataAnnKey, value : MetadataAnnValue) : MetadataAnnEntry =>
  key " = " value;

category MetadataAnn;
op mdAnn (entries : CommaSepBy MetadataAnnEntry) : MetadataAnn => "@[" entries "] ";

// Declare Strata Core-specific metadata for datatype declarations
metadata declareDatatype (name : Ident, typeParams : Ident,
constructors : Ident, testerTemplate : FunctionTemplate,
accessorTemplate : FunctionTemplate,
unsafeAccessorTemplate : FunctionTemplate);

// ---- Types ----
type bool;
type int;
// `string` and `smtString` are both SMT-LIB's strings, code points below 0x30000 (surrogates
// included); the printer writes `smtString`. The other string types hold the strings of the other
// carriers: `cpString` code points below 0x110000, `u16String` UTF-16 units, `u8String` bytes and
// `u32String` 32-bit units.
type string;
type smtString;
type cpString;
type u16String;
type u8String;
type u32String;
type regex;
type real;
// A bitvector type is `bv W`, where `W` is a width marker `W1 … W128`; a
// concrete type is written `bv W8`. Widths are types (not numbers) because a
// type-declaration parameter must be a type. The width marker is only valid as
// the argument to `bv`: `translateLMonoTy` maps `bv W8` to a width-8 bitvector
// and rejects a bare marker. Operators are polymorphic in `W` (see the wrappers
// below), so each family is one op over `bv W` rather than one per width.
type bv (n : Type);
type W1;
type W8;
type W16;
type W32;
type W64;
type W128;
type Map (dom : Type, range : Type);
type Sequence (elem : Type);
type Set (elem : Type);
// The heap API's types (--heap-api). The vocabulary has no meaning of its own:
// `Heap.Concrete.elaborateForPipeline` installs the concrete definitions for the
// program's declared fields.
type Heap;
type Tag;
type Ref;
type Field (t : Type);
type FieldId;
type Locs;

// ---- Type variables and binders ----
category TypeVar;
@[declareTVar(name)]
op type_var (name : Ident) : TypeVar => name;

category TypeArgs;
@[scope(args)]
op type_args (args : CommaSepBy TypeVar) : TypeArgs => "<" args ">";

category Bind;
@[declare(v, tp)]
op bind_mk (v : Ident, targs : Option TypeArgs, @[scope(targs)] tp : Type) : Bind =>
  v " : " targs tp;

category DeclList;
@[scope(b)]
op declAtom (b : Bind) : DeclList => b;
@[scope(b)]
op declPush (dl : DeclList, @[scope(dl)] b : Bind) : DeclList => dl:0 ", " b:0;

category MonoBind;
@[declare(v, tp)]
op mono_bind_mk (v : Ident, tp : Type) : MonoBind =>
  v " : " tp;

category MonoDeclList;
@[scope(b)]
op monoDeclAtom (b : MonoBind) : MonoDeclList => b;
@[scope(b)]
op monoDeclPush (dl : MonoDeclList, @[scope(dl)] b : MonoBind) : MonoDeclList =>
  dl:0 ", " b:0;

// ═══════════════════════════════════════════════════════════════════
// EXPRESSIONS
// ═══════════════════════════════════════════════════════════════════

// ---- Numeric literals ----
fn natToInt (n : Num) : int => n;
fn bv1Lit (n : Num) : bv W1 => "bv{1}" "(" n ")";
fn bv8Lit (n : Num) : bv W8 => "bv{8}" "(" n ")";
fn bv16Lit (n : Num) : bv W16 => "bv{16}" "(" n ")";
fn bv32Lit (n : Num) : bv W32 => "bv{32}" "(" n ")";
fn bv64Lit (n : Num) : bv W64 => "bv{64}" "(" n ")";
fn bv128Lit (n : Num) : bv W128 => "bv{128}" "(" n ")";

// ---- int -> bitvector casts ----
// One fn per width: the result width has no operand to infer it from, so it is
// fixed by the fn rather than a polymorphic `W`.
fn as_bv1   (e : int) : bv W1   => "as_bv1"   "(" e ")";
fn as_bv8   (e : int) : bv W8   => "as_bv8"   "(" e ")";
fn as_bv16  (e : int) : bv W16  => "as_bv16"  "(" e ")";
fn as_bv32  (e : int) : bv W32  => "as_bv32"  "(" e ")";
fn as_bv64  (e : int) : bv W64  => "as_bv64"  "(" e ")";
fn as_bv128 (e : int) : bv W128 => "as_bv128" "(" e ")";
// ---- String and real literals ----
// A string literal is an `Init.UStr` literal, with the escapes `\u{h}`, `\x{h}`, `\\`, `\"`,
// `\n`, `\r`, `\t` and `\0`. Unprefixed it is an SMT-LIB string (`smtString`); prefixed with
// `cp`, `u16`, `u8` or `u32` it is a `cpString`, `u16String`, `u8String` or `u32String`. The
// declared type `string` is nominal: this dialect skips the DDM type checker, and translation gives
// each literal the type of its prefix.
fn strLit (s : UStr) : string => s;
fn realLit (d : Decimal) : real => d;
// Exact rational literal `frac{num, den}`, used to print reals whose value has
// no terminating decimal representation (e.g. `1/3`). The leading token is
// `frac{` (containing `{`, like the `bv{N}` literals) rather than a bare `frac`
// keyword, so `frac` stays a valid identifier and does not collide with a
// user-declared function named `frac`. The brace form also avoids a collision
// with `safediv_expr`, which owns the infix `/` token.
fn fracLit (num : Num, den : Num) : real => "frac{" num ", " den "}";

// ---- Conditional and old-state ----
fn if (tp : Type, c : bool, t : tp, f : tp) : tp => @[prec(2)] "if " c:0 " then " t:0 " else " f:0;

fn old (tp : Type, v : tp) : tp => "old " v;

// ---- Type ascription ----
// `(e : T)` checks that `e` has type `T`. It fixes the type parameters of a
// polymorphic expression that nothing else determines, as in
// `sz((emp() : Sequence int))`; it never converts a value. As a call argument
// it keeps its own parentheses.
fn ascribe (tp : Type, e : tp) : tp => "(" e:0 " : " tp ")";

// ---- Maps ----
fn map_get (K : Type, V : Type, m : Map K V, k : K) : V => m "[" k "]";
fn map_set (K : Type, V : Type, m : Map K V, k : K, v : V) : Map K V =>
  m "[" k " := " v "]";
// map_const uses explicit key-type annotation syntax: the key type cannot be
// inferred from the single value argument, so it is written `mapConst<K>(v)`.
// The value type V is inferred from `v`.
fn map_const (K : Type, V : Type, v : V) : Map K V => "mapConst" "<" K ">" "(" v ")";
// The separation-logic functions Map.split, Map.sepConj and Map.sepImp are Core built-ins with
// syntax of their own, as mapConst is: their names are tokens, so a program cannot declare a
// function of the same name.
// Map.split(h, h1, h2, d): the heap h splits into the disjoint heaps h1 and h2, the value d
// meaning "unallocated".
fn map_split (K : Type, V : Type, h : Map K V, h1 : Map K V, h2 : Map K V, d : V) : bool =>
  "Map.split" "(" h ", " h1 ", " h2 ", " d ")";
// Map.sepConj(h, P1, P2, d): the heap h splits into disjoint heaps satisfying the predicates P1
// and P2, the value d meaning "unallocated".
fn map_sepConj (K : Type, V : Type, h : Map K V, P1 : Map K V -> bool, P2 : Map K V -> bool,
    d : V) : bool =>
  "Map.sepConj" "(" h ", " P1 ", " P2 ", " d ")";
// Map.sepImp(h, P1, P2, d): the separating implication (magic wand) P1 -* P2 at the heap h:
// every heap that splits into h and a disjoint heap satisfying P1 satisfies P2, the value d
// meaning "unallocated".
fn map_sepImp (K : Type, V : Type, h : Map K V, P1 : Map K V -> bool, P2 : Map K V -> bool,
    d : V) : bool =>
  "Map.sepImp" "(" h ", " P1 ", " P2 ", " d ")";

// ---- Sequences ----
// seq_empty uses explicit type annotation syntax since there are no value
// arguments to infer the type parameter from. Operators sharing a signature
// share one wrapper fn over a category of operator names, which keeps the
// generated Expr type small.
fn seq_empty (A : Type) : Sequence A => "Sequence.empty" "<" A ">" "(" ")";
fn seq_length (A : Type, s : Sequence A) : int => "Sequence.length" "(" s ")";
category SeqSelectOp;
op seq_select : SeqSelectOp => "Sequence.select";
op seq_select_unsafe : SeqSelectOp => "Sequence.select!";
fn seqSelectOp (A : Type, f : SeqSelectOp, s : Sequence A, i : int) : A =>
  f "(" s ", " i ")";
fn seq_append (A : Type, s1 : Sequence A, s2 : Sequence A) : Sequence A =>
  "Sequence.append" "(" s1 ", " s2 ")";
fn seq_build (A : Type, s : Sequence A, v : A) : Sequence A =>
  "Sequence.build" "(" s ", " v ")";
category SeqUpdateOp;
op seq_update : SeqUpdateOp => "Sequence.update";
op seq_update_unsafe : SeqUpdateOp => "Sequence.update!";
fn seqUpdateOp (A : Type, f : SeqUpdateOp, s : Sequence A, i : int, v : A)
  : Sequence A => f "(" s ", " i ", " v ")";
fn seq_contains (A : Type, s : Sequence A, v : A) : bool =>
  "Sequence.contains" "(" s ", " v ")";
category SeqSliceOp;
op seq_take : SeqSliceOp => "Sequence.take";
op seq_take_unsafe : SeqSliceOp => "Sequence.take!";
op seq_drop : SeqSliceOp => "Sequence.drop";
op seq_drop_unsafe : SeqSliceOp => "Sequence.drop!";
fn seqSliceOp (A : Type, f : SeqSliceOp, s : Sequence A, n : int)
  : Sequence A => f "(" s ", " n ")";

// ---- Sets ----
// set_empty takes an explicit element type, as seq_empty does.
fn set_empty (A : Type) : Set A => "Set.empty" "<" A ">" "(" ")";
fn set_contains (A : Type, s : Set A, x : A) : bool =>
  "Set.contains" "(" s ", " x ")";
category SetElemOp;
op set_insert : SetElemOp => "Set.insert";
op set_remove : SetElemOp => "Set.remove";
fn setElemOp (A : Type, f : SetElemOp, s : Set A, x : A) : Set A =>
  f "(" s ", " x ")";
category SetBinOp;
op set_union : SetBinOp => "Set.union";
op set_intersect : SetBinOp => "Set.intersect";
op set_difference : SetBinOp => "Set.difference";
fn setBinOp (A : Type, f : SetBinOp, s : Set A, t : Set A) : Set A =>
  f "(" s ", " t ")";

// ---- The heap API ----
// Parsed natively like Map and Set; the types are declared in the Types section.
// The allocator `Heap.new` is a procedure, resolved like any `call` target.
fn heap_null : Ref => "Ref.null";
fn field_id (T : Type, f : Field T) : FieldId => "Field.id" "(" f ")";
fn heap_read (T : Type, h : Heap, o : Ref, f : Field T) : T =>
  "Heap.read" "(" h ", " o ", " f ")";
fn heap_write (T : Type, h : Heap, o : Ref, f : Field T, v : T) : Heap =>
  "Heap.write" "(" h ", " o ", " f ", " v ")";
fn ref_tag (o : Ref) : Tag => "Ref.tag" "(" o ")";
fn heap_allocated (h : Heap, o : Ref) : bool => "Heap.allocated" "(" h ", " o ")";
fn heap_grows (h0 : Heap, h1 : Heap) : bool => "Heap.grows" "(" h0 ", " h1 ")";
fn heap_onlyModifies (h0 : Heap, h1 : Heap, L : Locs) : bool =>
  "Heap.onlyModifies" "(" h0 ", " h1 ", " L ")";
fn heap_allocatesExactly (h0 : Heap, h1 : Heap, r : Ref) : bool =>
  "Heap.allocatesExactly" "(" h0 ", " h1 ", " r ")";
fn locs_mem (L : Locs, o : Ref, k : FieldId) : bool => "Locs.mem" "(" L ", " o ", " k ")";
fn locs_none : Locs => "Locs.none" "(" ")";
fn locs_at (p : Ref, k : FieldId) : Locs => "Locs.at" "(" p ", " k ")";
fn locs_objs (s : Map Ref bool, k : FieldId) : Locs => "Locs.objs" "(" s ", " k ")";
fn locs_object (p : Ref) : Locs => "Locs.object" "(" p ")";
fn locs_unallocated (h : Heap) : Locs => "Locs.unallocated" "(" h ")";
fn locs_unallocatedAt (h : Heap, k : FieldId) : Locs =>
  "Locs.unallocatedAt" "(" h ", " k ")";
fn locs_union (A : Locs, B : Locs) : Locs => "Locs.union" "(" A ", " B ")";
fn locs_subset (A : Locs, B : Locs) : bool => "Locs.subset" "(" A ", " B ")";

// ---- Strings ----
// FIXME: Define polymorphic length and concat functions?
fn str_len (a : string) : int => "str.len" "(" a  ")";
fn str_concat (a : string, b : string) : string => "str.concat" "(" a ", " b ")";
fn str_substr (a : string, i : int, n : int) : string => "str.substr" "(" a ", " i ", " n ")";
fn str_toregex (a : string) : regex => "str.to.re" "(" a ")";
fn str_inregex (s : string, a : regex) : bool => "str.in.re" "(" s ", " a ")";
fn str_prefixof (s : string, t : string) : bool => "str.prefixof" "(" s ", " t ")";
fn str_suffixof (s : string, t : string) : bool => "str.suffixof" "(" s ", " t ")";
fn str_contains (s : string, t : string) : bool => "str.contains" "(" s ", " t ")";
fn str_indexof (s : string, t : string, i : int) : int => "str.indexof" "(" s ", " t ", " i ")";
fn str_replace (s : string, t : string, u : string) : string => "str.replace" "(" s ", " t ", " u ")";
fn str_at (s : string, i : int) : string => "str.at" "(" s ", " i ")";
fn str_lt (s : string, t : string) : bool => "str.lt" "(" s ", " t ")";
fn str_le (s : string, t : string) : bool => "str.le" "(" s ", " t ")";
fn str_to_code (s : string) : int => "str.to_code" "(" s ")";
fn str_from_code (n : int) : string => "str.from_code" "(" n ")";
fn str_from_int (n : int) : string => "str.from_int" "(" n ")";
fn str_to_int (s : string) : int => "str.to_int" "(" s ")";
// ---- Strings of the other carriers ----
// Each carrier other than SMT-LIB's has its own copy of the string operations, prefixed
// with the carrier (`cpstr.len`, `u16str.len`, `u8str.len`, `u32str.len`, ...), as the
// bit-vector operations are prefixed with their width. Operations sharing a signature share
// one wrapper fn, polymorphic in the string type `S` as the bit-vector wrappers are in `W`;
// `from_code` and `from_int` have no string operand, so each has one fn per carrier.
category UStrToInt;
op cpstr_len : UStrToInt => "cpstr.len";
op cpstr_to_code : UStrToInt => "cpstr.to_code";
op cpstr_to_int : UStrToInt => "cpstr.to_int";
op u16str_len : UStrToInt => "u16str.len";
op u16str_to_code : UStrToInt => "u16str.to_code";
op u16str_to_int : UStrToInt => "u16str.to_int";
op u8str_len : UStrToInt => "u8str.len";
op u8str_to_code : UStrToInt => "u8str.to_code";
op u8str_to_int : UStrToInt => "u8str.to_int";
op u32str_len : UStrToInt => "u32str.len";
op u32str_to_code : UStrToInt => "u32str.to_code";
op u32str_to_int : UStrToInt => "u32str.to_int";
fn ustrToInt (S : Type, f : UStrToInt, a : S) : int => f "(" a ")";
category UStrBin;
op cpstr_concat : UStrBin => "cpstr.concat";
op u16str_concat : UStrBin => "u16str.concat";
op u8str_concat : UStrBin => "u8str.concat";
op u32str_concat : UStrBin => "u32str.concat";
fn ustrBin (S : Type, f : UStrBin, a : S, b : S) : S => f "(" a ", " b ")";
category UStrSubstr;
op cpstr_substr : UStrSubstr => "cpstr.substr";
op u16str_substr : UStrSubstr => "u16str.substr";
op u8str_substr : UStrSubstr => "u8str.substr";
op u32str_substr : UStrSubstr => "u32str.substr";
fn ustrSubstr (S : Type, f : UStrSubstr, a : S, i : int, n : int) : S => f "(" a ", " i ", " n ")";
category UStrAt;
op cpstr_at : UStrAt => "cpstr.at";
op u16str_at : UStrAt => "u16str.at";
op u8str_at : UStrAt => "u8str.at";
op u32str_at : UStrAt => "u32str.at";
fn ustrAt (S : Type, f : UStrAt, a : S, i : int) : S => f "(" a ", " i ")";
category UStrIndexOf;
op cpstr_indexof : UStrIndexOf => "cpstr.indexof";
op u16str_indexof : UStrIndexOf => "u16str.indexof";
op u8str_indexof : UStrIndexOf => "u8str.indexof";
op u32str_indexof : UStrIndexOf => "u32str.indexof";
fn ustrIndexOf (S : Type, f : UStrIndexOf, a : S, b : S, i : int) : int => f "(" a ", " b ", " i ")";
category UStrBinBool;
op cpstr_contains : UStrBinBool => "cpstr.contains";
op cpstr_prefixof : UStrBinBool => "cpstr.prefixof";
op cpstr_suffixof : UStrBinBool => "cpstr.suffixof";
op cpstr_lt : UStrBinBool => "cpstr.lt";
op cpstr_le : UStrBinBool => "cpstr.le";
op u16str_contains : UStrBinBool => "u16str.contains";
op u16str_prefixof : UStrBinBool => "u16str.prefixof";
op u16str_suffixof : UStrBinBool => "u16str.suffixof";
op u16str_lt : UStrBinBool => "u16str.lt";
op u16str_le : UStrBinBool => "u16str.le";
op u8str_contains : UStrBinBool => "u8str.contains";
op u8str_prefixof : UStrBinBool => "u8str.prefixof";
op u8str_suffixof : UStrBinBool => "u8str.suffixof";
op u8str_lt : UStrBinBool => "u8str.lt";
op u8str_le : UStrBinBool => "u8str.le";
op u32str_contains : UStrBinBool => "u32str.contains";
op u32str_prefixof : UStrBinBool => "u32str.prefixof";
op u32str_suffixof : UStrBinBool => "u32str.suffixof";
op u32str_lt : UStrBinBool => "u32str.lt";
op u32str_le : UStrBinBool => "u32str.le";
fn ustrBinBool (S : Type, f : UStrBinBool, a : S, b : S) : bool => f "(" a ", " b ")";
category UStrTern;
op cpstr_replace : UStrTern => "cpstr.replace";
op u16str_replace : UStrTern => "u16str.replace";
op u8str_replace : UStrTern => "u8str.replace";
op u32str_replace : UStrTern => "u32str.replace";
fn ustrTern (S : Type, f : UStrTern, a : S, b : S, c : S) : S => f "(" a ", " b ", " c ")";
fn cpstr_from_code (n : int) : cpString => "cpstr.from_code" "(" n ")";
fn cpstr_from_int (n : int) : cpString => "cpstr.from_int" "(" n ")";
fn u16str_from_code (n : int) : u16String => "u16str.from_code" "(" n ")";
fn u16str_from_int (n : int) : u16String => "u16str.from_int" "(" n ")";
fn u8str_from_code (n : int) : u8String => "u8str.from_code" "(" n ")";
fn u8str_from_int (n : int) : u8String => "u8str.from_int" "(" n ")";
fn u32str_from_code (n : int) : u32String => "u32str.from_code" "(" n ")";
fn u32str_from_int (n : int) : u32String => "u32str.from_int" "(" n ")";
// ---- Validity predicates and conversions ----
// The validity predicates of each carrier (`str.scalar`, `cpstr.in_smt`, `u8str.wf_utf8`, ...)
// share one wrapper fn; each conversion between carriers (`str.widen_cp`, `cpstr.cast_smt`,
// `cpstr.encode_utf16`, `u8str.decode_utf8_esc`, ...) has its own fn, as its types are fixed.
category UStrPred;
op str_scalar : UStrPred => "str.scalar";
op cpstr_scalar : UStrPred => "cpstr.scalar";
op u32str_scalar : UStrPred => "u32str.scalar";
op cpstr_in_smt : UStrPred => "cpstr.in_smt";
op u32str_in_smt : UStrPred => "u32str.in_smt";
op cpstr_esc_only : UStrPred => "cpstr.esc_only";
op str_ascii : UStrPred => "str.ascii";
op cpstr_ascii : UStrPred => "cpstr.ascii";
op u16str_ascii : UStrPred => "u16str.ascii";
op u8str_ascii : UStrPred => "u8str.ascii";
op u32str_ascii : UStrPred => "u32str.ascii";
op str_latin1 : UStrPred => "str.latin1";
op cpstr_latin1 : UStrPred => "cpstr.latin1";
op u16str_latin1 : UStrPred => "u16str.latin1";
op u32str_latin1 : UStrPred => "u32str.latin1";
op str_no_astral_high : UStrPred => "str.no_astral_high";
op cpstr_no_astral_high : UStrPred => "cpstr.no_astral_high";
op u16str_no_astral_high : UStrPred => "u16str.no_astral_high";
op str_no_pairing : UStrPred => "str.no_pairing";
op cpstr_no_pairing : UStrPred => "cpstr.no_pairing";
op u16str_wf_utf16 : UStrPred => "u16str.wf_utf16";
op u8str_wf_utf8 : UStrPred => "u8str.wf_utf8";
op u8str_wf_utf8_pass : UStrPred => "u8str.wf_utf8_pass";
op u32str_fits_u16 : UStrPred => "u32str.fits_u16";
op u32str_fits_cp : UStrPred => "u32str.fits_cp";
fn ustrPred (S : Type, f : UStrPred, a : S) : bool => f "(" a ")";
fn str_widen_cp (s : string) : cpString => "str.widen_cp" "(" s ")";
fn u8str_widen_u16 (s : u8String) : u16String => "u8str.widen_u16" "(" s ")";
fn u16str_widen_u32 (s : u16String) : u32String => "u16str.widen_u32" "(" s ")";
fn cpstr_widen_u32 (s : cpString) : u32String => "cpstr.widen_u32" "(" s ")";
fn cpstr_cast_smt (s : cpString) : string => "cpstr.cast_smt" "(" s ")";
fn u16str_cast_u8 (s : u16String) : u8String => "u16str.cast_u8" "(" s ")";
fn u32str_cast_u16 (s : u32String) : u16String => "u32str.cast_u16" "(" s ")";
fn u32str_cast_cp (s : u32String) : cpString => "u32str.cast_cp" "(" s ")";
fn cpstr_encode_utf16 (s : cpString) : u16String => "cpstr.encode_utf16" "(" s ")";
fn u16str_decode_utf16 (s : u16String) : cpString => "u16str.decode_utf16" "(" s ")";
fn cpstr_encode_utf8 (s : cpString) : u8String => "cpstr.encode_utf8" "(" s ")";
fn cpstr_encode_utf8_pass (s : cpString) : u8String => "cpstr.encode_utf8_pass" "(" s ")";
fn cpstr_encode_utf8_esc (s : cpString) : u8String => "cpstr.encode_utf8_esc" "(" s ")";
fn u8str_decode_utf8 (s : u8String) : cpString => "u8str.decode_utf8" "(" s ")";
fn u8str_decode_utf8_pass (s : u8String) : cpString => "u8str.decode_utf8_pass" "(" s ")";
fn u8str_decode_utf8_esc (s : u8String) : cpString => "u8str.decode_utf8_esc" "(" s ")";
// ---- Regexes ----
fn re_allchar () : regex => "re.allchar" "(" ")";
fn re_all () : regex => "re.all" "(" ")";
fn re_range (s1 : string, s2 : string) : regex => "re.range" "(" s1 ", " s2 ")";
fn re_concat (r1 : regex, r2 : regex) : regex => "re.concat" "(" r1 ", " r2 ")";
fn re_star (r : regex) : regex => "re.*" "(" r ")";
fn re_plus (r : regex) : regex => "re.+" "(" r ")";
fn re_loop (r : regex, i : int, j : int) : regex => "re.loop" "(" r ", " i ", " j")";
fn re_union (r1 : regex, r2 : regex) : regex => "re.union" "(" r1 ", " r2 ")";
fn re_inter (r1 : regex, r2 : regex) : regex => "re.inter" "(" r1 ", " r2 ")";
fn re_comp (r : regex) : regex => "re.comp" "(" r ")";
fn re_none () : regex => "re.none" "(" ")";

// ---- Booleans ----
fn btrue : bool => "true";
fn bfalse : bool => "false";
fn not (b : bool) : bool => "!" b;
fn equiv (a : bool, b : bool) : bool => @[prec(4)] a " <==> " b;
fn implies (a : bool, b : bool) : bool => @[prec(5), rightassoc] a " ==> " b;
fn and (a : bool, b : bool) : bool => @[prec(10), leftassoc] a " && " b;
fn or (a : bool, b : bool) : bool => @[prec(8), leftassoc] a " || " b;

// ---- Equality ----
fn equal (tp : Type, a : tp, b : tp) : bool => @[prec(15)] a " == " b;
fn not_equal (tp : Type, a : tp, b : tp) : bool => @[prec(15)] a " != " b;

// ---- UnaryArithInt ----
category UnaryArithInt;
op int_neg : UnaryArithInt => "int.neg";
fn unaryArithInt (f : UnaryArithInt, a : int) : int => f "(" a ")";

// ---- UnaryArithReal ----
category UnaryArithReal;
op real_neg : UnaryArithReal => "real.neg";
fn unaryArithReal (f : UnaryArithReal, a : real) : real => f "(" a ")";

// ---- UnaryArithBv (width-polymorphic: a : bv W -> bv W) ----
category UnaryArithBv;
op bv1_neg : UnaryArithBv => "bv1.neg";
op bv1_not : UnaryArithBv => "bv1.not";
op bv8_neg : UnaryArithBv => "bv8.neg";
op bv8_not : UnaryArithBv => "bv8.not";
op bv16_neg : UnaryArithBv => "bv16.neg";
op bv16_not : UnaryArithBv => "bv16.not";
op bv32_neg : UnaryArithBv => "bv32.neg";
op bv32_not : UnaryArithBv => "bv32.not";
op bv64_neg : UnaryArithBv => "bv64.neg";
op bv128_neg : UnaryArithBv => "bv128.neg";
op bv64_not : UnaryArithBv => "bv64.not";
op bv128_not : UnaryArithBv => "bv128.not";
fn unaryArithBv (W : Type, f : UnaryArithBv, a : bv W) : bv W => f "(" a ")";

// ---- UnarySafeBv (width-polymorphic) ----
category UnarySafeBv;
op bv1_safeNeg : UnarySafeBv => "bv1.safeNeg";
op bv1_safeUNeg : UnarySafeBv => "bv1.safeUNeg";
op bv8_safeNeg : UnarySafeBv => "bv8.safeNeg";
op bv8_safeUNeg : UnarySafeBv => "bv8.safeUNeg";
op bv16_safeNeg : UnarySafeBv => "bv16.safeNeg";
op bv16_safeUNeg : UnarySafeBv => "bv16.safeUNeg";
op bv32_safeNeg : UnarySafeBv => "bv32.safeNeg";
op bv32_safeUNeg : UnarySafeBv => "bv32.safeUNeg";
op bv64_safeNeg : UnarySafeBv => "bv64.safeNeg";
op bv128_safeNeg : UnarySafeBv => "bv128.safeNeg";
op bv64_safeUNeg : UnarySafeBv => "bv64.safeUNeg";
op bv128_safeUNeg : UnarySafeBv => "bv128.safeUNeg";
fn unarySafeBv (W : Type, f : UnarySafeBv, a : bv W) : bv W => f "(" a ")";

// ---- UnaryOverflowBv (width-polymorphic: a : bv W -> bool) ----
category UnaryOverflowBv;
op bv1_sNegOverflow : UnaryOverflowBv => "bv1.sNegOverflow";
op bv1_uNegOverflow : UnaryOverflowBv => "bv1.uNegOverflow";
op bv8_sNegOverflow : UnaryOverflowBv => "bv8.sNegOverflow";
op bv8_uNegOverflow : UnaryOverflowBv => "bv8.uNegOverflow";
op bv16_sNegOverflow : UnaryOverflowBv => "bv16.sNegOverflow";
op bv16_uNegOverflow : UnaryOverflowBv => "bv16.uNegOverflow";
op bv32_sNegOverflow : UnaryOverflowBv => "bv32.sNegOverflow";
op bv32_uNegOverflow : UnaryOverflowBv => "bv32.uNegOverflow";
op bv64_sNegOverflow : UnaryOverflowBv => "bv64.sNegOverflow";
op bv128_sNegOverflow : UnaryOverflowBv => "bv128.sNegOverflow";
op bv64_uNegOverflow : UnaryOverflowBv => "bv64.uNegOverflow";
op bv128_uNegOverflow : UnaryOverflowBv => "bv128.uNegOverflow";
fn unaryOverflowBv (W : Type, f : UnaryOverflowBv, a : bv W) : bool => f "(" a ")";

// ---- CastBv (width-polymorphic: a : bv W -> int) ----
category CastBv;
op bv1_toUInt : CastBv => "bv1.toUInt";
op bv1_toInt : CastBv => "bv1.toInt";
op bv8_toUInt : CastBv => "bv8.toUInt";
op bv8_toInt : CastBv => "bv8.toInt";
op bv16_toUInt : CastBv => "bv16.toUInt";
op bv16_toInt : CastBv => "bv16.toInt";
op bv32_toUInt : CastBv => "bv32.toUInt";
op bv32_toInt : CastBv => "bv32.toInt";
op bv64_toUInt : CastBv => "bv64.toUInt";
op bv64_toInt : CastBv => "bv64.toInt";
op bv128_toUInt : CastBv => "bv128.toUInt";
op bv128_toInt : CastBv => "bv128.toInt";
fn castBv (W : Type, f : CastBv, a : bv W) : int => f "(" a ")";

// ---- BinaryArithBasicInt ----
category BinaryArithBasicInt;
op int_add : BinaryArithBasicInt => "int.add";
op int_sub : BinaryArithBasicInt => "int.sub";
op int_mul : BinaryArithBasicInt => "int.mul";
fn binaryArithBasicInt (f : BinaryArithBasicInt, a : int, b : int) : int => f "(" a ", " b ")";

// ---- BinaryArithBasicReal ----
category BinaryArithBasicReal;
op real_add : BinaryArithBasicReal => "real.add";
op real_sub : BinaryArithBasicReal => "real.sub";
op real_mul : BinaryArithBasicReal => "real.mul";
fn binaryArithBasicReal (f : BinaryArithBasicReal, a : real, b : real) : real => f "(" a ", " b ")";

// ---- BinaryArithBasicBv (width-polymorphic: a b : bv W -> bv W) ----
category BinaryArithBasicBv;
op bv1_add : BinaryArithBasicBv => "bv1.add";
op bv1_sub : BinaryArithBasicBv => "bv1.sub";
op bv1_mul : BinaryArithBasicBv => "bv1.mul";
op bv8_add : BinaryArithBasicBv => "bv8.add";
op bv8_sub : BinaryArithBasicBv => "bv8.sub";
op bv8_mul : BinaryArithBasicBv => "bv8.mul";
op bv16_add : BinaryArithBasicBv => "bv16.add";
op bv16_sub : BinaryArithBasicBv => "bv16.sub";
op bv16_mul : BinaryArithBasicBv => "bv16.mul";
op bv32_add : BinaryArithBasicBv => "bv32.add";
op bv32_sub : BinaryArithBasicBv => "bv32.sub";
op bv32_mul : BinaryArithBasicBv => "bv32.mul";
op bv64_add : BinaryArithBasicBv => "bv64.add";
op bv128_add : BinaryArithBasicBv => "bv128.add";
op bv64_sub : BinaryArithBasicBv => "bv64.sub";
op bv128_sub : BinaryArithBasicBv => "bv128.sub";
op bv64_mul : BinaryArithBasicBv => "bv64.mul";
op bv128_mul : BinaryArithBasicBv => "bv128.mul";
fn binaryArithBasicBv (W : Type, f : BinaryArithBasicBv, a : bv W, b : bv W) : bv W => f "(" a ", " b ")";

// ---- BinaryArithDivModInt ----
category BinaryArithDivModInt;
op int_div : BinaryArithDivModInt => "int.div";
op int_mod : BinaryArithDivModInt => "int.mod";
fn binaryArithDivModInt (f : BinaryArithDivModInt, a : int, b : int) : int => f "(" a ", " b ")";

// ---- BinaryArithDivModReal ----
category BinaryArithDivModReal;
op real_div : BinaryArithDivModReal => "real.div";
fn binaryArithDivModReal (f : BinaryArithDivModReal, a : real, b : real) : real => f "(" a ", " b ")";

// ---- BinaryArithDivModBv (width-polymorphic) ----
category BinaryArithDivModBv;
op bv1_uDiv : BinaryArithDivModBv => "bv1.uDiv";
op bv1_uMod : BinaryArithDivModBv => "bv1.uMod";
op bv1_sDiv : BinaryArithDivModBv => "bv1.sDiv";
op bv1_sMod : BinaryArithDivModBv => "bv1.sMod";
op bv8_uDiv : BinaryArithDivModBv => "bv8.uDiv";
op bv8_uMod : BinaryArithDivModBv => "bv8.uMod";
op bv8_sDiv : BinaryArithDivModBv => "bv8.sDiv";
op bv8_sMod : BinaryArithDivModBv => "bv8.sMod";
op bv16_uDiv : BinaryArithDivModBv => "bv16.uDiv";
op bv16_uMod : BinaryArithDivModBv => "bv16.uMod";
op bv16_sDiv : BinaryArithDivModBv => "bv16.sDiv";
op bv16_sMod : BinaryArithDivModBv => "bv16.sMod";
op bv32_uDiv : BinaryArithDivModBv => "bv32.uDiv";
op bv32_uMod : BinaryArithDivModBv => "bv32.uMod";
op bv32_sDiv : BinaryArithDivModBv => "bv32.sDiv";
op bv32_sMod : BinaryArithDivModBv => "bv32.sMod";
op bv64_uDiv : BinaryArithDivModBv => "bv64.uDiv";
op bv128_uDiv : BinaryArithDivModBv => "bv128.uDiv";
op bv64_uMod : BinaryArithDivModBv => "bv64.uMod";
op bv128_uMod : BinaryArithDivModBv => "bv128.uMod";
op bv64_sDiv : BinaryArithDivModBv => "bv64.sDiv";
op bv128_sDiv : BinaryArithDivModBv => "bv128.sDiv";
op bv64_sMod : BinaryArithDivModBv => "bv64.sMod";
op bv128_sMod : BinaryArithDivModBv => "bv128.sMod";
fn binaryArithDivModBv (W : Type, f : BinaryArithDivModBv, a : bv W, b : bv W) : bv W => f "(" a ", " b ")";

// ---- BinaryBitwiseBv (width-polymorphic) ----
category BinaryBitwiseBv;
op bv1_and : BinaryBitwiseBv => "bv1.and";
op bv1_or : BinaryBitwiseBv => "bv1.or";
op bv1_xor : BinaryBitwiseBv => "bv1.xor";
op bv1_shl : BinaryBitwiseBv => "bv1.shl";
op bv1_uShr : BinaryBitwiseBv => "bv1.uShr";
op bv1_sShr : BinaryBitwiseBv => "bv1.sShr";
op bv8_and : BinaryBitwiseBv => "bv8.and";
op bv8_or : BinaryBitwiseBv => "bv8.or";
op bv8_xor : BinaryBitwiseBv => "bv8.xor";
op bv8_shl : BinaryBitwiseBv => "bv8.shl";
op bv8_uShr : BinaryBitwiseBv => "bv8.uShr";
op bv8_sShr : BinaryBitwiseBv => "bv8.sShr";
op bv16_and : BinaryBitwiseBv => "bv16.and";
op bv16_or : BinaryBitwiseBv => "bv16.or";
op bv16_xor : BinaryBitwiseBv => "bv16.xor";
op bv16_shl : BinaryBitwiseBv => "bv16.shl";
op bv16_uShr : BinaryBitwiseBv => "bv16.uShr";
op bv16_sShr : BinaryBitwiseBv => "bv16.sShr";
op bv32_and : BinaryBitwiseBv => "bv32.and";
op bv32_or : BinaryBitwiseBv => "bv32.or";
op bv32_xor : BinaryBitwiseBv => "bv32.xor";
op bv32_shl : BinaryBitwiseBv => "bv32.shl";
op bv32_uShr : BinaryBitwiseBv => "bv32.uShr";
op bv32_sShr : BinaryBitwiseBv => "bv32.sShr";
op bv64_and : BinaryBitwiseBv => "bv64.and";
op bv128_and : BinaryBitwiseBv => "bv128.and";
op bv64_or : BinaryBitwiseBv => "bv64.or";
op bv128_or : BinaryBitwiseBv => "bv128.or";
op bv64_xor : BinaryBitwiseBv => "bv64.xor";
op bv128_xor : BinaryBitwiseBv => "bv128.xor";
op bv64_shl : BinaryBitwiseBv => "bv64.shl";
op bv128_shl : BinaryBitwiseBv => "bv128.shl";
op bv64_uShr : BinaryBitwiseBv => "bv64.uShr";
op bv128_uShr : BinaryBitwiseBv => "bv128.uShr";
op bv64_sShr : BinaryBitwiseBv => "bv64.sShr";
op bv128_sShr : BinaryBitwiseBv => "bv128.sShr";
fn binaryBitwiseBv (W : Type, f : BinaryBitwiseBv, a : bv W, b : bv W) : bv W => f "(" a ", " b ")";

// ---- BinarySafeInt ----
category BinarySafeInt;
op int_safeDiv : BinarySafeInt => "int.safeDiv";
op int_safeMod : BinarySafeInt => "int.safeMod";
fn binarySafeInt (f : BinarySafeInt, a : int, b : int) : int => f "(" a ", " b ")";

// ---- BinarySafeBv (width-polymorphic) ----
category BinarySafeBv;
op bv1_safeAdd : BinarySafeBv => "bv1.safeAdd";
op bv1_safeSub : BinarySafeBv => "bv1.safeSub";
op bv1_safeMul : BinarySafeBv => "bv1.safeMul";
op bv1_safeUAdd : BinarySafeBv => "bv1.safeUAdd";
op bv1_safeUSub : BinarySafeBv => "bv1.safeUSub";
op bv1_safeUMul : BinarySafeBv => "bv1.safeUMul";
op bv1_safeSDiv : BinarySafeBv => "bv1.safeSDiv";
op bv1_safeSMod : BinarySafeBv => "bv1.safeSMod";
op bv8_safeAdd : BinarySafeBv => "bv8.safeAdd";
op bv8_safeSub : BinarySafeBv => "bv8.safeSub";
op bv8_safeMul : BinarySafeBv => "bv8.safeMul";
op bv8_safeUAdd : BinarySafeBv => "bv8.safeUAdd";
op bv8_safeUSub : BinarySafeBv => "bv8.safeUSub";
op bv8_safeUMul : BinarySafeBv => "bv8.safeUMul";
op bv8_safeSDiv : BinarySafeBv => "bv8.safeSDiv";
op bv8_safeSMod : BinarySafeBv => "bv8.safeSMod";
op bv16_safeAdd : BinarySafeBv => "bv16.safeAdd";
op bv16_safeSub : BinarySafeBv => "bv16.safeSub";
op bv16_safeMul : BinarySafeBv => "bv16.safeMul";
op bv16_safeUAdd : BinarySafeBv => "bv16.safeUAdd";
op bv16_safeUSub : BinarySafeBv => "bv16.safeUSub";
op bv16_safeUMul : BinarySafeBv => "bv16.safeUMul";
op bv16_safeSDiv : BinarySafeBv => "bv16.safeSDiv";
op bv16_safeSMod : BinarySafeBv => "bv16.safeSMod";
op bv32_safeAdd : BinarySafeBv => "bv32.safeAdd";
op bv32_safeSub : BinarySafeBv => "bv32.safeSub";
op bv32_safeMul : BinarySafeBv => "bv32.safeMul";
op bv32_safeUAdd : BinarySafeBv => "bv32.safeUAdd";
op bv32_safeUSub : BinarySafeBv => "bv32.safeUSub";
op bv32_safeUMul : BinarySafeBv => "bv32.safeUMul";
op bv32_safeSDiv : BinarySafeBv => "bv32.safeSDiv";
op bv32_safeSMod : BinarySafeBv => "bv32.safeSMod";
op bv64_safeAdd : BinarySafeBv => "bv64.safeAdd";
op bv128_safeAdd : BinarySafeBv => "bv128.safeAdd";
op bv64_safeSub : BinarySafeBv => "bv64.safeSub";
op bv128_safeSub : BinarySafeBv => "bv128.safeSub";
op bv64_safeMul : BinarySafeBv => "bv64.safeMul";
op bv128_safeMul : BinarySafeBv => "bv128.safeMul";
op bv64_safeUAdd : BinarySafeBv => "bv64.safeUAdd";
op bv128_safeUAdd : BinarySafeBv => "bv128.safeUAdd";
op bv64_safeUSub : BinarySafeBv => "bv64.safeUSub";
op bv128_safeUSub : BinarySafeBv => "bv128.safeUSub";
op bv64_safeUMul : BinarySafeBv => "bv64.safeUMul";
op bv128_safeUMul : BinarySafeBv => "bv128.safeUMul";
op bv64_safeSDiv : BinarySafeBv => "bv64.safeSDiv";
op bv128_safeSDiv : BinarySafeBv => "bv128.safeSDiv";
op bv64_safeSMod : BinarySafeBv => "bv64.safeSMod";
op bv128_safeSMod : BinarySafeBv => "bv128.safeSMod";
fn binarySafeBv (W : Type, f : BinarySafeBv, a : bv W, b : bv W) : bv W => f "(" a ", " b ")";

// ---- BinaryTruncInt ----
category BinaryTruncInt;
op int_divT : BinaryTruncInt => "int.divT";
op int_modT : BinaryTruncInt => "int.modT";
op int_safeDivT : BinaryTruncInt => "int.safeDivT";
op int_safeModT : BinaryTruncInt => "int.safeModT";
fn binaryTruncInt (f : BinaryTruncInt, a : int, b : int) : int => f "(" a ", " b ")";

// ---- BinaryCmpBaseInt ----
category BinaryCmpBaseInt;
op int_le : BinaryCmpBaseInt => "int.le";
op int_lt : BinaryCmpBaseInt => "int.lt";
op int_ge : BinaryCmpBaseInt => "int.ge";
op int_gt : BinaryCmpBaseInt => "int.gt";
fn binaryCmpBaseInt (f : BinaryCmpBaseInt, a : int, b : int) : bool => f "(" a ", " b ")";

// ---- BinaryCmpBaseReal ----
category BinaryCmpBaseReal;
op real_le : BinaryCmpBaseReal => "real.le";
op real_lt : BinaryCmpBaseReal => "real.lt";
op real_ge : BinaryCmpBaseReal => "real.ge";
op real_gt : BinaryCmpBaseReal => "real.gt";
fn binaryCmpBaseReal (f : BinaryCmpBaseReal, a : real, b : real) : bool => f "(" a ", " b ")";

// ---- BinaryCmpBaseBv (width-polymorphic: a b : bv W -> bool) ----
category BinaryCmpBaseBv;
op bv1_uLe : BinaryCmpBaseBv => "bv1.uLe";
op bv1_uLt : BinaryCmpBaseBv => "bv1.uLt";
op bv1_uGe : BinaryCmpBaseBv => "bv1.uGe";
op bv1_uGt : BinaryCmpBaseBv => "bv1.uGt";
op bv8_uLe : BinaryCmpBaseBv => "bv8.uLe";
op bv8_uLt : BinaryCmpBaseBv => "bv8.uLt";
op bv8_uGe : BinaryCmpBaseBv => "bv8.uGe";
op bv8_uGt : BinaryCmpBaseBv => "bv8.uGt";
op bv16_uLe : BinaryCmpBaseBv => "bv16.uLe";
op bv16_uLt : BinaryCmpBaseBv => "bv16.uLt";
op bv16_uGe : BinaryCmpBaseBv => "bv16.uGe";
op bv16_uGt : BinaryCmpBaseBv => "bv16.uGt";
op bv32_uLe : BinaryCmpBaseBv => "bv32.uLe";
op bv32_uLt : BinaryCmpBaseBv => "bv32.uLt";
op bv32_uGe : BinaryCmpBaseBv => "bv32.uGe";
op bv32_uGt : BinaryCmpBaseBv => "bv32.uGt";
op bv64_uLe : BinaryCmpBaseBv => "bv64.uLe";
op bv128_uLe : BinaryCmpBaseBv => "bv128.uLe";
op bv64_uLt : BinaryCmpBaseBv => "bv64.uLt";
op bv128_uLt : BinaryCmpBaseBv => "bv128.uLt";
op bv64_uGe : BinaryCmpBaseBv => "bv64.uGe";
op bv128_uGe : BinaryCmpBaseBv => "bv128.uGe";
op bv64_uGt : BinaryCmpBaseBv => "bv64.uGt";
op bv128_uGt : BinaryCmpBaseBv => "bv128.uGt";
fn binaryCmpBaseBv (W : Type, f : BinaryCmpBaseBv, a : bv W, b : bv W) : bool => f "(" a ", " b ")";

// ---- BinaryCmpSignedBv (width-polymorphic) ----
category BinaryCmpSignedBv;
op bv1_sLe : BinaryCmpSignedBv => "bv1.sLe";
op bv1_sLt : BinaryCmpSignedBv => "bv1.sLt";
op bv1_sGe : BinaryCmpSignedBv => "bv1.sGe";
op bv1_sGt : BinaryCmpSignedBv => "bv1.sGt";
op bv8_sLe : BinaryCmpSignedBv => "bv8.sLe";
op bv8_sLt : BinaryCmpSignedBv => "bv8.sLt";
op bv8_sGe : BinaryCmpSignedBv => "bv8.sGe";
op bv8_sGt : BinaryCmpSignedBv => "bv8.sGt";
op bv16_sLe : BinaryCmpSignedBv => "bv16.sLe";
op bv16_sLt : BinaryCmpSignedBv => "bv16.sLt";
op bv16_sGe : BinaryCmpSignedBv => "bv16.sGe";
op bv16_sGt : BinaryCmpSignedBv => "bv16.sGt";
op bv32_sLe : BinaryCmpSignedBv => "bv32.sLe";
op bv32_sLt : BinaryCmpSignedBv => "bv32.sLt";
op bv32_sGe : BinaryCmpSignedBv => "bv32.sGe";
op bv32_sGt : BinaryCmpSignedBv => "bv32.sGt";
op bv64_sLe : BinaryCmpSignedBv => "bv64.sLe";
op bv128_sLe : BinaryCmpSignedBv => "bv128.sLe";
op bv64_sLt : BinaryCmpSignedBv => "bv64.sLt";
op bv128_sLt : BinaryCmpSignedBv => "bv128.sLt";
op bv64_sGe : BinaryCmpSignedBv => "bv64.sGe";
op bv128_sGe : BinaryCmpSignedBv => "bv128.sGe";
op bv64_sGt : BinaryCmpSignedBv => "bv64.sGt";
op bv128_sGt : BinaryCmpSignedBv => "bv128.sGt";
fn binaryCmpSignedBv (W : Type, f : BinaryCmpSignedBv, a : bv W, b : bv W) : bool => f "(" a ", " b ")";

// ---- BinaryOverflowBv (width-polymorphic: a b : bv W -> bool) ----
category BinaryOverflowBv;
op bv1_sAddOverflow : BinaryOverflowBv => "bv1.sAddOverflow";
op bv1_sSubOverflow : BinaryOverflowBv => "bv1.sSubOverflow";
op bv1_sMulOverflow : BinaryOverflowBv => "bv1.sMulOverflow";
op bv1_sDivOverflow : BinaryOverflowBv => "bv1.sDivOverflow";
op bv1_uAddOverflow : BinaryOverflowBv => "bv1.uAddOverflow";
op bv1_uSubOverflow : BinaryOverflowBv => "bv1.uSubOverflow";
op bv1_uMulOverflow : BinaryOverflowBv => "bv1.uMulOverflow";
op bv8_sAddOverflow : BinaryOverflowBv => "bv8.sAddOverflow";
op bv8_sSubOverflow : BinaryOverflowBv => "bv8.sSubOverflow";
op bv8_sMulOverflow : BinaryOverflowBv => "bv8.sMulOverflow";
op bv8_sDivOverflow : BinaryOverflowBv => "bv8.sDivOverflow";
op bv8_uAddOverflow : BinaryOverflowBv => "bv8.uAddOverflow";
op bv8_uSubOverflow : BinaryOverflowBv => "bv8.uSubOverflow";
op bv8_uMulOverflow : BinaryOverflowBv => "bv8.uMulOverflow";
op bv16_sAddOverflow : BinaryOverflowBv => "bv16.sAddOverflow";
op bv16_sSubOverflow : BinaryOverflowBv => "bv16.sSubOverflow";
op bv16_sMulOverflow : BinaryOverflowBv => "bv16.sMulOverflow";
op bv16_sDivOverflow : BinaryOverflowBv => "bv16.sDivOverflow";
op bv16_uAddOverflow : BinaryOverflowBv => "bv16.uAddOverflow";
op bv16_uSubOverflow : BinaryOverflowBv => "bv16.uSubOverflow";
op bv16_uMulOverflow : BinaryOverflowBv => "bv16.uMulOverflow";
op bv32_sAddOverflow : BinaryOverflowBv => "bv32.sAddOverflow";
op bv32_sSubOverflow : BinaryOverflowBv => "bv32.sSubOverflow";
op bv32_sMulOverflow : BinaryOverflowBv => "bv32.sMulOverflow";
op bv32_sDivOverflow : BinaryOverflowBv => "bv32.sDivOverflow";
op bv32_uAddOverflow : BinaryOverflowBv => "bv32.uAddOverflow";
op bv32_uSubOverflow : BinaryOverflowBv => "bv32.uSubOverflow";
op bv32_uMulOverflow : BinaryOverflowBv => "bv32.uMulOverflow";
op bv64_sAddOverflow : BinaryOverflowBv => "bv64.sAddOverflow";
op bv128_sAddOverflow : BinaryOverflowBv => "bv128.sAddOverflow";
op bv64_sSubOverflow : BinaryOverflowBv => "bv64.sSubOverflow";
op bv128_sSubOverflow : BinaryOverflowBv => "bv128.sSubOverflow";
op bv64_sMulOverflow : BinaryOverflowBv => "bv64.sMulOverflow";
op bv128_sMulOverflow : BinaryOverflowBv => "bv128.sMulOverflow";
op bv64_sDivOverflow : BinaryOverflowBv => "bv64.sDivOverflow";
op bv128_sDivOverflow : BinaryOverflowBv => "bv128.sDivOverflow";
op bv64_uAddOverflow : BinaryOverflowBv => "bv64.uAddOverflow";
op bv128_uAddOverflow : BinaryOverflowBv => "bv128.uAddOverflow";
op bv64_uSubOverflow : BinaryOverflowBv => "bv64.uSubOverflow";
op bv128_uSubOverflow : BinaryOverflowBv => "bv128.uSubOverflow";
op bv64_uMulOverflow : BinaryOverflowBv => "bv64.uMulOverflow";
op bv128_uMulOverflow : BinaryOverflowBv => "bv128.uMulOverflow";
fn binaryOverflowBv (W : Type, f : BinaryOverflowBv, a : bv W, b : bv W) : bool => f "(" a ", " b ")";

// ---- Bitvector concat and extract ----
fn bvconcat8 (a : bv W8, b : bv W8) : bv W16 => "bvconcat{8}{8}" "(" a ", " b ")";
fn bvconcat16 (a : bv W16, b : bv W16) : bv W32 => "bvconcat{16}{16}" "(" a ", " b ")";
fn bvconcat32 (a : bv W32, b : bv W32) : bv W64 => "bvconcat{32}{32}" "(" a ", " b ")";

fn bvextract_7_7 (a : bv W8) : bv W1 => "bvextract{7}{7}{8}" "(" a ")";
fn bvextract_15_15 (a : bv W16) : bv W1 => "bvextract{15}{15}{16}" "(" a ")";
fn bvextract_31_31 (a : bv W32) : bv W1 => "bvextract{31}{31}{32}" "(" a ")";
fn bvextract_7_0_16 (a : bv W16) : bv W8 => "bvextract{7}{0}{16}" "(" a ")";
fn bvextract_7_0_32 (a : bv W32) : bv W8 => "bvextract{7}{0}{32}" "(" a ")";
fn bvextract_15_0_32 (a : bv W32) : bv W16 => "bvextract{15}{0}{32}" "(" a ")";
fn bvextract_7_0_64 (a : bv W64) : bv W8 => "bvextract{7}{0}{64}" "(" a ")";
fn bvextract_15_0_64 (a : bv W64) : bv W16 => "bvextract{15}{0}{64}" "(" a ")";
fn bvextract_31_0_64 (a : bv W64) : bv W32 => "bvextract{31}{0}{64}" "(" a ")";

// ---- Quantifiers and binders ----
category TriggerGroup;
category Triggers;
op trigger (exprs : CommaSepBy Expr) : TriggerGroup =>
  " { " exprs " }\n  ";
op triggersAtom (group : TriggerGroup) : Triggers =>
  group;
op triggersPush (triggers : Triggers, group : TriggerGroup) : Triggers =>
  triggers group;

// Lambda abstraction
fn lambda (tp : Type, d : DeclList, @[scope(d)] body : tp) : fnOf(d, tp) =>
  @[prec(4)] "fun " d " => " body:3;

// "have" binding: `have x : T = v in body`. Syntactic sugar for a lambda
// application `(fun x : T => body) v`; `x` is in scope only in `body`. The
// binder is a single-element `DeclList`, reusing the same scoping machinery as
// `lambda`/`forall`.
fn have_expr (tp : Type, resTp : Type, d : DeclList, val : tp, @[scope(d)] body : resTp) : resTp =>
  @[prec(2)] "have " d " = " val:0 " in " body:3;

// Application of an expression to an argument
fn apply_expr (inTp : Type, outTp : Type, f : inTp -> outTp, x : inTp) : outTp =>
  "(" f ")" "(" x ")";

// Quantifiers without triggers
// A quantifier's body extends as far as possible, so a quantifier has the
// precedence of `<==>`, the loosest operator its body admits: it is printed in
// parentheses as an operand, as in `(forall x :: p) ==> q`, while a nested
// quantifier `forall x :: forall y :: p` needs none. `fun` is the same.
fn forall (d : DeclList, @[scope(d)] b : bool) : bool =>
  @[prec(4)] "forall " d " :: " b:3;
fn exists (d : DeclList, @[scope(d)] b : bool) : bool =>
  @[prec(4)] "exists " d " :: " b:3;

// Quantifiers with triggers
fn forallT (d : DeclList, @[scope(d)] triggers : Triggers,  @[scope(d)] b : bool) : bool =>
  @[prec(4)] "forall " d " :: " triggers indent(2, b:3);
fn existsT (d : DeclList, @[scope(d)] triggers : Triggers,  @[scope(d)] b : bool) : bool =>
  @[prec(4)] "exists " d " :: " triggers indent(2, b:3);

// ═══════════════════════════════════════════════════════════════════
// STATEMENTS
// ═══════════════════════════════════════════════════════════════════

// ---- Assignment targets ----
category Lhs;
op lhsIdent (v : Ident) : Lhs => v;
op lhsArray (tp : Type, a : Lhs, idx : tp) : Lhs => a "[" idx "]";

// ---- Statements (var, assign, assume/assert, if, call, blocks) ----
category Statement;
category Block;
category Else;
category Label;

op label (l : Ident) : Label => "[" l "]: ";
// `check` is a keyword (the check-only assertion), so a label named `check` is its own rule.
op labelCheckWord : Label => "[" "check" "]: ";

// The name of a block, a CFG block, or a goto or exit target. A name that is the keyword
// `check` is its own rule, as for `Label`.
category LabelName;
op labelNameIdent (l : Ident) : LabelName => l;
op labelNameCheck : LabelName => "check";

@[scope(dl)]
op varStatement (annots : Option MetadataAnn, dl : DeclList) : Statement => annots:0 "var " dl ";";
@[declare(v, tp)]
op initStatement (annots : Option MetadataAnn, tp : Type, v : Ident, e : tp) : Statement => annots:0 "var " v " : " tp " := " e ";";
op assign (annots : Option MetadataAnn, tp : Type, v : Lhs, e : tp) : Statement => annots:0 v:0 " := " e ";";
op assume (annots : Option MetadataAnn, label : Option Label, c : bool) : Statement =>
  annots:0 "assume " label c ";";
op assert (annots : Option MetadataAnn, label : Option Label, c : bool) : Statement =>
  annots:0 "assert " label c ";";
// A check-only assertion (`Cmd.check`): checked, but not assumed by later checks.
op checkStmt (annots : Option MetadataAnn, label : Option Label, c : bool) : Statement =>
  annots:0 "check " label c ";";
op cover (annots : Option MetadataAnn, label : Option Label, c : bool) : Statement =>
  annots:0 "cover " label c ";";
category ExprOrNondet;
op condDet (c : bool) : ExprOrNondet => "(" c ")";
op condNondet : ExprOrNondet => "*";

op if_statement (annots : Option MetadataAnn, c : ExprOrNondet, t : Block, f : Else) : Statement => annots:0 "if " c:0 " " t:0 f:0;
op else0 () : Else =>;
op else1 (f : Block) : Else => " else " f:0;
op havoc_statement (annots : Option MetadataAnn, v : Ident) : Statement => annots:0 "havoc " v ";";

// ---- Loops (invariants, measure, while) ----
category Invariant;
op invariant (label : Option Label, e : Expr) : Invariant => "invariant" label e ";";

category Invariants;
op nilInvariants : Invariants => ;
op consInvariants(label : Option Label, e : Expr, is : Invariants) : Invariants =>
  "invariant " label e "\n" is:0;

category Measure;
op measure_mk (e : Expr) : Measure => "decreases " e "\n";

op while_statement (annots : Option MetadataAnn, c : ExprOrNondet, m : Option Measure, is : Invariants, body : Block) : Statement =>
  annots:0 "while " c:0 "\n" m:0 is body:0;

category CallArg;
op callArgExpr (e : Expr) : CallArg => e;
op callArgOut (v : Ident) : CallArg => "out " v;
op callArgInout (v : Ident) : CallArg => "inout " v;

op call_statement (annots : Option MetadataAnn, f : Ident, args : CommaSepBy CallArg) : Statement =>
   annots:0 "call " f "(" args ")" ";";

@[scope(c)]
op block (c : NewlineSepBy Statement) : Block => "{\n  " indent(2, c) "\n}";
op block_statement (annots : Option MetadataAnn, label : LabelName, b : Block) : Statement =>
  annots:0 label ": " b:0;
op exit_statement (annots : Option MetadataAnn, label : LabelName) : Statement =>
  annots:0 "exit " label ";";

// ═══════════════════════════════════════════════════════════════════
// DECLARATIONS & PROGRAMS
// ═══════════════════════════════════════════════════════════════════

// ---- Procedure specs (requires / ensures) ----
category SpecElt;
category Free;
op free () : Free => "free ";
op ensures_spec (label : Option Label, free? : Option Free, b : bool) : SpecElt =>
  free?:0 "ensures " label b ";\n";
op requires_spec (label : Option Label, free? : Option Free, b : bool) : SpecElt =>
  free?:0 "requires " label b ";\n";

category Spec;
op spec_mk (elts : Seq SpecElt) : Spec => "spec " indent(2, "{\n" elts "} ");
// A contract about the fragment of the heap `h` the procedure owns, written exactly
// `spec separation(h)`: "spec separation(" is one token, so that `separation` stays an
// ordinary identifier. See `Core.SeparationSpec.separationSpec` for the whole-heap contract it
// stands for. The contract is proved in Lean: the SMT verifier refuses a program that has one,
// as unsupported (see `Core.SeparationSpec`).
op spec_separation_mk (h : Ident, elts : Seq SpecElt) : Spec =>
  "spec separation(" h ") " indent(2, "{\n" elts "} ");

// ---- Procedure parameter bindings ----
category Binding;
@[declare(name, tp)]
op mkBinding (name : Ident, tp : TypeP) : Binding => @[prec(40)] name " : " tp:0;
@[declare(name, tp)]
op outBinding (name : Ident, tp : TypeP) : Binding => @[prec(40)] "out " name " : " tp:0;
@[declare(name, tp)]
op inoutBinding (name : Ident, tp : TypeP) : Binding => @[prec(40)] "inout " name " : " tp:0;
@[declare(name, tp)]
op casesBinding (name : Ident, tp : TypeP) : Binding => @[prec(40)] "@[cases] " name " : " tp:0;

category Bindings;
@[scope(bindings)]
op mkBindings (bindings : CommaSepBy Binding) : Bindings => " (" bindings ")";

// ---- Commands (procedures, type/const/function declarations, programs) ----
// `opaque` before a body makes the procedure opaque (`Body.isOpaque`): its callers know it only
// through its contract, and its body is still verified.
category OpaqueMark;
op opaque_mark () : OpaqueMark => "opaque ";

op command_procedure (annots : Option MetadataAnn,
                      name : Ident,
                      typeArgs : Option TypeArgs,
                      @[scope(typeArgs)] b : Bindings,
                      @[scope(b)] s: Option Spec,
                      opq : Option OpaqueMark,
                      @[scope(b)] body : Option Block) :
  Command =>
  @[prec(10)] annots:0 "procedure " name typeArgs b "\n"
              s opq body ";\n";

// (FIXME) Change when DDM supports type declarations like so:
// type Array a;
// instead of
// type Array (a : Type);
// where the former is what Boogie does.
@[declareType(name, some args)]
op command_typedecl (annots : Option MetadataAnn, name : Ident, args : Option Bindings) : Command =>
  annots:0 "type " name args ";\n";

@[aliasType(name, some args, rhs)]
op command_typesynonym (annots : Option MetadataAnn,
                        name : Ident,
                        args : Option Bindings,
                        targs : Option TypeArgs,
                        @[scope(args)] rhs : Type) : Command =>
  annots:0 "type " name args " := " targs rhs ";\n";

// The `inline` marker, shared by constant and function definitions. It requests
// that the body be substituted at each use during symbolic evaluation.
category Inline;
op inline () : Inline => "inline ";

// A constant declaration. Sugar for a nullary function without a body.
//
// Neither constant form takes type arguments: a constant is monomorphic. A
// polymorphic nullary value is a function, and is written with `function`
// syntax, where the quantification is visible and in scope.
@[declare(name, r)]
op command_constdecl (annots : Option MetadataAnn,
                      name : Ident,
                      r : Type) : Command =>
  annots:0 "const " name ":" r ";\n";

// A constant with a right-hand side. Sugar for a nullary function whose body is
// `v`, taking the same defaults as a function definition: the value is recorded
// on the declaration, and it is substituted at each use only when marked
// `inline`.
//
// As in `command_fndef`, `inline?` is declared last but written first, so that
// the marker reads as a prefix of the declaration.
@[declare(name, r)]
op command_constdef (annots : Option MetadataAnn,
                     name : Ident,
                     r : Type,
                     v : r,
                     inline? : Option Inline) : Command =>
  annots:0 inline? "const " name ":" r " := " v ";\n";

@[declareFn(name, b, r)]
op command_fndecl (annots : Option MetadataAnn,
                   name : Ident,
                   typeArgs : Option TypeArgs,
                   @[scope(typeArgs)] b : Bindings,
                   @[scope(typeArgs)] r : Type) : Command =>
  annots:0 "function " name typeArgs b " : " r ";\n";

// Note: when editing command_fndef, consider whether recfn_decl needs
// matching edits.
@[declareFn(name, b, r)]
op command_fndef (annots : Option MetadataAnn,
                  name : Ident,
                  typeArgs : Option TypeArgs,
                  @[scope(typeArgs)] b : Bindings,
                  @[scope(typeArgs)] r : Type,
                  @[scope(b)] preconds : SpacePrefixSepBy SpecElt,
                  @[scope(b)] c : r,
                  // Prefer adding the inline attribute here so
                  // that the order of the arguments in the fndecl and fndef
                  // agree.
                  inline? : Option Inline) : Command =>
  annots:0 inline? "function " name typeArgs b " : " r indent(2, preconds) " {\n  " indent(2, c) "\n}\n";

// Recursive (and mutually recursive) function declarations.
// A single recursive function is a 1-element block, just like datatypes.
category RecFnDecl;

@[declareFn(name, b, r)]
op recfn_decl (name : Ident,
               typeArgs : Option TypeArgs,
               @[scope(typeArgs)] b : Bindings,
               @[scope(typeArgs)] r : Type,
               @[scope(b)] preconds : SpacePrefixSepBy SpecElt,
               @[scope(b)] decreases : Option Measure,
               @[scope(b)] c : r) : RecFnDecl =>
  "function " name typeArgs b " : " r indent(2, preconds) "\n" indent(2, decreases) "{\n  " indent(2, c) "\n}";

@[scope(recfns), preRegisterFunctions(recfns)]
op command_recfndefs (annots : Option MetadataAnn, recfns : NewlineSepBy RecFnDecl) : Command =>
  annots:0 "rec " recfns ";\n";

// Function declaration statement
@[declareFn(name, b, r)]
op funcDecl_statement (annots : Option MetadataAnn,
                       name : Ident,
                       typeArgs : Option TypeArgs,
                       @[scope(typeArgs)] b : Bindings,
                       @[scope(typeArgs)] r : Type,
                       @[scope(b)] preconds : SpacePrefixSepBy SpecElt,
                       @[scope(b)] body : r,
                       inline? : Option Inline) : Statement =>
  annots:0 inline? "function " name typeArgs b " : " r indent(2, preconds) " { " body " }";

// Type declaration statement
@[declareScopedType(name, some args)]
op typeDecl_statement (annots : Option MetadataAnn, name : Ident, args : Option Bindings) : Statement =>
  annots:0 "type " name args ";";

op command_axiom (annots : Option MetadataAnn, label : Option Label, e : bool) : Command =>
  annots:0 "axiom " label e ";\n";

// The name of a declaration followed by a parameter list, which unlike `Label`
// is not followed by a colon.
category DeclLabel;
op declLabel (l : Ident) : DeclLabel => "[" l "] ";

// `axiom [name] (x : T, ...) { triggers }: e;` stands for
// `axiom [name]: forall x : T, ... :: { triggers } e;`.
op command_axiom_params (annots : Option MetadataAnn, label : Option DeclLabel,
                         params : DeclList,
                         @[scope(params)] triggers : Option Triggers,
                         @[scope(params)] e : bool) : Command =>
  annots:0 "axiom " label "(" params ")" triggers ": " e ";\n";

// A lemma is a proposition that must be proved, written like an axiom.
op command_lemma (annots : Option MetadataAnn, label : Option Label, e : bool) : Command =>
  annots:0 "lemma " label e ";\n";

// Unlike an axiom, a lemma may take type parameters, written as for a procedure.
op command_lemma_params (annots : Option MetadataAnn, label : Option DeclLabel,
                         typeArgs : Option TypeArgs,
                         @[scope(typeArgs)] params : DeclList,
                         @[scope(params)] triggers : Option Triggers,
                         @[scope(params)] e : bool) : Command =>
  annots:0 "lemma " label typeArgs "(" params ")" triggers ": " e ";\n";

// A lemma with type parameters and no parameter list, `lemma [name] <a>: e;`.
op command_lemma_targs (annots : Option MetadataAnn, label : Option DeclLabel,
                        typeArgs : TypeArgs,
                        @[scope(typeArgs)] e : bool) : Command =>
  annots:0 "lemma " label typeArgs ": " e ";\n";

op command_distinct (annots : Option MetadataAnn, label : Option Label, exprs : CommaSepBy Expr) : Command =>
  annots:0 "distinct " label "[" exprs "]" ";\n";

// Top-level block command for parsing statements directly
op command_block (b : Block) : Command =>
  b ";\n";

// =====================================================================
// Datatype Syntax Categories
// =====================================================================

// Constructor syntax for datatypes
category Constructor;
category ConstructorList;

@[constructor(name, fields)]
op constructor_mk (name : Ident, fields : Option (CommaSepBy Binding)) :
    Constructor => name "(" fields ")";

@[constructorListAtom(c)]
op constructorListAtom (c : Constructor) : ConstructorList => "\n  " c:0;

@[constructorListPush(cl, c)]
op constructorListPush (cl : ConstructorList, c : Constructor)
    : ConstructorList => cl:0 ",\n  " c:0;

// preRegisterTypes on command_datatypes handles bringing datatype names into
// scope; @[scopeTVar(typeParams)] brings type parameters into scope for constructors.
category DatatypeDecl;

@[declareDatatype(name, typeParams, constructors,
    perConstructor([.datatype, .literal "..is", .constructor],
                   [.datatype], .builtin "bool"),
    perField([.datatype, .literal "..", .field], [.datatype], .fieldType),
    perField([.datatype, .literal "..", .field, .literal "!"], [.datatype], .fieldType))]
op datatype_decl (name : Ident,
                  typeParams : Option Bindings,
                  @[scopeTVar(typeParams)] constructors : ConstructorList)
      : DatatypeDecl =>
      "datatype " name typeParams " {" constructors "\n}";

// Unified datatype command: one or more datatype declarations separated by
// newlines, ending with a semicolon.
//
// `@[nonempty]` is load-bearing: see
// https://github.com/strata-org/Strata/issues/1146.
@[scope(datatypes), preRegisterTypes(datatypes)]
op command_datatypes (annots : Option MetadataAnn, @[nonempty] datatypes : NewlineSepBy DatatypeDecl) : Command =>
  annots:0 datatypes ";\n";

// =====================================================================
// CFG (Unstructured Control Flow) Syntax
// =====================================================================

// Transfer commands: how a basic block ends
category Transfer;

// Unconditional goto: exactly one target.
op transfer_goto (label : LabelName) : Transfer =>
  "goto " label ";";

// Nondeterministic goto: exactly two targets chosen nondeterministically.
op transfer_nondet_goto (label1 : LabelName, label2 : LabelName) : Transfer =>
  "goto " label1 ", " label2 ";";

// Conditional goto (deterministic: condition selects between two targets)
// NOTE: We use "branch" instead of "if" to avoid ambiguity with the
// structured if-statement syntax. The DDM parser registers tokens globally,
// so "if (" in Transfer would conflict with "if (" in Statement.
op transfer_cond_goto (c : Expr, lt : LabelName, lf : LabelName) : Transfer =>
  "branch (" c ") goto " lt " else " "goto " lf ";";

// Return/finish (terminate execution)
op transfer_return : Transfer =>
  "return;";

// The commands of a CFG basic block. The newline after them is printed only
// when there is at least one command, so a block with only a transfer prints
// no blank line.
category CFGCmds;
op cfg_cmds_nil () : CFGCmds =>;
@[scope(cmds)]
op cfg_cmds (@[nonempty] cmds : NewlineSepBy Statement) : CFGCmds => cmds "\n";

// A single CFG basic block: optional annotations, label, commands, transfer.
// The transfer is in scope of the block's own commands, so its condition sees
// the locals they declare. The annotations (`@[key]`, `@[key = "s"]`,
// `@[key = (e)]`) become the block's metadata; they are not in scope of the
// block's commands, so an expression in them sees what is in scope at the
// start of the block (e.g. a loop invariant on a loop-header block).
category CFGBlock;
@[scope(cmds)]
op cfg_block (annots : Option MetadataAnn, label : LabelName, cmds : CFGCmds,
              @[scope(cmds)] tr : Transfer) : CFGBlock =>
  annots:0 label ":" " {" indent(2, "\n" cmds tr) "\n}";

// A list of CFG blocks
category CFGBlocks;
op cfg_blocks_one (b : CFGBlock) : CFGBlocks => b:0;
// `@[scope(b)]` makes `b`'s declarations visible to every textually-later
// block. Visibility is purely left-to-right in source order — it is not
// goto/dominance aware, so a block cannot see declarations in a block written
// after it, even when the control-flow graph reaches it only via that later
// block. If a later block re-declares a propagated name it silently shadows
// the earlier one (ordinary nested-scope shadowing). The type checker scopes a
// CFG-local by dominance instead, and requires every declaration of a local to
// have the same type, so the declaration name resolution picks and the one the
// type checker picks agree on the local's type.
op cfg_blocks_cons (b : CFGBlock, @[scope(b)] rest : CFGBlocks) : CFGBlocks =>
  b:0 "\n" rest:0;

// CFG body: entry label + blocks
category CFGBody;
op cfg_body (entry : LabelName, blocks : CFGBlocks) : CFGBody =>
  "cfg " entry " {\n  " indent(2, blocks:0) "\n}";

// Procedure with CFG body
op command_cfg_procedure (annots : Option MetadataAnn,
                          name : Ident,
                          typeArgs : Option TypeArgs,
                          @[scope(typeArgs)] b : Bindings,
                          @[scope(b)] s : Option Spec,
                          opq : Option OpaqueMark,
                          @[scope(b)] body : CFGBody) :
  Command =>
  @[prec(10)] annots:0 "procedure " name typeArgs b "\n"
              s opq body ";\n";

// Procedure blocks: procedures that may call each other in any order, written
// like a `rec` function block. A member is written like a procedure command
// without its closing `;`; annotations before `rec` apply to every member. A
// call names its callee by a plain identifier, so no
// name needs registering before the members are parsed.
category RecProcDecl;

op recproc_decl (annots : Option MetadataAnn,
                 name : Ident,
                 typeArgs : Option TypeArgs,
                 @[scope(typeArgs)] b : Bindings,
                 @[scope(b)] s : Option Spec,
                 opq : Option OpaqueMark,
                 @[scope(b)] body : Option Block) : RecProcDecl =>
  @[prec(10)] annots:0 "procedure " name typeArgs b "\n" s opq body;

op recproc_cfg_decl (annots : Option MetadataAnn,
                     name : Ident,
                     typeArgs : Option TypeArgs,
                     @[scope(typeArgs)] b : Bindings,
                     @[scope(b)] s : Option Spec,
                     opq : Option OpaqueMark,
                     @[scope(b)] body : CFGBody) : RecProcDecl =>
  @[prec(10)] annots:0 "procedure " name typeArgs b "\n" s opq body;

op command_recprocdefs (annots : Option MetadataAnn, procs : NewlineSepBy RecProcDecl) :
  Command =>
  annots:0 "rec " procs ";\n";

#end

---------------------------------------------------------------------

namespace CoreDDM

#strata_gen Core

end CoreDDM

---------------------------------------------------------------------

end Strata
end
