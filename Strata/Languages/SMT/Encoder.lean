/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.SMT.Solver
import Std.Tactic.BVDecide.Normalize.Prop
import Strata.Languages.SMT.DDMTransform.Parse
import Strata.Languages.SMT.Factory
import Strata.Util.Name
import Strata.Util.Tactics

/-!
Based on Cedar's Term language.
(https://github.com/cedar-policy/cedar-spec/blob/main/cedar-lean/Cedar/SymCC/Encoder.lean)

This file defines the encoder, which translates a list of boolean Terms
into a list of SMT assertions. Term encoding is trusted.

## Architecture

The encoding pipeline has two layers:

1. **Solver layer** (`SolverM`): A stateful monad that wraps the solver process
   and caches `Term → SMT-LIB string` and `TermType → SMT-LIB string`
   conversions. All string formatting lives in the Solver layer.

2. **Encoder layer** (`EncoderM`): Sits on top of `SolverM` and translates
   `Term` values to SMT-LIB commands:
   - `functions`: Maps functions to their abbreviated identifiers in SMT (e.g., `f.0`, `f.1`).
   - `isFunUninterp`: Stores whether a function has a body
   - `usedNames`: Every emitted SMT-LIB identifier
     is routed through `Strata.Name.findUnique` against this set, guaranteeing
     global uniqueness without relying on naming conventions.

The Encoder works purely with `Term` values. The `SolverM` layer handles all
string conversion and caching when emitting commands.

Deduplication of common subexpressions is handled by the Core-level
common-subexpression-elimination pass (`CommonSubexprElim.lean`), which runs as
a pipeline phase before SMT encoding. This keeps the SMT encoder simple and
close to a 1-1 translation.

 We will use the following type representations for primitive types:
 * `TermType.bool`:     builtin SMT `Bool` type
 * `TermType.int`:      builtin SMT `Int` type
 * `TermType.string`:   builtin SMT `String` type
 * `TermType.regex`:    builtin SMT `RegLan` type
 * `TermType.bitvec n`: builtin SMT `(_ BitVec n)` type

 We will represent non-primitive types as SMT algebraic datypes:
 * `TermType.option T`: a parameterized SMT algebraic datatype of the same name,
   and with the constructors `(some (val T))` and `(none)`. For each constructor
   argument, SMTLib introduces a corresponding (total) selector function. We
   will translate `Term.some` nodes in the Term language as applications of the
   `val` selector function.

 Similarly to types and attributes, all uninterpreted functions, variables, and
 Terms are mapped to their SMT encoding that conforms to the SMTLib syntax. We
 keep track of these mappings to ensure that each Term construct is translated
 to its SMT encoding exactly once.  This translation invariant is necessary for
 correctness in the case of UF names and variable names.
-/

namespace Strata.SMT

open Solver

public section

/-- SMT-LIB reserved keywords that should not be used as variable names.
    Includes command names, logical connectives, sort names, and theory
    function symbols that cvc5 disallows shadowing. -/
def smtReservedKeywords : List String :=
  -- SMT-LIB reserved words from the DDM parser
  let parserKeywords := _root_.Strata.reservedKeywords.map (·.2)
  -- Additional keywords not in the parser list
  parserKeywords ++
   ["true", "false", "Int", "Bool", "Real", "Array", "BitVec",
   -- Symbols from SMT. Note: this must be synchronized with Strata's internal SMT solver which has a denylist of
   -- names of variables/UFs/sorts.
   -- Core theory symbols
   "abs", "and", "distinct", "/", "=", ">", ">=", "ite", "=>",
   "div", "is_int", "<", "<=", "-", "mod", "*", "not", "or", "+",
   "to_int", "to_real", "xor",
   -- Nonlinear arithmetic theory symbols
   "exp", "sin", "cos", "tan", "sqrt", "pi",
   -- String theory symbols
   "str.at", "str.++", "str.contains", "str.from_code", "str.from_int",
   "str.in_re", "str.indexof", "str.is_digit", "str.<=", "str.len",
   "str.<", "str.prefixof", "str.replace", "str.substr", "str.suffixof",
   "str.to_code", "str.to_int", "str.to_re",
   -- Regex theory symbols
   "re.*", "re.+", "re.opt", "re.++", "re.union", "re.inter", "re.diff",
   "re.comp", "re.loop", "re.^", "re.range", "re.none", "re.all",
   "re.allchar",
   -- Array theory symbols
   "select", "store"]

/-- Pre-computed set of SMT reserved keywords for O(1) lookup. -/
def smtReservedKeywordsSet : Std.HashSet String :=
  Std.HashSet.ofList smtReservedKeywords

/-- Name prefixes of the theory function symbols of cvc5 and z3 beyond those in
    `smtReservedKeywords` (sets, bags, sequences, relations, tables, tuples, nullables,
    finite fields, floating point). cvc5 rejects a `declare-fun` that shadows one. -/
def solverTheoryPrefixes : List String :=
  ["set.", "bag.", "seq.", "rel.", "table.", "tuple.", "nullable.", "ff.", "fp.", "char."]

/-- Whether `name` must not be emitted as a user function's SMT-LIB name: it is a
    reserved keyword, cvc5's tuple constructor `tuple`, or has a theory symbol's
    prefix. -/
def isSolverSymbol (name : String) : Bool :=
  smtReservedKeywordsSet.contains name || name == "tuple" ||
    solverTheoryPrefixes.any (name.startsWith ·)

structure EncoderState where
  /-- Maps a `UF` to its abbreviated SMT identifier (e.g., `f.0`, `f.1`).
      Holds every function emitted so far, whether as an uninterpreted
      `declare-fun` or an interpreted `define-fun`; use `isFunUninterp` to
      distinguish the two. -/
  functions : Std.HashMap UF String
  /-- For each emitted function (same keys as `functions`), records whether it
      was emitted as an uninterpreted `declare-fun` (`true`) or an interpreted
      `define-fun` (`false`). Lets callers detect the unsound case where a
      function is first referenced (declared uninterpreted) and only later
      reached as a definition. -/
  isFunUninterp : Std.HashMap UF Bool
  /-- Every SMT-LIB identifier emitted so far. All emit sites route through
      `Strata.Name.findUnique` against this set, guaranteeing global uniqueness
      without relying on naming conventions. -/
  usedNames : Std.HashSet String
  /-- The global names a bound variable spelled the same way would capture, so `bindName`
      renames it: the names of the functions the encoder defines (`ufId`), the names
      `uniquify` changed to avoid a clash (`x@1`), the names the state was created with
      (`initWithNames`), and the types and constructors `declareType` declares. -/
  capturable : Std.HashSet String := {}
  /-- The SMT-LIB names of the bound variables in scope (quantifier binders, and the formals
      of the function whose body is being encoded). `uniquify` avoids them, so no name made up
      inside a scope is captured by one of its bound variables. -/
  inScope : Std.HashSet String := {}
  /-- The bound variables in scope that `bindName` renamed: input name to SMT-LIB name.
      Empty unless an input bound name was in `capturable` or a solver symbol. -/
  boundRenames : Std.HashMap String String := {}
  /-- How many bound variables `bindName` has renamed so far; numbers the next one. -/
  boundRenameCount : Nat := 0

def EncoderState.init : EncoderState where
  functions := {}
  isFunUninterp := {}
  usedNames := smtReservedKeywordsSet

/-- Create an encoder state pre-populated with names already emitted to the
    solver (e.g. sort and datatype names declared before encoding begins). -/
def EncoderState.initWithNames (names : Std.HashSet String) : EncoderState where
  functions := {}
  isFunUninterp := {}
  usedNames := names.union smtReservedKeywordsSet
  capturable := names

/-- The first of `baseName`, `baseName@1`, `baseName@2`, … (`Strata.Name.findUniqueBy`) that is
    in neither `used` nor `inScope`, skipping `baseName` itself when it is a solver symbol. The
    solver reads no disambiguated name (`set.member@1`) as a theory symbol, so one suffix is
    enough. At most `used.size + inScope.size + 1` names are taken, so the search finds a free
    one. -/
private def findUniqueAvoiding (baseName : String) (inScope used : Std.HashSet String) :
    String :=
  let baseTaken := isSolverSymbol baseName
  Strata.Name.findUniqueBy
    (fun n => used.contains n || inScope.contains n || (baseTaken && n == baseName))
    (used.size + inScope.size + 1) baseName

/-- Allocate a globally unique SMT-LIB identifier based on `baseName`: one that is not in
    `usedNames` (emitted names and SMT reserved keywords) and not the name of a bound variable
    in scope, disambiguated via `@N` suffixes, and not `baseName` itself when that is a solver
    symbol. Registers the result, and records it in `capturable` when it differs from
    `baseName` or `capturable` holds. -/
def EncoderState.uniquify (s : EncoderState) (baseName : String) (capturable : Bool := false) :
    String × EncoderState :=
  let id := findUniqueAvoiding baseName s.inScope s.usedNames
  (id, { s with
    usedNames := s.usedNames.insert id
    capturable := if capturable || id != baseName then s.capturable.insert id else s.capturable })

/-- Bring the bound variable named `name` into scope, and return its SMT-LIB name: `name`
    itself, or a fresh `f.b{k}` when the bound variable would otherwise capture a name in its
    scope: a global name (`capturable`), or a solver symbol (`isSolverSymbol`: reserved
    keywords such as `true` and `select`, and theory symbols). A renaming is recorded in
    `boundRenames`. The caller restores `inScope` and `boundRenames` when the scope ends.

    The caller keeps bound-variable names apart from every global name that reaches the solver
    without being in `capturable`, such as a UF `encodeUF` declares under its own name, a name
    registered with `seedManagedName`, or a declaration the caller sends to the solver itself.
    A bound variable spelled like one of those is not renamed and captures it in its scope. -/
def EncoderState.bindName (s : EncoderState) (name : String) : String × EncoderState :=
  if !s.capturable.contains name && !isSolverSymbol name then
    (name, { s with inScope := s.inScope.insert name })
  else
    let k := s.boundRenameCount
    let (id, s) := { s with boundRenameCount := k + 1 }.uniquify s!"f.b{k}" (capturable := true)
    (id, { s with
      inScope := s.inScope.insert id
      boundRenames := s.boundRenames.insert name id })

abbrev EncoderM (α) := StateT EncoderState SolverEncodingM α


namespace Encoder

/-- Base name for internally generated UF identifiers. Correctness is enforced
    by the `usedNames` registry which disambiguates via `@N` suffixes on
    collision. -/
def ufId (n : Nat)                      : String := s!"f.{n}"

def ufNum   : EncoderM Nat := do return (← get).functions.size

/-- Allocate a globally unique SMT-LIB identifier (`EncoderState.uniquify`). -/
def uniquify (baseName : String) (capturable : Bool := false) : EncoderM String :=
  modifyGet (·.uniquify baseName capturable)

def declareType (id : String) (mks : List String) : EncoderM String := do
  let uniqueId ← uniquify id (capturable := true)
  let constrs ← mks.mapM fun name => do
    let uniqueName ← uniquify name (capturable := true)
    return SMTConstructor.mk uniqueName []
  declareDatatype uniqueId [] constrs
  return uniqueId

/-- `act` run with the bound variables `vs` in scope (`EncoderState.bindName`) and given them
    under their SMT-LIB names; the scope ends when `act` returns. -/
private def withBound {α} (vs : List TermVar) (act : List TermVar → EncoderM α) : EncoderM α := do
  let s ← get
  let (outerScope, outerRenames) := (s.inScope, s.boundRenames)
  let vs' ← vs.mapM fun v => modifyGet fun s =>
    let (id, s) := s.bindName v.id
    ({ v with id }, s)
  let r ← act vs'
  modify fun s => { s with inScope := outerScope, boundRenames := outerRenames }
  return r

def defineSet (ty : TermType) (tEncs : List Term) : EncoderM Term := do
  -- Build: (set.insert tN ... (set.insert t2 (set.insert t1 (as set.empty ty))))
  let empty : Term := .app (.datatype_op .constructor "set.empty") [] ty
  return tEncs.foldl (fun acc t => Term.app (.uf ⟨"set.insert", [t.typeOf, ty], ty⟩) [t, acc] ty) empty

def defineRecord (ty : TermType) (tEncs : List Term) : EncoderM Term := do
  return .app (.datatype_op .constructor ty.mkName) tEncs ty

/-- Register a managed name (a program variable's `declare-fun`/`define-fun`)
    in the encoder state, so later `encodeUF` calls reuse the raw name
    instead of declaring and uniquifying their own. -/
def seedManagedName (estate : EncoderState) (uf : UF) : EncoderState :=
  { estate with
    functions := estate.functions.insert uf uf.id
    isFunUninterp := estate.isFunUninterp.insert uf false
    usedNames := estate.usedNames.insert uf.id }

def encodeUF (uf : UF) : EncoderM String := do
  if let (.some enc) := (← get).functions.get? uf then return enc
  let baseName := uf.id
  let id ← uniquify baseName
  comment uf.id
  Solver.declareFun id uf.args uf.out
  modifyGet λ state => (id, {state with
    functions := state.functions.insert uf id
    isFunUninterp := state.isFunUninterp.insert uf true})

def defineApp (ty : TermType) (op : Op) (tEncs : List Term) : EncoderM Term := do
  match op with
  | .uf f =>
    let ufName ← encodeUF f
    let ufRef : UF := { id := ufName, args := f.args, out := f.out }
    return .app (.uf ufRef) tEncs ty
  | _ =>
    return .app op tEncs ty

-- Helper function for quantifier generation
def defineQuantifierHelper (qk : QuantifierKind) (args : List TermVar) (trEncs: List (List Term)) (bodyEnc : Term) : EncoderM Term := do
  return .quant qk args trEncs bodyEnc

def defineMultiAll (args : List TermVar) (trEncs: List (List Term)) (bodyEnc : Term) : EncoderM Term :=
  defineQuantifierHelper .all args trEncs bodyEnc

def defineMultiExist (args : List TermVar) (trEncs: List (List Term)) (bodyEnc : Term) : EncoderM Term :=
  defineQuantifierHelper .exist args trEncs bodyEnc

-- Convenience wrappers for single-variable quantifiers
def defineAll (x : String) (xty : TermType) (trEncs: List (List Term)) (bodyEnc : Term) : EncoderM Term :=
  defineQuantifierHelper .all [⟨x, xty⟩] trEncs bodyEnc

def defineExist (x : String) (xty : TermType) (trEncs: List (List Term)) (bodyEnc : Term) : EncoderM Term :=
  defineQuantifierHelper .exist [⟨x, xty⟩] trEncs bodyEnc

def mapM₁ {m : Type u → Type v} [Monad m] {α : Type w} {β : Type u}
  (xs : List α) (f : {x : α // x ∈ xs} → m β) : m (List β) :=
  xs.attach.mapM f

def encodeTerm (t : Term) : EncoderM Term := do
  let ty := t.typeOf
  let enc ←
    match t with
    | .var v            =>
      let rn := (← get).boundRenames
      if rn.isEmpty then return t
      match rn.get? v.id with
      | some id => return .var { v with id }
      | none => return t
    | .prim _           => return t
    | .none _           => return t
    | .some t₁          =>
      let t₁Enc ← encodeTerm t₁
      return .some t₁Enc
    | .app .re_allchar [] .regex => return t
    | .app .re_all     [] .regex => return t
    | .app .re_none    [] .regex => return t
    | .app .bvnego [inner] .bool =>
      match inner.typeOf with
      | .bitvec n =>
        let innerEnc ← encodeTerm inner
        let minVal : Term := .prim (.bitvec (BitVec.intMin n))
        defineApp ty .eq [innerEnc, minVal]
      | _ =>
        return Term.bool false
    | .app op ts _         => defineApp ty op (← mapM₁ ts (λ ⟨tᵢ, _⟩ => encodeTerm tᵢ))
    | .quant qk qargs tr body =>
      withBound qargs fun qargs => do
      let trEncs ← mapM₁ tr (fun ⟨ts, _⟩ => mapM₁ ts (fun ⟨ti, _⟩ => encodeTerm ti))
      let bodyEnc ← encodeTerm body
      match qk, qargs with
      | .all, [⟨x, xty⟩] => defineAll x xty trEncs bodyEnc
      | .all, _ => defineMultiAll qargs trEncs bodyEnc
      | .exist, [⟨x, xty⟩] => defineExist x xty trEncs bodyEnc
      | .exist, _ => defineMultiExist qargs trEncs bodyEnc
  pure enc
termination_by sizeOf t
decreasing_by
  all_goals first
    | term_by_mem
    | -- Trigger case: ti ∈ ts, ts ∈ tr (a direct field of `.quant`).
      add_mem_size_lemmas
      have h1 := List.sizeOf_lt_of_mem ‹_ ∈ tr›
      have h2 := List.sizeOf_lt_of_mem ‹_ ∈ _›
      simp_all; omega

def encodeFunctionDef (f : IF) : EncoderM String := do
  let uf := f.toUF
  if let (.some enc) := (← get).functions.get? uf then
    -- The function was already emitted.
    if ((← get).isFunUninterp.get? uf).getD false then
      throw (IO.userError s!"encodeFunctionDef: function '{uf.id}' was already \
                declared as uninterpreted before its definition was encoded.")
    else
      return enc
  let baseName := ufId (← ufNum)
  let id ← uniquify baseName (capturable := true)
  comment uf.id
  if f.isRec then
    -- Register the name before encoding the body, so the self-call inside it
    -- encodes to `id` instead of lazily declaring an uninterpreted twin.
    modify λ state => {state with
      functions := state.functions.insert uf id
      isFunUninterp := state.isFunUninterp.insert uf false}
    let (args, bodyEnc) ← withBound f.args fun args => do return (args, ← encodeTerm f.body)
    Solver.defineFunRecTerm id (args.map fun v => (v.id, v.ty)) uf.out bodyEnc
    return id
  let (args, bodyEnc) ← withBound f.args fun args => do return (args, ← encodeTerm f.body)
  Solver.defineFunTerm id (args.map fun v => (v.id, v.ty)) uf.out bodyEnc
  modifyGet λ state => (id, {state with
    functions := state.functions.insert uf id
    isFunUninterp := state.isFunUninterp.insert uf false})

/-- A utility for debugging. -/
def termToString (e : Term) : IO String := do
  let (result, text, _) ←
    Solver.recordToString (((Encoder.encodeTerm e).run EncoderState.init).run)
  match result with
  | .ok _ => pure text
  | .error err => throw (IO.userError (toString err))

/--
Once you've generated `Asserts` with one of the functions in Verifier.lean, you
can use this function to encode them as SMTLib assertions.

To actually solve these SMTLib assertions, you want to combine this `encode`
action with other `SolverM` actions, such as `Solver.check-sat` at a minimum.

Then you can run any `SolverM` action `act` with `act |>.run solver`, where
`solver` is a `Solver` instance you can construct using functions in
Solver.lean.

-/
def encode (ts : List Term) : SolverEncodingM Unit := do
  Solver.setLogic "ALL"
  Solver.declareDatatype "Option" ["X"]
    [⟨"none", []⟩, ⟨"some", [("val", .constr "X" [])]⟩]
  let initState := EncoderState.initWithNames (Std.HashSet.ofList ["Option", "none", "some", "val"])
  let (termEncs, _) ← ts.mapM encodeTerm |>.run initState
  for t in termEncs do
    Solver.assert t

/-- Encode each axiom and assert it. -/
def encodeAxioms (axms : Array Term) : EncoderM Unit := do
  let ids ← axms.mapM fun ax => encodeTerm ax
  for id in ids do
    Solver.assert id

end Encoder

end

namespace Strata.SMT
