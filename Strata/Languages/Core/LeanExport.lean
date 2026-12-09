/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.SMTEncoder
public import Strata.Languages.SMT.Lean.ExportConfig
public import Strata.Languages.SMT.Lean.Query

/-!
# Optional Lean export for Core verification

Set `Core.VerifyOptions.leanExport` to an `ExportConfig`. Each validity check that comes up
for export (`Scope`) and is in the config's scope is then also written as a Lean theorem
file: the proposition is Strata's translation to Lean of the check's validity query, and its
proof is left as `sorry`. That the translation is faithful is tested and reviewed, not proved
(docs/LeanExport.md). By default the scope is the checks the solver leaves undecided
(`unknown`, or a timeout). The solver's answers, and everything Core reports,
are unchanged.
-/

public section

open Lean Strata.SMT.LeanExport

namespace Core.LeanExport

/-! ## Printing

The proposition is written out in full: every constant by its full name with `@`, every
argument, universe level, instance and literal explicit, every binder with its type, an
instance binder (a `Nonempty` hypothesis the translator gives a declared sort or the array theory)
and an implicit binder (a type argument in the array theory's binders or in a law of the
datatypes) as one, and a variable whose type starts with an implicit binder (`select` and
`store`, a constructor or a tester of a parametric datatype) with `@`, so that all its arguments
are explicit. Nothing is left for Lean to infer, so the text elaborates to the
expression it was printed from, up to the names of binders (a binder is renamed when an
enclosing binder or a constant has its name, and Lean names the hypothesis of an implication
itself), and printing needs no Lean environment. A subterm that occurs more than once in a
term and whose text is at least `shareThreshold` bytes long is written once and bound by a
`let` without a type, as the solver's own format binds a shared term; unfolding those bindings
gives the expression the text was printed from. Only identical subterms are bound together: two
that differ in a binder's name are written separately. After `unfold vcProp`, Lean displays the
goal in the usual notation.

Nothing here type-checks the proposition, which would need an environment as well. The
translator builds a well-typed expression from a well-sorted query; an ill-sorted one gives a
file that Lean rejects when it is opened. -/

/-- The first component of every constant the expression uses. A binder with such a name
would capture a reference to the constant. -/
private def constantHeads (e : Expr) : Std.HashSet String :=
  e.foldConsts {} fun n heads => heads.insert n.getRoot.toString

private def levelText (l : Level) : Except String String :=
  match l.toNat with
  | some n => pure (toString n)
  | none => throw s!"Universe level '{l}' is not a numeral"

/-- The binders in scope, innermost last, and the names they use. The structure is shared
between a scope and the scopes under it, so entering a binder does not copy it. -/
private structure Binders where
  binders : Lean.PersistentArray String := {}
  names : Lean.PersistentHashSet String := {}
  /-- The last suffix tried for a name that was already taken. -/
  suffixes : Lean.PersistentHashMap String Nat := {}
  /-- The binders written with `@`: those whose type starts with an implicit binder
  (`markExplicit`). -/
  explicit : Lean.PersistentHashSet String := {}

/-- The scope under one more binder. A premise binds nothing a body can name; it is entered
with `none` and still counts as a binder. -/
private def Binders.enter (scope : Binders) (name : Option String) : Binders :=
  match name with
  | some name =>
    { scope with binders := scope.binders.push name, names := scope.names.insert name }
  | none => { scope with binders := scope.binders.push "_" }

/-- The binder a bound variable refers to. -/
private def Binders.binder? (scope : Binders) (index : Nat) : Option String :=
  if index < scope.binders.size then some (scope.binders.get! (scope.binders.size - 1 - index))
  else none

/-- A binder as it is written, and the scope under it. The name is always quoted, so that a
name that is a keyword or has unusual characters is still an identifier, and renamed when an
enclosing binder or a constant already uses it. -/
private def Binders.bind (heads : Std.HashSet String) (scope : Binders) (n : Name) :
    String × Binders := Id.run do
  let raw := n.toString (escape := false)
  let unusable := n.isAnonymous || n.hasMacroScopes || raw.isEmpty ||
    raw.any fun c => c == '»' || c == '\n' || c == '\r'
  let base := if unusable then "x" else raw
  let mut candidate := base
  -- Start after the suffixes already given to this name: many binders of one name do not
  -- each try them all again.
  let mut i := (scope.suffixes.find? base).getD 0
  let mut renamed := false
  while scope.names.contains s!"«{candidate}»" || heads.contains candidate do
    i := i + 1
    candidate := s!"{base}_{i}"
    renamed := true
  let name := s!"«{candidate}»"
  let scope := if renamed then { scope with suffixes := scope.suffixes.insert base i } else scope
  return (name, scope.enter name)

/-- `scope`, in which the binder `name` of type `t` is written with `@` when `t` takes an implicit
argument first. -/
private def Binders.markExplicit (scope : Binders) (name : String) (t : Expr) : Binders :=
  if t.consumeMData.binderInfo.isImplicit then
    { scope with explicit := scope.explicit.insert name }
  else scope

private unsafe def addressImpl (e : Expr) : UInt64 :=
  let mixed := (ptrAddrUnsafe e).toUInt64 * 0x9E3779B97F4A7C15
  (mixed >>> 32) ||| (mixed <<< 32)

/-- A number that tells one expression object from every other while both are alive: its
address in memory, multiplied by an odd constant and with its two halves exchanged, so that
the low bits, which a hash table looks at, differ between neighbouring objects. The tables of
the printer are keyed by it and not by the
expression: comparing two expressions goes through them, and on a chain tens of thousands of
levels deep Lean's hash of an expression repeats, so that every lookup would compare two
chains.

Two keys are equal exactly when the objects are the same, so a table can only miss that two
expressions are equal, never take two different ones for one. Such a miss costs size and
time, not correctness: a subterm is then written out again where it could have been bound
once. `render` makes equal subterms one object first, so there are no misses, and it keeps the
proposition alive while the tables are in use, so no address is given to a second object. -/
@[implemented_by addressImpl] private opaque address (e : Expr) : UInt64

/-- Which of the binders of a chain a term under them refers to. `e` stands under `before` of
them and `offset` binders of its own; the state holds the applications already looked at at
this place of the chain. Each subterm is looked at once, and a subterm that refers to nothing
outside itself is skipped. -/
private partial def markUsed (before : Nat) (e : Expr) (offset : Nat) :
    StateM (Std.HashSet (UInt64 × Nat) × Array Bool) Unit := do
  if e.looseBVarRange ≤ offset then return
  match e with
  | .bvar i =>
    let index := i - offset
    if index < before then modify fun (seen, used) => (seen, used.set! (before - 1 - index) true)
  | .app f a =>
    if (← get).1.contains (address e, offset) then return
    modify fun (seen, used) => (seen.insert (address e, offset), used)
    markUsed before f offset
    markUsed before a offset
  | .lam _ t b _ | .forallE _ t b _ =>
    markUsed before t offset
    markUsed before b (offset + 1)
  | .letE _ t v b _ =>
    markUsed before t offset
    markUsed before v offset
    markUsed before b (offset + 1)
  | .mdata _ e | .proj _ _ e => markUsed before e offset
  | _ => pure ()

/-- Text assembled from parts. A part is not copied into the text it stands in, so writing a
term takes time and memory in the size of the result, however deeply it nests, and a part can
stand in several places. -/
private inductive Text where
  | leaf (text : String)
  | node (parts : Array Text) (bytes : Nat)
deriving Inhabited

private def Text.bytes : Text → Nat
  | .leaf text => text.utf8ByteSize
  | .node _ bytes => bytes

private def Text.join (parts : Array Text) : Text :=
  .node parts (parts.foldl (fun bytes part => bytes + part.bytes) 0)

/-- The parts with `separator` between them. -/
private def Text.intercalate (separator : String) (parts : Array Text) : Text := Id.run do
  let mut joined : Array Text := Array.mkEmpty (2 * parts.size)
  for part in parts do
    unless joined.isEmpty do joined := joined.push (.leaf separator)
    joined := joined.push part
  return .join joined

/-- The text, appended to `out`. -/
private partial def Text.write (out : String) : Text → String
  | .leaf text => out ++ text
  | .node parts _ => parts.foldl Text.write out

/-- `total + bytes`, the length of a text that grows by `bytes`, unless that is more than a
file may hold. It is asked for every part of a long text as the part is written, so that
writing stops at the first part that does not fit. (The passes that come before writing,
preparation and translation, have run by then; `maxPreparedNodes` bounds those.) -/
private def addBytes (limit total bytes : Nat) : Except String Nat :=
  if total + bytes > limit then
    throw s!"The proposition is too large to write: its text is longer than {limit} bytes"
  else pure (total + bytes)

/-- A subterm's text and depth, unless the text is longer than a file may hold. -/
private def fitting (limit : Nat) (text : Text) (depth : Nat) : Except String (Text × Nat) := do
  let _ ← addBytes limit 0 text.bytes
  return (text, depth)

/-- A subterm that occurs more than once in a term and whose text is at least this long is
written once, in a `let`. A shorter one is written out where it stands. -/
private def shareThreshold : Nat := 256

/-- What is known while one term is written, not looking under its binders. -/
private structure Sharing where
  /-- How often each application and each binder expression occurs in the term, by address. -/
  uses : Std.HashMap UInt64 Nat := {}
  /-- The subterms that occur more than once and are written already, with what stands for each
  where it occurs (its text, or the name it is bound to) and how deeply that nests. -/
  written : Std.HashMap UInt64 (Text × Nat) := {}
  /-- The bindings of the subterms that are named, each after those it uses. -/
  bindings : Array Text := #[]
  /-- The length of the bound texts together. -/
  bindingBytes : Nat := 0
  /-- The deepest nesting among the bound texts. -/
  depth : Nat := 0

/-- Count how often each application and each binder expression (a function, a quantification,
a `have`) occurs in `e`. A binder expression counts as a whole and is not entered: under a
binder the same expression can stand for another value. An application met again is counted
and not entered again, so the count takes time in the size of the term as it is shared, not as
it is written out. -/
private partial def countUses (uses : Std.HashMap UInt64 Nat) (e : Expr) :
    Std.HashMap UInt64 Nat :=
  match e with
  | .mdata _ e => countUses uses e
  | .app .. =>
    match uses[address e]? with
    | some n => uses.insert (address e) (n + 1)
    | none => e.getAppArgs.foldl countUses (uses.insert (address e) 1)
  | .lam .. | .forallE .. | .letE .. => uses.insert (address e) (uses.getD (address e) 0 + 1)
  | _ => uses

mutual

/-- An expression as an argument: an atom as it is, anything else in parentheses. Also returns
how deeply the text nests, for the recursion limit the file sets. A subterm that occurs more
than once in the term is written once: where it occurs again, the text of the first time
stands, or the name it was bound to. -/
private partial def argText (heads : Std.HashSet String) (limit : Nat) (scope : Binders)
    (e : Expr) : StateT Sharing (Except String) (Text × Nat) :=
  match e with
  | .bvar i => match scope.binder? i with
    | some name => pure (.leaf (if scope.explicit.contains name then "@" ++ name else name), 1)
    | none => throw "Loose bound variable"
  | .const n ls => do
    let ls ← (ls.mapM levelText : Except String (List String))
    pure (.leaf ("@" ++ n.toString (escape := true) ++
      (if ls.isEmpty then "" else ".{" ++ ", ".intercalate ls ++ "}")), 1)
  | .sort l => do
    if l.isZero then pure (.leaf "Prop", 1) else pure (.leaf s!"(Sort {← levelText l})", 1)
  | .lit (.natVal n) => pure (.leaf s!"(nat_lit {n})", 1)
  | .lit (.strVal s) => pure (.leaf s.quote, 1)
  | .mdata _ e => argText heads limit scope e
  | .app .. | .lam .. | .forallE .. | .letE .. => do
    -- Only a subterm that occurs again is remembered: the text of one that occurs once is part
    -- of the text around it, and keeping every such text would keep the term many times over.
    let shared := (← get).uses.getD (address e) 0 > 1
    if shared then
      if let some known := (← get).written[address e]? then return known
    let (text, depth) ← compoundText heads limit scope e
    unless shared do return (text, depth)
    let state ← get
    let stands ← if text.bytes ≥ shareThreshold then
        let (name, _) := scope.bind heads (Name.mkSimple s!"_s{state.bindings.size + 1}")
        set { state with
          bindings := state.bindings.push (.join #[.leaf s!"let {name} := ", text, .leaf ";"])
          bindingBytes := ← addBytes limit state.bindingBytes text.bytes
          depth := max state.depth depth }
        pure (.leaf name, 1)
      else pure (text, depth)
    modify fun state => { state with written := state.written.insert (address e) stands }
    return stands
  | _ => throw "Unsupported expression"

/-- An application or a binder expression, written out. -/
private partial def compoundText (heads : Std.HashSet String) (limit : Nat) (scope : Binders)
    (e : Expr) : StateT Sharing (Except String) (Text × Nat) :=
  match e with
  | .lam n type b _ => do
    let (x, inner) := scope.bind heads n
    let (t, dt) ← argText heads limit scope type
    let (b, db) ← bodyText heads limit (inner.markExplicit x type) b
    fitting limit (.join #[.leaf s!"(fun ({x} : ", t, .leaf ") =>\n", b, .leaf ")"]) (max dt db + 1)
  | .forallE .. | .letE .. => do
    let (text, depth) ← bodyText heads limit scope e
    pure (.join #[.leaf "(", text, .leaf ")"], depth + 1)
  | _ => do
    let (f, depth) ← argText heads limit scope e.getAppFn
    let args := e.getAppArgs
    let mut parts : Array Text := (Array.mkEmpty (2 * args.size + 3)).push (.leaf "(") |>.push f
    let mut depth := depth
    let mut bytes := f.bytes
    for arg in args do
      let (text, d) ← argText heads limit scope arg
      parts := parts.push (.leaf " ") |>.push text
      depth := max depth d
      bytes ← addBytes limit bytes text.bytes
    fitting limit (.join (parts.push (.leaf ")"))) (depth + 1)

/-- A term, with the subterms that occur in it more than once bound by `let` in front of it. A
term that uses a subterm several times (the operand of `abs`, the condition of an `if` in its
instance, an operand of a chain) would otherwise write it out each time, and nesting such
terms would multiply the text. Sharing stops at binders. -/
private partial def termText (heads : Std.HashSet String) (limit : Nat) (scope : Binders)
    (e : Expr) : Except String (Text × Nat) := do
  let ((text, depth), state) ← (argText heads limit scope e).run { uses := countUses {} e }
  if state.bindings.isEmpty then return (text, depth)
  fitting limit
    (.join #[.leaf "(", .intercalate "\n" (state.bindings.push text), .leaf ")"])
    (max depth state.depth + state.bindings.size + 1)

/-- An expression in body position. A chain of quantifiers, premises and `have` bindings is
written one per line, without nesting, so that a long chain stays flat in the text. -/
private partial def bodyText (heads : Std.HashSet String) (limit : Nat) (scope : Binders)
    (e : Expr) : Except String (Text × Nat) := do
  -- The chain, and what follows it.
  let mut links : Array Expr := #[]
  let mut last := e
  repeat
    match last with
    | .mdata _ b => last := b
    | .forallE _ _ b _ | .letE _ _ _ b _ => links := links.push last; last := b
    | _ => break
  -- A quantification whose variable nothing refers to is a premise. A short chain asks each
  -- binder, which looks through all that follows it. A long chain is gone through once:
  -- asking would look through it once per binder. On a short chain the single pass costs
  -- more than asking, and a term with many nested binders has many short chains.
  let mark (used : Array Bool) (before : Nat) (terms : List Expr) : Array Bool :=
    -- What was seen at one place of the chain says nothing at the next: the same expression
    -- means other binders there.
    ((terms.forM fun t => markUsed before t 0).run ({}, used)).2.2
  let mut used := Array.replicate links.size false
  if links.size ≤ 4 then
    for i in [0:links.size] do
      if let Expr.forallE _ _ b _ := links[i]! then used := used.set! i (b.hasLooseBVar 0)
  else
    for i in [0:links.size] do
      match links[i]! with
      | Expr.forallE _ t _ _ => used := mark used i [t]
      | Expr.letE _ t v _ _ => used := mark used i [t, v]
      | _ => pure ()
    used := mark used links.size [last]
  let mut lines : Array Text := Array.mkEmpty (links.size + 1)
  let mut scope := scope
  let mut depth := 0
  let mut bytes := 0
  for i in [0:links.size] do
    let mut line : Text := default
    match links[i]! with
    | .forallE n type _ binderInfo =>
      let (t, d) ← termText heads limit scope type
      depth := max depth d
      if binderInfo.isInstImplicit then
        -- An instance binder (the translator's `Nonempty` hypothesis of a declared sort, or the
        -- array theory's `inst` and its two premises) is written as one, so that it elaborates
        -- to the binder it was printed from.
        let (x, inner) := scope.bind heads n
        line := .join #[.leaf s!"∀ [{x} : ", t, .leaf "],"]
        scope := inner.markExplicit x type
      else if binderInfo.isImplicit then
        let (x, inner) := scope.bind heads n
        line := .join #[.leaf s!"∀ \{{x} : ", t, .leaf "},"]
        scope := inner.markExplicit x type
      else if used[i]! then
        let (x, inner) := scope.bind heads n
        line := .join #[.leaf s!"∀ ({x} : ", t, .leaf "),"]
        scope := inner.markExplicit x type
      else
        line := .join #[t, .leaf " →"]
        scope := scope.enter none
    | .letE n type v _ nondep =>
      let (x, inner) := scope.bind heads n
      let (t, dt) ← termText heads limit scope type
      let (v, dv) ← termText heads limit scope v
      depth := max depth (max dt dv)
      line := .join #[
        .leaf s!"{if nondep then "have" else "let"} {x} : ", t, .leaf " := ", v, .leaf ";"]
      scope := inner.markExplicit x type
    | _ => continue
    lines := lines.push line
    bytes ← addBytes limit bytes line.bytes
  let (final, d) ← termText heads limit scope last
  -- Lean elaborates a chain by recursion, one level per line.
  fitting limit (.intercalate "\n" (lines.push final)) (max depth d + lines.size)

end

/-- The text of a closed proposition, and how deeply it nests; an error when the text would be
longer than `limit` bytes. Equal subterms are made one object first, which is what lets the
printer's tables go by `address`. -/
private def render (limit : Nat) (e : Expr) : Except String (String × Nat) := do
  let e := ShareCommon.shareCommon' e
  let (text, depth) ← bodyText (constantHeads e) limit {} e
  return (text.write "", depth)

/-! ## Datatypes

A proposition that binds datatypes (`Translate.withDatatypes`) has one premise for their laws,
marked by the translator. The file writes those laws once, as the definition `datatypeLaws` of the
binders they refer to, and both the proposition and the witness (the theorem that the binders have
a model) apply it, so that the kernel sees that both speak of the same laws. The witness is proved
in the file by a model, Lean inductives in the namespace `SMTModel`, one for each datatype: each
of its binders gets the model's type, constructor, tester or selector (a selector gives a fixed
value on a value of another constructor), and each law a proof of the fixed form of its kind. -/

/-- The name of the definition of the datatypes' laws in an exported file. -/
private def lawsName : Name := `datatypeLaws

/-- The namespace of the model of the datatypes in an exported file. -/
private def modelRoot : String := "SMTModel"

/-- The leading binders of `e` up to the premise of the datatypes' laws, and the laws; `none` when
`e` has no such premise among its leading binders. -/
private def lawsChain (e : Expr) : Option (Array (Name × Expr × BinderInfo) × Expr) := Id.run do
  let mut e := e
  let mut chain : Array (Name × Expr × BinderInfo) := #[]
  repeat
    match e with
    | .forallE n t b bi =>
      if _root_.Translate.isDatatypeLaws t then
        return some (chain, t.consumeMData)
      chain := chain.push (n, t, bi)
      e := b
    | _ => return none
  return none

/-- The positions in `chain` of the binders that `laws` refers to, and of those that the types of
those refer to, transitively, in increasing order: the parameters of `datatypeLaws`. -/
private def lawsParams (chain : Array (Name × Expr × BinderInfo)) (laws : Expr) : Array Nat :=
  Id.run do
  let k := chain.size
  let mut selected : Array Bool := (Array.range k).map fun j => laws.hasLooseBVar (k - 1 - j)
  -- From the innermost binder out, so that one pass finds every binder a selected type names.
  for j' in [0:k] do
    let j := k - 1 - j'
    if selected[j]! then
      let t := chain[j]!.2.1
      for i in [0:j] do
        if t.hasLooseBVar (j - 1 - i) then selected := selected.set! i true
  return (Array.range k).filter (selected[·]!)

/-- The parameters of `datatypeLaws` (name and type) and its body: the binders of `chain` at the
positions `selected` and `laws`, with the bound variables renumbered for that list of binders. -/
private def lawsDefinition (chain : Array (Name × Expr × BinderInfo)) (selected : Array Nat)
    (laws : Expr) : Except String (Array (Name × Expr) × Expr) := do
  let fvars : Array Expr := (Array.range chain.size).map fun j => .fvar ⟨.num `_dtlaws j⟩
  let chosen : Array Expr := selected.map (fvars[·]!)
  let close (e : Expr) (before : Nat) (upTo : Nat) : Except String Expr := do
    let e := (e.instantiateRev (fvars.extract 0 before)).abstract (chosen.extract 0 upTo)
    if e.hasFVar then throw "The laws of the datatypes refer to a binder they are not given"
    return e
  let params ← selected.mapIdxM fun i j => do
    let (n, t, _) := chain[j]!
    return (n, ← close t j i)
  return (params, ← close laws chain.size selected.size)

/-- `datatypeLaws` applied to the binders at the positions `selected` of a chain of `depth`
binders. -/
private def lawsApplication (selected : Array Nat) (depth : Nat) : Expr :=
  mkAppN (.const lawsName []) (selected.map fun s => .bvar (depth - 1 - s))

/-- The proposition with its premise of the datatypes' laws replaced by `lawsApplication`. -/
private def withLawsApplied (selected : Array Nat) (e : Expr) (depth : Nat := 0) : Expr :=
  match e with
  | .forallE n t b bi =>
    if _root_.Translate.isDatatypeLaws t then .forallE n (lawsApplication selected depth) b bi
    else .forallE n t (withLawsApplied selected b (depth + 1)) bi
  | e => e

/-- The witness (`Translate.withDatatypes`) with its laws replaced by `lawsApplication`: it has
the proposition's leading binders up to the datatypes, then an `Exists` for each binder of the
datatypes, then the laws or their conjunction with the `Nonempty` facts. -/
private def witnessWithLawsApplied (selected : Array Nat) (e : Expr) (depth : Nat := 0) : Expr :=
  if _root_.Translate.isDatatypeLaws e then lawsApplication selected depth else
  match e with
  | .forallE n t b bi => .forallE n t (witnessWithLawsApplied selected b (depth + 1)) bi
  | .app (.app (.const ``Exists ls) t) (.lam n t' b bi) =>
    mkApp2 (.const ``Exists ls) t (.lam n t' (witnessWithLawsApplied selected b (depth + 1)) bi)
  | .app (.app (.const ``And []) l) r =>
    if _root_.Translate.isDatatypeLaws l then
      mkApp2 (.const ``And []) (lawsApplication selected depth) r
    else e
  | e => e

/-- Names that Lean reads in a way of its own somewhere a datatype file or its reader writes a
binder's name: `_root_` (the root namespace, in `_root_.X`), `_`, `rfl` and `this` (patterns and
the anonymous hypothesis of `intro` and `have`), `sorry`, the keywords listed here (which a
reader must quote; the printer writes every binder that bears a name of the query quoted, so a
keyword not listed still reads back), and the components of the names Lean generates itself
(`_hyg`, `_private`, `_uniq`, `_auxLemma`).
The printer renames a binder of a datatype file that has one of them, as it renames one that
meets a constant, so that `intro` of the names shown in the goal works. -/
private def specialNames : List String :=
  ["_root_", "_", "rfl", "this", "sorry", "Type", "Sort", "Prop", "fun", "λ", "by", "at", "let",
   "have", "show", "from", "match", "with", "do", "if", "then", "else", "in", "where", "end",
   "calc", "suffices", "nomatch", "nofun", "forall", "exists", "deriving", "instance", "theorem",
   "def", "abbrev", "example", "structure", "class", "inductive", "mutual", "namespace",
   "section", "open", "variable", "universe", "set_option", "attribute", "local", "private",
   "protected", "partial", "unsafe", "noncomputable", "macro", "syntax", "notation", "import",
   "termination_by", "decreasing_by", "for", "unless", "return", "mut", "try", "catch",
   "finally", "break", "continue", "_hyg", "_private", "_uniq", "_auxLemma"]

/-- The names under which the witness's proof introduces the first `count` leading binders of its
statement: names of the file's own (`w:<k>`), never a name of the query, so that no name Lean reads
specially (`rfl` in `intro` is a pattern) and no name the proof refers to (`_root_`) is met. -/
private def introNames (count : Nat) : Array String :=
  (Array.range count).map fun k => s!"«w:{k}»"

/-- The text of `def datatypeLaws (x₁ : T₁) … : Prop := body`, and how deeply it nests. -/
private def lawsDefinitionText (heads : Std.HashSet String) (limit : Nat)
    (params : Array (Name × Expr)) (body : Expr) : Except String (String × Nat) := do
  let mut scope : Binders := {}
  let mut parts : Array Text := #[]
  let mut depth := 0
  for (n, t) in params do
    let (x, inner) := scope.bind heads n
    let (tt, d) ← termText heads limit scope t
    parts := parts.push (.join #[.leaf s!"({x} : ", tt, .leaf ")"])
    depth := max depth d
    scope := inner.markExplicit x t
  let (b, d) ← bodyText heads limit scope body
  let text := Text.join #[.leaf s!"def {lawsName} ", .intercalate "\n    " parts,
    .leaf " : Prop :=\n", b]
  let _ ← addBytes limit 0 text.bytes
  return (text.write "", max depth d + params.size)

/-- What the model text needs to know of the binders around the datatypes: the arguments the
model's declarations are given (the array theory's `Arr`, then the declared sorts), by the text
that stands for each, the texts of their `Nonempty` instances, and what a sort of the query is
written as. -/
private structure ModelNames where
  /-- The text of the array theory's `Arr`, when the proposition binds it. -/
  arr : Option String
  /-- The text of the array theory's instance `∀ α β [Nonempty α] [Nonempty β], Nonempty (Arr α β)`,
  when the witness binds it. -/
  arrInst : Option String := none
  /-- Each declared sort's SMT name, with the text that stands for it. -/
  sorts : List (String × String)
  /-- Each declared sort's SMT name, with the text of its instance `∀ α…, Nonempty (s α…)`, when
  the witness binds it. -/
  insts : List (String × String) := []
  /-- Each declared sort's number of arguments, in the order of `sorts`. -/
  arities : List Nat
  /-- Each type parameter in scope, with the text that stands for it. -/
  params : List (String × String) := []
  /-- The datatypes of the mutual block being declared, which its constructors name by their
  short names (the inductives are not constants yet). -/
  block : List String := []
  /-- The number of each datatype, which names its inductive in the model (`modelType`). -/
  ids : Std.HashMap String Nat := {}
  /-- The bound on the bytes of the file (`ExportConfig.maxFileBytes`): no sort's text the model
  or the witness writes may be longer (`modelSort`). -/
  limit : Nat := 0

/-- The arguments of the model's declarations: `Arr`, then the declared sorts. -/
private def ModelNames.args (m : ModelNames) : List String := m.arr.toList ++ m.sorts.map (·.2)

/-- A name of the model, quoted; an error for a name that cannot be quoted. -/
private def quoted (n : String) : Except String String :=
  if n.any (fun c => c == '»' || c == '\n' || c == '\r') || n.isEmpty then
    throw s!"The name '{n}' cannot be written in the model of the datatypes"
  else pure s!"«{n}»"

/-- The words `parts` that are not empty, with a space between two. -/
private def spaced (parts : List String) : String := " ".intercalate (parts.filter (· ≠ ""))

/-- `f` applied to `args`, in parentheses when there are arguments. -/
private def applyText (f : String) (args : List String) : String :=
  if args.isEmpty then f else s!"({spaced (f :: args)})"

/-- The name of the model's datatype `d`, as it is declared: `SMTModel.«d:<k>»`, by the datatype's
number `k` (`ModelNames.ids`), a name of the file's own that no name of the query gives. A
datatype's own name may be one Lean reads specially as a name's component, even quoted (`_root_`
is refused as a declaration's name, `_hyg` makes the compiler fail); it stands only in a comment
of the model (`modelText`), so it must be one that `quoted` takes. -/
private def modelType (names : ModelNames) (d : String) : Except String String := do
  let _ ← quoted d
  let some k := names.ids[d]? | throw s!"The datatype '{d}' has no number in the model"
  return s!"{modelRoot}.«d:{k}»"

/-- The model's datatype `d`, or its constant `c` (`c:<C>`, `t:<C>`, `s:<S>`, `rec`), as the model
and the witness name it: from the root (`_root_.SMTModel.«d:<k>»`), so that no declaration of the
namespace `SMTModel` and no binder of the witness captures the name; a datatype of the block being
declared (`names.block`) by its declared name, which is not a constant yet. -/
private def modelRef (names : ModelNames) (d : String) (c : Option String := none) :
    Except String String := do
  let ty ← modelType names d
  let ty := if names.block.contains d then ty else s!"_root_.{ty}"
  match c with
  | none => return ty
  | some "rec" => return s!"{ty}.rec"
  | some c => return s!"{ty}.{← quoted c}"

/-- A sort as the model writes it: `Prop`, `Int`, `BitVec n`, the array theory's `Arr`, a declared
sort or a type parameter by the text of `names`, and a datatype by its model applied to the
model's arguments and its own. Names of Lean's library are written from the root (`_root_.Int`),
so that a datatype of that name, which is a declaration of the namespace `SMTModel`, does not
capture them in the model's declarations. A text longer than `names.limit` is refused as soon as
it is written, before a sort built from it is: a sort shares its arguments (`substParams` puts one
argument at every occurrence of a parameter), while its text writes each occurrence out, so that the
text of a chain of instances can double at each step. -/
private partial def modelSort (names : ModelNames) (datatypes : Std.HashSet String)
    (ty : Strata.SMT.TermType) : Except String String := do
  let text ← modelSortText names datatypes ty
  if text.utf8ByteSize > names.limit then
    throw s!"The model of the datatypes is too large to write: the text of a sort is longer than \
      {names.limit} bytes"
  return text
where
  /-- The text of `modelSort`, its arguments' texts bounded by `modelSort`. -/
  modelSortText (names : ModelNames) (datatypes : Std.HashSet String)
      (ty : Strata.SMT.TermType) : Except String String := do
    match ty with
    | .prim .bool => return "Prop"
    | .prim .int => return "_root_.Int"
    | .prim (.bitvec n) => return s!"(_root_.BitVec {n})"
    | .constr "Array" [k, v] =>
      let some arr := names.arr | throw "An array sort in a datatype, without the array theory"
      return s!"({arr} {← modelSort names datatypes k} {← modelSort names datatypes v})"
    | .constr n [] =>
      if let some p := names.params.lookup n then return p
      if datatypes.contains n then return applyText s!"@{← modelRef names n}" names.args
      if let some s := names.sorts.lookup n then return s
      throw s!"The sort '{n}' has no text in the model of the datatypes"
    | .constr n args =>
      let args ← args.mapM (modelSort names datatypes)
      if datatypes.contains n then
        return applyText s!"@{← modelRef names n}" (names.args ++ args)
      if let some s := names.sorts.lookup n then return applyText s args
      throw s!"The sort '{n}' has no text in the model of the datatypes"
    | ty => throw s!"The sort '{reprStr ty}' has no text in the model of the datatypes"

/-- The values the witness's proof binds: one `let` for each sort of a datatype, an SMT array or a
declared sort that it needs a value of, so that each value is written once however often it is
used. Written out at every use, the value of a datatype whose two fields are of the datatype before
it would double with every such datatype. -/
private structure Values where
  /-- The name bound to the value of each sort, by the sort's text in the witness. -/
  bound : Std.HashMap String String := {}
  /-- The `let` lines, each after the lines of the values it uses. -/
  lines : Array String := #[]
  /-- The bytes of the sorts' texts written so far (`sortText`), against the file's bound. -/
  written : Nat := 0

/-- The state of `modelValue` and `modelNonempty`: the values bound so far. -/
private abbrev ValueM := StateT Values (Except String)

/-- The text of the sort `ty` (`modelSort`), its bytes counted against the file's bound
(`ModelNames.limit`) with those of the sorts written before it: the witness writes the sorts of the
instances its values need, which can be many. -/
private def sortText (names : ModelNames) (datatypes : Std.HashSet String)
    (ty : Strata.SMT.TermType) : ValueM String := do
  let text ← modelSort names datatypes ty
  let written := (← get).written + text.utf8ByteSize
  if written > names.limit then
    throw s!"The model of the datatypes is too large to write: the texts of its sorts are longer \
      than {names.limit} bytes"
  modify fun state => { state with written }
  return text

/-- At most how many values the witness's proof binds: one for each instance that the fields of the
query's datatypes reach, which can be many more than the query names (a datatype with two fields
of the datatype before it, at two instances, doubles them). 3,071 values were measured at 11 s
and 1.2 GiB, 6,143 at 42 s and 2.6 GiB, 16,383 at more than four minutes and 10 GiB. -/
private def maxWitnessValues : Nat := 4000

/-- The name bound to the value `value` of the sort whose text is `sort`: a new `let` line
(`«v:<k>»`, a name of the file's own) unless the sort has a value bound already. -/
private def bindValue (sort : String) (value : ValueM String) : ValueM String := do
  if let some name := (← get).bound[sort]? then return name
  let value ← value
  let state ← get
  if state.lines.size ≥ maxWitnessValues then
    throw s!"The witness of the datatypes is too large for Lean to check: it needs values of more \
      than {maxWitnessValues} sorts, the instances that the fields of the datatypes reach"
  let name := s!"«v:{state.lines.size}»"
  set ({ bound := state.bound.insert sort name,
         lines := state.lines.push s!"  let {name} : {sort} := {value}"
         written := state.written } : Values)
  return name

mutual
/-- A value of the sort `ty` as the witness writes it: of a datatype, its value constructor
(`valueConstructors`) applied to values of its fields; `True`, `0` and the bit-vector `0` of the
sorts of Lean's library; of an SMT array sort or a declared sort, `Classical.ofNonempty` with the
proof of its `Nonempty` written out (`modelNonempty`), since instance resolution does not use the
array theory's instance for a `Nonempty` it would have to find itself. A value of any sort but
those of Lean's library is bound once (`bindValue`) and named at every use. -/
private partial def modelValue (names : ModelNames)
    (byName : Std.HashMap String Translate.Datatype)
    (chosen : Std.HashMap String (String × List (String × Strata.SMT.TermType)))
    (ty : Strata.SMT.TermType) : ValueM String := do
  let datatypes : Std.HashSet String := byName.keys.foldl (·.insert ·) {}
  match ty with
  | .prim .bool => return "_root_.True"
  | .prim .int => return "(_root_.Int.ofNat 0)"
  | .prim (.bitvec n) => return s!"(_root_.BitVec.ofNat {n} 0)"
  | .constr n args =>
    let sort ← sortText names datatypes ty
    bindValue sort do
      match byName[n]?, chosen[n]? with
      | some d, some (c, fields) =>
        let args' ← args.mapM (sortText names datatypes)
        let values ← fields.mapM fun (_, fty) =>
          modelValue names byName chosen (_root_.Translate.substParams d.params args fty)
        return applyText s!"@{← modelRef names n s!"c:{c}"}" (names.args ++ args' ++ values)
      | _, _ =>
        return s!"(@_root_.Classical.ofNonempty {sort} {← modelNonempty names byName chosen ty})"
  | ty => throw s!"The sort '{reprStr ty}' has no value in the model of the datatypes"

/-- A proof of `Nonempty` of the sort `ty` as the model writes it: of an SMT array sort, the array
theory's instance applied to the proofs for its index and value sorts; of a declared sort, its
instance; of any other sort, its value (`modelValue`). -/
private partial def modelNonempty (names : ModelNames)
    (byName : Std.HashMap String Translate.Datatype)
    (chosen : Std.HashMap String (String × List (String × Strata.SMT.TermType)))
    (ty : Strata.SMT.TermType) : ValueM String := do
  let datatypes : Std.HashSet String := byName.keys.foldl (·.insert ·) {}
  match ty with
  | .constr "Array" [k, v] =>
    let some inst := names.arrInst | throw "An array sort in a datatype, without the array theory"
    return applyText s!"@{inst}" [← sortText names datatypes k, ← sortText names datatypes v,
      ← modelNonempty names byName chosen k, ← modelNonempty names byName chosen v]
  | .constr n args =>
    if datatypes.contains n then
      return s!"(_root_.Nonempty.intro {← modelValue names byName chosen ty})"
    let some inst := names.insts.lookup n
      | throw s!"The sort '{n}' has no instance in the model of the datatypes"
    return applyText inst (← args.mapM (sortText names datatypes))
  | ty => return s!"(_root_.Nonempty.intro {← modelValue names byName chosen ty})"
end

/-- The model of the datatypes `blocks`, as Lean declarations: for each block an `inductive` (a
`mutual` block of them for a mutual block), with the model's arguments (`names.args`, named
`_o<k>` here) and the block's type parameters (`_p<k>`) as parameters, and a constructor `c:<C>`
for each constructor; for each tester the query uses, `t:<C>`, the proposition that the value is
`C` applied to some fields, which is the right side of the tester's law, so that the law holds by
`Iff.rfl`; for each selector it uses, `s:<S>`, the field on a value of its constructor and the value
it is given on any other. Every name the declarations use is written from the root (`modelRef`,
`modelSort`), but the datatypes of the block an `inductive` declares. Each line counts against
`budget`, the bytes the file's bound leaves for the model, as it is appended, so that a model too
large to write is refused before it is built: an `inductive` repeats the model's arguments, so
that many datatypes beside many declared sorts would give a text of their product. -/
private def modelText (blocks : List (List Translate.Datatype)) (names : ModelNames)
    (uses : Translate.DatatypeUses) (budget : Nat) : Except String String := do
  let datatypes : Std.HashSet String := blocks.flatten.foldl (·.insert ·.name) {}
  let outer := names.args.zipIdx.map fun (_, i) => s!"«_o{i}»"
  let outerNames : ModelNames := { names with
    arr := names.arr.map fun _ => "«_o0»"
    sorts := names.sorts.zipIdx.map fun ((s, _), i) =>
      (s, s!"«_o{i + (if names.arr.isSome then 1 else 0)}»") }
  let sortType (arity : Nat) : String :=
    if arity == 0 then "Type" else s!"({" → ".intercalate (List.replicate (arity + 1) "Type")})"
  let outerTypes : List String := (names.arr.map fun _ => "(Type → Type → Type)").toList ++
    names.arities.map sortType
  let outerBinders (open_ close_ : String) : String :=
    " ".intercalate ((outer.zip outerTypes).map fun (o, t) => s!"{open_}{o} : {t}{close_}")
  let mut lines : Array String := #[]
  let mut written : Nat := 0
  let push (lines : Array String) (written : Nat) (line : String) :
      Except String (Array String × Nat) := do
    let written := written + line.utf8ByteSize + 1
    if written > budget then
      throw s!"The model of the datatypes is too large to write: its declarations are longer than \
        the {budget} bytes the file's bound leaves for them"
    return (lines.push line, written)
  let usedSelectors : Std.HashSet (String × String) :=
    uses.selectors.foldl (fun s (d, sel, _) => s.insert (d, sel)) {}
  for block in blocks do
    let params := (block.head?.map (·.params)).getD []
    let ps := params.zipIdx.map fun (p, i) => (p, s!"«_p{i}»")
    -- In the `inductive`s the block's datatypes are named as declared; after them, from the root.
    let declaring : ModelNames := { outerNames with params := ps, block := block.map (·.name) }
    let inner : ModelNames := { outerNames with params := ps }
    let selfType (names : ModelNames) (d : String) : Except String String := do
      return applyText (← modelRef names d) (outer ++ ps.map (·.2))
    let paramBinders := spaced (ps.map fun (_, p) => s!"({p} : Type)")
    if block.length > 1 then (lines, written) ← push lines written "mutual"
    for d in block do
      (lines, written) ← push lines written
        s!"-- {← modelType names d.name}: the datatype {← quoted d.name}"
      (lines, written) ← push lines written (spaced ["inductive", ← modelType names d.name,
        outerBinders "(" ")", paramBinders, ": Type where"])
      for (c, fields) in d.constructors do
        let fs ← fields.zipIdx.mapM fun ((_, ty), i) => do
          return s!"(x{i} : {← modelSort declaring datatypes ty})"
        (lines, written) ← push lines written ("  " ++ spaced (["|", ← quoted s!"c:{c}"] ++ fs ++
          [":", ← selfType declaring d.name]))
    if block.length > 1 then (lines, written) ← push lines written "end"
    let implicitParams := spaced (ps.map fun (_, p) => "{" ++ p ++ " : Type}")
    for d in block do
      for (c, fields) in d.constructors do
        unless uses.testers.contains (d.name, c) do continue
        let self ← selfType inner d.name
        let head := spaced ["@[simp] def", s!"{← modelType names d.name}.{← quoted s!"t:{c}"}",
          outerBinders "(" ")", implicitParams, ":", self, "→ Prop"]
        -- The right side of the tester's law (`Translate.blockLaws`): `v = C` without fields,
        -- `∃ x0 … xk, v = C x0 … xk` with fields.
        let built := spaced ([s!"@_root_.Eq {self} v", "(" ++ spaced
          ([s!".{← quoted s!"c:{c}"}"] ++ fields.zipIdx.map fun (_, i) => s!"x{i}") ++ ")"])
        let body ← fields.zipIdx.foldrM (fun ((_, ty), i) body => do
          return s!"_root_.Exists fun (x{i} : {← modelSort inner datatypes ty}) => {body}") built
        (lines, written) ← push lines written s!"{head} := fun v => {body}"
      let mut seen : Std.HashSet String := {}
      for (c, fields) in d.constructors do
        for ((sel, ty), i) in fields.zipIdx do
          unless usedSelectors.contains (d.name, sel) && !seen.contains sel do continue
          seen := seen.insert sel
          let fty ← modelSort inner datatypes ty
          let pattern := fields.zipIdx.map fun (_, j) => if j == i then "x" else "_"
          let single := d.constructors.length == 1
          let default := if single then "" else s!"(d : {fty})"
          let name := s!"{← modelType names d.name}.{← quoted s!"s:{sel}"}"
          let self ← selfType inner d.name
          (lines, written) ← push lines written (spaced ["@[simp] def", name,
              outerBinders "(" ")", implicitParams, default, ":", self, "→", fty])
          (lines, written) ← push lines written
            ("  " ++ spaced (["|", s!".{← quoted s!"c:{c}"}"] ++ pattern ++ ["=> x"]))
          unless single do (lines, written) ← push lines written "  | _ => d"
  return "\n".intercalate lines.toList

/-- The proof of the witness: `intro` of the leading binders (`intros`, names of the file's own,
`introNames`), the model's object for each binder of the datatypes, the proof of each law in the
order `Translate.withDatatypes` states them, and a value of each instance `uses.sorts`. Each law is
proved by the kernel's reduction and the constructors' injectivity and disjointness (`cases`,
`nomatch`), without `simp`, and every name of the model and of Lean's library is written from the
root, so that no binder of the statement captures it. -/
private def witnessProof (blocks : List (List Translate.Datatype)) (names : ModelNames)
    (uses : Translate.DatatypeUses) (intros : Array String) : Except String String := do
  let datatypes : Std.HashSet String := blocks.flatten.foldl (·.insert ·.name) {}
  let byName : Std.HashMap String Translate.Datatype :=
    blocks.flatten.foldl (fun m d => m.insert d.name d) {}
  let chosen := valueConstructors blocks.flatten
  let args := " ".intercalate names.args
  let applied (c : String) : String := if names.args.isEmpty then s!"@{c}" else s!"(@{c} {args})"
  let mut objects : Array String := #[]
  for d in blocks.flatten do
    objects := objects.push (applied (← modelRef names d.name))
  for block in blocks do
    for d in block do
      for (c, _) in d.constructors do
        objects := objects.push (applied (← modelRef names d.name s!"c:{c}"))
    for d in block do
      for (c, _) in d.constructors do
        if uses.testers.contains (d.name, c) then
          objects := objects.push (applied (← modelRef names d.name s!"t:{c}"))
  let mut values : Values := {}
  for (dn, sel, θ) in uses.selectors do
    let some d := byName[dn]? | throw s!"Unknown datatype '{dn}'"
    let some (_, fields) := d.constructors.find? (·.2.any (·.1 == sel))
      | throw s!"Unknown selector '{sel}'"
    let some (_, ty) := fields.find? (·.1 == sel) | throw s!"Unknown selector '{sel}'"
    let θ' ← θ.mapM (modelSort names datatypes)
    let mut default : List String := []
    unless d.constructors.length == 1 do
      let (value, state) ← (modelValue names byName chosen
        (_root_.Translate.substParams d.params θ ty)).run values
      values := state
      default := [value]
    objects := objects.push
      (applyText s!"@{← modelRef names dn s!"s:{sel}"}" (names.args ++ θ' ++ default))
  let mut proofs : Array String := #[]
  for block in blocks do
    for d in block do
      let n := d.constructors.length
      for _ in [0:n * (n - 1) / 2] do
        proofs := proofs.push "(by intros; exact nofun)"
      for (_, fields) in d.constructors do
        unless fields.isEmpty do
          let refls := List.replicate fields.length "_root_.rfl"
          let equal := if fields.length == 1 then "_root_.rfl" else s!"⟨{", ".intercalate refls}⟩"
          proofs := proofs.push s!"(by intros; rename_i h; cases h; exact {equal})"
    let cases := (block.map (·.constructors.length)).sum
    let caseNames := " ".intercalate ((List.range cases).map (s!"c{·}"))
    let motiveNames := " ".intercalate ((List.range block.length).map (s!"p{·}"))
    match block with
    | [d] =>
      proofs := proofs.push s!"(fun p0 {caseNames} x => {← modelRef names d.name "rec"} \
        (motive := p0) {caseNames} x)"
    | _ =>
      let motives := " ".intercalate ((List.range block.length).map fun k =>
        s!"(motive_{k + 1} := p{k})")
      let goals ← block.mapM fun d => do
        return s!"fun x => {← modelRef names d.name "rec"} {motives} {caseNames} x"
      proofs := proofs.push s!"(fun {motiveNames} {caseNames} => ⟨{", ".intercalate goals}⟩)"
    -- A tester's law: the model's tester is the law's right side (`modelText`), so that the law
    -- holds by `Iff.rfl`, in time linear in the constructor's fields.
    for d in block do
      for (c, _) in d.constructors do
        if uses.testers.contains (d.name, c) then
          proofs := proofs.push "(fun _ => _root_.Iff.rfl)"
  for _ in uses.selectors do
    proofs := proofs.push "(by intros; rfl)"
  let (nonempty, bound) ← (uses.sorts.toList.mapM fun ty => do
    return s!"⟨{← modelValue names byName chosen ty}⟩").run values
  let introLine := if intros.isEmpty then [] else [s!"  intro {" ".intercalate intros.toList}"]
  let lawsProof := match proofs.toList with
    | [p] => p
    | ps => s!"⟨{",\n    ".intercalate ps}⟩"
  return "\n".intercalate (introLine ++ bound.lines.toList ++
    [s!"  refine ⟨{",\n    ".intercalate (objects.toList ++ ["?_"] ++ nonempty)}⟩",
     s!"  unfold {lawsName}", s!"  exact {lawsProof}"])

/-- The datatype sections of an exported file, for a proposition `validity` whose premise of the
datatypes' laws is `lawsChain`'s, the witness `witness`, the datatypes `blocks` and their uses
`uses`, and the declared sorts `sorts` of the prepared context: the definition `datatypeLaws`, the
proposition with the laws applied, the model, and the witness with its statement and proof; with
how deeply each nests. -/
private structure DatatypeTexts where
  /-- The definition `datatypeLaws`. -/
  laws : String
  /-- The proposition, with `datatypeLaws` applied in place of the laws. -/
  proposition : String
  /-- The model: the inductives and their testers and selectors. -/
  model : String
  /-- The statement of `datatypes_have_a_model`. -/
  witness : String
  /-- Its proof. -/
  proof : String
  /-- How deeply the texts nest, for the recursion limit of the file. -/
  depth : Nat

/-- How deeply the parentheses of a text nest. The model and the witness's proof write sorts that
neither the proposition nor the witness's statement has: the instances that the fields reach. -/
private def nesting (text : String) : Nat :=
  (text.foldl (fun (deepest, level) c =>
    if c == '(' then (max deepest (level + 1), level + 1)
    else if c == ')' then (deepest, level - 1) else (deepest, level)) (0, 0)).1

/-- The texts of `DatatypeTexts`, or an error when a part cannot be written. -/
private def datatypeTexts (limit : Nat) (validity witness : Expr)
    (blocks : List (List Translate.Datatype)) (uses : Translate.DatatypeUses)
    (sorts : List Strata.SMT.Sort) : Except String DatatypeTexts := do
  let some (chain, laws) := lawsChain validity
    | throw "The proposition has no premise of the laws of its datatypes"
  let selected := lawsParams chain laws
  let (params, body) ← lawsDefinition chain selected laws
  -- The proof names `datatypeLaws` (`unfold`), so that no binder may take that name; it names
  -- the model and Lean's library from the root (`modelRef`). A binder with a name Lean reads
  -- specially is renamed (`specialNames`).
  let extra : List String := lawsName.toString :: specialNames
  let headsOf (e : Expr) : Std.HashSet String := extra.foldl (·.insert ·) (constantHeads e)
  let (lawsText, d1) ← lawsDefinitionText (headsOf body) limit params body
  let validity := ShareCommon.shareCommon' (withLawsApplied selected validity)
  let (proposition, d2) ← (do
    let (text, depth) ← bodyText (headsOf validity) limit {} validity
    pure (text.write "", depth))
  let witness := ShareCommon.shareCommon' (witnessWithLawsApplied selected witness)
  let (witnessText, d3) ← (do
    let (text, depth) ← bodyText (headsOf witness) limit {} witness
    pure (text.write "", depth))
  -- The binders before the datatypes: the array theory's, when it is bound, and each declared
  -- sort with its instance.
  let arrays := _root_.Translate.bindsArrayTheory validity
  let base := if arrays then _root_.Translate.arrayTheoryBinders.size else 0
  let count := base + 2 * sorts.length
  let intros := introNames count
  let names : ModelNames := {
    arr := if arrays then intros[0]? else none
    arrInst := if arrays then intros[base - 1]? else none
    sorts := sorts.zipIdx.map fun (s, i) => (s.name, intros[base + 2 * i]!)
    insts := sorts.zipIdx.map fun (s, i) => (s.name, intros[base + 2 * i + 1]!)
    arities := sorts.map (·.arity)
    ids := blocks.flatten.zipIdx.foldl (fun ids (d, k) => ids.insert d.name k) {}
    limit }
  -- The model is charged line by line against what the other sections leave of the bound.
  let before := lawsText.utf8ByteSize + proposition.utf8ByteSize + witnessText.utf8ByteSize
  if before > limit then
    throw s!"The file is too large to write: its datatype sections are longer than {limit} bytes"
  let model ← modelText blocks names uses (limit - before)
  let proof ← witnessProof blocks names uses intros
  -- All the sections count against one bound, as the file holds them all: the laws, the
  -- proposition, the witness's statement, and the model and the proof, which grow with the
  -- datatypes and the sorts the query names (each value is written once, `bindValue`).
  let _ ← [lawsText.utf8ByteSize, proposition.utf8ByteSize, witnessText.utf8ByteSize,
      model.utf8ByteSize, proof.utf8ByteSize].foldlM (fun total bytes => do
    if total + bytes > limit then
      throw s!"The file is too large to write: its datatype sections are longer than {limit} \
        bytes"
    pure (total + bytes)) 0
  return { laws := lawsText, proposition, model, witness := witnessText, proof,
           depth := [d1, d2, d3, nesting model, nesting proof].foldl max 0 }

/-- The answer that a validity result of the per-obligation path stands for. An error result
is a timeout when its message says so, although Core reports it as a solver error: a check the
solver gave up on for time is undecided, and belongs to the default scope. -/
def Answer.ofResult : Imperative.SMT.Result Core.Expression.Ident → Answer
  | .unsat => .proved
  | .sat _ => .refuted
  | .unknown _ => .unknown
  | .err message => match Imperative.SMT.failureOfMessage message with
    | .timeout _ => .timeout
    | _ => .error

/-- The answer for the decision of a solver session that walks several checks. -/
def Answer.ofSessionDecision : Strata.SMT.Decision → Answer
  | .unsat => .provedInSession
  | .sat => .refuted
  | .unknown => .unknown
  | .timeout => .timeout

/-- The solver's answer, as the file's header reports it. -/
private def Answer.text : Answer → String
  | .proved => "unsat (the solver found the query valid)"
  | .provedInSession => "unsat (in a solver session that may hold more than this query states)"
  | .refuted => "sat (the solver found a counterexample)"
  | .unknown => "unknown"
  | .timeout => "timeout"
  | .error => "error"
  | .notAsked => "not asked"

/-- A label as part of a file name: every character other than an ASCII letter or digit, `_`,
`-` and `.` becomes `_`; a name that would start with `.` or `-`, or be empty, gets `vc` in front,
so that it is neither hidden nor read as an option; and the first 96 characters are kept. -/
private def fileStem (label : String) : String :=
  let kept := label.map fun c => if c.isAlphanum || c == '_' || c == '-' || c == '.' then c else '_'
  let kept :=
    if kept.startsWith "." || kept.startsWith "-" || kept.isEmpty then "vc" ++ kept else kept
  (kept.take 96).toString

/-- Lean's default recursion limit. -/
private def defaultRecursionLimit : Nat := 512

/-- A proposition longer than this, in bytes, is given all the time Lean needs to read it. -/
private def largeProposition : Nat := 65536

/-- Lean's default bound on the heartbeats of a declaration (`maxHeartbeats`, in thousands). -/
private def defaultHeartbeats : Nat := 200000

/-- The heartbeats the witness `datatypes_have_a_model` is given, in thousands: its own budget,
linear in the bytes of its statement, its proof, the model it refers to and the laws it proves,
and never below Lean's default. Its proof has steps linear in the text (each law in a fixed way,
`witnessProof`), so a generous factor leaves room for any shape the export writes. -/
private def witnessHeartbeats (bytes : Nat) : Nat := max defaultHeartbeats (200 * bytes)

/-- The exported file: the proposition as a definition, and a theorem whose proof is left
open. A proposition that nests deeper than Lean's default recursion limit allows gets a
higher limit, for the whole file. The header's answer is that of the run that writes the
file. When the proposition binds the array theory (`arrays`), five more lines of the header say
what it quantifies over, and that the solver's `unsat` does not mean that it holds. When it binds
datatypes (`datatypes`, `datatypeTexts`), eight more lines say what it quantifies over and what the
witness shows; the definition of the laws comes before the proposition, which is the one with the
laws applied, and the model and the witness come after it, before `vc`; the witness has a heartbeat
budget of its own, from its size and the laws' (`witnessHeartbeats`). -/
private def fileText (label answer proposition : String) (depth : Nat) (arrays : Bool)
    (datatypes : Option DatatypeTexts := none) : String :=
  let label := label.map fun c => if c == '\n' || c == '\r' then ' ' else c
  let depth := max depth ((datatypes.map (·.depth)).getD 0)
  let limit := 8 * depth + 256
  let recursion := if limit ≤ defaultRecursionLimit then ""
    else s!"set_option maxRecDepth {limit}\n"
  -- Lean gives up on a declaration that takes it too long; a large proposition takes long,
  -- as a definition and as the statement of the theorem.
  let large := proposition.utf8ByteSize > largeProposition ||
    ((datatypes.map fun t => t.laws.utf8ByteSize).getD 0) > largeProposition
  let patience := if large then "set_option maxHeartbeats 0 in\n" else ""
  let arrayLines := if !arrays then "" else
    "-- The query has SMT arrays: `vcProp` quantifies over every `Arr`, `select` and `store` that\n\
     -- satisfy the laws of SMT-LIB's ArraysEx (read over write at the same index and at another\n\
     -- index, extensionality), with an array type that is not empty when its index and value\n\
     -- types are not. A solver can have arrays that these laws do not give (z3 has constant\n\
     -- arrays), so its answer `unsat` does not mean that `vcProp` holds.\n"
  let datatypeLines := if datatypes.isNone then "" else
    "-- The query has SMT datatypes: `vcProp` quantifies over every type, constructor, tester\n\
     -- and selector of them that satisfy their laws (`datatypeLaws`): two constructors give\n\
     -- different values, a constructor is injective, induction over each mutual block, a tester\n\
     -- holds of the values of its constructor, and a selector gives its field on a value of its\n\
     -- own constructor (on a value of another constructor SMT-LIB leaves its value open, and so\n\
     -- does `vcProp`). A selector of a parametric datatype is bound for each instance the query\n\
     -- applies it at. `datatypes_have_a_model` proves that the laws have a model, Lean\n\
     -- inductives, so that they do not contradict each other; it shows nothing about the rest.\n"
  let lawsText := match datatypes with
    | none => ""
    | some t => s!"{patience}set_option linter.unusedVariables false in\n{t.laws}\n\n"
  let proposition := match datatypes with
    | none => proposition
    | some t => t.proposition
  -- The model and the witness have a heartbeat budget of their own, from their size and that of
  -- the laws (`witnessHeartbeats`), set in the section around them when it is above Lean's
  -- default.
  let witnessText := match datatypes with
    | none => ""
    | some t =>
      let beats := witnessHeartbeats (t.witness.utf8ByteSize + t.proof.utf8ByteSize +
        t.model.utf8ByteSize + t.laws.utf8ByteSize)
      -- The section is without `SizeOf` instances for the model's inductives: an inductive of the
      -- model has every retained declared sort as a parameter, and Lean does not generate the
      -- instance for many.
      let budget := if beats > defaultHeartbeats then s!"set_option maxHeartbeats {beats}\n"
        else ""
      s!"section\nset_option genSizeOf false\n{budget}\
        -- A model of the datatypes, for the witness below: one inductive for each \
        datatype.\n{t.model}\n\nset_option linter.unusedVariables false in\n\
        theorem datatypes_have_a_model :\n{t.witness} := by\n{t.proof}\n\nend\n\n"
  s!"-- Strata verification condition: {label}\n\
     -- Solver's answer: {answer}\n\
     -- `vcProp` is Strata's translation to Lean of the query it builds for the solver for this\n\
     -- condition: for every interpretation of its declared symbols and every value of a\n\
     -- division or modulo by zero (`divByZero`, `modByZero`, bound when it has a div or mod),\n\
     -- the assumptions imply the goal. A proof of `vc` shows the condition as far as that\n\
     -- translation is faithful, which is tested and reviewed, not proved (docs/LeanExport.md).\n\
     -- The proposition is written out in full, with every type, instance and literal explicit,\n\
     -- so that Lean reads back the expression Strata built, up to the names of binders. After\n\
     -- `unfold vcProp` the goal is displayed in the usual notation. Definitions are `have`\n\
     -- bindings, and a long subterm that occurs several times in a term is bound once by a\n\
     -- `let`; `dsimp only` unfolds both into the goal, which some tactics (`omega`) need.\n\
     {arrayLines}\
     {datatypeLines}\
     {recursion}\
     {lawsText}\
     {patience}\
     set_option linter.unusedVariables false in\n\
     def vcProp : Prop :=\n\
     {proposition}\n\n\
     {witnessText}\
     {patience}\
     theorem vc : vcProp := by\n  unfold vcProp\n  sorry\n"

/-- Publish the fully written file `staged` under the name `file`, unless a file of that name
exists. The name is given by a hard link, which fails when the name exists, whoever created
it and however shortly before, and otherwise makes the file appear under that name at once,
complete. Returns whether the file was published. Either way the removal of `staged` is
attempted and an existing file is untouched; when the link fails for another reason (the
directory is on a file system without hard links, for one), nothing is left under `file`. -/
def publish (staged file : System.FilePath) : IO Bool := do
  let outcome ← (IO.FS.hardLink staged file).toBaseIO
  try IO.FS.removeFile staged catch _ => pure ()
  match outcome with
  | .ok () => return true
  | .error (.alreadyExists ..) => return false
  | .error error => throw <| .userError s!"The file cannot be published by a hard link: {error}"

/-- Create the file `path` with the text `text`, unless a file of that name exists; returns
whether it was created. The file is closed when this returns. After an error no file of this
function's making is left: when the file cannot be created there is none, and when the text
cannot be written the file is removed. -/
private def writeNew (path : System.FilePath) (text : String) : IO Bool := do
  let handle ← try IO.FS.Handle.mk path .writeNew catch
    | .alreadyExists .. => return false
    | error => throw error
  try
    handle.putStr text
    handle.flush
  catch error =>
    try IO.FS.removeFile path catch _ => pure ()
    throw error
  return true

/-- Numbers the files this process is writing, so that no two of them share a name. -/
private initialize stagedFiles : IO.Ref Nat ← IO.mkRef 0

/-- Write the validity query of one check as a Lean theorem file, when the scope covers the
solver's `answer` to it. Nothing is returned, and nothing the caller reports depends on it. A
query that is not translated, and a write that fails or does not read back, are reported to
the observer and leave no file. (The read-back goes through the system's cache and nothing
is synced: a file system that takes a text into its cache and cannot store it later may go
unnoticed.) The file name is the label and a hash of the proposition, so it does not depend on the
order in which checks finish. A file that exists is never overwritten (stage `kept`): its
name says that it states the same theorem, and its proof may have been filled in. -/
def ExportConfig.exportValidity (config : ExportConfig) (answer : Answer)
    (context : Core.SMT.Context) (assumptions : List Strata.SMT.Term)
    (goal : Strata.SMT.Term) (definitions : List Core.VarDefinition)
    (declarations : List Core.VarDeclaration) (label : String) : IO Unit := do
  unless config.scope.covers answer do return
  -- An observer that fails stops nothing.
  let report (event : Event) : IO Unit := try config.observe event catch _ => pure ()
  let rendered ← (do
    match prepareClosed context assumptions goal definitions declarations with
    | .ok query =>
      -- A datatype file's sections first: they count against the file's bound together, and a
      -- query whose file would be too large is refused before its proposition is written out.
      let datatypes ← match query.witness with
        | none => pure none
        | some witness => some <$> IO.ofExcept (datatypeTexts config.maxFileBytes
            query.validity witness query.datatypes query.uses query.context.sorts.toList)
      -- A datatype file writes the proposition with `datatypeLaws` applied, which is among its
      -- sections; the proposition with the laws written out is not rendered.
      let (proposition, depth) ← match datatypes with
        | some t => pure (t.proposition, t.depth)
        | none => IO.ofExcept (render config.maxFileBytes query.validity)
      pure (proposition, depth, _root_.Translate.bindsArrayTheory query.validity, datatypes)
    | .error message => throw <| .userError (← message.toString) :
      IO (String × Nat × Bool × Option DatatypeTexts)).toBaseIO
  let .ok (proposition, depth, arrays, datatypes) := rendered
    | if let .error error := rendered then
        report { label, stage := .preparationFailure, diagnostic := toString error }
  let outcome ← (do
    IO.FS.createDirAll config.directory
    -- A datatype file's name hashes the proposition with its laws written out.
    let hashed := match datatypes with
      | none => proposition
      | some t => t.laws ++ "\n" ++ t.proposition
    let name := s!"{fileStem label}_{(hash hashed).toBitVec.toHex}.lean"
    let file := config.directory / name
    -- Looked for first, so that a check exported before costs no write.
    if ← file.pathExists then return (false, file)
    -- Written under a name of its own and then published, so a reader never sees a file
    -- half written and two workers exporting the same proposition do not interleave.
    let serial ← stagedFiles.modifyGet fun n => (n, n + 1)
    let staged := config.directory /
      s!".{name}.{← IO.Process.getPID}_{serial}_{← IO.monoNanosNow}.tmp"
    let text := fileText label answer.text proposition depth arrays datatypes
    let discardStaged : IO Unit := try IO.FS.removeFile staged catch _ => pure ()
    -- A file of that name that exists is another writer's, and stays.
    unless ← writeNew staged text do
      throw <| .userError s!"The staging name {staged} is taken"
    -- Read back before it is published: a disk without room can show only when the file is
    -- closed, which Lean does not report, and would leave a short file under the name.
    let readBack ← try IO.FS.readFile staged catch error => discardStaged; throw error
    unless readBack == text do
      discardStaged
      throw <| .userError "The file system did not keep the text of the file"
    return (← publish staged file, file) : IO (Bool × System.FilePath)).toBaseIO
  match outcome with
  | .ok (published, file) =>
    report { label, stage := if published then .exported else .kept, file := some file }
  | .error error => report { label, stage := .writeFailure, diagnostic := toString error }

/-- `exportValidity` for a check of a program, unless a variable the check declares or defines
has the name of a function (`functionAmong` finds one among the names it is given). The
context of such a check can have one symbol for the two (it does for a function without
parameters and of the variable's sort), and its terms then do not tell them apart, so the
file would state another condition than the check's. Such a check, when the scope covers
it, is reported as not prepared. Strata's type checker rejects a procedure whose parameter or
local variable has a function's name; a variable that a phase introduces (a common
subexpression) can still meet a function of its name. -/
def ExportConfig.exportCheck (config : ExportConfig)
    (functionAmong : List String → Option String)
    (answer : Answer) (context : Core.SMT.Context) (assumptions : List Strata.SMT.Term)
    (goal : Strata.SMT.Term) (definitions : List Core.VarDefinition)
    (declarations : List Core.VarDeclaration) (label : String) : IO Unit := do
  unless config.scope.covers answer do return
  match functionAmong (declarations.map (·.name) ++ definitions.map (·.name)) with
  | some name =>
    let diagnostic := s!"'{name}' is the name of a function and of a variable of the check"
    try config.observe { label, stage := .preparationFailure, diagnostic } catch _ => pure ()
  | none => config.exportValidity answer context assumptions goal definitions declarations label

end Core.LeanExport
