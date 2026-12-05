/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.SMT.Translate
import all Strata.Languages.SMT.DenoteTyped
import Strata.Languages.SMT.Symbol
import Strata.Util.ListUtils

public section

/-!
# Preparing SMT queries for the Lean export

Preparation has two parts. `prepareTerms` is a pure function on SMT terms and contexts: it
assembles the query the solver was sent (`completeContext`; that the assembly matches what the
encoders send is tested, not proved), prunes it to what the goal, the assumptions and the
context's axioms reach, refuses what is not translated, and normalizes operator shapes the shallow
translator does not accept. A binary integer `div` or `mod` is left as it is: the translator gives a
division or modulo by zero its own meaning (below).
`prepareClosed` runs the steps in this order: `withinPreparedNodes` refuses a query that is too
large; `declareApplied` declares the functions the terms apply that no declaration lists, as the
solver's encoder does; `prepareTerms` assembles from that context and prepares; and the result
goes to the shallow translator (`translateQueryWithWitness`: `translateQuery` with its options
`arrays` and `datatypes`, and the statement that the datatypes' binders have a model). The
assembled query of `prepareTerms_sound` is the one `prepareTerms` builds, so `declareApplied`
belongs to the tested assembly, not to what is proved.

The sorts translated are Bool, Int, BitVec, SMT arrays (`Array` of two translated sorts), the
uninterpreted sorts the context declares (`declare-sort`, of any arity, applied to translated
sorts) and the datatypes the solver is sent (`Translate.datatypeBlocks`, applied to translated
sorts); uninterpreted functions and `define-fun` definitions are. A query with an array sort is
translated for every implementation of the laws of SMT-LIB's `ArraysEx` (read over write at the
same index and at another index, extensionality) in which an array type has an element when its
index and value types have one; the proposition binds that implementation in front. A query
with a datatype is translated for every interpretation of the datatypes it reaches that satisfies
their laws (`Translate.withDatatypes`); a datatype's declaration is checked by `checkDatatypes`.
A query that reaches a String, Real or RegLan value or the solver's `Option` is refused with a
diagnostic and writes no file, and so is a query that reaches a sort `Array` of another number of
arguments or one the context declares, a declared sort whose name another declared sort, a sort
alias or a datatype of the query has, or a datatype that `checkDatatypes` refuses
(`admissible`).
Sort aliases are left to the translator's own `define-sort` handling.

What is proved, and what is not (`Strata.Languages.SMT.Lean.QueryCorrect`, `prepareTerms_sound`):
- One direction only: if the prepared query entails its goal, so does the assembled query with
  the original assumptions and goal. Both sides are read in Strata's typed SMT semantics
  (`Strata.SMT.DenoteTyped`).
- Under one hypothesis that nothing checks at run time: that the assembled query is well formed
  (`SMTQuery.WF`). It covers the whole assembled query, including what pruning drops. That the
  prepared query is then well formed is proved (`prepareTerms_WF`).
- `SMTQuery.WF` admits only a fragment, listed exactly in the module comment of
  `Strata.Languages.SMT.Lean.QueryCorrect`: roughly the binary forms of the connectives, `=`,
  integer arithmetic and comparisons, with negation, `ite`, `distinct`, quantifiers, `Option`,
  arrays, declared sorts and the constructors, testers and selectors of declared datatypes, and no
  bit-vector, string or real operation. On a query outside it the theorem says nothing. In
  particular, of the normalization rules only the rule for `distinct` of two or more operands is
  proved; the output of the others (`and`/`or` with fewer than two operands, n-ary chains, n-ary
  `div`, `distinct` of zero or one operand) is pinned by `QueryTests`, not proved.
- That semantics reads an SMT string as a Lean `String`, which is not the solver's string; the
  export refuses strings, so no exported query relies on that reading.
- The theorem says nothing about the translation to Lean, `translateQuery`, or the printing of
  the proposition: that the proposition of a file means the prepared query is not proved. That
  covers the translator's reading of arrays, under the binders of `Translate.arrayTheoryBinders`,
  and of datatypes, under the binders and laws of `Translate.withDatatypes`.
- Integer division and modulo by zero: Strata's semantics leaves their values unspecified (an
  interpretation chooses them), and the translator does the same in Lean. When the query uses
  integer `div` or `mod`, it quantifies over two functions `divByZero` and `modByZero` and writes
  `x div y` as `if y = 0 then divByZero x else x / y`; where it translates a `div` or `mod`
  with another number of operands, it refuses the query (it translates no trigger and no
  definition that pruning drops). That translation is part of what is tested, not proved.
-/

namespace Strata.SMT.LeanExport

open Lean

/-- The query an exported file states, before translation. -/
structure PreparedTerms where
  context : Core.SMT.Context
  assumptions : List Term
  goal : Term

/-- A prepared query and the proposition it translates to: the validity of `goal` under
`assumptions` in `context`. When the proposition binds datatypes, also the statement that their
binders have a model (`witness`, `translateQueryWithWitness`), the datatypes it binds by mutual
block (`datatypes`) and what the query uses of them (`uses`), from which the file's model of the
datatypes is written. -/
structure PreparedQuery extends PreparedTerms where
  validity : Expr
  witness : Option Expr := none
  datatypes : List (List Translate.Datatype) := []
  uses : Translate.DatatypeUses := {}

/-- The context the solver was sent: the given one with the obligation's own declarations and
definitions. A declaration named like a definition is refused: given a function definition `x`
of the context and a declaration `x`, the solver's encoders declare `x` and do not define it, and
given a declaration and a definition of one name they send both, which the solver rejects. A
symbol of the context that the obligation defines is the usual case (a common subexpression):
the encoders send the definition, and so does this context, through `kept`. -/
def completeContext (ctx : Core.SMT.Context)
    (definitions : List Core.VarDefinition)
    (declarations : List Core.VarDeclaration) : Except String Core.SMT.Context := do
  let contextDefinitions : Std.HashSet String :=
    ctx.ifs.toArray.foldl (fun names f => names.insert f.id) {}
  let declared : Std.HashSet String := declarations.foldl (fun names d => names.insert d.name) {}
  let mut ctx := ctx
  let mut signatures : Std.HashMap String UF := {}
  for uf in ctx.ufs.toArray ++ ctx.ifs.toArray.map IF.toUF do
    if let some prior := signatures[uf.id]? then
      unless prior == uf do
        throw s!"Conflicting signature for '{uf.id}'"
    signatures := signatures.insert uf.id uf
  for d in declarations do
    if contextDefinitions.contains d.name then
      throw s!"Declaration '{d.name}' has the name of a definition in the context"
    let uf : UF := { id := d.name, args := [], out := d.ty }
    if let some prior := signatures[d.name]? then
      unless prior == uf do
        throw s!"Conflicting managed declaration '{d.name}'"
    signatures := signatures.insert d.name uf
    ctx := ctx.addUF uf
  let mut definedNames := contextDefinitions
  for d in definitions do
    if definedNames.contains d.name then
      throw s!"Duplicate definition '{d.name}'"
    if declared.contains d.name then
      throw s!"Definition '{d.name}' has the name of a declaration"
    let f : SMT.IF := { id := d.name, args := [], out := d.ty, body := d.body }
    if let some prior := signatures[d.name]? then
      unless prior == f.toUF do
        throw s!"Conflicting managed definition '{d.name}'"
    unless d.body.typeOf == d.ty do
      throw s!"Definition '{d.name}' has a different body sort"
    signatures := signatures.insert d.name f.toUF
    definedNames := definedNames.insert d.name
    ctx := { ctx with ifs := ctx.ifs.insert f }
  let kept := ctx.ufs.toArray.filter fun uf =>
    !ctx.ifs.containsKey uf
  return { ctx with ufs := .ofArray kept }

/-- Visit each term before its children, including quantifier bodies and triggers. -/
private def foldTerm {α : Type} (visit : α → Term → α) (acc : α) (t : Term) : α :=
  let acc := visit acc t
  match t with
  | .app _ args _ => args.attach.foldl (fun acc t => foldTerm visit acc t.1) acc
  | .some t => foldTerm visit acc t
  | .quant _ _ triggers body =>
    triggers.attach.foldl (fun acc ts =>
      ts.1.attach.foldl (fun acc t => foldTerm visit acc t.1) acc)
      (foldTerm visit acc body)
  | _ => acc
termination_by sizeOf t
decreasing_by all_goals simp_wf; all_goals grind [→ List.sizeOf_lt_of_mem]

/-- Add to `acc` every function that `t` applies, including below quantifiers and in triggers. -/
def collectFunctions (acc : Std.HashSet UF) (t : Term) : Std.HashSet UF :=
  foldTerm (fun acc t => match t with
    | .app (.uf f) _ _ => acc.insert f
    | _ => acc) acc t

/-- The functions the query and every context axiom reach, through definition bodies. -/
def neededFunctions (ctx : Core.SMT.Context) (roots : List Term) : Std.HashSet UF := Id.run do
  let mut needed := (roots ++ ctx.axms.toList).foldl collectFunctions {}
  -- Each needed definition's body is collected once. Definitions usually precede their uses,
  -- so a pass from the last definition to the first reaches the fixed point, and a pass that
  -- collects nothing ends the search. Every pass before that one collects at least one more
  -- definition, so `ctx.ifs.size + 1` passes suffice and the loop needs no `partial` definition.
  let definitions := ctx.ifs.toArray.reverse
  let mut collected : Std.HashSet UF := {}
  for _ in [0:ctx.ifs.size + 1] do
    let before := collected.size
    for f in definitions do
      if needed.contains f.toUF && !collected.contains f.toUF then
        needed := collectFunctions needed f.body
        collected := collected.insert f.toUF
    if collected.size == before then break
  return needed

/-- The declarations and definitions of `ctx` that `needed` names, in context order. -/
def retainedContext (ctx : Core.SMT.Context) (needed : Std.HashSet UF) : Core.SMT.Context :=
  -- A filtered array of distinct elements is still distinct; store it verbatim.
  { ctx with
    ufs := .ofArrayUnchecked (ctx.ufs.toArray.filter needed.contains)
    ifs := .ofArrayUnchecked (ctx.ifs.toArray.filter fun f => needed.contains f.toUF) }

/-- Retain the closure rooted in the query and every context axiom. -/
def retainFunctions (ctx : Core.SMT.Context) (roots : List Term) :
    Except String Core.SMT.Context := do
  let needed := neededFunctions ctx roots
  let retained := retainedContext ctx needed
  let given : Std.HashSet UF := retained.ifs.toArray.foldl (fun given f => given.insert f.toUF)
    (retained.ufs.toArray.foldl (fun given f => given.insert f) {})
  for f in needed.toArray do
    unless given.contains f do
      throw s!"Missing function declaration or definition '{f.id}'"
  for f in retained.ifs.toArray do
    if f.isRec then throw s!"Recursive define-fun '{f.id}' is unsupported"
  return retained

/-- Each alias name with its definition; the first definition of a name counts, as for
`List.lookup` (`admissible` refuses a name defined twice before it resolves anything). -/
def aliasDefinitions (ctx : Core.SMT.Context) : Std.HashMap String TermType :=
  ctx.tySubst.foldl (fun m (name, ty) => if m.contains name then m else m.insert name ty) {}

/-- The aliases resolved so far, and those being resolved (to find a cycle). -/
abbrev ResolveM := StateT (Std.HashMap String TermType × Std.HashSet String) (Except String)

/-- Resolve the aliases in `ty`. Each alias is resolved once and remembered, so the time is
linear in the number of aliases. A chain of aliases each defined as the next one's bare name
(`A := B`) is followed by a loop, so its length costs no stack; an alias reached through a
compound sort (`A := Option B`, `A := C B`) is resolved by recursion, one level per such step.
An alias whose resolution reaches itself is refused. -/
partial def resolveSortIn (definitions : Std.HashMap String TermType) (ty : TermType) :
    ResolveM TermType := do
  match ty with
  | .constr n [] =>
    unless definitions.contains n do return ty
    let mut chain : Array String := #[]
    let mut current := ty
    let mut found : Option TermType := none
    repeat
      match current with
      | .constr m [] =>
        match definitions[m]? with
        | none => found := some current; break
        | some definition =>
          let (resolved, active) ← get
          if let some r := resolved[m]? then found := some r; break
          if active.contains m then throw "Cyclic sort alias"
          set (resolved, active.insert m)
          chain := chain.push m
          current := definition
      | _ => break
    -- The end of the chain is a resolved sort, a sort that names no alias, or a compound sort.
    let result ← match found with
      | some r => pure r
      | none => resolveSortIn definitions current
    modify fun (resolved, active) =>
      (chain.foldl (fun m name => m.insert name result) resolved, chain.foldl (·.erase ·) active)
    return result
  | .constr n args => return .constr n (← args.mapM (resolveSortIn definitions))
  | .option ty => return .option (← resolveSortIn definitions ty)
  | ty => return ty

/-- Resolve the aliases in `ty`; a cycle is refused ("Cyclic sort alias"). -/
def resolveSort (ctx : Core.SMT.Context) (ty : TermType) : Except String TermType :=
  (resolveSortIn (aliasDefinitions ctx) ty).run' ({}, {})

/-- Add `ty` and the sorts it is built from to `acc`, each sort once. -/
private def collectSort (acc : Array TermType) (ty : TermType) : Array TermType :=
  let acc := if acc.contains ty then acc else acc.push ty
  match ty with
  | .option ty => collectSort acc ty
  | .constr _ args => args.foldl collectSort acc
  | _ => acc

/-- The sorts the term `t` names itself, not below it: its own sort, the argument sorts of the
function it applies, and the sorts of the variables it binds when it is a quantifier. -/
private def nodeSorts (t : Term) : List TermType :=
  t.typeOf :: match t with
    | .app (.uf uf) _ _ => uf.args
    | .quant _ vars _ _ => vars.map (·.ty)
    | _ => []

/-- Add to `acc`, with their component sorts (`collectSort`), the sort of every subterm of `t`,
the sort of every variable a quantifier of `t` binds, and the argument sorts of every function
`t` applies (`nodeSorts` of every subterm). Triggers are included, although the translator drops
them: a sort that occurs only in a trigger is checked like any other, so such a query is refused
rather than exported (fail closed). (`collectFunctions` walks triggers too, so a function applied
only there is retained.) -/
private def collectTermSorts (acc : Array TermType) (t : Term) : Array TermType :=
  foldTerm (fun acc t => (nodeSorts t).foldl collectSort acc) acc t

/-- The result and argument sorts of the declared and the defined functions of `ctx`. -/
private def signatureSorts (ctx : Core.SMT.Context) : List TermType :=
  (ctx.ufs.toList ++ ctx.ifs.toList.map IF.toUF).flatMap fun uf => uf.out :: uf.args

/-- Every sort the pruned query reaches: in its terms, its quantified variables and the
signatures of its retained functions. The sorts are taken as written, aliases unresolved, so
that the alias names the query uses can be read from them. Resolve a sort before checking it. -/
private def requiredSorts (ctx : Core.SMT.Context) (roots : List Term) : Array TermType :=
  (signatureSorts ctx).foldl collectSort (roots.foldl collectTermSorts #[])

/-- The sort aliases the pruned query reaches: those its sorts name (`required`, the query's
`requiredSorts`), and those the definitions of reached aliases name. The translator introduces every
alias it is given, so an alias the query does not use must not reach it: its definition may be a
sort that is not translated, which is no reason to refuse the query or to write a file that names
it. -/
def reachedAliases (ctx : Core.SMT.Context) (required : Array TermType) : Map String TermType :=
  if ctx.tySubst.isEmpty then [] else
  let named (reached : Std.HashSet String) (ty : TermType) : Std.HashSet String :=
    (collectSort #[] ty).foldl (fun reached ty =>
      match ty with
      | .constr name [] => reached.insert name
      | _ => reached) reached
  let direct := required.foldl named {}
  -- An alias may be defined by another: follow each reached alias's definition once.
  let definitions := aliasDefinitions ctx
  let rec close (fuel : Nat) (pending : List String) (reached : Std.HashSet String) :
      Std.HashSet String :=
    match fuel, pending with
    | 0, _ | _, [] => reached
    | fuel + 1, name :: rest =>
      match definitions[name]? with
      | none => close fuel rest reached
      | some ty =>
        let new := (named {} ty).toList.filter fun n =>
          definitions.contains n && !reached.contains n
        close fuel (new ++ rest) (new.foldl (·.insert ·) reached)
  -- `pending` starts with the names the query's sorts give, aliases or not; after that only
  -- aliases enter it, each at most once (it enters `reached` at the same time). So the fuel, one
  -- step for each of those names and one more, suffices.
  let reached := close (direct.size + ctx.tySubst.length + 1) direct.toList direct
  ctx.tySubst.filter fun (name, _) => reached.contains name

/-- The names of the sorts `required` has, and of the sorts that the definitions of the sort
aliases they reach (`reachedAliases`) are built from. An alias the query does not use is no reason
to look at the datatypes its definition names. -/
def namedSorts (ctx : Core.SMT.Context) (required : Array TermType) : Std.HashSet String :=
  let named (s : Std.HashSet String) (ty : TermType) : Std.HashSet String :=
    match ty with
    | .constr n _ => s.insert n
    | _ => s
  ((reachedAliases ctx required).foldl (fun acc (_, ty) => collectSort acc ty) #[]).foldl named
    (required.foldl named {})

/-- The datatype blocks the solver is sent (`Translate.datatypeBlocks`) that the sorts `required`
and the definitions of the context's sort aliases reach (`Translate.reachedBlocks`). -/
def requiredBlocks (ctx : Core.SMT.Context) (required : Array TermType) :
    List (List Translate.Datatype) :=
  if ctx.seenDatatypes.isEmpty then [] else
  Translate.reachedBlocks (Translate.datatypeBlocks ctx) (namedSorts ctx required)

/-- `required` and, with the sorts they are built from, the sorts of the fields of the datatypes it
reaches (`requiredBlocks`), each with its type parameters replaced by `Bool`, a sort that is
translated: so that the sort check sees the rest of them and the declared sorts they use are
kept. -/
def withFieldSorts (ctx : Core.SMT.Context) (required : Array TermType) : Array TermType :=
  required ++ ((requiredBlocks ctx required).flatten.flatMap fun d =>
    d.constructors.flatMap fun (_, fields) => fields.map fun (_, ty) =>
      Translate.substParams d.params (d.params.map fun _ => .bool) ty).foldl collectSort #[]

/-- The declared sorts of `ctx` that the pruned query reaches, in their order of declaration: those
its sorts are built from (`required`, the query's `requiredSorts`, which takes in triggers too) and
those the definitions of the sort aliases it reaches (`aliases`) are built from. The translator
binds every declared sort it is given, before the aliases, whose definitions may name them; a sort
the query does not reach must not reach it, as for aliases (`reachedAliases`). -/
def reachedSorts (ctx : Core.SMT.Context) (required : Array TermType)
    (aliases : Map String TermType) : Array Strata.SMT.Sort :=
  if ctx.sorts.size == 0 then #[] else
  -- `requiredSorts` holds the sorts its sorts are built from already.
  let built := required.toList ++ ((aliases.map (·.2)).foldl collectSort #[]).toList
  let named : Std.HashSet Strata.SMT.Sort := built.foldl (fun named ty =>
    match ty with
    | .constr name args => named.insert { name, arity := args.length }
    | _ => named) {}
  ctx.sorts.toArray.filter named.contains

/-- Refuse a declared sort that the query reaches when another declaration of the context has its
name: another declared sort (`declaredTwice` holds the names the context declares with more than
one number of arguments) or a datatype. (A sort alias of that name is refused by `admissible`.)
The solver would be sent two declarations of one symbol, while the file keeps them apart. -/
private def checkDeclaredSort (ctx : Core.SMT.Context) (declaredTwice : Std.HashSet String)
    (s : Strata.SMT.Sort) : Except String Unit := do
  if declaredTwice.contains s.name then
    throw s!"declared sort '{s.name}': the context declares another sort of that name"
  -- Datatypes are known by their Core names, sorts by their SMT names: the datatype that the
  -- solver is sent under `s.name` is the one of Core name `Core.coreSortName s.name`, if
  -- `Core.smtSortName` gives that datatype the name `s.name`.
  let datatype := Core.coreSortName s.name
  if Core.smtSortName datatype == s.name &&
      ((ctx.datatypes.getType datatype).isSome || ctx.seenDatatypes.contains datatype) then
    throw s!"declared sort '{s.name}': a datatype of the context has that name"

/-- The sorts that are translated: Bool, Int, bit-vectors, SMT arrays (`Array` of two arguments)
over sorts that are translated, a sort the context declares (`declared`), with the name and the
number of arguments of its declaration, applied to sorts that are translated, and a datatype the
query reaches (`datatypes`, its SMT name and number of type parameters) applied to sorts that are
translated (its declaration is checked by `checkDatatypes`). A declared sort is also checked by
`checkDeclaredSort` (with `declaredTwice`). A sort named `Array` is never a declared sort here:
with two arguments the translator reads it as its array sort, whatever the
context declares, so `Array` of two arguments is refused when the context declares a sort of that
name and number of arguments, and `Array` of another number of arguments is refused always. A
query that reaches another sort is refused. Strings are refused because the solver's strings are
sequences of code points 0..0x2FFFF while Lean's `String` is another set of values, so a proof
about Lean strings need not hold for the solver's; the sort check sees every term, so a string
literal is refused too. -/
private def checkSupportedSort (ctx : Core.SMT.Context)
    (declared : Std.HashSet Strata.SMT.Sort)
    (declaredTwice : Std.HashSet String) (datatypes : Std.HashMap String Nat) (ty : TermType) :
    Except String Unit :=
  match ty with
  | .prim .bool | .prim .int | .prim (.bitvec _) => pure ()
  | .constr name args => do
    if name == "Array" then
      unless args.length == 2 do
        throw s!"unsupported sort '{oneLine ty}': a sort named `Array` is not translated, since \
          the translator reads `Array` with two arguments as the array sort"
      if declared.contains { name, arity := 2 } then
        throw s!"unsupported sort '{oneLine ty}': the query declares a sort `Array` of two \
          arguments, which the translator reads as the array sort"
      args.attach.forM fun ⟨arg, _⟩ => checkSupportedSort ctx declared declaredTwice datatypes arg
      return
    unless declared.contains { name, arity := args.length } do
      if datatypes[name]? == some args.length then
        args.attach.forM fun ⟨arg, _⟩ => checkSupportedSort ctx declared declaredTwice datatypes arg
        return
      let arguments := if args.length == 1 then "argument" else "arguments"
      throw s!"unsupported sort '{oneLine ty}': the query declares no sort '{name}' with \
        {args.length} {arguments}, and no datatype of that name has as many type parameters"
    checkDeclaredSort ctx declaredTwice { name, arity := args.length }
    args.attach.forM fun ⟨arg, _⟩ => checkSupportedSort ctx declared declaredTwice datatypes arg
  | .prim .string =>
    throw "unsupported sort 'String': the solver's strings (sequences of code points \
      0..0x2FFFF) are not Lean's `String`, so a proof about one need not hold for the other"
  | .prim .real => throw "unsupported sort 'Real'"
  | .prim .regex => throw "unsupported sort 'RegLan': regexes are not supported"
  | .option _ => throw s!"unsupported sort '{oneLine ty}': Option is not translated"
termination_by sizeOf ty
decreasing_by all_goals simp_wf; all_goals grind [→ List.sizeOf_lt_of_mem]
where
  /-- `reprStr` of a sort can break lines and indent; a diagnostic is one line, single-spaced. -/
  oneLine (ty : TermType) : String :=
    " ".intercalate (((reprStr ty).replace "\n" " ").splitOn " " |>.filter (· ≠ ""))

/-- Refuse a field's sort that a datatype file cannot state: a sort that is not translated (a
String, a Real, a regex, `Option`, a sort that is neither declared nor a datatype the query
reaches), and a datatype of the field's own block anywhere but as the whole sort of the field and
at the block's type parameters (a nested or non-uniform occurrence; Strata's type checker and the
solver's encoder refuse both already). `params` are the block's type parameters, `block` its
datatypes, `datatypes` the reached datatypes with their numbers of type parameters. -/
private def checkFieldSort (declared : Std.HashSet Strata.SMT.Sort)
    (datatypes : Std.HashMap String Nat) (params block : List String) (field : String)
    (top : Bool) (ty : TermType) : Except String Unit := do
  let notTranslated (what : String) : Except String Unit :=
    throw s!"{field} has the sort {what}, which is not translated"
  match ty with
  | .prim .bool | .prim .int | .prim (.bitvec _) => pure ()
  | .prim .string => notTranslated "String (the solver's strings are not Lean's `String`)"
  | .prim .real => notTranslated "Real"
  | .prim .regex => notTranslated "RegLan"
  | .option _ => notTranslated "Option"
  | .constr n args =>
    if args.isEmpty && params.contains n then return
    if block.contains n then
      unless top && args == params.map (TermType.constr · []) do
        throw s!"{field}: datatype '{n}' of its own block stands in its sort other than as the \
          whole sort at the block's type parameters"
      return
    let known := (n == "Array" && args.length == 2) ||
      datatypes[n]? == some args.length || declared.contains { name := n, arity := args.length }
    unless known do
      notTranslated s!"'{n}' of {args.length} arguments, neither declared nor a datatype"
    args.attach.forM fun ⟨a, _⟩ => checkFieldSort declared datatypes params block field false a
termination_by sizeOf ty
decreasing_by all_goals simp_wf; all_goals first | omega | grind [→ List.sizeOf_lt_of_mem]

/-- For each datatype of `all`, the constructor whose value the file's witness builds: the first one
whose fields all have values, found in rounds as Core's type factory finds them (a field's sort has
a value when every datatype it names, at any depth, has one; a value of every other sort is at
hand: each SMT sort has one; the datatype's own type parameters name no datatype), so that the
values it builds are finite
(`Strata.SMT.DenoteTyped.inhabitedDatatypes`). A datatype without one has no entry. -/
def valueConstructors (all : List Translate.Datatype) :
    Std.HashMap String (String × List (String × TermType)) := Id.run do
  let names : Std.HashSet String := all.foldl (·.insert ·.name) {}
  let mut chosen : Std.HashMap String (String × List (String × TermType)) := {}
  for _ in [0:all.length + 1] do
    let before := chosen.size
    for d in all do
      if chosen.contains d.name then continue
      if let some c := d.constructors.find? (·.2.all fun (_, ty) =>
          (Strata.SMT.DenoteTyped.TermType.sortNames
            (Translate.substParams d.params (d.params.map fun _ => .bool) ty)).all fun n =>
              !names.contains n || chosen.contains n) then
        chosen := chosen.insert d.name c
    if chosen.size == before then break
  return chosen

/-- At most how many steps the type check of a query may take (`checkTyped`): the checker looks a
function up in a list at each application, so a term costs it its function applications times the
functions it applies. At the bound the check takes about half a minute. -/
def maxTypeCheckSteps : Nat := 1000000000

/-- Refuse a query that Strata's typed SMT semantics does not type-check
(`Strata.SMT.DenoteTyped.Term.typeCheck`, which `SMTQuery.WF` asks of every term): the goal, the
assumptions and the axioms at the sort Bool, and the body of each definition at its result sort,
all against the context's declared sorts, functions and datatypes. `prepareClosed` asks it of a
query with datatypes, before and after `prepareTerms`: the translator is not proved and trusts
the sorts written on the terms, so a term outside the semantics (a tester whose result is not
Bool, a selector at another sort than its field's, a constructor applied to arguments of other
sorts, an operand whose operator does not give the sort written on it) could be read as something
provable. The semantics has no bit-vector or string operation and no connective of more than two
arguments: a query with datatypes that uses one is refused. So is a query whose check would take
more than `maxSteps` steps. -/
def checkTyped (ctx : Core.SMT.Context) (assumptions : List Term) (goal : Term)
    (maxSteps : Nat := maxTypeCheckSteps) : Except String Unit := do
  let dts : Strata.SMT.DenoteTyped.DatatypeCtx := (Translate.datatypeBlocks ctx).map (·.map fun d =>
    (d.name, d.params, d.constructors.map fun (n, fs) => { name := n, args := fs }))
  let uss := ctx.sorts.toList ++ dts.flatten.map fun d => ⟨d.1, d.2.1.length⟩
  let ufs := ctx.ufs.toList ++ ctx.ifs.toList.map IF.toUF
  -- Each check: what it is of, its bound variables, its sort and its term.
  let checks : List (String × List TermVar × TermType × Term) :=
    ("the goal", [], .bool, goal) :: assumptions.map (("an assumption", [], .bool, ·)) ++
    ctx.axms.toList.map (("an axiom", [], .bool, ·)) ++
    ctx.ifs.toList.map fun f => (s!"the definition of '{f.id}'", f.args, f.out, f.body)
  -- The checker looks a function up among the functions at each application.
  let steps := checks.foldl (fun steps (_, _, _, t) => steps + (collectFunctions {} t).size *
    foldTerm (fun n t => match t with | .app (.uf _) _ _ => n + 1 | _ => n) 0 t) 0
  if steps > maxSteps then
    throw s!"The query is too large to type-check in Strata's typed SMT semantics: its terms \
      apply functions {steps} times, each application counted once for every function its term \
      applies, more than {maxSteps}"
  -- The checker is given the declared functions that the term applies, the only ones it looks up.
  let declared : Std.HashSet UF := ufs.foldl (·.insert ·) {}
  checks.forM fun (what, vars, expected, t) =>
    let applied := (collectFunctions {} t).toList.filter declared.contains
    match Strata.SMT.DenoteTyped.Term.typeCheck ⟨uss, applied, vars, dts⟩ t with
    | .ok ty => unless ty == expected do
        throw s!"{what} is not well typed in Strata's typed SMT semantics: its sort is \
          '{repr ty}', not '{repr expected}'"
    | .error e => throw s!"{what} is not well typed in Strata's typed SMT semantics: {e}"

/-- What the model and the witness of a file cost Lean grows with five counts, and the export
writes a file only when each is within its bound, taken from exported files compiled alone. The
first four are sums over the datatypes the query reaches:
- the pairs of two constructors of the same datatype, each with a disjointness law and a proof of
  it (an enumeration of 100 constructors, 4,950 pairs: 12 s and 1.7 GiB; of 150, 11,175 pairs:
  35 s and 4.6 GiB);
- the fields under those laws, for each pair the fields of both constructors (150 constructors of
  4 fields, 89,400 of them: 62 s and 6.8 GiB);
- the objects the witness gives, one for each datatype, constructor, used tester and used selector
  (and a `Nonempty` for each instance of a datatype the query names, counted with them), which
  Lean's kernel checks under one nested `∃` at a cost that grows with their cube (50
  constructors of 4 fields with every tester and selector used, 301 objects: 11 s and 1.6 GiB; 95
  such constructors, 571 objects: 45 s and 6.5 GiB);
- the fields of the constructors, each counted once for every datatype of its mutual block, since
  the kernel checks the inductives of a block together (20 datatypes of one constructor of 255
  fields, 5,100: 75 s and 4.6 GiB; 60 such: 236 s and 13 GiB; a mutual block of 100 datatypes of
  one field each, 10,000: 73 s; one of 40 datatypes with a field of each: not within 280 s);
- the most parameters of an inductive of the model, which takes every declared sort of the query
  and the type parameters of its datatype (130 datatypes beside 16 declared sorts: 8 s; beside 128:
  93 s and 4.9 GiB; a mutual block of 38 datatypes of 16 type parameters: 18 s; of 60: 150 s). The
  array theory's `Arr`, one more parameter of each inductive when the query has an array sort, is
  not counted. -/
structure WitnessCounts where
  pairs : Nat
  pairFields : Nat
  objects : Nat
  blockFields : Nat
  parameters : Nat

/-- The `WitnessCounts` of the datatypes `blocks` that a query of `sorts` declared sorts reaches, of
which it uses the testers and selectors `uses`. -/
def witnessCounts (blocks : List (List Translate.Datatype)) (uses : Translate.DatatypeUses)
    (sorts : Nat) : WitnessCounts :=
  let all := blocks.flatten
  let fields (d : Translate.Datatype) : Nat := (d.constructors.map (·.2.length)).sum
  { pairs := (all.map fun d => d.constructors.length * (d.constructors.length - 1) / 2).sum
    pairFields := (all.map fun d => (d.constructors.length - 1) * fields d).sum
    objects := all.length + (all.map (·.constructors.length)).sum + uses.testers.size +
      uses.selectors.size + uses.sorts.size
    blockFields := (blocks.map fun block => block.length * (block.map fields).sum).sum
    parameters := if all.isEmpty then 0 else sorts + (all.map (·.params.length)).foldl max 0 }

/-- The bounds on the `WitnessCounts` of a query that the export writes a file for. -/
def maxWitnessCounts : WitnessCounts :=
  { pairs := 8000, pairFields := 100000, objects := 400, blockFields := 3000, parameters := 16 }

/-- The most fields of one constructor that the export writes a file for: Lean does not compile an
inductive type with a constructor of more fields. -/
def maxFields : Nat := 255

/-- Refuse a datatype that the export does not write as a file (the blocks are those the query
reaches, `requiredBlocks`): a mutual block whose datatypes do not have the same type parameters
(a Lean `mutual` inductive needs them), a type parameter named twice, a field whose sort is not
stated (`checkFieldSort`), a constructor of more than `maxFields` fields, and a datatype for which
the file's witness cannot be
written: one without a constructor whose fields all have values, so that no value of the datatype
can be built (`valueConstructors`). Also refused: a type parameter with the name of a declared sort
or of a datatype that the solver is sent before the parameter's datatype or with it (`sent`, all
the blocks in their order). Core's encoder writes a field of that sort and a field of the parameter
alike (`datatype E {..}; type A := E; datatype Box (E : Type) { MkBox (item : A) }`), so the query
does not say which one a field is, and the file would read it as the parameter. -/
private def checkDatatypes (declared : Std.HashSet Strata.SMT.Sort)
    (sent blocks : List (List Translate.Datatype)) : Except String Unit := do
  let reached : Std.HashSet String := blocks.flatten.foldl (·.insert ·.name) {}
  let mut inScope : Std.HashSet String := declared.fold (·.insert ·.name) {}
  for block in sent do
    inScope := block.foldl (·.insert ·.name) inScope
    for d in block do
      if reached.contains d.name then
        if let some p := d.params.find? inScope.contains then
          throw s!"datatype '{d.name}': its type parameter '{p}' has the name of a declared sort \
            or of a datatype declared before it or with it, and the query does not tell a field \
            of that sort from a field of the parameter"
  let datatypes : Std.HashMap String Nat :=
    blocks.flatten.foldl (fun m d => m.insert d.name d.params.length) {}
  for block in blocks do
    let params := (block.head?.map (·.params)).getD []
    let names := block.map (·.name)
    for d in block do
      unless d.params == params do
        throw s!"datatype '{d.name}': the datatypes of its mutual block have different type \
          parameters"
      unless d.params.nodupB do
        throw s!"datatype '{d.name}': a type parameter is named twice"
      if let some (c, fields) := d.constructors.find? (·.2.length > maxFields) then
        throw s!"datatype '{d.name}': its constructor '{c}' has {fields.length} fields, more than \
          {maxFields}; Lean does not compile the model's constructor"
    for d in block do
      for (c, fields) in d.constructors do
        for (f, ty) in fields do
          checkFieldSort declared datatypes params names
            s!"datatype '{d.name}': field '{f}' of constructor '{c}'" true ty
  let all := blocks.flatten
  let chosen := valueConstructors all
  if let some d := all.find? (!chosen.contains ·.name) then
    throw s!"datatype '{d.name}': the export cannot write the witness that its datatypes have a \
      model, since no value of '{d.name}' can be built from its constructors"

/-- The variables bound around a term: the nearest binder of each name, and the names as the
solver's text writes them. Both are shared between a scope and the scopes under it, so a
term under many binders does not look through them all at every symbol. -/
private structure BoundVars where
  nearest : Lean.PersistentHashMap String TermVar := {}
  symbols : Lean.PersistentHashSet String := {}

/-- Enter the scope of the binders `vars`: each becomes the nearest binder of its name, and its
name as the solver's text writes it is marked bound. -/
private def BoundVars.enter (bound : BoundVars) (vars : List TermVar) : BoundVars :=
  vars.foldl (fun bound v => {
    nearest := bound.nearest.insert v.id v
    symbols := bound.symbols.insert (_root_.Strata.SMT.Symbol.escapeForSMT v.id) }) bound

/-- Whether no name stands twice among `vars` (linear: `List.nodupB` uses a hash set). -/
private def distinctNames (vars : List TermVar) : Bool :=
  (vars.map (·.id)).nodupB

/-- Whether `name` has the shape of a name the solver's encoder generates: `f.<n>` for every
function it defines, `<name>@<n>` for a symbol renamed apart from another. A binder of that shape
could capture a generated name in the solver's text, where the proposition, which keeps the names
apart, does not: the file would state another query than the solver was sent. The rule goes by the
shape alone, so it also refuses such a name when Strata's own pipeline gave it (`me@1` in a Laurel
postcondition); the pipeline names a quantified variable that shadows another that way, so nested
quantifiers over one name are refused too. A narrower rule has to compare with the names the encoder
emitted (its state), and to keep refusing `f.<n>`. -/
private def generatedShape (name : String) : Bool :=
  ["@", "."].any fun separator =>
    match (name.splitOn separator).reverse with
    | last :: _ :: _ => !last.isEmpty && last.all Char.isDigit
    | _ => false

/-- SMT binds by name, whereas the shallow translator keys variables by their
typed identity and keeps UFs separate. Reject terms where those scopes differ, and binders that
could capture a name the solver's encoder generates. -/
private def checkBindings (globals : Std.HashSet String) (bound : BoundVars) (t : Term) :
    Except String Unit := do
  let checkSymbol (symbol : String) (includeGlobals : Bool := true) := do
    if bound.symbols.contains symbol then
      throw s!"Symbol '{symbol}' is shadowed by an SMT binder"
    if includeGlobals && globals.contains symbol then
      throw s!"Symbol '{symbol}' is also the name of a function the query declares or defines"
  match t with
  | .var v =>
    unless bound.nearest.find? v.id == some v do
      throw s!"Variable '{v.id}' does not match its nearest SMT binder"
  | .app (.uf f) args _ =>
    checkSymbol (_root_.Strata.SMT.Symbol.escapeForSMT f.id) false
    for t in args do checkBindings globals bound t
  | .app op args _ =>
    match op with
    | .bv (.zero_extend _) | .bv (.int_to_bv _) | .bv (.extract _ _) |
      .str (.re_index _) | .str (.re_loop _ _) =>
      -- Indexed identifiers do not refer to plain bound variables.
      pure ()
    | _ => checkSymbol op.mkName
    for t in args do checkBindings globals bound t
  | .prim (.bool b) => checkSymbol (if b then "true" else "false")
  | .none _ => checkSymbol "none"
  | .some t =>
    checkSymbol "some"
    checkBindings globals bound t
  | .quant _ vars triggers body =>
    unless distinctNames vars do
      throw "Duplicate SMT quantifier binder"
    if let some v := vars.find? (generatedShape ·.id) then
      throw s!"SMT binder '{v.id}' has the shape of a name the solver's encoder generates"
    let bound := bound.enter vars
    checkBindings globals bound body
    for ts in triggers do
      for t in ts do checkBindings globals bound t
  | _ => pure ()
termination_by sizeOf t
decreasing_by all_goals simp_wf; all_goals grind [→ List.sizeOf_lt_of_mem]

/-- The conjunction of `terms` as a balanced tree of binary `and`s, `true` when there are none:
its depth grows with the logarithm of the number of conjuncts, so a long conjunction does not
nest deeply. -/
def conjunction (terms : List Term) : Term :=
  match terms with
  | [] => .bool true
  | [t] => t
  | t :: u :: rest =>
    let half := (rest.length + 2) / 2
    .app .and [conjunction ((t :: u :: rest).take half),
      conjunction ((t :: u :: rest).drop half)] .bool
termination_by terms.length
decreasing_by all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- `x ≠ y` for every unordered pair of distinct positions, first position outermost. -/
def distinctPairs : List Term → List Term
  | [] => []
  | x :: rest => rest.map (fun y => .app .not [.app .eq [x, y] .bool] .bool) ++ distinctPairs rest

/-- Normalize n-ary operations into the binary shapes the shallow translator accepts. -/
def normalizeTerm (t : Term) : Term :=
  match t with
  | .some t => .some (normalizeTerm t)
  | .quant q vs ts b => .quant q vs (ts.map (·.map normalizeTerm)) (normalizeTerm b)
  | .app op args ty =>
    let args := args.map normalizeTerm
    match op, args with
    | .core .and, [] => .bool true
    | .core .or, [] => .bool false
    | .core .and, [x] | .core .or, [x] => x
    | .core .distinct, _ => conjunction (distinctPairs args)
    | .core .eq, x :: y :: z :: rest =>
      conjunction (chain .eq (x :: y :: z :: rest))
    | .num .le, x :: y :: z :: rest =>
      conjunction (chain .le (x :: y :: z :: rest))
    | .num .lt, x :: y :: z :: rest =>
      conjunction (chain .lt (x :: y :: z :: rest))
    | .num .ge, x :: y :: z :: rest =>
      conjunction (chain .ge (x :: y :: z :: rest))
    | .num .gt, x :: y :: z :: rest =>
      conjunction (chain .gt (x :: y :: z :: rest))
    -- SMT-LIB `div` is left-associative; the translator takes binary applications only.
    | .num .div, x :: y :: z :: rest =>
      (z :: rest).foldl (fun acc t => .app .div [acc, t] ty) (.app .div [x, y] ty)
    | _, _ => .app op args ty
  | _ => t
termination_by sizeOf t
decreasing_by all_goals simp_wf; all_goals grind [→ List.sizeOf_lt_of_mem]
where
  chain (op : Op) (args : List Term) : List Term :=
    match args with
    | x :: y :: rest => .app op [x, y] .bool :: chain op (y :: rest)
    | _ => []

/-- Replace every definition body and axiom of `ctx` by `f` of it. The keys of the
definitions (their signatures) do not change, so the arrays are stored verbatim. -/
def mapContextTerms (f : Term → Term) (ctx : Core.SMT.Context) : Core.SMT.Context :=
  { ctx with
    ifs := .ofArrayUnchecked (ctx.ifs.toArray.map fun d => { d with body := f d.body })
    axms := .ofArrayUnchecked (ctx.axms.toArray.map f) }

/-- The largest query that preparation works on, counted in term nodes after normalization plus
binders: every quantified variable, declared symbol, definition, definition parameter, declaration
and sort alias counts as one node. The bound also bounds the binders of the proposition, because
Lean's runtime cannot represent a variable that crosses 2^20 − 1 = 1,048,575 or more binders (the
translator would panic). Each binder of the proposition is counted: a declared symbol, a definition
or a parameter directly, an assumption or axiom (a premise) by its term, and a function declared on
first use by the application that declares it. A declared sort of `n` arguments counts as `n + 2`
nodes: the translator binds the sort and its `Nonempty` hypothesis, whose type binds the `n`
arguments. A query with an array sort counts `arrayTheoryNodes` more, for the binders of the
array theory that the translator puts in front of it. Preparation adds no binder, and the
translator at most two that are not counted (`divByZero` and `modByZero`), so 1,000,000 keeps
the proposition well below that limit. -/
def maxPreparedNodes : Nat := 1000000

/-- What the binders of the array theory (`Translate.arrayTheoryBinders`) count for in the size
bound: one node for each binder they bind, theirs and those inside their types. -/
private def arrayTheoryNodes : Nat :=
  _root_.Translate.arrayTheoryBinders.foldl (fun n (_, t, _) => n + 1 + binders t) 0
where
  /-- The number of `∀` binders in `e`, in binder types and bodies. -/
  binders : Expr → Nat
    | .forallE _ t b _ => 1 + binders t + binders b
    | _ => 0

/-- Whether `p` holds of `ty` or of a sort it is built from, the sorts `collectSort` gives for `ty`
(`anySort_eq_collectSort` in `QueryProps.lean`). It stops at the first and collects none, so it
takes time linear in the size of `ty`. -/
private def anySort (p : TermType → Bool) (ty : TermType) : Bool :=
  p ty ||
  match ty with
  | .option ty => anySort p ty
  | .constr _ args => args.attach.any fun ty => anySort p ty.1
  | _ => false
termination_by sizeOf ty
decreasing_by all_goals simp_wf; all_goals first | omega | grind [→ List.sizeOf_lt_of_mem]

/-- Whether `ty` is an SMT array sort or is built from one. -/
private def isOrHasArraySort (ty : TermType) : Bool :=
  anySort (fun
    | .constr "Array" [_, _] => true
    | _ => false) ty

/-- Whether a sort that a subterm of `t` names (`nodeSorts`) is an SMT array or is built from one.
The subterms are those `foldTerm` visits, triggers included, so the sorts looked at are those
`collectTermSorts` collects; none is collected here. -/
private def termHasArraySort (t : Term) : Bool :=
  foldTerm (fun found t => found || (nodeSorts t).any isOrHasArraySort) false t

/-- Whether a sort of the query of `context`, `definitions` and `declarations` whose terms are
`terms`, as it is given before pruning, is an SMT array or is built from one: a sort in the
signature of a function (`signatureSorts`), the sort of a definition or of a declaration, the
definition of a sort alias, or a sort that a subterm names (`termHasArraySort`). Pruning keeps a
subset of these, so a query whose proposition binds the array theory has one. No part of a sort
is collected and nothing across the terms, and the terms after the first that has one are not
walked, so that it costs at most one walk of the query. -/
private def hasArraySort (context : Core.SMT.Context) (terms : List Term)
    (definitions : List Core.VarDefinition) (declarations : List Core.VarDeclaration) : Bool :=
  (signatureSorts context ++ definitions.map (·.ty) ++ declarations.map (·.ty) ++
      context.tySubst.map (·.2)).any isOrHasArraySort ||
    terms.any termHasArraySort

/-- The number of nodes `normalizeTerm t` has as a tree, counting each quantified variable as a
node, or `none` once the count passes `limit`. Normalization writes a middle operand of a chain
twice and an operand of `distinct` once for every other operand, so nesting them multiplies the
size, and the passes after normalization walk their input as a tree. The count is taken on `t`
itself and visits at most `limit` of its nodes; `visited` is the number visited so far. A
`distinct` whose pairs alone pass the limit is refused before its operands are visited. -/
partial def normalizedNodes (limit : Nat) (t : Term) (visited : Nat := 0) :
    Option (Nat × Nat) := do
  if visited ≥ limit then none
  let mut visited := visited + 1
  let mut size := 1
  match t with
  | .some t =>
    let (n, v) ← normalizedNodes limit t visited
    size := 1 + n
    visited := v
  | .quant _ vars triggers body =>
    size := size + vars.length
    if size > limit then none
    for t in body :: triggers.flatten do
      let (n, v) ← normalizedNodes limit t visited
      size := size + n
      visited := v
  | .app op args _ =>
    if let .core .distinct := op then
      -- Each operand stands in `n - 1` pairs and each pair adds a `not` and an `=`, whatever
      -- the operands are; a query this wide is refused without visiting them.
      let n := args.length
      if (n - 1) * n + 2 * (n * (n - 1) / 2) > limit then none
    let mut sizes : Array Nat := Array.mkEmpty args.length
    for t in args do
      let (n, v) ← normalizedNodes limit t visited
      sizes := sizes.push n
      visited := v
    let total := sizes.foldl (· + ·) 0
    let n := sizes.size
    -- The shapes `normalizeTerm` gives: `conjunction` of `k ≥ 1` conjuncts adds `k - 1` nodes,
    -- of none the node `true`.
    let conjoined (k : Nat) : Nat := if k == 0 then 1 else k - 1
    size := match op with
      | .core .and | .core .or => if n == 0 then 1 else if n == 1 then total else 1 + total
      | .core .distinct =>
        (n - 1) * total + 2 * (n * (n - 1) / 2) + conjoined (n * (n - 1) / 2)
      | .core .eq | .num .le | .num .lt | .num .ge | .num .gt =>
        if n > 2 then 2 * total - sizes[0]! - sizes[n - 1]! + (n - 1) + conjoined (n - 1)
        else 1 + total
      | .num .div => if n > 2 then total + (n - 1) else 1 + total
      | _ => 1 + total
  | _ => pure ()
  if size > limit then none
  return (size, visited)

/-- Refuse a query whose terms, normalized, have more than `maxPreparedNodes` nodes as trees,
together with its binders, the array theory's among them for a query with an array sort. Every
pass of preparation and the translator walk a term as a tree, so a term whose subterms are
shared in memory, or multiplied by normalization, would cost them its size written out. This
check comes before all of them and visits at most `maxPreparedNodes` nodes itself; it looks for
an array sort only when the query is within `arrayTheoryNodes` of the bound. -/
def withinPreparedNodes (context : Core.SMT.Context) (assumptions : List Term) (goal : Term)
    (definitions : List Core.VarDefinition) (declarations : List Core.VarDeclaration) :
    Except String Unit := do
  let tooLarge := s!"The query is too large to export: its normalized terms and its binders \
    have more than {maxPreparedNodes} nodes"
  -- Every declared symbol, definition, definition parameter, declaration and sort alias is a
  -- binder, and every declared sort of `n` arguments `n + 2`.
  let mut nodes := context.ufs.size + definitions.length + declarations.length +
    context.tySubst.length + context.sorts.toArray.foldl (fun n s => n + 2 + s.arity) 0 +
    context.ifs.toList.foldl (fun n f => n + 1 + f.args.length) 0
  if nodes > maxPreparedNodes then throw tooLarge
  let terms := goal :: assumptions ++ definitions.map (·.body) ++ context.axms.toList ++
    context.ifs.toList.map (·.body)
  for t in terms do
    match normalizedNodes (maxPreparedNodes - nodes) t with
    | some (size, _) => nodes := nodes + size
    | none => throw tooLarge
  if nodes + arrayTheoryNodes > maxPreparedNodes &&
      hasArraySort context terms definitions declarations then
    throw tooLarge

/-- The terms of a query: its goal, its assumptions, the axioms and the definition bodies. -/
def queryTerms (ctx : Core.SMT.Context) (assumptions : List Term) (goal : Term) : List Term :=
  goal :: assumptions ++ ctx.axms.toList ++ ctx.ifs.toList.map (·.body)

/-- `admissible` with the sorts the query reaches (`requiredSorts`) given as `required`, so that
`prepareTerms` collects them once for the check and the pruning. -/
private def admissibleWith (ctx : Core.SMT.Context) (assumptions : List Term) (goal : Term)
    (required : Array TermType) : Except String Unit := do
  let globals : Std.HashSet String :=
    (ctx.ufs.toList.map (·.id) ++ ctx.ifs.toList.map (·.id)).foldl
      (fun globals id => globals.insert (_root_.Strata.SMT.Symbol.escapeForSMT id)) {}
  for t in goal :: assumptions ++ ctx.axms.toList do
    checkBindings globals {} t
  for f in ctx.ifs.toArray do
    unless distinctNames f.args do
      throw s!"Duplicate SMT parameter in '{f.id}'"
    if let some v := f.args.find? (generatedShape ·.id) then
      throw s!"SMT parameter '{v.id}' of '{f.id}' has the shape of a name the solver's encoder \
        generates"
    checkBindings globals (({} : BoundVars).enter f.args) f.body
  -- The query's own lookup takes an alias's first definition, the translator its last.
  unless (ctx.tySubst.map (·.1)).nodupB do
    throw "Duplicate sort alias"
  -- Only the sorts the pruned query reaches matter: a datatype declared for another
  -- obligation is no reason to refuse this one. Aliases are resolved for the check.
  -- One resolution state for all the sorts, so that each alias is resolved once.
  let definitions := aliasDefinitions ctx
  let declared : Std.HashSet Strata.SMT.Sort := ctx.sorts.toArray.foldl (·.insert ·) {}
  let declaredNames : Std.HashSet String := ctx.sorts.toArray.foldl (·.insert ·.name) {}
  let declaredTwice : Std.HashSet String :=
    if declaredNames.size == ctx.sorts.size then {} else
    (ctx.sorts.toArray.foldl (fun (seen, twice) (s : Strata.SMT.Sort) =>
      if seen.contains s.name then (seen, twice.insert s.name) else (seen.insert s.name, twice))
      (({} : Std.HashSet String), ({} : Std.HashSet String))).2
  -- The datatypes the query reaches, checked before the sorts, so that a field's sort that is not
  -- translated is reported as such.
  let blocks := requiredBlocks ctx required
  checkDatatypes declared (Translate.datatypeBlocks ctx) blocks
  let datatypes : Std.HashMap String Nat :=
    blocks.flatten.foldl (fun m d => m.insert d.name d.params.length) {}
  let checkAll : ResolveM Unit := required.forM fun ty => do
    checkSupportedSort ctx declared declaredTwice datatypes (← resolveSortIn definitions ty)
  checkAll.run' ({}, {})
  -- A sort alias and a declared sort of one name: the solver is sent both, and a reached alias
  -- hides the sort from the check above and from the translator.
  unless ctx.tySubst.isEmpty do
    let aliasNames : Std.HashSet String := ctx.tySubst.foldl (·.insert ·.1) {}
    let aliases := reachedAliases ctx required
    if let some s := (reachedSorts ctx required aliases).find? (aliasNames.contains ·.name) then
      throw s!"declared sort '{s.name}': a sort alias of the query has that name"
    if let some name := aliases.keys.find? declaredNames.contains then
      throw s!"declared sort '{name}': a sort alias of the query has that name"

/-- The checks that refuse a query that is not translated: SMT binders that would
change what a symbol refers to, duplicate parameters, and unsupported sorts among those the query
reaches (`requiredSorts`). Nothing here changes the query. -/
def admissible (ctx : Core.SMT.Context) (assumptions : List Term) (goal : Term) :
    Except String Unit :=
  admissibleWith ctx assumptions goal
    (withFieldSorts ctx (requiredSorts ctx (queryTerms ctx assumptions goal)))

/-- The pure part of preparation: assemble, prune, filter, normalize.
`Strata.SMT.LeanExport.prepareTerms_sound` (in `QueryCorrect`) shows, in Strata's typed SMT
semantics, that when the result entails its goal, so does the assembled query
`completeContext context definitions declarations` with the original assumptions and goal; one
direction only, and only when the assembled query is well formed (`SMTQuery.WF`), which nothing
checks at run time. The module comment of `Strata.Languages.SMT.Lean.QueryCorrect` lists the
fragment that `SMTQuery.WF` admits. -/
def prepareTerms (context : Core.SMT.Context) (assumptions : List Term) (goal : Term)
    (definitions : List Core.VarDefinition) (declarations : List Core.VarDeclaration) :
    Except String PreparedTerms := do
  let ctx ← completeContext context definitions declarations
  let ctx ← retainFunctions ctx (goal :: assumptions)
  -- The sorts the pruned query reaches, collected once for the check and the pruning.
  let roots := queryTerms ctx assumptions goal
  let required := withFieldSorts ctx (requiredSorts ctx roots)
  admissibleWith ctx assumptions goal required
  -- The translator is given only the declared sorts and the sort aliases the pruned query
  -- reaches.
  let aliases := reachedAliases ctx required
  let ctx := mapContextTerms normalizeTerm { ctx with
    sorts := .ofArrayUnchecked (reachedSorts ctx required aliases)
    tySubst := aliases }
  return { context := ctx, assumptions := assumptions.map normalizeTerm,
           goal := normalizeTerm goal }

/-- The solver's encoder declares a function the first time a term applies it, also when the
context does not list it (the abstracted functions of termination lemmas, for example). Add
those declarations, in the order the terms apply them, so that the assembled query is the one
the solver received. A name the context, a definition or a declaration already gives is left
alone. -/
def declareApplied (ctx : Core.SMT.Context) (roots : List Term)
    (definitions : List Core.VarDefinition) (declarations : List Core.VarDeclaration) :
    Core.SMT.Context :=
  let known : Std.HashSet String :=
    (ctx.ufs.toArray.map (·.id) ++ ctx.ifs.toArray.map (·.id)).foldl (·.insert ·) {}
  let known := definitions.foldl (fun known d => known.insert d.name) known
  let known := declarations.foldl (fun known d => known.insert d.name) known
  let terms := roots ++ definitions.map (·.body) ++ ctx.axms.toList ++
    ctx.ifs.toArray.toList.map (·.body)
  let (_, applied) := terms.foldl (fun state t =>
    foldTerm (fun (known, applied) t => match t with
      | .app (.uf f) _ _ =>
        if known.contains f.id then (known, applied) else (known.insert f.id, applied.push f)
      | _ => (known, applied)) state t) (known, (#[] : Array UF))
  applied.foldl (fun ctx f => ctx.addUF f) ctx

/-- Prepare a closed validity proposition over the supported sorts: the size check
(`withinPreparedNodes`), the functions declared on first use, the pure preparation, then the
shallow translation (`translateQuery`), with arrays read for every implementation of the laws
of `ArraysEx` (`Translate.arrayTheoryBinders`).
Needs no Lean environment. -/
def prepareClosed (context : Core.SMT.Context)
    (assumptions : List Term) (goal : Term)
    (definitions : List Core.VarDefinition)
    (declarations : List Core.VarDeclaration) : Except MessageData PreparedQuery := do
  match withinPreparedNodes context assumptions goal definitions declarations with
  | .ok () => pure ()
  | .error message => throw m!"{message}"
  let context := declareApplied context (goal :: assumptions) definitions declarations
  let p ← match prepareTerms context assumptions goal definitions declarations with
    | .ok p => pure p
    | .error message => throw m!"{message}"
  let datatypes := Translate.reachedDatatypes p.context p.assumptions p.goal
  -- A file whose witness Lean could not check in reasonable time and memory is not written.
  let uses := Translate.datatypeUses datatypes p.context p.assumptions p.goal
  let counts := witnessCounts datatypes uses p.context.sorts.toList.length
  let tooLarge (what : String) (n max : Nat) : MessageData :=
    m!"the witness that the datatypes of the query have a model would be too large for Lean to \
      check: {n} {what}, more than {max}"
  unless counts.pairs ≤ maxWitnessCounts.pairs do
    throw (tooLarge "pairs of constructors" counts.pairs maxWitnessCounts.pairs)
  unless counts.pairFields ≤ maxWitnessCounts.pairFields do
    throw (tooLarge "fields under the pairs of constructors" counts.pairFields
      maxWitnessCounts.pairFields)
  unless counts.objects ≤ maxWitnessCounts.objects do
    throw (tooLarge "datatypes, their instances, constructors, testers and selectors"
      counts.objects maxWitnessCounts.objects)
  unless counts.blockFields ≤ maxWitnessCounts.blockFields do
    throw (tooLarge "fields of constructors (each counted for every datatype of its mutual block)"
      counts.blockFields maxWitnessCounts.blockFields)
  unless counts.parameters ≤ maxWitnessCounts.parameters do
    throw (tooLarge "declared sorts and type parameters of a datatype" counts.parameters
      maxWitnessCounts.parameters)
  -- A query with datatypes is translated only when the typed semantics type-checks it: as the
  -- solver was sent it (the query that `prepareTerms_sound` asks to be well formed; normalizing
  -- can turn a term outside the semantics into one inside it), and as it is translated. It is a
  -- query with datatypes when it reaches one as it was sent: a trigger may be the only term that
  -- does, or a term that normalizing drops.
  unless context.seenDatatypes.isEmpty do
    let typed := do
      let sent ← completeContext context definitions declarations
      let pruned ← retainFunctions sent (goal :: assumptions)
      let reached :=
        requiredBlocks pruned (requiredSorts pruned (queryTerms pruned assumptions goal))
      unless datatypes.isEmpty && reached.isEmpty do
        checkTyped sent assumptions goal
        checkTyped p.context p.assumptions p.goal
    match typed with
    | .ok () => pure ()
    | .error message => throw m!"{message}"
  let (validity, witness) ←
    _root_.translateQueryWithWitness p.context p.assumptions p.goal (arrays := true)
  let closed (e : Expr) : Bool := !(e.hasFVar || e.hasMVar || e.hasLooseBVars)
  unless closed validity && witness.all closed do
    throw m!"Prepared query is not closed"
  return { p with validity, witness, datatypes, uses }

end Strata.SMT.LeanExport
