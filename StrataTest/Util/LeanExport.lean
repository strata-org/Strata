/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.LeanExport
public import Lean.Meta.Check
public import Lean.Elab.SyntheticMVars
public import Lean.Parser.Extension
public import Strata.Util.Process
public import Lean.Elab.Command
import all Strata.Languages.SMT.DenoteTyped

/-! # Shared helpers of the Lean export tests -/

public section

namespace Core.LeanExport.Tests

open Lean Strata.SMT.LeanExport in
/-- `prepareClosed`, with Lean's own check that the result is a well-typed proposition. The
check needs a Lean environment, which these tests have and the export does not. -/
def prepare (context : Core.SMT.Context)
    (assumptions : List Strata.SMT.Term) (goal : Strata.SMT.Term)
    (definitions : List Core.VarDefinition)
    (declarations : List Core.VarDeclaration) : MetaM PreparedQuery := do
  let query ← ofExcept (prepareClosed context assumptions goal definitions declarations)
  Meta.check query.validity
  unless ← Meta.isProp query.validity do throwError "Prepared query is not a proposition"
  return query

open Lean in
/-- `e` with the name of every binder erased; the kind of each binder stays. -/
private partial def eraseBinderNames (e : Expr) : Expr :=
  e.replace fun
    | .forallE _ t b kind =>
      some (.forallE .anonymous (eraseBinderNames t) (eraseBinderNames b) kind)
    | .lam _ t b kind => some (.lam .anonymous (eraseBinderNames t) (eraseBinderNames b) kind)
    | .letE _ t v b nondep =>
      some (.letE .anonymous (eraseBinderNames t) (eraseBinderNames v) (eraseBinderNames b) nondep)
    | _ => none

open Lean in
/-- Whether `a` and `b` are the same expression up to the names of binders. `==` on expressions
ignores the kinds of binders as well; here the kind of every binder counts, so that an instance
binder is not taken for an explicit one. -/
def sameUpToBinderNames (a b : Expr) : Bool :=
  (eraseBinderNames a).equal (eraseBinderNames b)

def has (text pattern : String) : Bool := (text.splitOn pattern).length > 1

/-- The proposition text of an exported file: from the line after `def vcProp` to the first
blank line. -/
def propositionOf (text : String) : Except String String :=
  match text.splitOn "def vcProp : Prop :=\n" with
  | [_, rest] => match rest.splitOn "\n\n" with
    | proposition :: _ :: _ => pure proposition
    | _ => throw "no blank line ends the proposition of the exported file"
  | _ => throw "the exported file does not define `vcProp` exactly once"

open Lean in
/-- Unfold the `let` bindings in an expression. The printer binds a subterm that occurs
several times by a `let`; the translator's own definitions are `have` bindings and stay. -/
partial def unshare (e : Expr) : Expr :=
  e.replace fun
    | .letE _ _ value body false => some (unshare (body.instantiate1 (unshare value)))
    | _ => none

open Lean in
/-- The proposition that the text `proposition` elaborates to, in the environment of the caller
and with the namespaces it opens. -/
def elabProposition (proposition : String) : Elab.TermElabM Expr := do
  let stx ← ofExcept (Parser.runParserCategory (← getEnv) `term proposition)
  withOptions (·.set `maxRecDepth (100000 : Nat)) do
    let e ← Elab.Term.withoutErrToSorry <| Elab.Term.elabTerm stx (some (mkSort Level.zero))
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e

/-- The number of occurrences of `pattern` in `text`. -/
def occurrences (text pattern : String) : Nat := (text.splitOn pattern).length - 1

/-- The declared sort `name` of `arity` arguments. -/
def declaredSort (name : String) (arity : Nat := 0) : Strata.SMT.Sort := { name, arity }

/-- A constant `name` of sort `ty`. -/
def constant (name : String) (ty : Strata.SMT.TermType) : Strata.SMT.UF :=
  { id := name, args := [], out := ty }

/-- The term that applies `uf` to no arguments: a constant. -/
def call (uf : Strata.SMT.UF) : Strata.SMT.Term := .app (.uf uf) [] uf.out

/-- `a = b`. -/
def equality (a b : Strata.SMT.Term) : Strata.SMT.Term := .app .eq [a, b] .bool

/-- The instance binder of the array theory (`Translate.arrayTheoryBinders`) as an exported file
writes it, with its binder kinds: the instance binder, its two type arguments and the two instance
binders that guard it. -/
def arrayInstanceText : String :=
  "\n∀ [«inst» : (∀ («α» : (Sort 1)),\n∀ («β» : (Sort 1)),\n\
    ∀ [«h» : (@Nonempty.{1} «α»)],\n∀ [«h_1» : (@Nonempty.{1} «β»)],\n\
    (@Nonempty.{1} («Arr» «α» «β»)))],\n"

/-- The names of the declared sorts of `arity` arguments that the exported text `text` binds, each
followed at once by its instance binder, whatever the names. For one argument the two binders are
written `∀ («S» : ((Sort 1) →\n(Sort 1))),\n` and
`∀ [«inst» : (∀ («α» : (Sort 1)),\n(@Nonempty.{1} («S» «α»)))],\n`, for none
`∀ («S» : (Sort 1)),\n` and `∀ [«inst» : (@Nonempty.{1} «S»)],\n`, with the same name `S` in the
sort's binder and in the instance's type. The instance binder may have any name that starts with
`inst`, and the arguments of its type any names. -/
def boundSorts (text : String) (arity : Nat) : List String :=
  -- `s` without its prefix `pre`, when it has it.
  let after (s pre : String) : Option String := (s.dropPrefix? pre).map (·.toString)
  -- The name that `s` starts with, up to the `»` that closes it.
  let nameAt (s : String) : String := (s.splitOn "»").headD ""
  let sortType := if arity == 0 then "(Sort 1)" else
    s!"({" →\n".intercalate (List.replicate (arity + 1) "(Sort 1)")})"
  let pieces := text.splitOn "∀ («"
  pieces.zipIdx.filterMap fun (piece, i) => do
    let name := nameAt piece
    let header := s!"{name}» : {sortType}),\n∀ [«inst"
    -- A piece ends at the next `∀ («`, which the type of an instance binds its arguments with:
    -- the text from the binder on is taken for a binder of the sort's form only.
    guard (i > 0 && piece.startsWith header)
    let tail ← after ("∀ («".intercalate (pieces.drop i)) header
    -- The type of the instance binder, after its name.
    let mut rest ← match tail.splitOn "» : " with
      | _ :: type :: more => some ("» : ".intercalate (type :: more))
      | _ => none
    let mut arguments := #[]
    for k in List.range arity do
      let opening := if k == 0 then "(∀ («" else "∀ («"
      let argument := nameAt ((after rest opening).getD "")
      rest ← after rest s!"{opening}{argument}» : (Sort 1)),\n"
      arguments := arguments.push s!"«{argument}»"
    let applied := if arity == 0 then s!"«{name}»)]" else
      s!"(«{name}» {" ".intercalate arguments.toList})))]"
    let _ ← after rest s!"(@Nonempty.\{1} {applied},\n"
    return name

/-- A configuration that writes to `directory`, and the events it reports, in order. -/
def recording (directory : System.FilePath) (scope : Scope := .undecided) :
    IO (ExportConfig × IO.Ref (Array Event)) := do
  let events ← IO.mkRef (#[] : Array Event)
  return ({ directory, scope, observe := fun event => events.modify (·.push event) }, events)

/-- The `.lean` files of a directory, by name; none when the directory does not exist. Any
other entry is an error, the log of the command-line flags aside: the export leaves nothing
beside its files, no staged file either. -/
def leanFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  unless ← dir.pathExists do return #[]
  let entries := (← dir.readDir).filter (·.fileName != "export.log")
  if let some stray := entries.find? (!·.fileName.endsWith ".lean") then
    throw <| IO.userError s!"{dir} holds `{stray.fileName}`, which is no exported file"
  return (entries.map (·.path)).qsort (·.toString < ·.toString)

/-- The label part of an exported file's name: the name without the hash of the proposition.
Compared with the labels exported, it tells that each check has one file and no other. -/
def stem (file : System.FilePath) : String :=
  ((file.fileName.getD "").dropEnd "_0123456789abcdef.lean".length).toString

/-- Unsets the module search paths and the sysroot that `lake` sets for the processes it
starts, so that a process given this environment finds no module of this build. -/
def noLeanEnvironment : Array (String × Option String) :=
  #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none), ("LEAN_SYSROOT", none)]

/-- `IO.Process.output` with a deadline (`Strata.outputWithin`): when the process has not ended
after `seconds`, its process group is stopped and this is an error. -/
def outputWithin (args : IO.Process.SpawnArgs) (seconds : Nat := 600) :
    IO IO.Process.Output := do
  let (output, stopped) ← Strata.outputWithin args (seconds * 1000)
  if stopped then
    throw <| IO.userError s!"{args.cmd} has not ended after {seconds} s; it was stopped"
  return output

/-- Run Lean on an exported file, in the file's directory and without the search paths of
this build: the file imports nothing, compiles, and Lean reports the open proof and nothing
else. -/
def compilesAlone (file : System.FilePath) : IO Unit := do
  if ((← IO.FS.readFile file).splitOn "\n").any (·.startsWith "import") then
    throw <| IO.userError s!"{file} has an import"
  let name := file.fileName.getD ""
  let output ← outputWithin {
    cmd := ((← Lean.findSysroot) / "bin" / "lean").toString, args := #[name], cwd := file.parent,
    env := noLeanEnvironment }
  -- A message starts with the file and the position, then its severity.
  let messages := ((output.stdout ++ output.stderr).splitOn "\n").filter (!·.isEmpty)
  unless output.exitCode == 0 && messages.length == 1 && messages.all (fun message =>
      message.startsWith s!"{name}:" &&
      message.endsWith ": warning: declaration uses `sorry`") do
    throw <| IO.userError s!"{file} does not compile on its own with the open proof as the \
      only message: {messages.take 20}"

/-- Export one undecided check, labelled `one`, and return the text of the single file written;
with `alone`, also require that the file compiles alone (`compilesAlone`). -/
def exportOne (goal : Strata.SMT.Term) (definitions : List Core.VarDefinition := [])
    (ctx : Core.SMT.Context := {}) (assumptions : List Strata.SMT.Term := [])
    (alone : Bool := false) : IO String :=
  IO.FS.withTempDir fun dir => do
    let (config, events) ← recording dir
    config.exportValidity .unknown ctx assumptions goal definitions [] "one"
    let files ← leanFiles dir
    unless files.map stem == #["one"] do
      let diagnostics := (← events.get).map fun e => s!"{e.stage}: {e.diagnostic}"
      throw <| IO.userError s!"expected one exported file, got {files.size}; {diagnostics}"
    if alone then compilesAlone files[0]!
    IO.FS.readFile files[0]!

/-- Strata's function arrays meet the guarded hypothesis of the array theory's binders
(`Translate.arrayTheoryBinders`), that an array type has an element when its index and value types
have one: an `SmtArray` exists whenever the value type has an element `b`, the constant array
`SmtArray.const b`. (`SmtArrayTheory.Arr α β` is `SmtArray α β` by definition.) -/
private theorem smtArrayTheory_nonempty : ∀ (α β : Type) [Nonempty α] [Nonempty β],
    Nonempty (SmtArray α β) :=
  fun _ _ _ hβ => hβ.elim fun b => ⟨SmtArray.const b⟩

open Lean in
/-- The arguments that instantiate the array theory's binders (`Translate.arrayTheoryBinders`) at
Strata's function arrays: the fields `Arr`, `select`, `store`, `select_store_self`,
`select_store_of_ne` and `ext` of `SmtArrayTheory`, and `smtArrayTheory_nonempty`. -/
def smtArrayFields : Array Expr :=
  #[``Strata.SMT.DenoteTyped.ArrayTheory.Arr, ``Strata.SMT.DenoteTyped.ArrayTheory.select,
    ``Strata.SMT.DenoteTyped.ArrayTheory.store,
    ``Strata.SMT.DenoteTyped.ArrayTheory.select_store_self,
    ``Strata.SMT.DenoteTyped.ArrayTheory.select_store_of_ne,
    ``Strata.SMT.DenoteTyped.ArrayTheory.ext].map
    (fun field => .app (.const field []) (.const ``Strata.SMT.DenoteTyped.SmtArrayTheory [])) ++
  #[.const ``Core.LeanExport.Tests.smtArrayTheory_nonempty []]

open Lean in
/-- Have the kernel check `value : type` as the theorem `name`. -/
def kernelChecks (name : Name) (type value : Expr) : MetaM Unit :=
  addDecl (.thmDecl { name, levelParams := [], type, value })

open Lean Strata.SMT.LeanExport in
/-- The bridge of an array query: the kernel checks, as the theorem `bridge_<name>`, that the
proposition `proposition` (the query's, or the one read back from its file), instantiated at
Strata's function arrays (`SmtArrayTheory`), implies the translation of the prepared query at
`SmtArray` (`translateQuery` with its option `arrays` off). The check is definitional: the
instantiated binders unfold to `SmtArray`'s operations. The calling file must see the body of
`SmtArrayTheory` (`import all Strata.Languages.SMT.DenoteTyped`). -/
def checkBridge (name : String) (query : PreparedQuery) (proposition : Expr := query.validity) :
    MetaM Unit := do
  let atSmtArray ← ofExcept (_root_.translateQuery query.context query.assumptions query.goal)
  kernelChecks (.mkSimple s!"bridge_{name}") (mkForall `h .default proposition atSmtArray)
    (mkLambda `h .default proposition (mkAppN (.bvar 0) smtArrayFields))

/-- A tester: whether `x` is a value of the constructor `c`. -/
def tester (c : String) (x : Strata.SMT.Term) : Strata.SMT.Term :=
  .app (.datatype_op .tester c) [x] .bool

/-- A selector `s` (`D..field`) applied to `x`, of sort `ty`. -/
def selector (s : String) (x : Strata.SMT.Term) (ty : Strata.SMT.TermType) : Strata.SMT.Term :=
  .app (.datatype_op .selector s) [x] ty

/-- The constructor `c` applied to `args`, of the datatype sort `ty`. -/
def construct (c : String) (args : List Strata.SMT.Term) (ty : Strata.SMT.TermType) :
    Strata.SMT.Term :=
  .app (.datatype_op .constructor c) args ty

/-- A context in which the datatypes of the mutual blocks `blocks` are known and used, as the
encoder leaves them (`SMT.Context.withTypeFactory`, `seenDatatypes`), with the declared sorts
`sorts` and the functions `ufs`. -/
def datatypeContext (blocks : Array (List (Lambda.LDatatype Unit)))
    (ufs : Array Strata.SMT.UF := #[]) (sorts : Array Strata.SMT.Sort := #[]) :
    Core.SMT.Context :=
  { sorts := .ofArray sorts, ufs := .ofArray ufs, datatypes := .ofFactory blocks
    seenDatatypes := blocks.foldl (fun s b => b.foldl (·.insert ·.name) s) {} }

/-- The text of the definition `datatypeLaws` of an exported file, from `def datatypeLaws` to the
first blank line. -/
def lawsOf (text : String) : Except String String :=
  match text.splitOn "\ndef datatypeLaws " with
  | [_, rest] => match rest.splitOn "\n\n" with
    | laws :: _ :: _ => pure ("def datatypeLaws " ++ laws)
    | _ => throw "no blank line ends the definition of the datatypes' laws"
  | _ => throw "the exported file does not define `datatypeLaws` exactly once"

/-- The statement of the witness `datatypes_have_a_model` of an exported datatype file. -/
def witnessStatementOf (text : String) : Except String String :=
  match text.splitOn "\ntheorem datatypes_have_a_model :\n" with
  | [_, rest] => match rest.splitOn " := by\n" with
    | statement :: _ :: _ => pure statement
    | _ => throw "no proof follows the statement of the witness"
  | _ => throw "the exported file does not state `datatypes_have_a_model` exactly once"

open Lean in
/-- The number of `Nonempty` conjuncts that the witness `e` states after the laws: of
`∀ …, ∃ x₁ … xₙ, laws ∧ Nonempty T₁ ∧ … ∧ Nonempty Tₖ`, `k`. -/
partial def witnessNonempty : Expr → Nat
  | .forallE _ _ body _ => witnessNonempty body
  | .letE _ _ _ body _ => witnessNonempty body
  | .mdata _ e => witnessNonempty e
  | .app (.app (.const ``Exists _) _) (.lam _ _ body _) => witnessNonempty body
  | e => conjuncts e
where
  /-- The `Nonempty` conjuncts of a conjunction. -/
  conjuncts : Expr → Nat
    | .app (.app (.const ``And _) a) b => conjuncts a + conjuncts b
    | .app (.const ``Nonempty _) _ => 1
    | _ => 0

open Lean Elab Command in
/-- Elaborate the command `text` in the environment of the caller. -/
def elabCommandText (text : String) : CommandElabM Unit := do
  let stx ← ofExcept (Parser.runParserCategory (← getEnv) `command text)
  withScope (fun scope => { scope with opts := scope.opts.set `maxRecDepth (100000 : Nat) }) do
    elabCommand stx
  if (← get).messages.hasErrors then
    throwError "the command does not elaborate: {text.take 2000}"

open Lean Elab Command in
/-- Declare, from the text of an exported datatype file, its laws as `datatypeLaws_<name>`, its
proposition as `vcProp_<name>` and the statement of its witness as `witness_<name>`
(`linter.unusedVariables` off, as the file has it), so that tests can state theorems about the
file's proposition and read the statements back. -/
def declareExported (text name : String) : CommandElabM Unit := do
  let rename (s : String) : String :=
    (s.replace "datatypeLaws" s!"datatypeLaws_{name}").replace "def vcProp " s!"def vcProp_{name} "
  elabCommandText ("set_option linter.unusedVariables false in\n" ++
    rename (← ofExcept (lawsOf text)))
  elabCommandText ("set_option linter.unusedVariables false in\n" ++
    rename s!"def vcProp : Prop :=\n{← ofExcept (propositionOf text)}")
  elabCommandText ("set_option linter.unusedVariables false in\n" ++
    rename s!"def witness_{name} : Prop :=\n{← ofExcept (witnessStatementOf text)}")

open Lean in
/-- `e` without its metadata. -/
partial def stripMData (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ b => some (stripMData b)
    | _ => none

end Core.LeanExport.Tests
