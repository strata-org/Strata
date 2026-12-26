/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.DDMTransform.Translate
public import Strata.Languages.Core.ProgramType
public import Strata.Transform.CoreTypeCheckBody

/-! # Migrating the declaration order of a program's text

`Core.migrateDeclOrderText` applies the migration of `Core.Program.blockForwardCalls`
(`--migrate-decl-order`) to the text of a Core program and returns the migrated text, which
`strata migrateDeclOrder` prints. The DDM parser discards comments, so the text is not
reprinted from the program: it is spliced from slices of the original text, cut at the source
ranges of the parsed commands, so that the comments and the layout of the program are kept.

Core's concrete syntax gives a program function no axioms of its own, so the first step of the
migration, which moves such axioms into program axioms after their function blocks
(`Core.Program.liftFuncAxioms`), leaves a parsed program unchanged.

For each span of `Core.Program.forwardCallSpans` that is not already one procedure block, the
text of the span is rewritten as:

* the declarations of the span other than procedures, in their order;
* then its procedures with a name, in the order of `SplitBlocks.splitProcRun`: callees first,
  each strongly connected component of two or more procedures as one `rec procedure` block, the
  others as procedure commands. A block has `rec ` before its first member and the `;` of its
  last only (`command_recprocdefs` writes a member like a procedure command without its `;`); a
  procedure outside any block ends with `;`. A procedure block of the span keeps its `rec` and
  its `;` only where its members still start and end a block;
* then its top-level block commands, in their order.

**Comments.** A comment between two declarations belongs to the declaration that follows it:
the text between the end of one declaration and the start of the next, from its first character
other than whitespace, moves with the next. So a comment written above a declaration stays above
it, and a comment after a declaration on its line moves with the declaration on the next line.
The whitespace before it separates the two places and stays where it is, replaced by a newline
if it has none while the text between the two declarations has a line break or a line comment:
the moved declarations fill the places of the span's declarations in their new order. A comment
inside a declaration is part of its text. The text before the first command (the
`program Core;` header and the comments before the first declaration) and the text after the
last command never move.

The rewrite reads the program that both routes of `--migrate-decl-order` migrate, the
translation of the parsed text before its type check or, with the heap API, before its heap
elaboration (`Core.translateSourceWithWarnings`); it fails, rather than guess, if the order it
produces differs from the one of `Program.blockForwardCalls` on that program. A program that
the migration leaves unchanged comes back byte-identical (`migrateDeclOrderText_unchanged`, in
`Strata.Transform.MigrateDeclOrderTextProps`).

A top-level block command `{ … };` is translated to a procedure without a name, which no
procedure calls: the migration places the procedures without a name of a span after the
others, in their order, outside any block, as commands. `migrateDeclOrderFile`, which
`strata migrateDeclOrder` runs, also parses its output again and checks that it declares the
migrated program's declarations in their order (`declShape`), so that a wrong splice is an
error rather than broken text.

The rewrite is a tool and is not trusted: its output is checked again when it is verified. -/

public section

namespace Core
namespace MigrateDeclOrderText

open StrataDDM (SourceRange Operation Arg)


/-- The source of one declaration of a translated program: the position of its command among
    the program's commands, its source range and, for a member of a `rec procedure` block, its
    position in the block and the number of members. -/
structure DeclSource where
  cmd : Nat
  range : SourceRange
  member : Option (Nat × Nat) := none

/-- The sources of the declarations that `Strata.translateProgram` makes of the commands of
    `p`, in order: one per command, and one per member of a `rec procedure` block. The
    declarations of `type` declarations in procedure bodies, which the translation places at
    the start of the program, have none. -/
def declSources (p : StrataDDM.Program) : Array DeclSource := Id.run do
  let mut out := #[]
  for h : c in [0:p.commands.size] do
    let op := p.commands[c]
    if op.name == q`Core.command_recprocdefs then
      if let some (StrataDDM.ArgF.seq _ _ ms) := op.args[1]? then
        for h : j in [0:ms.size] do
          out := out.push { cmd := c, range := ms[j].ann, member := some (j, ms.size) }
        continue
    out := out.push { cmd := c, range := op.ann }
  return out

/-- `s` without the last `;` before its trailing whitespace, if it ends so. -/
def dropClosingSemi (s : String) : String :=
  let (ws, rest) := s.toList.reverse.span Char.isWhitespace
  match rest with
  | ';' :: more => String.ofList (more.reverse ++ ws.reverse)
  | _ => s

end MigrateDeclOrderText

open MigrateDeclOrderText in
/-- The text of the program `p`, parsed from `ictx`, migrated by `Program.blockForwardCalls`,
    and the warnings of the migration; see the module documentation. `heapApi` translates `p`
    as the heap-API route does. An error if `p` does not translate, if a procedure block with
    annotations before `rec` (which apply to every member) lies in a span that the migration
    rewrites, which may split the block or move its members into other blocks, or if the text
    does not match the translated program. -/
@[expose] def migrateDeclOrderText (p : StrataDDM.Program) (ictx : Lean.Parser.InputContext)
    (heapApi : Bool := false) :
    Except String (String × List Strata.Message) := do
  let (program, errors) := Strata.TransM.run ictx (Strata.translateProgram p) (heapApi := heapApi)
  unless errors.isEmpty do throw s!"the program does not translate to Core: {errors}"
  let (migrated, warnings) := program.blockForwardCalls
  if migrated = program then return (ictx.inputString, warnings)
  let text := ictx.inputString
  let slice (a b : String.Pos.Raw) : String := String.Pos.Raw.extract text a b
  let decls := program.decls.toArray
  let srcs := declSources p
  let cmds := p.commands
  if decls.size < srcs.size then throw "the program has fewer declarations than commands"
  -- `hoisted`: the declarations of body `type` declarations at the start of the program.
  let hoisted := decls.size - srcs.size
  let cmdStart (c : Nat) : String.Pos.Raw := (cmds[c]?.map (·.ann.start)).getD text.rawEndPos
  let cmdStop (c : Nat) : String.Pos.Raw := (cmds[c]?.map (·.ann.stop)).getD text.rawEndPos
  -- Of declaration `k` (a source index): the text between it and the declaration before it,
  -- without the `rec` of its block; the same text with that `rec`; and its own text, with the
  -- closing `;` of its block if it is a block's last member.
  let piece (k : Nat) : Except String (String × String × String) := do
    let some d := srcs[k]? | throw "a declaration has no source"
    let prevStop := if d.cmd == 0 then cmdStart 0 else cmdStop (d.cmd - 1)
    match d.member with
    | none =>
      let gap := slice prevStop d.range.start
      return (gap, gap, slice d.range.start d.range.stop)
    | some (j, n) =>
      let some op := cmds[d.cmd]? | throw "a block member has no command"
      if let some (StrataDDM.ArgF.option _ (some _)) := op.args[0]? then
        throw s!"the procedure block at byte {op.ann.start.byteIdx} has annotations before \
          `rec`, which apply to every member, and lies in a span that the migration rewrites: \
          move them onto its members first"
      let (gap, withRec) ←
        if j == 0 then do
          let head := (slice op.ann.start d.range.start).toList
          unless head.take 3 == ['r', 'e', 'c'] do
            throw s!"the procedure block at byte {op.ann.start.byteIdx} does not start with `rec`"
          pure (slice prevStop op.ann.start ++
            String.ofList ((head.drop 3).dropWhile Char.isWhitespace),
            slice prevStop d.range.start)
        else
          let some prev := srcs[k - 1]? | throw "a block member has no predecessor"
          let gap := slice prev.range.stop d.range.start
          pure (gap, gap)
      let tail := if j + 1 == n then slice d.range.stop op.ann.stop else ""
      return (gap, withRec, slice d.range.start d.range.stop ++ tail)
  -- A gap's leading whitespace, which separates two declarations and stays in its place, and
  -- the rest, which the declaration after it owns.
  let splitGap (g : String) : String × String :=
    let (ws, rest) := g.toList.span Char.isWhitespace
    (String.ofList ws, String.ofList rest)
  -- The separator that stays in the place of a gap: its leading whitespace, or a line break if
  -- that has none while the gap has a line break or a line comment, so that a declaration
  -- moved into the place does not land on the line of the declaration before it. The line
  -- break is `\r\n` when the gap has one, so CRLF line endings are kept.
  let separator (g : String) : String :=
    let ws := (splitGap g).1
    if !ws.contains '\n' && (g.contains '\n' || (g.splitOn "//").length > 1) then
      if (g.splitOn "\r\n").length > 1 then "\r\n" else "\n"
    else ws
  let isBlock := Program.spanIsProcBlock decls
  let mut out := ""
  let mut order : Array Decl := decls.extract 0 hoisted
  let mut nextDecl := hoisted
  -- `copied`: the end of the text copied so far.
  let mut copied : String.Pos.Raw := 0
  for (s, e) in Program.forwardCallSpans program.decls do
    if isBlock s e || s < hoisted then continue
    let some ds := srcs[s - hoisted]? | throw "a span has no source"
    let some de := srcs[e - hoisted]? | throw "a span has no source"
    unless (ds.member.all (·.1 == 0)) && (de.member.all fun (j, n) => j + 1 == n) do
      throw "a span cuts a procedure block"
    let regionStart := if ds.cmd == 0 then cmdStart 0 else cmdStop (ds.cmd - 1)
    out := out ++ slice copied regionStart
    order := order ++ decls.extract nextDecl s
    let idx := (List.range (e + 1 - s)).map (· + s)
    let others := idx.filter fun i => !(decls[i]?.map (·.isProc)).getD false
    let isProcNamed (named : Bool) (i : Nat) : Bool :=
      (decls[i]?.map fun d => d.isProc && d.name.name.isEmpty != named).getD false
    let procs := idx.filter (isProcNamed true)
    let nameless := idx.filter (isProcNamed false)
    -- The procedures in the order the migration gives them, each with its block tag, `none`
    -- for a procedure outside any block: the named ones split (`SplitBlocks.splitProcRun`),
    -- then those without a name (top-level block commands), unsplit and outside any block.
    let run := Program.namedRun (procs.filterMap (decls[·]?))
    let rest := nameless.filterMap (decls[·]?)
    let split := SplitBlocks.splitProcRun run ++ rest
    let pos := SplitBlocks.positions (run.map (·.name.name))
    let placedNamed : List (Nat × Option String) ←
      if SplitBlocks.splitProcRun run = run then pure (procs.zip (run.map (·.procBlockTag?)))
      else (SplitBlocks.splitProcRun run).mapM fun d => do
        let some i := (pos.get? d.name.name).bind (procs[·]?)
          | throw "a split procedure has no position"
        pure (i, d.procBlockTag?)
    let placed := placedNamed ++ nameless.zip (rest.map (·.procBlockTag?))
    -- The declarations of the span in their new order, each with the text it owns, fill
    -- the places of the declarations of the span in the text, each after its separator.
    let mut moved : Array String := #[]
    for i in others do
      let (gap, _, body) ← piece (i - hoisted)
      moved := moved.push ((splitGap gap).2 ++ body)
    for h : q in [0:placed.length] do
      let (i, t) := placed[q]
      let (gap, withRec, body) ← piece (i - hoisted)
      -- A procedure ends with `;` when it is outside any block or its block's last member.
      let starts := t.isSome && (q == 0 || (placed[q - 1]?.map (·.2)) != some t)
      let ends := t.isNone || (placed[q + 1]?.map (·.2)) != some t
      let body := if !ends then dropClosingSemi body
        else if dropClosingSemi body != body then body else body ++ ";"
      -- `rec ` goes right before the first member of a block, after the text it owns; a member
      -- that was the first of a block keeps its own `rec`, which is dropped where it no longer
      -- starts one.
      let owned := if !starts then (splitGap gap).2
        else if withRec != gap then (splitGap withRec).2 else (splitGap gap).2 ++ "rec "
      moved := moved.push (owned ++ body)
    for h : t in [0:idx.length] do
      let (_, withRec, _) ← piece (idx[t] - hoisted)
      out := out ++ separator withRec ++ moved[t]?.getD ""
    order := order ++ (others.filterMap (decls[·]?)).toArray ++ split.toArray
    nextDecl := e + 1
    copied := cmdStop de.cmd
  out := out ++ slice copied text.rawEndPos
  order := order ++ decls.extract nextDecl decls.size
  unless order.toList = migrated.decls do
    throw "internal error: the rewritten order differs from the migration's"
  return (out, warnings)

/-- The name, kind and procedure block tag of each declaration of `ds`: what the order of a
    program's text determines. -/
def declShape (ds : List Decl) : List (String × DeclKind × Option String) :=
  ds.map fun d => (d.name.name, d.kind, d.procBlockTag?)

/-- `migrateDeclOrderText` on the text `text` of the file `fileName`, from which `p` was
    parsed by `parse`, and the warnings of the migration, each rendered by
    `migrationWarningLine`. The text is taken without normalizing its line endings, as the
    parser reads it, so that both the slices of the output and the positions of the warnings
    index `text` as read.

    The output is checked before it is returned: unless it is `text` itself, it must parse with
    `parse` and translate to declarations of the names, kinds and block tags (`declShape`) of
    the program `Program.blockForwardCalls` migrates `p` to, else the result is an error. -/
def migrateDeclOrderFile (parse : String → IO StrataDDM.Program) (p : StrataDDM.Program)
    (text fileName : String) (heapApi : Bool := false) :
    IO (Except String (String × List String)) := do
  let raw := Lean.Parser.mkInputContext text fileName (normalizeLineEndings := false)
  let (out, warnings) ← match migrateDeclOrderText p raw heapApi with
    | .ok r => pure r
    | .error e => return .error e
  let lines := warnings.map (migrationWarningLine raw.fileMap)
  if out == text then return .ok (out, lines)
  let expected :=
    (Strata.TransM.run raw (Strata.translateProgram p) (heapApi := heapApi)).1.blockForwardCalls.1
  let p' ← try parse out catch e =>
    return .error s!"internal error: the migrated text does not parse: {e}"
  let raw' := Lean.Parser.mkInputContext out fileName (normalizeLineEndings := false)
  let (q, errors) := Strata.TransM.run raw' (Strata.translateProgram p') (heapApi := heapApi)
  unless errors.isEmpty && declShape q.decls == declShape expected.decls do
    return .error "internal error: the migrated text does not declare the migrated program's \
      declarations in its order"
  return .ok (out, lines)

end Core
