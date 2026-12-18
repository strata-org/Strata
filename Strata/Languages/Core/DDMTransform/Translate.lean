/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Env
public import Strata.Languages.Core.SeparationSpec
public import Strata.Languages.Core.DDMTransform.Bindings
import Strata.Languages.Core.HeapSignatures
public import Strata.Languages.Core.DDMTransform.FracLit
open StrataDDM


---------------------------------------------------------------------
namespace Strata

/- Translating concrete syntax into abstract syntax -/

open Lambda Imperative Lean.Parser
open Std (ToFormat Format format)

public section

/-- Location of expressions this file builds itself. -/
abbrev translateLoc : ExprSourceLoc := ExprSourceLoc.synthesized "translate"

---------------------------------------------------------------------

/- Translation Monad -/

structure TransState where
  inputCtx : InputContext
  errors : Array String
  globalContext : GlobalContext := {}
  /-- The program-level declarations of the `type` declarations in the body of the
      declaration being translated (`hoistTypeDecls`), which `translateCoreDecls` places at the
      start of the program. -/
  hoistedTypeDecls : List Core.Decl := []
  /-- The names of the program-level types: those the program's commands declare, and the
      hoisted ones so far. -/
  declaredTypeNames : List String := []
  heapApi : Bool := false

@[expose]
def TransM := StateM TransState
  deriving Monad

@[expose]
def TransM.run (ictx : InputContext) (m : TransM α) (gctx : GlobalContext := {})
    (heapApi : Bool := false) : (α × Array String) :=
  let (v, s) := StateT.run m { inputCtx := ictx, errors := #[], globalContext := gctx, heapApi }
  (v, s.errors)

def TransM.error [Inhabited α] (msg : String) : TransM α := do
  fun s => ((), { s with errors := s.errors.push msg })
  return panic msg

/-- Record a translation error without panicking, then continue with `fallback`.
    Use for malformed user input (as opposed to internal invariant violations,
    which use `TransM.error`). -/
def TransM.recordError (msg : String) (fallback : α) : TransM α := do
  fun s => ((), { s with errors := s.errors.push msg })
  return fallback

---------------------------------------------------------------------

/- Metadata -/

def SourceRange.toMetaData (ictx : InputContext) (sr : SourceRange) : Imperative.MetaData Core.Expression :=
  Imperative.MetaData.ofSourceRange (.file ictx.fileName) sr

def getOpMetaData (op : Operation) : TransM (Imperative.MetaData Core.Expression) :=
  return SourceRange.toMetaData (← StateT.get).inputCtx op.ann

def getArgMetaData (arg : Arg) : TransM (Imperative.MetaData Core.Expression) :=
  return SourceRange.toMetaData (← StateT.get).inputCtx arg.ann

---------------------------------------------------------------------

def checkOp (op : Operation) (name : QualifiedIdent) (argc : Nat) :
  TransM (Option α) := do
  if op.name != name then
    TransM.error s!"Op name mismatch! \n\
                   Name: {repr name}\n\
                   Op: {repr op}"
  if op.args.size != argc then
    TransM.error s!"Op args size mismatch! \n\
                    Argc: {argc}\n\
                    Op arg size: {op.args.size}\n\
                    Op: {repr op}"
  return none

def checkOpArg (arg : Arg) (name : QualifiedIdent) (argc : Nat) : TransM (Array Arg) := do
  let .op op := arg
    | return .ofFn fun (_ : Fin argc) => default
  if op.name != name then
    panic! s!"Expected {name} when given {op.name}"
  if op.args.size != argc then
    panic! s!"Expected {name} to have {argc} arguments but {op.args.size} given"
  assert! op.name == name
  assert! op.args.size == argc
  pure op.args

---------------------------------------------------------------------

def translateCommaSep [Inhabited α] (f : Arg → TransM α) (arg : Arg) :
  TransM (Array α) := do
  let .seq _ .comma args := arg
    | TransM.error s!"Expected commaSepList: {repr arg}"
  args.mapM f

def translateOption [Inhabited α] (f : Option Arg → TransM α) (arg : Arg) :
  TransM α := do
  let .option _ maybe_arg := arg
    | TransM.error s!"Expected Option: {repr arg}"
  f maybe_arg

---------------------------------------------------------------------

def translateIdent (Identifier : Type) [Coe String Identifier] [Inhabited Identifier]
  (arg : Arg) : TransM Identifier := do
  let .ident _ name := arg
    | TransM.error s!"Expected ident: {repr arg}"
  pure name

/-- Translate an optional `Core.label` argument, returning the user-supplied
    label name if one was written, or `none` otherwise. The label `[check]`, whose name is a
    keyword, is `Core.labelCheckWord` and names `check`. -/
def translateOptionLabel? (arg : Arg) : TransM (Option String) := do
  translateOption (fun maybe_arg => do
                    match maybe_arg with
                    | none => return none
                    | some (.op lop) =>
                      if lop.name == q`Core.labelCheckWord then return some "check"
                      let args ← checkOpArg (.op lop) q`Core.label 1
                      return some (← translateIdent String args[0]!)
                    | some lop => let args ← checkOpArg lop q`Core.label 1
                                  return some (← translateIdent String args[0]!))
                  arg

/-- Translate a `Core.LabelName` argument (a block, goto or exit label) to the label's name.
    The name `check`, a keyword, is `Core.labelNameCheck`. -/
def translateLabelName (arg : Arg) : TransM String := do
  let .op op := arg
    | TransM.error s!"Expected a label name: {repr arg}"
  match op.name with
  | q`Core.labelNameCheck => return "check"
  | q`Core.labelNameIdent =>
    let args ← checkOpArg (.op op) q`Core.labelNameIdent 1
    translateIdent String args[0]!
  | _ => TransM.error s!"translateLabelName: unexpected op {repr op.name}"

def translateOptionLabel (default : String) (arg : Arg) : TransM String := do
  return (← translateOptionLabel? arg).getD default

def translateNat (arg : Arg) : TransM Nat := do
  let .num _ n := arg
    | TransM.error s!"translateNat expects num lit"
  return n

def translateBitVec (width : Nat) (arg : Arg) : TransM Nat := do
  let .num _ n := arg
    | TransM.error s!"translateBitVec expects num lit"
  return (n % (2 ^ width))

def translateStr (arg : Arg) : TransM String := do
  let .strlit _ s := arg
    | TransM.error s!"translateStr expects string lit"
  return s

/-- The string constant of a Core string literal: an `Init.UStr` literal, unprefixed for an SMT-LIB
    string (whose elements the parser has already checked to be below `0x30000`) and prefixed with
    `cp`, `u16`, `u8` or `u32` for the strings of the other carriers. An `Init.Str` argument, the
    form of Ion files written before `Init.UStr`, is read as the SMT-LIB string of its code
    points. An element outside its carrier, which only an Ion file can give, is an error. -/
def translateStrLit (arg : Arg) : TransM LConst := do
  let outside := "string literal has a code point outside SMT-LIB's string alphabet (0x0-0x2FFFF)"
  let ofList (c : Strata.Str.Carrier) (elems : Array Nat) : TransM LConst :=
    match Strata.Str.StrOf.ofList? c elems.toList with
    | some s => return .strConst c s
    | none =>
      if c = .smt then TransM.recordError outside (.strConst .smt Strata.SmtStr.empty)
      else TransM.recordError s!"string literal has an element outside its carrier \
        ({Lambda.strTyName c})" (.strConst c (Strata.Str.StrOf.empty c))
  match arg with
  | .ustrlit _ .smt elems => ofList .smt elems
  | .ustrlit _ .cp elems => ofList .codePoints elems
  | .ustrlit _ .u16 elems => ofList .units elems
  | .ustrlit _ .u8 elems => ofList .bytes elems
  | .ustrlit _ .u32 elems => ofList .units32 elems
  | .strlit _ s =>
    match Strata.SmtStr.ofString? s with
    | some v => return .strConst .smt v
    | none => TransM.recordError outside (.strConst .smt Strata.SmtStr.empty)
  | _ =>
    haveI : Inhabited LConst := ⟨.strConst .smt Strata.SmtStr.empty⟩
    TransM.error s!"translateStrLit expects a string literal"

def translateReal (arg : Arg) : TransM Decimal := do
  let .decimal _ d := arg
    | TransM.error s!"translateReal expects decimal lit"
  return d

---------------------------------------------------------------------

/- MetadataAnn Translation -/

/-- Translate a MetadataAnnKey to a string (bare or dialect-prefixed). -/
def translateMetadataAnnKey (arg : Arg) : TransM String := do
  let .op op := arg
    | TransM.error s!"translateMetadataAnnKey expected op {repr arg}"
  match op.name, op.args with
  | q`Core.mdAnnKeyBare, #[nameArg] =>
    translateIdent String nameArg
  | q`Core.mdAnnKeyPrefixed, #[dialectArg, nameArg] =>
    let dialect ← translateIdent String dialectArg
    let name ← translateIdent String nameArg
    return s!"{dialect}.{name}"
  | _, _ => TransM.error s!"translateMetadataAnnKey: unexpected {repr op.name}"

/-- Parse the flat-string form of a `Provenance` back into structured data.

Provenance values are the only `MetaDataElem.Value` variant that carries
structured data (Uri + byte range, or synthesized origin) serialized as a flat
string in the grammar. Without re-parsing, they'd be stored as `.msg` and break
`getProvenance`/`getFileRange`/`getRelatedFileRanges`.

Two string forms are accepted, matching how `Provenance` is formatted:
- Synthesized origin: `<synthesized:BODY>`, where `BODY` is parsed by
  `SynthesizedOrigin.ofFormatString` (e.g. `<synthesized:smt-encode>`).
- Source location: `PATH:START-STOP`, where `START`/`STOP` are byte offsets
  (`Nat`) and `PATH` is the file path. The path may itself contain colons
  (e.g. a URI), so we split off only the final `:`-segment as the range and
  rejoin the rest as the path (e.g. `s3://bucket/foo.st:100-200`).

Returns `none` if the string matches neither form (the caller then falls back
to storing the raw string as `.msg`). -/
private def parseProvenanceString (s : String) : Option Strata.Provenance :=
  if s.startsWith "<synthesized:" && s.endsWith ">" then
    let inner := ((s.drop "<synthesized:".length).dropEnd 1).toString
    match Strata.SynthesizedOrigin.ofFormatString inner with
    | some origin => some (.synthesized origin)
    | none => none
  else
    let parts := s.splitOn ":"
    if parts.length < 2 then none
    else
      let rangeStr := parts.getLast!
      let path := String.intercalate ":" (parts.dropLast)
      match rangeStr.splitOn "-" with
      | [startStr, stopStr] =>
        match startStr.toNat?, stopStr.toNat? with
        | some start, some stop =>
          let sr : StrataDDM.SourceRange := { start := ⟨start⟩, stop := ⟨stop⟩ }
          some (.loc (.file path) sr)
        | _, _ => none
      | _ => none

/-- Translate a MetadataAnnEntry to a MetaDataElem.

    Expression values (`@[key = (e)]`) are translated with `translateE` when it is
    given, and otherwise reported as an error: translating an expression needs the
    bindings in scope at the annotation. -/
def translateMetadataAnnEntry
    (arg : Arg) (translateE : Option (Arg → TransM Core.Expression.Expr) := none) :
    TransM (Imperative.MetaDataElem Core.Expression) := do
  let .op op := arg
    | TransM.error s!"translateMetadataAnnEntry expected op {repr arg}"
  -- The marks only Lean code sets (`Core.reservedMetaDataKeys`) are not annotations: one is
  -- reported as an error, and the translation carries no mark (the default element).
  let reserved (key : String) : TransM Bool :=
    if Core.reservedMetaDataKeys.contains key then
      TransM.recordError s!"annotation `{key}` is reserved: only Strata sets it" true
    else pure false
  match op.name, op.args with
  | q`Core.mdAnnFlag, #[keyArg] =>
    let key ← translateMetadataAnnKey keyArg
    if ← reserved key then return default
    return { fld := .label key, value := .switch true }
  | q`Core.mdAnnKV, #[keyArg, valArg] =>
    let key ← translateMetadataAnnKey keyArg
    if ← reserved key then return default
    let .op valOp := valArg
      | TransM.error s!"translateMetadataAnnEntry: expected op for value {repr valArg}"
    match valOp.name, valOp.args with
    | q`Core.mdAnnValStr, #[strArg] =>
      let s ← translateStr strArg
      let fld : Imperative.MetaDataElem.Field Core.Expression := .label key
      if fld == Imperative.MetaData.provenanceField ||
         fld == Imperative.MetaData.relatedFileRange ||
         fld == (.label Imperative.MetaData.invariantProvenanceLabel) then
        match parseProvenanceString s with
        | some prov => return { fld, value := .provenance prov }
        | none => return { fld, value := .msg s }
      else
        return { fld := .label key, value := .msg s }
    | q`Core.mdAnnValExpr, #[eArg] =>
      match translateE with
      | some f => return { fld := .label key, value := .expr (← f eArg) }
      | none =>
        let pos := (← StateT.get).inputCtx.fileMap.toPosition valArg.ann.start
        TransM.recordError
          s!"{pos.line}:{pos.column}: annotation `{key}`: an expression value \
             (`@[{key} = (e)]`) is supported only on a CFG block"
          { fld := .label key, value := .switch true }
    | _, _ => TransM.error s!"translateMetadataAnnEntry: unexpected value {repr valOp.name}"
  | _, _ => TransM.error s!"translateMetadataAnnEntry: unexpected {repr op.name}"

/-- Translate an Option MetadataAnn argument into MetaData.
    Returns empty metadata if the annotation is absent. Expression values are
    translated with `translateE` (see `translateMetadataAnnEntry`). -/
def translateOptMetadataAnn
    (arg : Arg) (translateE : Option (Arg → TransM Core.Expression.Expr) := none) :
    TransM (Imperative.MetaData Core.Expression) := do
  let .option _ ann := arg
    | TransM.error s!"translateOptMetadataAnn unexpected {repr arg}"
  match ann with
  | none => return Imperative.MetaData.empty
  | some annArg =>
    let .op annOp := annArg
      | TransM.error s!"translateOptMetadataAnn expected op {repr annArg}"
    let _ ← checkOpArg annArg q`Core.mdAnn 1
    let entries ← translateCommaSep (translateMetadataAnnEntry · translateE) annOp.args[0]!
    return entries

/-- Merge explicit annotation metadata (`annMd`) into source-position metadata
    (`md`).

    `getOpMetaData` derives a `provenance` element from the op's DDM source
    position. There is only ever one `provenance`, so an explicit
    `@[provenance = …]` replaces that derived one instead of being appended
    and ignored. Other keys stay additive. A future metadata validator can
    reject bad input like duplicate `provenance`; for now the last one wins. -/
def mergeAnnMetaData (md annMd : Imperative.MetaData Core.Expression) :
    Imperative.MetaData Core.Expression :=
  let provField : Imperative.MetaDataElem.Field Core.Expression :=
    Imperative.MetaData.provenanceField
  annMd.foldl (init := md) fun acc elem =>
    if elem.fld == provField then
      (acc.eraseElem provField).push elem
    else acc.push elem

/-- Merge explicit annotation metadata into source-position metadata from an op.
    Combines `getOpMetaData` (source positions) with `translateOptMetadataAnn`
    (user-supplied annotations). -/
def getMetaDataWithAnn (op : Operation) (annotsArg : Arg) :
    TransM (Imperative.MetaData Core.Expression) := do
  let annMd ← translateOptMetadataAnn annotsArg
  let md ← getOpMetaData op
  return mergeAnnMetaData md annMd

---------------------------------------------------------------------

inductive GenKind where
  | var_def | axiom_def | assume_def | assert_def | cover_def
  deriving DecidableEq

/--
Counters for assigning default names for various definitions.
-/
structure GenNum where
  var_def : Nat
  axiom_def : Nat
  assume_def : Nat
  assert_def : Nat
  cover_def : Nat
  deriving Repr

/-- A scoped frame of the translator. :) -/
structure TransBindings where
  boundTypeVars : Array TyIdentifier := #[]
  boundVars : Array (Core.CoreExpr) := #[]
  freeVars  : Array Core.Decl := #[]
  gen : GenNum := (GenNum.mk 0 0 0 0 0)

/-- The variable in scope that the name `x` refers to, the innermost one of that name, as the
    term a plain reference to it is translated to. -/
def TransBindings.var? (bindings : TransBindings) (x : Core.CoreIdent) :
    Option Core.CoreExpr :=
  bindings.boundVars.findRev? fun | .read _ y _ => y == x | _ => false

def getGenCount (gen_kind : GenKind) (g : GenNum) : Nat :=
  match gen_kind with
  | .var_def => g.var_def
  | .axiom_def => g.axiom_def
  | .assume_def => g.assume_def
  | .assert_def => g.assert_def
  | .cover_def => g.cover_def

def incrNum (gen_kind : GenKind) (b : TransBindings) : TransBindings :=
  let gen := b.gen
  let new_gen :=
    match gen_kind with
    | .var_def => { gen with var_def := gen.var_def + 1 }
    | .axiom_def => { gen with axiom_def := gen.axiom_def + 1 }
    | .assume_def => { gen with assume_def := gen.assume_def + 1 }
    | .assert_def => { gen with assert_def := gen.assert_def + 1 }
    | .cover_def => { gen with cover_def := gen.cover_def + 1 }
  { b with gen := new_gen }

/-- Choose the Core local-variable name used for a lowered internal function.

DDM resolves the source name positionally through `boundVars`, so the stored
binding may use a different Core identifier. Keep the source name when it is
available for readable output; on shadowing, mint a reserved-prefix name that
is fresh among variables already in lexical scope. -/
private partial def localFunctionBindingName
    (bindings : TransBindings) (sourceName : Core.CoreIdent) : Core.CoreIdent :=
  let used (name : Core.CoreIdent) := bindings.boundVars.any fun
    | .read _ boundName _ => boundName == name
    | _ => false
  if !used sourceName then sourceName
  else
    let rec findFresh (n : Nat) : Core.CoreIdent :=
      let candidate : Core.CoreIdent := ⟨s!"$__localfn_{sourceName.name}_{n}", ()⟩
      if used candidate then findFresh (n + 1) else candidate
    findFresh 0

/-- Generate a default label and increment the counter for the given kind. -/
def nextLabel (namePrefix : String) (kind : GenKind) (labelArg : Arg)
    (bindings : TransBindings) : TransM (String × TransBindings) := do
  let default_name := s!"{namePrefix}_{getGenCount kind bindings.gen}"
  let bindings := incrNum kind bindings
  let l ← translateOptionLabel default_name labelArg
  return (l, bindings)

instance : ToFormat TransBindings where
  format b := f!"BoundTypeVars: {b.boundTypeVars}\
                {Format.line}\
                BoundVars: {b.boundVars}\
                {Format.line}\
                FreeVars: {b.freeVars}\
                {Format.line}\
                Gen: {repr b.gen}"

instance : Inhabited (List Core.Statement × TransBindings) where
  default := ([], {})

instance : Inhabited Core.Decl where
  default := .type (.con { name := "badguy", params := [] }) .empty

instance : Inhabited (Core.Procedure.CheckAttr) where
  default := .Default

instance : Inhabited (Core.Decl × TransBindings) where
  default := (.type (.con { name := "badguy", params := [] }) .empty, {})

instance : Inhabited (Core.Decls × TransBindings) where
  default := ([], {})

instance : Inhabited (List Core.CoreIdent × TransBindings) where
  default := ([], {})

instance : Inhabited (List TyIdentifier × TransBindings) where
  default := ([], {})

---------------------------------------------------------------------

def translateTypeBinding (bindings : TransBindings) (op : Arg) :
  TransM (TyIdentifier × TransBindings) := do
  -- (FIXME) Account for metadata.
  let bargs ← checkOpArg op q`Core.mkBinding 2
  let id ← translateIdent TyIdentifier bargs[0]!
  -- (TODO) It looks like other elements of `bargs` are irrelevant here?
  -- Perhaps we should not using `Bindings` for type declarations.
  let bindings := { bindings with boundTypeVars := bindings.boundTypeVars ++ [id]}
  return (id, bindings)

def translateTypeBindings (bindings : TransBindings) (ops : Array Arg) :
  TransM ((Array TyIdentifier) × TransBindings) := do
  let (ans, bindings) ← go bindings ops.toList
  return (ans.toArray, bindings)
  where go bindings ops : TransM ((List TyIdentifier) × TransBindings) := do
  match ops with
  | [] => return ([], bindings)
  | op :: orest =>
    let (id, bindings) ← translateTypeBinding bindings op
    let (rid, bindings) ← go bindings orest
    return (id :: rid, bindings)

mutual
partial def translateLMonoTy (bindings : TransBindings) (arg : Arg) :
  TransM LMonoTy := do
  let .type tp := arg
    | TransM.error s!"translateLMonoTy expected type {repr arg}"
  match tp with
  -- Bitvectors are `bv W`, where the width marker `W1 … W128` fixes the width.
  | .ident _ q`Core.bv #[.ident _ q`Core.W1 #[]] => pure <| .bitvec 1
  | .ident _ q`Core.bv #[.ident _ q`Core.W8 #[]] => pure <| .bitvec 8
  | .ident _ q`Core.bv #[.ident _ q`Core.W16 #[]] => pure <| .bitvec 16
  | .ident _ q`Core.bv #[.ident _ q`Core.W32 #[]] => pure <| .bitvec 32
  | .ident _ q`Core.bv #[.ident _ q`Core.W64 #[]] => pure <| .bitvec 64
  | .ident _ q`Core.bv #[.ident _ q`Core.W128 #[]] => pure <| .bitvec 128
  -- A width marker is only meaningful as the argument to `bv`; a bare marker
  -- (or `bv` applied to anything else) is malformed user input, so record the
  -- error and continue with a fallback type rather than panicking.
  | .ident _ q`Core.W1 _ | .ident _ q`Core.W8 _ | .ident _ q`Core.W16 _
  | .ident _ q`Core.W32 _ | .ident _ q`Core.W64 _ | .ident _ q`Core.W128 _ =>
      TransM.recordError s!"bitvector width marker used outside `bv`: {repr tp}" (.bitvec 8)
  | .ident _ q`Core.bv argst =>
      TransM.recordError s!"`bv` expects a width marker `W1 … W128`, got {repr argst}" (.bitvec 8)
  -- `smtString` is SMT-LIB's string type, which Core calls `string`.
  | .ident _ q`Core.smtString #[] => pure .string
  | .ident _ i argst =>
      let argst' ← translateLMonoTys bindings (argst.map ArgF.type)
      pure <| (.tcons i.name argst'.toList)
  | .fvar _ i argst =>
    assert! i < bindings.freeVars.size
    let decl := bindings.freeVars[i]!
    let ty_core ← match decl with
                  | .type (.con tcons) _md =>
                    -- Type Declaration
                    let ty := tcons.toType
                    -- While the "unsafe" below looks scary, we should be alright as far as
                    -- Core is concerned. See `Core.TypeConstructor`, where there is no
                    -- facility for providing the type arguments.
                    pure ty.toMonoTypeUnsafe
                  | .type (.syn syn) _md =>
                    let ty := syn.toLHSLMonoTy
                    pure ty
                  | .type (.data block) _md =>
                    -- Datatype Declaration (possibly mutual)
                    -- Look up the type name from the GlobalContext using the fvar index
                    let gctx := (← StateT.get).globalContext
                    let ldatatype : LDatatype Unit := match gctx.nameOf? i, block with
                      | some name, _ =>
                        match block.find? (fun (d : LDatatype Unit) => d.name == name) with
                        | some d => d
                        | none => panic! s!"Error: datatype {name} not found in block"
                      | none, d :: _ => d
                      | none, [] => panic! "Empty datatype block"
                    let args := ldatatype.typeArgs.map LMonoTy.ftvar
                    pure (.tcons ldatatype.name args)
                  | _ =>
                    TransM.error
                      s!"translateLMonoTy not yet implemented for this declaration: \
                         {format decl}\n\
                         ty: {repr tp} bindings: {format bindings}"
    match argst with
    | #[] => return ty_core
    | _ =>
      let argst' ← translateLMonoTys bindings (argst.map ArgF.type)
      match ty_core with
      -- (TODO) Is ignoring the args of `.tcons` safe here?
      | .tcons name _ => return (.tcons name argst'.toList)
      | _ => TransM.error s!"translateLMonoTy not yet implemented {repr tp}"
  | .bvar _ i =>
    assert! i < bindings.boundTypeVars.size
    let var := bindings.boundTypeVars[bindings.boundTypeVars.size - (i+1)]!
    return (.ftvar var)
  | .tvar _ name =>
    return (.ftvar name)
  | .arrow _ arg res =>
    let arg' ← translateLMonoTy bindings (.type arg)
    let res' ← translateLMonoTy bindings (.type res)
    return (.arrow arg' res')

partial def translateLMonoTys (bindings : TransBindings) (args : Array Arg) :
  TransM (Array LMonoTy) :=
  args.mapM (fun a => translateLMonoTy bindings a)
end

def translateTypeVar (op : Arg) : TransM TyIdentifier := do
  let args ← checkOpArg op q`Core.type_var 1
  translateIdent TyIdentifier args[0]!

def translateTypeArgs (op : Arg) : TransM (Array TyIdentifier) := do
  translateOption (fun x => do match x with
                  | none => return Array.empty
                  | some a =>
                    let args ← checkOpArg a q`Core.type_args 1
                    translateCommaSep translateTypeVar args[0]!)
                  op

def translateTypeSynonym (bindings : TransBindings) (op : Operation) :
  TransM (Core.Decl × TransBindings) := do
  let _ ← @checkOp (Core.Decl × TransBindings) op q`Core.command_typesynonym 5
  let annotsArg := op.args[0]!
  let name ← translateIdent TyIdentifier op.args[1]!
  let (targs, bindings) ←
    translateOption
      (fun maybearg =>
            do match maybearg with
            | none => pure ([], bindings)
            | some arg =>
              let bargs ← checkOpArg arg q`Core.mkBindings 1
              match bargs[0]! with
              | .seq _ .comma args =>
                let (arr, bindings) ← translateTypeBindings bindings args
                return (arr.toList, bindings)
              | _ => TransM.error
                      s!"translateTypeSynonym expects a comma separated list: {repr bargs[0]!}")
                    op.args[2]!
  let typedef ← translateLMonoTy bindings op.args[4]!
  let md ← getMetaDataWithAnn op annotsArg
  let decl := Core.Decl.type (.syn { name := name, typeArgs := targs, type := typedef }) md
  return (decl, { bindings with freeVars := bindings.freeVars.push decl })


def translateTypeDecl (bindings : TransBindings) (op : Operation) :
  TransM (Core.Decl × TransBindings) := do
  let _ ← @checkOp (Core.Decl × TransBindings) op q`Core.command_typedecl 3
  let annotsArg := op.args[0]!
  let name ← translateIdent TyIdentifier op.args[1]!
  let params ←
    translateOption
      (fun maybearg =>
            do match maybearg with
            | none => pure []
            | some arg =>
              let bargs ← checkOpArg arg q`Core.mkBindings 1
              match bargs[0]! with
              | .seq _ .comma args => do
                args.toList.mapM fun argOp => do
                  let bindArgs ← checkOpArg argOp q`Core.mkBinding 2
                  translateIdent String bindArgs[0]!
              | _ => TransM.error
                      s!"translateTypeDecl expects a comma separated list: {repr bargs[0]!}")
                    op.args[2]!
  let md ← getMetaDataWithAnn op annotsArg
  let decl := Core.Decl.type (.con { name := name, params := params }) md
  return (decl, { bindings with freeVars := bindings.freeVars.push decl })

---------------------------------------------------------------------

def translateBindMk (bindings : TransBindings) (arg : Arg) :
   TransM (Core.CoreIdent × List TyIdentifier × LMonoTy) := do
  let .op op := arg
    | TransM.error s!"translateBindMk expected op {repr arg}"
  match op.name, op.args with
  | q`Core.bind_mk, #[ida, targsa, tpa] =>
    let id ← translateIdent Core.CoreIdent ida
    let args ← translateTypeArgs targsa
    let tp ← translateLMonoTy bindings tpa
    return (id, args.toList, tp)
  | _, _ =>
    TransM.error s!"translateBindMk unimplemented for {repr arg}"

def translateMonoBindMk (bindings : TransBindings) (arg : Arg) :
   TransM (Core.CoreIdent × LMonoTy) := do
  let .op op := arg
    | TransM.error s!"translateMonoBindMk expected op {repr arg}"
  match op.name, op.args with
  | q`Core.mono_bind_mk, #[ida, tpa] =>
    let id ← translateIdent Core.CoreIdent ida
    let tp ← translateLMonoTy bindings tpa
    return (id, tp)
  | _, _ =>
    TransM.error s!"translateMonoBindMk unimplemented for {repr arg}"

partial def translateDeclList (bindings : TransBindings) (arg : Arg) :
  TransM (ListMap Core.Expression.Ident LTy) := do
  let .op op := arg
    | TransM.error s!"translateDeclList expects an op {repr arg}"
  match op.name with
  | q`Core.declAtom =>
    let args ← checkOpArg arg q`Core.declAtom 1
    let (id, targs, mty) ← translateBindMk bindings args[0]!
    let lty := .forAll targs mty
    pure [(id, lty)]
  | q`Core.declPush =>
    let args ← checkOpArg arg q`Core.declPush 2
    let fst ← translateDeclList bindings args[0]!
    let (id, targs, mty) ← translateBindMk bindings args[1]!
    let lty : LTy := .forAll targs mty
    pure (fst ++ ListMap.ofList [(id, lty)])
  | _ => TransM.error s!"translateDeclList unimplemented for {repr op}"

partial def translateMonoDeclList (bindings : TransBindings) (arg : Arg) :
  TransM (ListMap Core.Expression.Ident LMonoTy) := do
  let .op op := arg
    | TransM.error s!"translateMonoDeclList expects an op {repr arg}"
  match op.name with
  | q`Core.monoDeclAtom =>
    let args ← checkOpArg arg q`Core.monoDeclAtom 1
    let (id, mty) ← translateMonoBindMk bindings args[0]!
    pure [(id, mty)]
  | q`Core.monoDeclPush =>
    let args ← checkOpArg arg q`Core.monoDeclPush 2
    let fst ← translateMonoDeclList bindings args[0]!
    let (id, mty) ← translateMonoBindMk bindings args[1]!
    pure (fst ++ ListMap.ofList [(id, mty)])
  | q`Core.mkBindings =>
    let args ← checkOpArg arg q`Core.mkBindings 1
    let .seq _ _ bindingSeq := args[0]!
      | TransM.error s!"mkBindings expects seq {repr args[0]!}"
    let bindings ← bindingSeq.mapM (fun bindingArg => do
      let .op bindingOp := bindingArg
        | TransM.error s!"Expected binding op {repr bindingArg}"
      if bindingOp.name == q`Core.mkBinding then
        let bindingArgs ← checkOpArg bindingArg q`Core.mkBinding 2
        let id ← translateIdent Core.CoreIdent bindingArgs[0]!
        let mty ← translateLMonoTy bindings bindingArgs[1]!
        pure (id, mty)
      else
        TransM.error s!"Expected mkBinding, got {bindingOp.name}")
    pure bindings.toList
  | _ => TransM.error s!"translateMonoDeclList unimplemented for {repr op}"

def translateOptionMonoDeclList (bindings : TransBindings) (arg : Arg) :
  TransM (ListMap Core.Expression.Ident LMonoTy) :=
  translateOption
    (fun maybedecls => do match maybedecls with
        | none => return []
        | some decls => translateMonoDeclList bindings decls)
    arg
---------------------------------------------------------------------

partial def dealiasTypeExpr (p : Program) (te : TypeExpr) : TypeExpr :=
  match te with
  | (.fvar _ idx #[]) =>
    match p.globalContext.kindOf! idx with
    | .expr te => dealiasTypeExpr p te
    | .type [] (.some te) => dealiasTypeExpr p te
    | _ => te
  | _ => te

/-- Hash map from each Core builtin function's qualified identifier to its
    Core operator expression; consumed by `translateFn`. Adding a
    new builtin is a one-line entry. The mapping depends only on the
    identifier, not on the expected type. -/
private def translateFnTable : Std.HashMap QualifiedIdent Core.Expression.Expr := .ofList [
  (q`Core.equiv, Core.boolEquivOp),
  (q`Core.implies, Core.boolImpliesOp),
  (q`Core.and, Core.boolAndOp),
  (q`Core.or, Core.boolOrOp),
  (q`Core.not, Core.boolNotOp),

  -- int
  (q`Core.int_neg, Core.intNegOp),
  (q`Core.int_add, Core.intAddOp),
  (q`Core.int_sub, Core.intSubOp),
  (q`Core.int_mul, Core.intMulOp),
  (q`Core.int_div, Core.intDivOp),
  (q`Core.int_mod, Core.intModOp),
  (q`Core.int_safeDiv, Core.intSafeDivOp),
  (q`Core.int_safeMod, Core.intSafeModOp),
  (q`Core.int_divT, Core.intDivTOp),
  (q`Core.int_modT, Core.intModTOp),
  (q`Core.int_safeDivT, Core.intSafeDivTOp),
  (q`Core.int_safeModT, Core.intSafeModTOp),
  (q`Core.int_le, Core.intLeOp),
  (q`Core.int_lt, Core.intLtOp),
  (q`Core.int_ge, Core.intGeOp),
  (q`Core.int_gt, Core.intGtOp),
  -- real
  (q`Core.real_neg, Core.realNegOp),
  (q`Core.real_add, Core.realAddOp),
  (q`Core.real_sub, Core.realSubOp),
  (q`Core.real_mul, Core.realMulOp),
  (q`Core.real_div, Core.realDivOp),
  (q`Core.real_le, Core.realLeOp),
  (q`Core.real_lt, Core.realLtOp),
  (q`Core.real_ge, Core.realGeOp),
  (q`Core.real_gt, Core.realGtOp),
  -- bv1
  (q`Core.bv1_neg, Core.bv1NegOp),
  (q`Core.bv1_add, Core.bv1AddOp),
  (q`Core.bv1_sub, Core.bv1SubOp),
  (q`Core.bv1_mul, Core.bv1MulOp),
  (q`Core.bv1_uDiv, Core.bv1UDivOp),
  (q`Core.bv1_uMod, Core.bv1UModOp),
  (q`Core.bv1_sDiv, Core.bv1SDivOp),
  (q`Core.bv1_sMod, Core.bv1SModOp),
  (q`Core.bv1_not, Core.bv1NotOp),
  (q`Core.bv1_and, Core.bv1AndOp),
  (q`Core.bv1_or, Core.bv1OrOp),
  (q`Core.bv1_xor, Core.bv1XorOp),
  (q`Core.bv1_shl, Core.bv1ShlOp),
  (q`Core.bv1_uShr, Core.bv1UShrOp),
  (q`Core.bv1_sShr, Core.bv1SShrOp),
  (q`Core.bv1_uLe, Core.bv1ULeOp),
  (q`Core.bv1_uLt, Core.bv1ULtOp),
  (q`Core.bv1_uGe, Core.bv1UGeOp),
  (q`Core.bv1_uGt, Core.bv1UGtOp),
  (q`Core.bv1_sLe, Core.bv1SLeOp),
  (q`Core.bv1_sLt, Core.bv1SLtOp),
  (q`Core.bv1_sGe, Core.bv1SGeOp),
  (q`Core.bv1_sGt, Core.bv1SGtOp),
  (q`Core.bv1_safeAdd, Core.bv1SafeAddOp),
  (q`Core.bv1_safeSub, Core.bv1SafeSubOp),
  (q`Core.bv1_safeMul, Core.bv1SafeMulOp),
  (q`Core.bv1_safeUAdd, Core.bv1SafeUAddOp),
  (q`Core.bv1_safeUSub, Core.bv1SafeUSubOp),
  (q`Core.bv1_safeUMul, Core.bv1SafeUMulOp),
  (q`Core.bv1_safeNeg, Core.bv1SafeNegOp),
  (q`Core.bv1_safeUNeg, Core.bv1SafeUNegOp),
  (q`Core.bv1_safeSDiv, Core.bv1SafeSDivOp),
  (q`Core.bv1_safeSMod, Core.bv1SafeSModOp),
  (q`Core.bv1_sNegOverflow, Core.bv1SNegOverflowOp),
  (q`Core.bv1_uNegOverflow, Core.bv1UNegOverflowOp),
  (q`Core.bv1_sAddOverflow, Core.bv1SAddOverflowOp),
  (q`Core.bv1_sSubOverflow, Core.bv1SSubOverflowOp),
  (q`Core.bv1_sMulOverflow, Core.bv1SMulOverflowOp),
  (q`Core.bv1_sDivOverflow, Core.bv1SDivOverflowOp),
  (q`Core.bv1_uAddOverflow, Core.bv1UAddOverflowOp),
  (q`Core.bv1_uSubOverflow, Core.bv1USubOverflowOp),
  (q`Core.bv1_uMulOverflow, Core.bv1UMulOverflowOp),
  -- bv8
  (q`Core.bv8_neg, Core.bv8NegOp),
  (q`Core.bv8_add, Core.bv8AddOp),
  (q`Core.bv8_sub, Core.bv8SubOp),
  (q`Core.bv8_mul, Core.bv8MulOp),
  (q`Core.bv8_uDiv, Core.bv8UDivOp),
  (q`Core.bv8_uMod, Core.bv8UModOp),
  (q`Core.bv8_sDiv, Core.bv8SDivOp),
  (q`Core.bv8_sMod, Core.bv8SModOp),
  (q`Core.bv8_not, Core.bv8NotOp),
  (q`Core.bv8_and, Core.bv8AndOp),
  (q`Core.bv8_or, Core.bv8OrOp),
  (q`Core.bv8_xor, Core.bv8XorOp),
  (q`Core.bv8_shl, Core.bv8ShlOp),
  (q`Core.bv8_uShr, Core.bv8UShrOp),
  (q`Core.bv8_sShr, Core.bv8SShrOp),
  (q`Core.bv8_uLe, Core.bv8ULeOp),
  (q`Core.bv8_uLt, Core.bv8ULtOp),
  (q`Core.bv8_uGe, Core.bv8UGeOp),
  (q`Core.bv8_uGt, Core.bv8UGtOp),
  (q`Core.bv8_sLe, Core.bv8SLeOp),
  (q`Core.bv8_sLt, Core.bv8SLtOp),
  (q`Core.bv8_sGe, Core.bv8SGeOp),
  (q`Core.bv8_sGt, Core.bv8SGtOp),
  (q`Core.bv8_safeAdd, Core.bv8SafeAddOp),
  (q`Core.bv8_safeSub, Core.bv8SafeSubOp),
  (q`Core.bv8_safeMul, Core.bv8SafeMulOp),
  (q`Core.bv8_safeUAdd, Core.bv8SafeUAddOp),
  (q`Core.bv8_safeUSub, Core.bv8SafeUSubOp),
  (q`Core.bv8_safeUMul, Core.bv8SafeUMulOp),
  (q`Core.bv8_safeNeg, Core.bv8SafeNegOp),
  (q`Core.bv8_safeUNeg, Core.bv8SafeUNegOp),
  (q`Core.bv8_safeSDiv, Core.bv8SafeSDivOp),
  (q`Core.bv8_safeSMod, Core.bv8SafeSModOp),
  (q`Core.bv8_sNegOverflow, Core.bv8SNegOverflowOp),
  (q`Core.bv8_uNegOverflow, Core.bv8UNegOverflowOp),
  (q`Core.bv8_sAddOverflow, Core.bv8SAddOverflowOp),
  (q`Core.bv8_sSubOverflow, Core.bv8SSubOverflowOp),
  (q`Core.bv8_sMulOverflow, Core.bv8SMulOverflowOp),
  (q`Core.bv8_sDivOverflow, Core.bv8SDivOverflowOp),
  (q`Core.bv8_uAddOverflow, Core.bv8UAddOverflowOp),
  (q`Core.bv8_uSubOverflow, Core.bv8USubOverflowOp),
  (q`Core.bv8_uMulOverflow, Core.bv8UMulOverflowOp),
  -- bv16
  (q`Core.bv16_neg, Core.bv16NegOp),
  (q`Core.bv16_add, Core.bv16AddOp),
  (q`Core.bv16_sub, Core.bv16SubOp),
  (q`Core.bv16_mul, Core.bv16MulOp),
  (q`Core.bv16_uDiv, Core.bv16UDivOp),
  (q`Core.bv16_uMod, Core.bv16UModOp),
  (q`Core.bv16_sDiv, Core.bv16SDivOp),
  (q`Core.bv16_sMod, Core.bv16SModOp),
  (q`Core.bv16_not, Core.bv16NotOp),
  (q`Core.bv16_and, Core.bv16AndOp),
  (q`Core.bv16_or, Core.bv16OrOp),
  (q`Core.bv16_xor, Core.bv16XorOp),
  (q`Core.bv16_shl, Core.bv16ShlOp),
  (q`Core.bv16_uShr, Core.bv16UShrOp),
  (q`Core.bv16_sShr, Core.bv16SShrOp),
  (q`Core.bv16_uLe, Core.bv16ULeOp),
  (q`Core.bv16_uLt, Core.bv16ULtOp),
  (q`Core.bv16_uGe, Core.bv16UGeOp),
  (q`Core.bv16_uGt, Core.bv16UGtOp),
  (q`Core.bv16_sLe, Core.bv16SLeOp),
  (q`Core.bv16_sLt, Core.bv16SLtOp),
  (q`Core.bv16_sGe, Core.bv16SGeOp),
  (q`Core.bv16_sGt, Core.bv16SGtOp),
  (q`Core.bv16_safeAdd, Core.bv16SafeAddOp),
  (q`Core.bv16_safeSub, Core.bv16SafeSubOp),
  (q`Core.bv16_safeMul, Core.bv16SafeMulOp),
  (q`Core.bv16_safeUAdd, Core.bv16SafeUAddOp),
  (q`Core.bv16_safeUSub, Core.bv16SafeUSubOp),
  (q`Core.bv16_safeUMul, Core.bv16SafeUMulOp),
  (q`Core.bv16_safeNeg, Core.bv16SafeNegOp),
  (q`Core.bv16_safeUNeg, Core.bv16SafeUNegOp),
  (q`Core.bv16_safeSDiv, Core.bv16SafeSDivOp),
  (q`Core.bv16_safeSMod, Core.bv16SafeSModOp),
  (q`Core.bv16_sNegOverflow, Core.bv16SNegOverflowOp),
  (q`Core.bv16_uNegOverflow, Core.bv16UNegOverflowOp),
  (q`Core.bv16_sAddOverflow, Core.bv16SAddOverflowOp),
  (q`Core.bv16_sSubOverflow, Core.bv16SSubOverflowOp),
  (q`Core.bv16_sMulOverflow, Core.bv16SMulOverflowOp),
  (q`Core.bv16_sDivOverflow, Core.bv16SDivOverflowOp),
  (q`Core.bv16_uAddOverflow, Core.bv16UAddOverflowOp),
  (q`Core.bv16_uSubOverflow, Core.bv16USubOverflowOp),
  (q`Core.bv16_uMulOverflow, Core.bv16UMulOverflowOp),
  -- bv32
  (q`Core.bv32_neg, Core.bv32NegOp),
  (q`Core.bv32_add, Core.bv32AddOp),
  (q`Core.bv32_sub, Core.bv32SubOp),
  (q`Core.bv32_mul, Core.bv32MulOp),
  (q`Core.bv32_uDiv, Core.bv32UDivOp),
  (q`Core.bv32_uMod, Core.bv32UModOp),
  (q`Core.bv32_sDiv, Core.bv32SDivOp),
  (q`Core.bv32_sMod, Core.bv32SModOp),
  (q`Core.bv32_not, Core.bv32NotOp),
  (q`Core.bv32_and, Core.bv32AndOp),
  (q`Core.bv32_or, Core.bv32OrOp),
  (q`Core.bv32_xor, Core.bv32XorOp),
  (q`Core.bv32_shl, Core.bv32ShlOp),
  (q`Core.bv32_uShr, Core.bv32UShrOp),
  (q`Core.bv32_sShr, Core.bv32SShrOp),
  (q`Core.bv32_uLe, Core.bv32ULeOp),
  (q`Core.bv32_uLt, Core.bv32ULtOp),
  (q`Core.bv32_uGe, Core.bv32UGeOp),
  (q`Core.bv32_uGt, Core.bv32UGtOp),
  (q`Core.bv32_sLe, Core.bv32SLeOp),
  (q`Core.bv32_sLt, Core.bv32SLtOp),
  (q`Core.bv32_sGe, Core.bv32SGeOp),
  (q`Core.bv32_sGt, Core.bv32SGtOp),
  (q`Core.bv32_safeAdd, Core.bv32SafeAddOp),
  (q`Core.bv32_safeSub, Core.bv32SafeSubOp),
  (q`Core.bv32_safeMul, Core.bv32SafeMulOp),
  (q`Core.bv32_safeUAdd, Core.bv32SafeUAddOp),
  (q`Core.bv32_safeUSub, Core.bv32SafeUSubOp),
  (q`Core.bv32_safeUMul, Core.bv32SafeUMulOp),
  (q`Core.bv32_safeNeg, Core.bv32SafeNegOp),
  (q`Core.bv32_safeUNeg, Core.bv32SafeUNegOp),
  (q`Core.bv32_safeSDiv, Core.bv32SafeSDivOp),
  (q`Core.bv32_safeSMod, Core.bv32SafeSModOp),
  (q`Core.bv32_sNegOverflow, Core.bv32SNegOverflowOp),
  (q`Core.bv32_uNegOverflow, Core.bv32UNegOverflowOp),
  (q`Core.bv32_sAddOverflow, Core.bv32SAddOverflowOp),
  (q`Core.bv32_sSubOverflow, Core.bv32SSubOverflowOp),
  (q`Core.bv32_sMulOverflow, Core.bv32SMulOverflowOp),
  (q`Core.bv32_sDivOverflow, Core.bv32SDivOverflowOp),
  (q`Core.bv32_uAddOverflow, Core.bv32UAddOverflowOp),
  (q`Core.bv32_uSubOverflow, Core.bv32USubOverflowOp),
  (q`Core.bv32_uMulOverflow, Core.bv32UMulOverflowOp),
  -- bv64
  (q`Core.bv64_neg, Core.bv64NegOp),
  (q`Core.bv128_neg, Core.bv128NegOp),
  (q`Core.bv64_add, Core.bv64AddOp),
  (q`Core.bv128_add, Core.bv128AddOp),
  (q`Core.bv64_sub, Core.bv64SubOp),
  (q`Core.bv128_sub, Core.bv128SubOp),
  (q`Core.bv64_mul, Core.bv64MulOp),
  (q`Core.bv128_mul, Core.bv128MulOp),
  (q`Core.bv64_uDiv, Core.bv64UDivOp),
  (q`Core.bv128_uDiv, Core.bv128UDivOp),
  (q`Core.bv64_uMod, Core.bv64UModOp),
  (q`Core.bv128_uMod, Core.bv128UModOp),
  (q`Core.bv64_sDiv, Core.bv64SDivOp),
  (q`Core.bv128_sDiv, Core.bv128SDivOp),
  (q`Core.bv64_sMod, Core.bv64SModOp),
  (q`Core.bv128_sMod, Core.bv128SModOp),
  (q`Core.bv64_not, Core.bv64NotOp),
  (q`Core.bv128_not, Core.bv128NotOp),
  (q`Core.bv64_and, Core.bv64AndOp),
  (q`Core.bv128_and, Core.bv128AndOp),
  (q`Core.bv64_or, Core.bv64OrOp),
  (q`Core.bv128_or, Core.bv128OrOp),
  (q`Core.bv64_xor, Core.bv64XorOp),
  (q`Core.bv128_xor, Core.bv128XorOp),
  (q`Core.bv64_shl, Core.bv64ShlOp),
  (q`Core.bv128_shl, Core.bv128ShlOp),
  (q`Core.bv64_uShr, Core.bv64UShrOp),
  (q`Core.bv128_uShr, Core.bv128UShrOp),
  (q`Core.bv64_sShr, Core.bv64SShrOp),
  (q`Core.bv128_sShr, Core.bv128SShrOp),
  (q`Core.bv64_uLe, Core.bv64ULeOp),
  (q`Core.bv128_uLe, Core.bv128ULeOp),
  (q`Core.bv64_uLt, Core.bv64ULtOp),
  (q`Core.bv128_uLt, Core.bv128ULtOp),
  (q`Core.bv64_uGe, Core.bv64UGeOp),
  (q`Core.bv128_uGe, Core.bv128UGeOp),
  (q`Core.bv64_uGt, Core.bv64UGtOp),
  (q`Core.bv128_uGt, Core.bv128UGtOp),
  (q`Core.bv64_sLe, Core.bv64SLeOp),
  (q`Core.bv128_sLe, Core.bv128SLeOp),
  (q`Core.bv64_sLt, Core.bv64SLtOp),
  (q`Core.bv128_sLt, Core.bv128SLtOp),
  (q`Core.bv64_sGe, Core.bv64SGeOp),
  (q`Core.bv128_sGe, Core.bv128SGeOp),
  (q`Core.bv64_sGt, Core.bv64SGtOp),
  (q`Core.bv128_sGt, Core.bv128SGtOp),
  (q`Core.bv64_safeAdd, Core.bv64SafeAddOp),
  (q`Core.bv128_safeAdd, Core.bv128SafeAddOp),
  (q`Core.bv64_safeSub, Core.bv64SafeSubOp),
  (q`Core.bv128_safeSub, Core.bv128SafeSubOp),
  (q`Core.bv64_safeMul, Core.bv64SafeMulOp),
  (q`Core.bv128_safeMul, Core.bv128SafeMulOp),
  (q`Core.bv64_safeUAdd, Core.bv64SafeUAddOp),
  (q`Core.bv128_safeUAdd, Core.bv128SafeUAddOp),
  (q`Core.bv64_safeUSub, Core.bv64SafeUSubOp),
  (q`Core.bv128_safeUSub, Core.bv128SafeUSubOp),
  (q`Core.bv64_safeUMul, Core.bv64SafeUMulOp),
  (q`Core.bv128_safeUMul, Core.bv128SafeUMulOp),
  (q`Core.bv64_safeNeg, Core.bv64SafeNegOp),
  (q`Core.bv128_safeNeg, Core.bv128SafeNegOp),
  (q`Core.bv64_safeUNeg, Core.bv64SafeUNegOp),
  (q`Core.bv128_safeUNeg, Core.bv128SafeUNegOp),
  (q`Core.bv64_safeSDiv, Core.bv64SafeSDivOp),
  (q`Core.bv128_safeSDiv, Core.bv128SafeSDivOp),
  (q`Core.bv64_safeSMod, Core.bv64SafeSModOp),
  (q`Core.bv128_safeSMod, Core.bv128SafeSModOp),
  (q`Core.bv64_sNegOverflow, Core.bv64SNegOverflowOp),
  (q`Core.bv128_sNegOverflow, Core.bv128SNegOverflowOp),
  (q`Core.bv64_uNegOverflow, Core.bv64UNegOverflowOp),
  (q`Core.bv128_uNegOverflow, Core.bv128UNegOverflowOp),
  (q`Core.bv64_sAddOverflow, Core.bv64SAddOverflowOp),
  (q`Core.bv128_sAddOverflow, Core.bv128SAddOverflowOp),
  (q`Core.bv64_sSubOverflow, Core.bv64SSubOverflowOp),
  (q`Core.bv128_sSubOverflow, Core.bv128SSubOverflowOp),
  (q`Core.bv64_sMulOverflow, Core.bv64SMulOverflowOp),
  (q`Core.bv128_sMulOverflow, Core.bv128SMulOverflowOp),
  (q`Core.bv64_sDivOverflow, Core.bv64SDivOverflowOp),
  (q`Core.bv128_sDivOverflow, Core.bv128SDivOverflowOp),
  (q`Core.bv64_uAddOverflow, Core.bv64UAddOverflowOp),
  (q`Core.bv128_uAddOverflow, Core.bv128UAddOverflowOp),
  (q`Core.bv64_uSubOverflow, Core.bv64USubOverflowOp),
  (q`Core.bv128_uSubOverflow, Core.bv128USubOverflowOp),
  (q`Core.bv64_uMulOverflow, Core.bv64UMulOverflowOp),
  (q`Core.bv128_uMulOverflow, Core.bv128UMulOverflowOp),
  -- bitvector -> int casts
  (q`Core.bv1_toUInt, .op translateLoc ⟨"Bv1.ToUInt", ()⟩ (.some (.arrow (.bitvec 1) .int))),
  (q`Core.bv1_toInt, .op translateLoc ⟨"Bv1.ToInt",  ()⟩ (.some (.arrow (.bitvec 1) .int))),
  (q`Core.bv8_toUInt, .op translateLoc ⟨"Bv8.ToUInt", ()⟩ (.some (.arrow (.bitvec 8) .int))),
  (q`Core.bv8_toInt, .op translateLoc ⟨"Bv8.ToInt",  ()⟩ (.some (.arrow (.bitvec 8) .int))),
  (q`Core.bv16_toUInt, .op translateLoc ⟨"Bv16.ToUInt", ()⟩ (.some (.arrow (.bitvec 16) .int))),
  (q`Core.bv16_toInt, .op translateLoc ⟨"Bv16.ToInt",  ()⟩ (.some (.arrow (.bitvec 16) .int))),
  (q`Core.bv32_toUInt, .op translateLoc ⟨"Bv32.ToUInt", ()⟩ (.some (.arrow (.bitvec 32) .int))),
  (q`Core.bv32_toInt, .op translateLoc ⟨"Bv32.ToInt",  ()⟩ (.some (.arrow (.bitvec 32) .int))),
  (q`Core.bv64_toUInt, .op translateLoc ⟨"Bv64.ToUInt", ()⟩ (.some (.arrow (.bitvec 64) .int))),
  (q`Core.bv64_toInt, .op translateLoc ⟨"Bv64.ToInt",  ()⟩ (.some (.arrow (.bitvec 64) .int))),
  (q`Core.bv128_toUInt, .op translateLoc ⟨"Bv128.ToUInt", ()⟩ (.some (.arrow (.bitvec 128) .int))),
  (q`Core.bv128_toInt, .op translateLoc ⟨"Bv128.ToInt",  ()⟩ (.some (.arrow (.bitvec 128) .int))),

  (q`Core.bvconcat8, Core.bv8ConcatOp),
  (q`Core.bvconcat16, Core.bv16ConcatOp),
  (q`Core.bvconcat32, Core.bv32ConcatOp),
  (q`Core.bvextract_7_7, Core.bv8Extract_7_7_Op),
  (q`Core.bvextract_15_15, Core.bv16Extract_15_15_Op),
  (q`Core.bvextract_31_31, Core.bv32Extract_31_31_Op),
  (q`Core.bvextract_7_0_16, Core.bv16Extract_7_0_Op),
  (q`Core.bvextract_7_0_32, Core.bv32Extract_7_0_Op),
  (q`Core.bvextract_15_0_32, Core.bv32Extract_15_0_Op),
  (q`Core.bvextract_7_0_64, Core.bv64Extract_7_0_Op),
  (q`Core.bvextract_15_0_64, Core.bv64Extract_15_0_Op),
  (q`Core.bvextract_31_0_64, Core.bv64Extract_31_0_Op),




  -- grouped sequence and set operators
  (q`Core.seq_select, Core.coreOpExpr (.seq .Select)),
  (q`Core.seq_select_unsafe, Core.coreOpExpr (.seq .SelectUnsafe)),
  (q`Core.seq_update, Core.coreOpExpr (.seq .Update)),
  (q`Core.seq_update_unsafe, Core.coreOpExpr (.seq .UpdateUnsafe)),
  (q`Core.seq_take, Core.coreOpExpr (.seq .Take)),
  (q`Core.seq_take_unsafe, Core.coreOpExpr (.seq .TakeUnsafe)),
  (q`Core.seq_drop, Core.coreOpExpr (.seq .Drop)),
  (q`Core.seq_drop_unsafe, Core.coreOpExpr (.seq .DropUnsafe)),
  (q`Core.set_insert, Core.coreOpExpr (.set .Insert)),
  (q`Core.set_remove, Core.coreOpExpr (.set .Remove)),
  (q`Core.set_union, Core.coreOpExpr (.set .Union)),
  (q`Core.set_intersect, Core.coreOpExpr (.set .Intersect)),
  (q`Core.set_difference, Core.coreOpExpr (.set .Difference)),

  (q`Core.str_len, Core.strLengthOp),
  (q`Core.str_concat, Core.strConcatOp),
  (q`Core.str_substr, Core.strSubstrOp),
  (q`Core.str_toregex, Core.strToRegexOp),
  (q`Core.str_inregex, Core.strInRegexOp),
  (q`Core.str_prefixof, Core.strPrefixOfOp),
  (q`Core.str_suffixof, Core.strSuffixOfOp),
  (q`Core.str_contains, Core.strContainsOp),
  (q`Core.str_indexof, Core.strIndexOfOp),
  (q`Core.str_replace, Core.strReplaceOp),
  (q`Core.str_at, Core.strAtOp),
  (q`Core.str_lt, Core.strLtOp),
  (q`Core.str_le, Core.strLeOp),
  (q`Core.str_to_code, Core.strToCodeOp),
  (q`Core.str_from_code, Core.strFromCodeOp),
  (q`Core.str_from_int, Core.strFromIntOp),
  (q`Core.str_to_int, Core.strToIntOp),
  -- the string operations of the other carriers (`StrOpSpecs` in `Factory.lean`)
  (q`Core.cpstr_len, Core.cpStrLengthOp),
  (q`Core.cpstr_concat, Core.cpStrConcatOp),
  (q`Core.cpstr_substr, Core.cpStrSubstrOp),
  (q`Core.cpstr_at, Core.cpStrAtOp),
  (q`Core.cpstr_indexof, Core.cpStrIndexOfOp),
  (q`Core.cpstr_contains, Core.cpStrContainsOp),
  (q`Core.cpstr_prefixof, Core.cpStrPrefixOfOp),
  (q`Core.cpstr_suffixof, Core.cpStrSuffixOfOp),
  (q`Core.cpstr_replace, Core.cpStrReplaceOp),
  (q`Core.cpstr_lt, Core.cpStrLtOp),
  (q`Core.cpstr_le, Core.cpStrLeOp),
  (q`Core.cpstr_to_code, Core.cpStrToCodeOp),
  (q`Core.cpstr_from_code, Core.cpStrFromCodeOp),
  (q`Core.cpstr_to_int, Core.cpStrToIntOp),
  (q`Core.cpstr_from_int, Core.cpStrFromIntOp),
  (q`Core.u16str_len, Core.u16StrLengthOp),
  (q`Core.u16str_concat, Core.u16StrConcatOp),
  (q`Core.u16str_substr, Core.u16StrSubstrOp),
  (q`Core.u16str_at, Core.u16StrAtOp),
  (q`Core.u16str_indexof, Core.u16StrIndexOfOp),
  (q`Core.u16str_contains, Core.u16StrContainsOp),
  (q`Core.u16str_prefixof, Core.u16StrPrefixOfOp),
  (q`Core.u16str_suffixof, Core.u16StrSuffixOfOp),
  (q`Core.u16str_replace, Core.u16StrReplaceOp),
  (q`Core.u16str_lt, Core.u16StrLtOp),
  (q`Core.u16str_le, Core.u16StrLeOp),
  (q`Core.u16str_to_code, Core.u16StrToCodeOp),
  (q`Core.u16str_from_code, Core.u16StrFromCodeOp),
  (q`Core.u16str_to_int, Core.u16StrToIntOp),
  (q`Core.u16str_from_int, Core.u16StrFromIntOp),
  (q`Core.u8str_len, Core.u8StrLengthOp),
  (q`Core.u8str_concat, Core.u8StrConcatOp),
  (q`Core.u8str_substr, Core.u8StrSubstrOp),
  (q`Core.u8str_at, Core.u8StrAtOp),
  (q`Core.u8str_indexof, Core.u8StrIndexOfOp),
  (q`Core.u8str_contains, Core.u8StrContainsOp),
  (q`Core.u8str_prefixof, Core.u8StrPrefixOfOp),
  (q`Core.u8str_suffixof, Core.u8StrSuffixOfOp),
  (q`Core.u8str_replace, Core.u8StrReplaceOp),
  (q`Core.u8str_lt, Core.u8StrLtOp),
  (q`Core.u8str_le, Core.u8StrLeOp),
  (q`Core.u8str_to_code, Core.u8StrToCodeOp),
  (q`Core.u8str_from_code, Core.u8StrFromCodeOp),
  (q`Core.u8str_to_int, Core.u8StrToIntOp),
  (q`Core.u8str_from_int, Core.u8StrFromIntOp),
  (q`Core.u32str_len, Core.u32StrLengthOp),
  (q`Core.u32str_concat, Core.u32StrConcatOp),
  (q`Core.u32str_substr, Core.u32StrSubstrOp),
  (q`Core.u32str_at, Core.u32StrAtOp),
  (q`Core.u32str_indexof, Core.u32StrIndexOfOp),
  (q`Core.u32str_contains, Core.u32StrContainsOp),
  (q`Core.u32str_prefixof, Core.u32StrPrefixOfOp),
  (q`Core.u32str_suffixof, Core.u32StrSuffixOfOp),
  (q`Core.u32str_replace, Core.u32StrReplaceOp),
  (q`Core.u32str_lt, Core.u32StrLtOp),
  (q`Core.u32str_le, Core.u32StrLeOp),
  (q`Core.u32str_to_code, Core.u32StrToCodeOp),
  (q`Core.u32str_from_code, Core.u32StrFromCodeOp),
  (q`Core.u32str_to_int, Core.u32StrToIntOp),
  (q`Core.u32str_from_int, Core.u32StrFromIntOp),
  -- the validity predicates and the conversions (`StrExtraSpecs` in `Factory.lean`)
  (q`Core.str_scalar, Core.strScalarOp),
  (q`Core.cpstr_scalar, Core.cpStrScalarOp),
  (q`Core.u32str_scalar, Core.u32StrScalarOp),
  (q`Core.cpstr_in_smt, Core.cpStrInSmtOp),
  (q`Core.u32str_in_smt, Core.u32StrInSmtOp),
  (q`Core.cpstr_esc_only, Core.cpStrEscOnlyOp),
  (q`Core.str_ascii, Core.strAsciiOp),
  (q`Core.cpstr_ascii, Core.cpStrAsciiOp),
  (q`Core.u16str_ascii, Core.u16StrAsciiOp),
  (q`Core.u8str_ascii, Core.u8StrAsciiOp),
  (q`Core.u32str_ascii, Core.u32StrAsciiOp),
  (q`Core.str_latin1, Core.strLatin1Op),
  (q`Core.cpstr_latin1, Core.cpStrLatin1Op),
  (q`Core.u16str_latin1, Core.u16StrLatin1Op),
  (q`Core.u32str_latin1, Core.u32StrLatin1Op),
  (q`Core.str_no_astral_high, Core.strNoAstralHighOp),
  (q`Core.cpstr_no_astral_high, Core.cpStrNoAstralHighOp),
  (q`Core.u16str_no_astral_high, Core.u16StrNoAstralHighOp),
  (q`Core.str_no_pairing, Core.strNoPairingOp),
  (q`Core.cpstr_no_pairing, Core.cpStrNoPairingOp),
  (q`Core.u16str_wf_utf16, Core.u16StrWfUtf16Op),
  (q`Core.u8str_wf_utf8, Core.u8StrWfUtf8Op),
  (q`Core.u8str_wf_utf8_pass, Core.u8StrWfUtf8PassOp),
  (q`Core.u32str_fits_u16, Core.u32StrFitsU16Op),
  (q`Core.u32str_fits_cp, Core.u32StrFitsCpOp),
  (q`Core.str_widen_cp, Core.strWidenCpOp),
  (q`Core.u8str_widen_u16, Core.u8StrWidenU16Op),
  (q`Core.u16str_widen_u32, Core.u16StrWidenU32Op),
  (q`Core.cpstr_widen_u32, Core.cpStrWidenU32Op),
  (q`Core.cpstr_cast_smt, Core.cpStrCastSmtOp),
  (q`Core.u16str_cast_u8, Core.u16StrCastU8Op),
  (q`Core.u32str_cast_u16, Core.u32StrCastU16Op),
  (q`Core.u32str_cast_cp, Core.u32StrCastCpOp),
  (q`Core.cpstr_encode_utf16, Core.cpStrEncodeUtf16Op),
  (q`Core.u16str_decode_utf16, Core.u16StrDecodeUtf16Op),
  (q`Core.cpstr_encode_utf8, Core.cpStrEncodeUtf8Op),
  (q`Core.cpstr_encode_utf8_pass, Core.cpStrEncodeUtf8PassOp),
  (q`Core.cpstr_encode_utf8_esc, Core.cpStrEncodeUtf8EscOp),
  (q`Core.u8str_decode_utf8, Core.u8StrDecodeUtf8Op),
  (q`Core.u8str_decode_utf8_pass, Core.u8StrDecodeUtf8PassOp),
  (q`Core.u8str_decode_utf8_esc, Core.u8StrDecodeUtf8EscOp),
  (q`Core.re_all, Core.reAllOp),
  (q`Core.re_allchar, Core.reAllCharOp),
  (q`Core.re_range, Core.reRangeOp),
  (q`Core.re_concat, Core.reConcatOp),
  (q`Core.re_star, Core.reStarOp),
  (q`Core.re_plus, Core.rePlusOp),
  (q`Core.re_loop, Core.reLoopOp),
  (q`Core.re_union, Core.reUnionOp),
  (q`Core.re_inter, Core.reInterOp),
  (q`Core.re_comp, Core.reCompOp),
  (q`Core.re_none, Core.reNoneOp),
]

def translateFn (ty? : Option LMonoTy) (q : QualifiedIdent) : TransM Core.Expression.Expr :=
  match translateFnTable[q]? with
  | some op => return op
  | none => TransM.error s!"translateFn: Unknown/unimplemented function {repr q} at type {repr ty?}"

/-- Extract the operator name from a grouped-operator wrapper's first argument.

Type-specific and collection operators (`int.add`, `bv8.uLt`, `Set.union`, …)
are grouped in the grammar: a handful of wrapper `fn`s in `Expr`
(`binaryArithBasic`, `unaryArith`, …) each take a leading category argument
(`BinaryArithBasic`, `UnaryArith`, …) whose nullary op *is* the operator name
(`Core.int_add`, `Core.bv8_uLt`, …). This reads that name so `translateFn` can
map it to its Core op. -/
private def translateOpGroupName (a : Arg) : TransM QualifiedIdent := do
  let .op op := a
    | TransM.error s!"translateOpGroupName expected op {repr a}"
  match op.args with
  | #[] => return op.name
  | _ => TransM.error s!"translateOpGroupName: expected nullary op, got {repr op.name}"

/-- Build the URI for the current translation unit. -/
private def getUri : TransM Uri := do
  return .file (← StateT.get).inputCtx.fileName

/-- Apply `fn` to `args` at location `l`. An operator head taken from the
factory carries a synthesized location; it gets the call's location instead, so
every node of the call points at the call's source text. -/
private def locApp (l : ExprSourceLoc) (fn : Core.Expression.Expr)
    (args : List Core.Expression.Expr) : Core.Expression.Expr :=
  let fn := match fn with
    | .op m o ty => if m.isSynthesized then .op l o ty else fn
    | _ => fn
  .mkApp l fn args

mutual

/-- Shared binding setup for lambdas and quantifiers: translates the declaration list,
    creates scoped bound variables, and translates the body in the extended scope. -/
partial
def withScopedBindings
  (p : Program)
  (bindings : TransBindings) (xsa : Arg) (bodya : Arg) :
  TransM (ListMap Core.Expression.Ident Core.Expression.Ty × TransBindings × Core.Expression.Expr) := do
    let xsArray ← translateDeclList bindings xsa
    let n := xsArray.size
    let m := ExprSourceLoc.ofUriRange (← getUri) xsa.ann
    let newBoundVars := List.toArray (xsArray.mapIdx (fun i _ => LExpr.bvar m (n - 1 - i)))
    let boundVars' := bindings.boundVars ++ newBoundVars
    let xbindings := { bindings with boundVars := boundVars' }
    let b ← translateExpr p xbindings bodya
    return (xsArray, xbindings, b)

partial
def translateLambda
  (p : Program)
  (bindings : TransBindings) (xsa : Arg) (bodya : Arg) :
  TransM Core.Expression.Expr := do
    let (xsArray, _, b) ← withScopedBindings p bindings xsa bodya
    let m := ExprSourceLoc.ofUriRange (← getUri) xsa.ann
    let buildLambda := fun (name, ty) e =>
      match ty with
      | .forAll [] mty =>
        .abs m name.name (.some mty) e
      | _ => panic! s!"Expected monomorphic type in lambda, got: {ty}" -- nopanic:ok
    return xsArray.foldr buildLambda (init := b)

/-- Translate a `have x : T = value in body` binding. `body` is translated with
    `x` in scope (reusing `withScopedBindings`, as `lambda` does); `value` is
    translated in the outer scope. Desugars to `(λ x : T. body) value` via
    `LExpr.mkHave`. -/
partial
def translateHave
  (p : Program)
  (bindings : TransBindings) (xsa : Arg) (vala : Arg) (bodya : Arg) :
  TransM Core.Expression.Expr := do
    let (xsArray, _, body) ← withScopedBindings p bindings xsa bodya
    let (name, ty) ← match xsArray.toList with
      | [b] => pure b
      | _ => TransM.error s!"have binding expects exactly one variable, got {xsArray.toList.length}"
    let mty ← match ty with
      | .forAll [] mty => pure mty
      | _ => TransM.error s!"Expected monomorphic type in have binding, got: {ty}"
    let value ← translateExpr p bindings vala
    return LExpr.mkHave (ExprSourceLoc.ofUriRange (← getUri) xsa.ann) name.name (.some
        mty) value body

partial
def translateQuantifier
  (qk: QuantifierKind)
  (p : Program)
  (bindings : TransBindings) (xsa : Arg) (triggersa: Option Arg) (bodya: Arg) :
  TransM Core.Expression.Expr := do
    let (xsArray, xbindings, b) ← withScopedBindings p bindings xsa bodya
    let m := ExprSourceLoc.ofUriRange (← getUri) xsa.ann

    -- Handle triggers if present
    let triggers ← match triggersa with
      | none => pure (LExpr.noTrigger m)
      | some tsa => translateTriggers p xbindings tsa

    -- Create one quantifier constructor per variable
    -- Trigger attached to only the innermost quantifier
    let buildQuantifier := fun (name, ty) (e, first) =>
      match ty with
      | .forAll [] mty =>
        let triggers := if first then
            triggers
          else
            LExpr.noTrigger m
        (.quant m qk name.name (.some mty) triggers e, false)
      | _ => panic! s!"Expected monomorphic type in quantifier, got: {ty}"

    return xsArray.foldr buildQuantifier (init := (b, true)) |>.1

partial
def translateTriggerGroup (p: Program) (bindings : TransBindings) (arg : Arg) :
  TransM Core.Expression.Expr := do
  let .op op := arg
    | TransM.error s!"translateTriggerGroup expected op, got {repr arg}"
  let m := ExprSourceLoc.ofUriRange (← getUri) op.ann
  match op.name, op.args with
  | q`Core.trigger, #[tsa] => do
   let ts  ← translateCommaSep (fun t => translateExpr p bindings t) tsa
   return ts.foldl (fun g t => .app m (.app m Core.addTriggerOp t) g) Core.emptyTriggerGroupOp
  | _, _ => panic! s!"Unexpected operator in trigger group"

partial
def translateTriggers (p: Program) (bindings : TransBindings) (arg : Arg) :
  TransM Core.Expression.Expr := do
  let .op op := arg
    | TransM.error s!"translateTriggers expected op, got: {repr arg}"
  let m := ExprSourceLoc.ofUriRange (← getUri) op.ann
  match op.name, op.args with
  | q`Core.triggersAtom, #[group] =>
    let g ← translateTriggerGroup p bindings group
    return .app m (.app m Core.addTriggerGroupOp g) Core.emptyTriggersOp
  | q`Core.triggersPush, #[triggers, group] => do
    let ts ← translateTriggers p bindings triggers
    let g ← translateTriggerGroup p bindings group
    return .app m (.app m Core.addTriggerGroupOp g) ts
  | _, _ => panic! s!"Unexpected operator in trigger"

/-- Resolve a function from a `recFuncBlock` by its global-context index. -/
partial def resolveRecFunc (funcs : List Core.Function) (idx : Nat) : TransM Core.Function := do
  let gctx := (← StateT.get).globalContext
  match gctx.nameOf? idx with
  | some name =>
    match funcs.find? (fun f => f.name.name == name) with
    | some f => pure f
    | none => TransM.error s!"function {name} not found in recFuncBlock"
  | none => TransM.error s!"resolveRecFunc: no name for index {idx} in global context"

partial def translateExpr (p : Program) (bindings : TransBindings) (arg : Arg) :
  TransM Core.Expression.Expr := do
  let .expr expr := arg
    | TransM.error s!"translateExpr expected expr {repr arg}"
  let uri ← getUri
  let loc (sr : SourceRange) : ExprSourceLoc := ExprSourceLoc.ofUriRange uri sr
  let (op, args) := expr.flatten
  match op, args with
  -- Constants/Literals
  | .fn m q`Core.btrue, [] =>
    return .boolConst (loc m) true
  | .fn m q`Core.bfalse, [] =>
    return .boolConst (loc m) false
  | .fn m q`Core.natToInt, [xa] =>
    let n ← translateNat xa
    return .intConst (loc m) n
  | .fn m q`Core.bv1Lit, [xa] =>
    let n ← translateBitVec 1 xa
    return .bitvecConst (loc m) 1 n
  | .fn m q`Core.bv8Lit, [xa] =>
    let n ← translateBitVec 8 xa
    return .bitvecConst (loc m) 8 n
  | .fn m q`Core.bv16Lit, [xa] =>
    let n ← translateBitVec 16 xa
    return .bitvecConst (loc m) 16 n
  | .fn m q`Core.bv32Lit, [xa] =>
    let n ← translateBitVec 32 xa
    return .bitvecConst (loc m) 32 n
  | .fn m q`Core.bv64Lit, [xa] =>
    let n ← translateBitVec 64 xa
    return .bitvecConst (loc m) 64 n
  | .fn m q`Core.bv128Lit, [xa] =>
    let n ← translateBitVec 128 xa
    return .bitvecConst (loc m) 128 n
  | .fn m q`Core.strLit, [xa] =>
    return .const (loc m) (← translateStrLit xa)
  | .fn m q`Core.realLit, [xa] =>
    let x ← translateReal xa
    return .rationalConst (loc m) (StrataDDM.Decimal.toRat x)
  | .fn m q`Core.fracLit, [na, da] =>
    let num ← translateNat na
    let den ← translateNat da
    if den == 0 then
      -- A zero denominator is invalid user input, so record the error
      -- and fall back to `rationalConst 0`.
      TransM.recordError "fracLit: denominator must be non-zero" (.rationalConst (loc m) 0)
    else
      return .rationalConst (loc m) (Core.FracLit.fracDecode num den)
  -- Equality
  | .fn m q`Core.equal, [_tpa, xa, ya] =>
    let x ← translateExpr p bindings xa
    let y ← translateExpr p bindings ya
    return .eq (loc m) x y
  | .fn m q`Core.not_equal, [_tpa, xa, ya] =>
    let x ← translateExpr p bindings xa
    let y ← translateExpr p bindings ya
    return locApp (loc m) Core.boolNotOp [.eq (loc m) x y]
  -- Int → Bv casts
  | .fn m q`Core.as_bv1,   [xa] => return .app (loc m) (.op (loc m) ⟨"Int.ToBv1",
      ()⟩ (.some (.arrow .int (.bitvec 1))))   (← translateExpr p bindings xa)
  | .fn m q`Core.as_bv8,   [xa] => return .app (loc m) (.op (loc m) ⟨"Int.ToBv8",
      ()⟩ (.some (.arrow .int (.bitvec 8))))   (← translateExpr p bindings xa)
  | .fn m q`Core.as_bv16,  [xa] => return .app (loc m) (.op (loc m) ⟨"Int.ToBv16",
      ()⟩ (.some (.arrow .int (.bitvec 16))))  (← translateExpr p bindings xa)
  | .fn m q`Core.as_bv32,  [xa] => return .app (loc m) (.op (loc m) ⟨"Int.ToBv32",
      ()⟩ (.some (.arrow .int (.bitvec 32))))  (← translateExpr p bindings xa)
  | .fn m q`Core.as_bv64,  [xa] => return .app (loc m) (.op (loc m) ⟨"Int.ToBv64",
      ()⟩ (.some (.arrow .int (.bitvec 64))))  (← translateExpr p bindings xa)
  | .fn m q`Core.as_bv128, [xa] => return .app (loc m) (.op (loc m) ⟨"Int.ToBv128",
      ()⟩ (.some (.arrow .int (.bitvec 128)))) (← translateExpr p bindings xa)
  -- If-then-else expression
  | .fn m q`Core.if, [_tpa, ca, ta, fa] =>
    let c ← translateExpr p bindings ca
    let t ← translateExpr p bindings ta
    let f ← translateExpr p bindings fa
    return .ite (loc m) c t f
  -- Re.AllChar
  | .fn m q`Core.re_allchar, [] =>
    let fn ← translateFn .none q`Core.re_allchar
    return locApp (loc m) fn []
  -- Re.None
  | .fn m q`Core.re_none, [] =>
    let fn ← translateFn .none q`Core.re_none
    return locApp (loc m) fn []
  -- Re.All
  | .fn m q`Core.re_all, [] =>
    let fn ← translateFn .none q`Core.re_all
    return locApp (loc m) fn []
  -- Sequence.empty (1 type arg, 0 value args)
  | .fn m q`Core.seq_empty, [atp] =>
     let ety ← translateLMonoTy bindings atp
     let fn : Core.CoreExpr :=
       Core.coreOpExpr (.seq .Empty)
         (.some (Core.seqTy ety))
     return locApp (loc m) fn []
  -- Set.empty (1 type arg, 0 value args)
  | .fn m q`Core.set_empty, [atp] =>
     let ety ← translateLMonoTy bindings atp
     let fn : Core.CoreExpr :=
       Core.coreOpExpr (.set .Empty)
         (.some (Core.setTy ety))
     return locApp (loc m) fn []
  -- Unary function applications
  -- Unary heap operators precede the generic unary alternative below.
  | .fn m q`Core.ref_tag, [oa] =>
     return locApp (loc m) Core.Heap.refTagFunc.opExpr [← translateExpr p bindings oa]
  | .fn m q`Core.locs_object, [pa] =>
     return locApp (loc m) Core.Heap.locsObjectFunc.opExpr [← translateExpr p bindings pa]
  | .fn m q`Core.locs_unallocated, [ha] =>
     return locApp (loc m) Core.Heap.locsUnallocatedFunc.opExpr
       [← translateExpr p bindings ha]
  | .fn m fni, [xa] =>
    match fni with
    | q`Core.not
    | q`Core.bvextract_7_7
    | q`Core.bvextract_15_15
    | q`Core.bvextract_31_31
    | q`Core.bvextract_7_0_16
    | q`Core.bvextract_7_0_32
    | q`Core.bvextract_15_0_32
    | q`Core.bvextract_7_0_64
    | q`Core.bvextract_15_0_64
    | q`Core.bvextract_31_0_64
    | q`Core.str_len
    | q`Core.str_toregex
    | q`Core.str_to_code
    | q`Core.str_from_code
    | q`Core.str_from_int
    | q`Core.str_to_int
    | q`Core.cpstr_from_code
    | q`Core.cpstr_from_int
    | q`Core.u16str_from_code
    | q`Core.u16str_from_int
    | q`Core.u8str_from_code
    | q`Core.u8str_from_int
    | q`Core.u32str_from_code
    | q`Core.u32str_from_int
    | q`Core.str_widen_cp
    | q`Core.u8str_widen_u16
    | q`Core.u16str_widen_u32
    | q`Core.cpstr_widen_u32
    | q`Core.cpstr_cast_smt
    | q`Core.u16str_cast_u8
    | q`Core.u32str_cast_u16
    | q`Core.u32str_cast_cp
    | q`Core.cpstr_encode_utf16
    | q`Core.u16str_decode_utf16
    | q`Core.cpstr_encode_utf8
    | q`Core.cpstr_encode_utf8_pass
    | q`Core.cpstr_encode_utf8_esc
    | q`Core.u8str_decode_utf8
    | q`Core.u8str_decode_utf8_pass
    | q`Core.u8str_decode_utf8_esc
    | q`Core.re_star
    | q`Core.re_plus
    | q`Core.re_comp => do
      let fn ← translateFn .none fni
      let x ← translateExpr p bindings xa
      return locApp (loc m) fn [x]
    | _ => TransM.error s!"translateExpr unimplemented {repr op} {repr args}"
  -- Grouped type-specific unary operators. The wrapper's first arg names
  -- the operation (`int.neg`, `bv8.not`, `bv8.toUInt`, …); `translateFn` maps it
  -- to the monomorphic Core op.
  | .fn m q`Core.unaryArithInt, [fa, xa]
  | .fn m q`Core.unaryArithReal, [fa, xa]
  -- Bitvector unary wrappers are width-polymorphic (`unaryArithBv (W : Type, f,
  -- a : bv W)`); the `W` slot is a placeholder `resolve` fills from the operand,
  -- so it is ignored here. The operation (including width) is the nullary op
  -- `fa` (e.g. `Core.bv8_neg`), which `translateFn` matches to a Core op.
  | .fn m q`Core.unaryArithBv, [_, fa, xa]
  | .fn m q`Core.unarySafeBv, [_, fa, xa]
  | .fn m q`Core.unaryOverflowBv, [_, fa, xa]
  | .fn m q`Core.castBv, [_, fa, xa]
  -- The string wrappers of the other carriers ignore their string-type slot likewise.
  | .fn m q`Core.ustrToInt, [_, fa, xa]
  | .fn m q`Core.ustrPred, [_, fa, xa] =>
    let fn ← translateFn .none (← translateOpGroupName fa)
    let x ← translateExpr p bindings xa
    return locApp (loc m) fn [x]
  -- Grouped type-specific binary operators. The wrapper's first arg names
  -- the operation (`int.add`, `bv8.uLt`, `bv8.sAddOverflow`, …).
  | .fn m q`Core.binaryArithBasicInt, [fa, xa, ya]
  | .fn m q`Core.binaryArithBasicReal, [fa, xa, ya]
  | .fn m q`Core.binaryArithDivModInt, [fa, xa, ya]
  | .fn m q`Core.binaryArithDivModReal, [fa, xa, ya]
  | .fn m q`Core.binarySafeInt, [fa, xa, ya]
  | .fn m q`Core.binaryTruncInt, [fa, xa, ya]
  | .fn m q`Core.binaryCmpBaseInt, [fa, xa, ya]
  | .fn m q`Core.binaryCmpBaseReal, [fa, xa, ya]
  -- Bitvector binary wrappers are width-polymorphic (`… (W : Type, f, a b : bv
  -- W)`); the `W` slot is a placeholder `resolve` fills from the operands, so it
  -- is ignored here. The operation (including width) is the nullary op `fa`
  -- (e.g. `Core.bv8_uLt`), which `translateFn` matches to a Core op.
  | .fn m q`Core.binaryArithBasicBv, [_, fa, xa, ya]
  | .fn m q`Core.binaryArithDivModBv, [_, fa, xa, ya]
  | .fn m q`Core.binaryBitwiseBv, [_, fa, xa, ya]
  | .fn m q`Core.binarySafeBv, [_, fa, xa, ya]
  | .fn m q`Core.binaryCmpBaseBv, [_, fa, xa, ya]
  | .fn m q`Core.binaryCmpSignedBv, [_, fa, xa, ya]
  | .fn m q`Core.binaryOverflowBv, [_, fa, xa, ya]
  -- Sequence and set wrappers likewise ignore their leading element-type
  -- slot, which `resolve` fills from the collection operand.
  | .fn m q`Core.seqSelectOp, [_, fa, xa, ya]
  | .fn m q`Core.seqSliceOp, [_, fa, xa, ya]
  | .fn m q`Core.setElemOp, [_, fa, xa, ya]
  | .fn m q`Core.setBinOp, [_, fa, xa, ya]
  | .fn m q`Core.ustrBin, [_, fa, xa, ya]
  | .fn m q`Core.ustrAt, [_, fa, xa, ya]
  | .fn m q`Core.ustrBinBool, [_, fa, xa, ya] =>
    let fn ← translateFn .none (← translateOpGroupName fa)
    let x ← translateExpr p bindings xa
    let y ← translateExpr p bindings ya
    return locApp (loc m) fn [x, y]
  | .fn m q`Core.seqUpdateOp, [_, fa, xa, ya, za]
  | .fn m q`Core.ustrSubstr, [_, fa, xa, ya, za]
  | .fn m q`Core.ustrIndexOf, [_, fa, xa, ya, za]
  | .fn m q`Core.ustrTern, [_, fa, xa, ya, za] =>
    let fn ← translateFn .none (← translateOpGroupName fa)
    let x ← translateExpr p bindings xa
    let y ← translateExpr p bindings ya
    let z ← translateExpr p bindings za
    return locApp (loc m) fn [x, y, z]
  -- Strings
  | .fn m q`Core.str_concat, [xa, ya] =>
     let x ← translateExpr p bindings xa
     let y ← translateExpr p bindings ya
     return locApp (loc m) Core.strConcatOp [x, y]
  | .fn m q`Core.str_substr, [xa, ia, na] =>
     let x ← translateExpr p bindings xa
     let i ← translateExpr p bindings ia
     let n ← translateExpr p bindings na
     return locApp (loc m) Core.strSubstrOp [x, i, n]
  | .fn m q`Core.str_indexof, [xa, ya, ia] =>
     let x ← translateExpr p bindings xa
     let y ← translateExpr p bindings ya
     let i ← translateExpr p bindings ia
     return locApp (loc m) Core.strIndexOfOp [x, y, i]
  | .fn m q`Core.str_replace, [xa, ya, za] =>
     let x ← translateExpr p bindings xa
     let y ← translateExpr p bindings ya
     let z ← translateExpr p bindings za
     return locApp (loc m) Core.strReplaceOp [x, y, z]
  | .fn _ q`Core.old, [_tp, xa] =>
     let x ← translateExpr p bindings xa
     match x with
     | .read m' ident ty => return .read m' (Core.CoreIdent.mkOld ident.name) ty
     | _ =>
       let hint := if (← StateT.get).heapApi then
         " (write `Heap.read(old h, o, f)` rather than `old(Heap.read(h, o, f))`)" else ""
       TransM.recordError s!"old: expected an identifier, got {format x}{hint}" x
  -- Type ascription: `(e : T)` is the identity on `e` at type `T`.
  | .fn m q`Core.ascribe, [tpa, ea] =>
     let ty ← translateLMonoTy bindings tpa
     let e ← translateExpr p bindings ea
     return LExpr.mkAscription (loc m) ty e
  -- Map get/set: key and value types are implicit in the surface syntax. Like
  -- the seq operators, the type arguments are left as placeholders and Core's
  -- `resolve` recovers them from the map argument. (map_const below keeps its
  -- annotation — its key type cannot be recovered from the value argument.)
  | .fn m q`Core.map_get, [_ktp, _vtp, ma, ia] =>
     let fn : Core.CoreExpr := Core.coreOpExpr (.map .Select)
     let mv ← translateExpr p bindings ma
     let i ← translateExpr p bindings ia
     return locApp (loc m) fn [mv, i]
  | .fn m q`Core.map_set, [_ktp, _vtp, ma, ia, xa] =>
     let fn : Core.CoreExpr := Core.coreOpExpr (.map .Update)
     let mv ← translateExpr p bindings ma
     let i ← translateExpr p bindings ia
     let x ← translateExpr p bindings xa
     return locApp (loc m) fn [mv, i, x]
  -- The heap API. Like the map operators, the implicit payload type parameter is
  -- left for Core's `resolve` to fill from the arguments. The operator heads come
  -- from the API's signatures (`HeapSignatures.lean`), which the source
  -- elaboration later defines for the program's declared fields.
  | .fn m q`Core.heap_null, [] =>
     return Core.Heap.nullFunc.opExpr.replaceMetadata1 (loc m)
  | .fn m q`Core.locs_none, [] =>
     return Core.Heap.locsNoneFunc.opExpr.replaceMetadata1 (loc m)
  | .fn m q`Core.field_id, [_tp, fa] =>
     return locApp (loc m) Core.Heap.fieldIdFunc.opExpr [← translateExpr p bindings fa]
  | .fn m q`Core.heap_read, [_tp, ha, oa, fa] =>
     return locApp (loc m) Core.Heap.readFunc.opExpr
       [← translateExpr p bindings ha, ← translateExpr p bindings oa,
        ← translateExpr p bindings fa]
  | .fn m q`Core.heap_write, [_tp, ha, oa, fa, va] =>
     return locApp (loc m) Core.Heap.writeFunc.opExpr
       [← translateExpr p bindings ha, ← translateExpr p bindings oa,
        ← translateExpr p bindings fa, ← translateExpr p bindings va]
  | .fn m q`Core.heap_allocated, [ha, oa] =>
     return locApp (loc m) Core.Heap.allocatedFunc.opExpr
       [← translateExpr p bindings ha, ← translateExpr p bindings oa]
  | .fn m q`Core.heap_grows, [h0a, h1a] =>
     return locApp (loc m) Core.Heap.growsFunc.opExpr
       [← translateExpr p bindings h0a, ← translateExpr p bindings h1a]
  | .fn m q`Core.heap_onlyModifies, [h0a, h1a, la] =>
     return locApp (loc m) Core.Heap.onlyModifiesFunc.opExpr
       [← translateExpr p bindings h0a, ← translateExpr p bindings h1a,
        ← translateExpr p bindings la]
  | .fn m q`Core.heap_allocatesExactly, [h0a, h1a, ra] =>
     return locApp (loc m) Core.Heap.allocatesExactlyFunc.opExpr
       [← translateExpr p bindings h0a, ← translateExpr p bindings h1a,
        ← translateExpr p bindings ra]
  | .fn m q`Core.locs_mem, [la, oa, ka] =>
     return locApp (loc m) Core.Heap.locsMemFunc.opExpr
       [← translateExpr p bindings la, ← translateExpr p bindings oa,
        ← translateExpr p bindings ka]
  | .fn m q`Core.locs_at, [pa, ka] =>
     return locApp (loc m) Core.Heap.locsAtFunc.opExpr
       [← translateExpr p bindings pa, ← translateExpr p bindings ka]
  | .fn m q`Core.locs_objs, [sa, ka] =>
     return locApp (loc m) Core.Heap.locsObjsFunc.opExpr
       [← translateExpr p bindings sa, ← translateExpr p bindings ka]
  | .fn m q`Core.locs_unallocatedAt, [ha, ka] =>
     return locApp (loc m) Core.Heap.locsUnallocatedAtFunc.opExpr
       [← translateExpr p bindings ha, ← translateExpr p bindings ka]
  | .fn m q`Core.locs_union, [aa, ba] =>
     return locApp (loc m) Core.Heap.locsUnionFunc.opExpr
       [← translateExpr p bindings aa, ← translateExpr p bindings ba]
  | .fn m q`Core.locs_subset, [aa, ba] =>
     return locApp (loc m) Core.Heap.locsSubsetFunc.opExpr
       [← translateExpr p bindings aa, ← translateExpr p bindings ba]
  | .fn m q`Core.map_const, [ktp, vtp, va] =>
     let kty ← translateLMonoTy bindings ktp
     let vty ← translateLMonoTy bindings vtp
     let fn : Core.CoreExpr := (Core.coreOpExpr (.map .Const) (.some (LMonoTy.mkArrow vty [Core.mapTy kty vty])))
     let v ← translateExpr p bindings va
     return locApp (loc m) fn [v]
  | .fn m q`Core.map_split, [_ktp, _vtp, ha, h1a, h2a, da] =>
     let fn : Core.CoreExpr := Core.coreOpExpr (.map .Split)
     let h ← translateExpr p bindings ha
     let h1 ← translateExpr p bindings h1a
     let h2 ← translateExpr p bindings h2a
     let d ← translateExpr p bindings da
     return locApp (loc m) fn [h, h1, h2, d]
  | .fn m q`Core.map_sepConj, [_ktp, _vtp, ha, p1a, p2a, da] =>
     let fn : Core.CoreExpr := Core.coreOpExpr (.map .SepConj)
     let h ← translateExpr p bindings ha
     let p1 ← translateExpr p bindings p1a
     let p2 ← translateExpr p bindings p2a
     let d ← translateExpr p bindings da
     return locApp (loc m) fn [h, p1, p2, d]
  | .fn m q`Core.map_sepImp, [_ktp, _vtp, ha, p1a, p2a, da] =>
     let fn : Core.CoreExpr := Core.coreOpExpr (.map .SepImp)
     let h ← translateExpr p bindings ha
     let p1 ← translateExpr p bindings p1a
     let p2 ← translateExpr p bindings p2a
     let d ← translateExpr p bindings da
     return locApp (loc m) fn [h, p1, p2, d]
  -- Seq operations. The type parameter is implicit in the surface syntax, so
  -- the type argument is left as a placeholder; Core's `resolve` recovers the
  -- element type from the sequence argument.
  | .fn m q`Core.seq_length, [_, sa] =>
     let fn : Core.CoreExpr := Core.coreOpExpr (.seq .Length)
     let s ← translateExpr p bindings sa
     return locApp (loc m) fn [s]
  | .fn m q`Core.seq_append, [_, s1a, s2a] =>
     let fn : Core.CoreExpr := Core.coreOpExpr (.seq .Append)
     let s1 ← translateExpr p bindings s1a
     let s2 ← translateExpr p bindings s2a
     return locApp (loc m) fn [s1, s2]
  | .fn m q`Core.seq_build, [_, sa, va] =>
     let fn : Core.CoreExpr := Core.coreOpExpr (.seq .Build)
     let s ← translateExpr p bindings sa
     let v ← translateExpr p bindings va
     return locApp (loc m) fn [s, v]
  | .fn m q`Core.seq_contains, [_, sa, va] =>
     let fn : Core.CoreExpr := Core.coreOpExpr (.seq .Contains)
     let s ← translateExpr p bindings sa
     let v ← translateExpr p bindings va
     return locApp (loc m) fn [s, v]
  -- Set.contains: `resolve` recovers the element type.
  | .fn m q`Core.set_contains, [_, sa, xa] =>
     let fn : Core.CoreExpr := Core.coreOpExpr (.set .Contains)
     let s ← translateExpr p bindings sa
     let x ← translateExpr p bindings xa
     return locApp (loc m) fn [s, x]
  -- Lambda abstraction
  | .fn _ q`Core.lambda, [_, xsa, ba] =>
    translateLambda p bindings xsa ba
  -- "have" binding: have x : T = value in body
  | .fn _ q`Core.have_expr, [_, _, xsa, vala, ba] =>
    translateHave p bindings xsa vala ba
  -- Expression application: (f)(x)
  | .fn m q`Core.apply_expr, [_, _, fa, xa] => do
    let f ← translateExpr p bindings fa
    let x ← translateExpr p bindings xa
    return locApp (loc m) f [x]
  -- Quantifiers
  | .fn _ q`Core.forall, [xsa, ba] =>
    translateQuantifier .all p bindings xsa .none ba
  | .fn _ q`Core.exists, [xsa, ba] =>
    translateQuantifier .exist p bindings xsa .none ba
  | .fn _ q`Core.forallT, [xsa, tsa, ba] =>
    translateQuantifier .all p bindings xsa (.some tsa) ba
  | .fn _ q`Core.existsT, [xsa, tsa, ba] =>
    translateQuantifier .exist p bindings xsa (.some tsa) ba
  -- Binary function applications (monomorphic)
  | .fn m fni, [xa, ya] =>
    let fn ← translateFn .none fni
    let x ← translateExpr p bindings xa
    let y ← translateExpr p bindings ya
    return locApp (loc m) fn [x, y]
  | .fn m q`Core.re_loop, [xa, ya, za] =>
    let fn ← translateFn .none q`Core.re_loop
    let x ← translateExpr p bindings xa
    let y ← translateExpr p bindings ya
    let z ← translateExpr p bindings za
    return locApp (loc m) fn [x, y, z]
  -- NOTE: Bound and free variables are numbered differently. Bound variables
  -- ascending order (so closer to deBrujin levels).
  | .bvar m i, argsa => do
    if i < bindings.boundVars.size then
      let expr := bindings.boundVars[bindings.boundVars.size - (i+1)]!
      match argsa with
      | [] =>
        -- A reference to a bound name carries the location of the reference,
        -- not of the binder.
        match expr with
        | .bvar _ _ => return .bvar (loc m) i
        | _ => return expr.replaceMetadata1 (loc m)
      | _ =>
        let fn := match expr with
          | .bvar _ _ => LExpr.bvar (loc m) i
          | e => e.replaceMetadata1 (loc m)
        let args ← translateExprs p bindings argsa.toArray
        return locApp (loc m) fn args.toList
    else
      -- Bound variable index exceeds boundVars - check if it's a local function
      let funcIndex := i - bindings.boundVars.size
      if funcIndex < bindings.freeVars.size then
        let decl := bindings.freeVars[funcIndex]!
        match decl with
        | .func func _md =>
          match argsa with
          | [] => return func.opExpr.replaceMetadata1 (loc m)
          | _ =>
            let args ← translateExprs p bindings argsa.toArray
            return locApp (loc m) func.opExpr args.toList
        | .recFuncBlock funcs _md =>
          let func ← resolveRecFunc funcs funcIndex
          match argsa with
          | [] => return func.opExpr.replaceMetadata1 (loc m)
          | _ =>
            let args ← translateExprs p bindings argsa.toArray
            return locApp (loc m) func.opExpr args.toList
        | _ => TransM.error s!"translateExpr out-of-range bound variable: {i}"
      else
        TransM.error s!"translateExpr out-of-range bound variable: {i}"
  | .fvar m i, [] =>
    assert! i < bindings.freeVars.size
    let decl := bindings.freeVars[i]!
    let ty? ← match p.globalContext.kindOf! i with
              |.expr te => pure (some (← translateLMonoTy bindings (.type te)))
              | _ => pure none
    match decl with
    | .func func _md =>
      -- 0-ary Function
      return (.op (loc m) func.name ty?)
    | .recFuncBlock funcs _md =>
      let func ← resolveRecFunc funcs i
      return (.op (loc m) func.name ty?)
    | _ =>
      TransM.error s!"translateExpr unimplemented fvar decl (no args): {format decl}"
  | .fvar m i, argsa =>
    -- Call of a function declared/defined in Core.
    assert! i < bindings.freeVars.size
    let decl := bindings.freeVars[i]!
    match decl with
    | .func func _md =>
      let args ← translateExprs p bindings argsa.toArray
      return locApp (loc m) func.opExpr args.toList
    | .recFuncBlock funcs _md =>
      let func ← resolveRecFunc funcs i
      let args ← translateExprs p bindings argsa.toArray
      return locApp (loc m) func.opExpr args.toList
    | _ =>
     TransM.error s!"translateExpr unimplemented fvar decl: {format decl} \nargs:{repr argsa}"
  | op, args =>
    TransM.error s!"translateExpr unimplemented op:\n\
                     Op: {repr op}\n\
                     Args: {repr args}\n\
                     Bindings: {format bindings}}"

partial def translateExprs (p : Program) (bindings : TransBindings) (args : Array Arg) :
  TransM (Array Core.Expression.Expr) :=
  args.mapM (fun a => translateExpr p bindings a)
end

---------------------------------------------------------------------

def translateInvariant (p : Program) (bindings : TransBindings) (arg : Arg) :
    TransM (List (String × Core.Expression.Expr)) := do
  match arg with
  | .option _ (.some m) => do
    -- invariant takes: label (Option Label), e (Expr)
    let args ← checkOpArg m q`Core.invariant 2
    let label ← translateOptionLabel "" args[0]!
    let e ← translateExpr p bindings args[1]!
    pure [(label, e)]
  | _ => pure []

partial def translateInvariants (p : StrataDDM.Program) (bindings : TransBindings) (arg : Arg) :
  TransM (List (String × Core.Expression.Expr)) := do
  let .op op := arg
    | TransM.error s!"translateInvariants expects an op {repr arg}"
  match op.name with
  | q`Core.nilInvariants =>
    pure []
  | q`Core.consInvariants =>
    -- consInvariants takes: label (Option Label), e (Expr), is (Invariants)
    let args ← checkOpArg arg q`Core.consInvariants 3
    let label ← translateOptionLabel "" args[0]!
    let i ← translateExpr p bindings args[1]!
    let is ← translateInvariants p bindings args[2]!
    pure ((label, i)::is)
  | _ => TransM.error s!"translateInvariants unimplemented for {repr op}"

def translateMeasure (p : Program) (bindings : TransBindings) (arg : Arg) :
    TransM (Option Core.Expression.Expr) := do
  match arg with
  | .option _ (.some m) =>
    let args ← checkOpArg m q`Core.measure_mk 1
    let e ← translateExpr p bindings args[0]!
    pure (some e)
  | _ => pure none


def initVarStmts (tpids : ListMap Core.Expression.Ident LTy) (bindings : TransBindings)
    (md : MetaData Core.Expression):
  TransM ((List Core.Statement) × TransBindings) := do
  match tpids with
  | [] => return ([], bindings)
  | (id, tp) :: rest =>
    let s := Core.Statement.init id tp .nondet md
    let (stmts, bindings) ← initVarStmts rest bindings md
    return ((s :: stmts), bindings)

def translateVarStatement (bindings : TransBindings) (annotsArg : Arg) (decls : Array Arg)
    (md : MetaData Core.Expression):
  TransM ((List Core.Statement) × TransBindings) := do
  if decls.size != 1 then
    TransM.error s!"translateVarStatement unexpected decls length {repr decls}"
  else
    let md := mergeAnnMetaData md (← translateOptMetadataAnn annotsArg)
    let tpids ← translateDeclList bindings decls[0]!
    let (stmts, bindings) ← initVarStmts tpids bindings md
    let newVars ← tpids.mapM (fun (id, ty) =>
                    if h: ty.isMonoType then
                      return ((LExpr.read translateLoc id (ty.toMonoType h)): LExprId
                          Core.CoreLParams.mono)
                    else
                      TransM.error s!"translateVarStatement requires {id} to have a monomorphic type, but it has type {ty}")
    let bbindings := bindings.boundVars ++ newVars
    return (stmts, { bindings with boundVars := bbindings })

def translateInitStatement (p : Program) (bindings : TransBindings) (annotsArg : Arg)
    (args : Array Arg) (md : MetaData Core.Expression):
  TransM ((List Core.Statement) × TransBindings) := do
  if args.size != 3 then
    TransM.error "translateInitStatement unexpected arg length {repr decls}"
  else
    let md := mergeAnnMetaData md (← translateOptMetadataAnn annotsArg)
    let mty ← translateLMonoTy bindings args[0]!
    let lhs ← translateIdent Core.CoreIdent args[1]!
    let val ← translateExpr p bindings args[2]!
    let ty := (.forAll [] mty)
    let newBinding: Core.CoreExpr := LExpr.read translateLoc lhs mty
    let bbindings := bindings.boundVars ++ [newBinding]
    return ([.init lhs ty (.det val) md], { bindings with boundVars := bbindings })


/-- Translate an ExprOrNondet argument to ExprOrNondet. -/
private def translateCondBool (p : Program) (bindings : TransBindings) (a : Arg) :
    TransM (Imperative.ExprOrNondet Core.Expression) := do
  let .op op := a
    | TransM.error s!"translateCondBool expected op {repr a}"
  match op.name, op.args with
  | q`Core.condNondet, #[] => pure .nondet
  | q`Core.condDet, #[ca] => pure (.det (← translateExpr p bindings ca))
  | _, _ => TransM.error s!"translateCondBool: unexpected {repr op.name}"

/-- Build a nested map-update expression: `nestMapUpdate base [i1, i2] v` produces
    `map_update(base, i1, map_update(map_select(base, i1), i2, v))`. -/
private def nestMapUpdate (m : Core.ExpressionMetadata) (base : Core.Expression.Expr) (idxs : List
    Core.Expression.Expr)
    (rhs : Core.Expression.Expr) : Core.Expression.Expr :=
  let selectOp := Core.coreOpExpr (.map .Select)
  let updateOp := Core.coreOpExpr (.map .Update)
  match idxs with
  | [] => rhs
  | [i] => locApp m updateOp [base, i, rhs]
  | i :: rest =>
    let inner := locApp m selectOp [base, i]
    let updatedInner := nestMapUpdate m inner rest rhs
    locApp m updateOp [base, i, updatedInner]

/-- Decompose an LHS into a base identifier and a (reversed) list of index
    expressions. For `m[k1][k2]`, returns `(m, [k2, k1])`. -/
partial def translateLhsParts (p : Program) (bindings : TransBindings) (arg : Arg) :
    TransM (Core.CoreIdent × List Core.Expression.Expr) := do
  let .op op := arg
    | TransM.error s!"translateLhsParts expected op {repr arg}"
  match op.name, op.args with
  | q`Core.lhsIdent, #[id] =>
    let ident ← translateIdent Core.CoreIdent id
    return (ident, [])
  | q`Core.lhsArray, #[_tpa, lhsa, idxa] =>
    let (ident, idxsRev) ← translateLhsParts p bindings lhsa
    let idx ← translateExpr p bindings idxa
    return (ident, idx :: idxsRev)
  | _, _ => TransM.error s!"translateLhsParts: unimplemented for {repr arg}"

/-! ### Type declarations in bodies

Core statements declare no types. A `type` declaration written in a body becomes a program-level
declaration placed at the start of the program, so that it precedes every use, including uses
that procedure inlining copies into an earlier caller. -/

mutual
/-- The `type` declaration statements in `a`, in order, at any depth. -/
def argTypeDeclStatements : Arg → List Operation
  | .op o => opTypeDeclStatements o
  | .option _ (some a) => argTypeDeclStatements a
  | .seq _ _ ⟨l⟩ => argsTypeDeclStatements l
  | _ => []
termination_by structural a => a

/-- The `type` declaration statements in `o` and its arguments, in order. -/
def opTypeDeclStatements : Operation → List Operation
  | ⟨ann, name, ⟨args⟩⟩ =>
    (if name == q`Core.typeDecl_statement then [⟨ann, name, ⟨args⟩⟩] else []) ++
      argsTypeDeclStatements args
termination_by structural o => o

/-- The `type` declaration statements in the arguments `l`, in order. -/
def argsTypeDeclStatements : List Arg → List Operation
  | [] => []
  | a :: l => argTypeDeclStatements a ++ argsTypeDeclStatements l
termination_by structural l => l
end

/-- The type constructor and metadata of a `type` declaration statement `op`. -/
def translateTypeDeclStatement (op : Operation) :
    TransM (TypeConstructor × Imperative.MetaData Core.Expression) := do
  let annotsArg := op.args[0]!
  let namea := op.args[1]!
  let argsa := op.args[2]!
  let name ← translateIdent String namea
  let (typeParams : List String) ← match argsa with
    | .option _ (.some binds) => do
      let bargs ← checkOpArg binds q`Core.mkBindings 1
      match bargs[0]! with
      | .seq _ .comma args => do
        args.toList.mapM fun argOp => do
          let bindArgs ← checkOpArg argOp q`Core.mkBinding 2
          translateIdent String bindArgs[0]!
      | _ => TransM.error
              s!"typeDecl_statement expects a comma separated list: {repr bargs[0]!}"
    | .option _ .none => pure []
    | _ => TransM.error s!"Invalid type arguments {repr argsa}"
  let md ← getMetaDataWithAnn op annotsArg
  return ({ name := name, params := typeParams }, md)

/-- Record, for `translateCoreDecls`, the program-level declarations of the `type` declaration
    statements in the body `body` of the declaration `owner` (a procedure name, or empty for a
    top-level block command). A body type becomes a program-level type, so its name must be new:
    a name declared at the program level (before or after `owner`), or by an earlier `type`
    statement of any body, is reported at the statement's position, and the statement is
    dropped. -/
def hoistTypeDecls (owner : String) (body : Arg) : TransM Unit := do
  let mut decls : Array Core.Decl := #[]
  for op in argTypeDeclStatements body do
    -- `translateBlock` already translated `op` and recorded its errors; drop the repeats.
    let errors := (← StateT.get).errors
    let (tc, md) ← translateTypeDeclStatement op
    fun s => ((), { s with errors := errors })
    if (← StateT.get).declaredTypeNames.contains tc.name then
      let pos := (← StateT.get).inputCtx.fileMap.toPosition op.ann.start
      let site := if owner.isEmpty then "Block command" else s!"Procedure '{owner}'"
      TransM.recordError
        s!"{pos.line}:{pos.column}: {site}: type '{tc.name}' is already declared at the \
           program level" ()
    else
      decls := decls.push (Core.Decl.type (.con tc) md)
      fun s => ((), { s with declaredTypeNames := tc.name :: s.declaredTypeNames })
  fun s => ((), { s with hoistedTypeDecls := decls.toList })

mutual
partial def translateFnPreconds (p : Program) (name : Core.CoreIdent) (bindings : TransBindings) (arg : Arg) :
  TransM (List (Strata.DL.Util.FuncPrecondition Core.Expression.Expr Core.Expression.ExprMetadata)) := do
  let .seq _ sep args := arg
    | TransM.error s!"translateFnPreconds expected seq {repr arg}"
  if sep != .none && sep != .spacePrefix then
    TransM.error s!"translateFnPreconds unexpected separator {repr sep}"
  let preconds ← args.foldlM (init := ([], 0)) fun (acc, count) specElt => do
    let .op op := specElt
      | TransM.error s!"translateFnPreconds expected op {repr specElt}"
    match op.name with
    | q`Core.requires_spec =>
      let args ← checkOpArg specElt q`Core.requires_spec 3
      let _l ← translateOptionLabel s!"{name.name}_requires_{count}" args[0]!
      let e ← translateExpr p bindings args[2]!
      return (acc ++ [⟨e, ExprSourceLoc.ofUriRange (← getUri) op.ann⟩], count + 1)
    | _ => TransM.error s!"translateFnPreconds: only requires allowed, got {repr op.name}"
  return preconds.1

/-- Translate an assert/cover/assume statement with optional metadata annotations. -/
partial def translateLabeledCheck (p : Program) (bindings : TransBindings) (op : Operation)
    (namePrefix : String) (kind : GenKind) (annotsArg la ca : Arg)
    (mk : String → Core.Expression.Expr → MetaData Core.Expression → Core.Statement)
    (promoteLabelToSummary : Bool := false) :
    TransM (List Core.Statement × TransBindings) := do
  let c ← translateExpr p bindings ca
  let userLabel? ← translateOptionLabel? la
  let (l, bindings) ← nextLabel namePrefix kind la bindings
  let md ← getMetaDataWithAnn op annotsArg
  -- A user-written label (`assert [name]: ...`) is the author's own description
  -- of the obligation, so record it as the user-facing property summary (unless
  -- one is already set). Failed-VC diagnostics then describe the assertion by
  -- that summary rather than exposing the internal obligation label; obligations
  -- with no user label keep the generic description and are told apart by their
  -- source location. Auto-generated labels (`assert_N`) are not promoted.
  let md := match promoteLabelToSummary, userLabel? with
    | true, some ul => if md.getPropertySummary.isSome then md else md.withPropertySummary ul
    | _, _ => md
  return ([mk l c md], bindings)

partial def translateStmt (p : Program) (bindings : TransBindings) (arg : Arg) :
  TransM (List Core.Statement × TransBindings) := do
  let .op op := arg
    | TransM.error s!"translateStmt expected op {repr arg}"

  match op.name, op.args with
  | q`Core.varStatement, #[annotsArg, declsArg] =>
    translateVarStatement bindings annotsArg #[declsArg] (← getOpMetaData op)
  | q`Core.initStatement, #[annotsArg, tpa, va, ea] =>
    translateInitStatement p bindings annotsArg #[tpa, va, ea] (← getOpMetaData op)
  | q`Core.assign, #[annotsArg, _tpa, lhsa, ea] =>
    let (lhs, idxsRev) ← translateLhsParts p bindings lhsa
    let val ← translateExpr p bindings ea
    let md ← getMetaDataWithAnn op annotsArg
    let opLoc := ExprSourceLoc.ofUriRange (← getUri) op.ann
    -- The map of `m[k] := v` is the variable the name resolves to, typed as a plain reference to
    -- it is, so that `m := m[k := v]`, which prints as `m[k] := v`, reads back as itself.
    let base := match bindings.var? lhs with
      | some e => e.replaceMetadata1 opLoc
      | none => .read opLoc lhs none
    let rhs := match idxsRev.reverse with
      | [] => val
      | idxs => nestMapUpdate opLoc base idxs val
    return ([.set lhs rhs md], bindings)
  | q`Core.havoc_statement, #[annotsArg, ida] =>
    let id ← translateIdent Core.CoreIdent ida
    let md ← getMetaDataWithAnn op annotsArg
    return ([.havoc id md], bindings)
  | q`Core.assert, #[annotsArg, la, ca] =>
    translateLabeledCheck p bindings op "assert" .assert_def annotsArg la ca .assert
      (promoteLabelToSummary := true)
  | q`Core.checkStmt, #[annotsArg, la, ca] =>
    -- A check-only assertion is labeled and summarized as an assertion is.
    translateLabeledCheck p bindings op "assert" .assert_def annotsArg la ca .check
      (promoteLabelToSummary := true)
  | q`Core.cover, #[annotsArg, la, ca] =>
    translateLabeledCheck p bindings op "cover" .cover_def annotsArg la ca .cover
  | q`Core.assume, #[annotsArg, la, ca] =>
    translateLabeledCheck p bindings op "assume" .assume_def annotsArg la ca .assume
  | q`Core.if_statement, #[annotsArg, ca, ta, fa] =>
    let (tss, thenBindings) ← translateBlock p bindings ta
    let (fss, elseBindings) ← translateElse p { bindings with gen := thenBindings.gen } fa
    let md ← getMetaDataWithAnn op annotsArg
    let cond ← translateCondBool p bindings ca
    return ([.ite cond tss fss md], { bindings with gen := elseBindings.gen })
  | q`Core.while_statement, #[annotsArg, ca, ma, ia, ba] =>
    let measure ← translateMeasure p bindings ma
    let invs ← translateInvariants p bindings ia
    -- Only the label counters propagate out of the body; propagating its
    -- declarations would shift variable indices in the guard and later statements.
    let (bodyss, bodyBindings) ← translateBlock p bindings ba
    let md ← getMetaDataWithAnn op annotsArg
    let guard ← translateCondBool p bindings ca
    return ([.loop guard measure invs bodyss md], { bindings with gen := bodyBindings.gen })
  | q`Core.call_statement, #[annotsArg, fa, callArgsa] =>
    let f ← translateIdent String fa
    let .seq _ .comma rawArgs := callArgsa
      | TransM.error s!"Expected comma-separated call args: {repr callArgsa}"
    let mut callArgs : List (Imperative.CallArg Core.Expression) := []
    for a in rawArgs do
      let .op aop := a
        | TransM.error s!"translateCallArg expects an op: {repr a}"
      match aop.name with
      | q`Core.callArgOut =>
        let bargs ← checkOpArg a q`Core.callArgOut 1
        callArgs := callArgs ++ [.outArg (← translateIdent Core.CoreIdent bargs[0]!)]
      | q`Core.callArgInout =>
        let bargs ← checkOpArg a q`Core.callArgInout 1
        callArgs := callArgs ++ [.inoutArg (← translateIdent Core.CoreIdent bargs[0]!)]
      | q`Core.callArgExpr =>
        let bargs ← checkOpArg a q`Core.callArgExpr 1
        callArgs := callArgs ++ [.inArg (← translateExpr p bindings bargs[0]!)]
      | _ => TransM.error s!"translateCallArg: unexpected op {repr aop.name}"
    let md ← getMetaDataWithAnn op annotsArg
    return ([.call f none callArgs md], bindings)
  | q`Core.block_statement, #[annotsArg, la, ba] =>
    let l ← translateLabelName la
    let (ss, innerBindings) ← translateBlock p bindings ba
    let md ← getMetaDataWithAnn op annotsArg
    return ([.block l ss md], { bindings with gen := innerBindings.gen })
  | q`Core.exit_statement, #[annotsArg, la] =>
    let l ← translateLabelName la
    let md ← getMetaDataWithAnn op annotsArg
    return ([.exit l md], bindings)
  | q`Core.funcDecl_statement, #[annotsArg, namea, typeArgsa, bindingsa, returna, precondsa, bodya, _inlinea] =>
    let name ← translateIdent Core.CoreIdent namea
    let typeArgs ← translateTypeArgs typeArgsa
    if !typeArgs.isEmpty then
      return ← TransM.recordError
        s!"local function '{name.name}': polymorphism in local functions is not supported"
        ([], bindings)

    let .seq _ sep precondArgs := precondsa
      | return ← TransM.error s!"translateStmt expected local-function preconditions, got {repr precondsa}"
    if sep != .none && sep != .spacePrefix then
      return ← TransM.error s!"translateStmt unexpected local-function precondition separator {repr sep}"
    if !precondArgs.isEmpty then
      return ← TransM.recordError
        s!"local function '{name.name}': preconditions are not supported"
        ([], bindings)

    let inputs ← translateMonoDeclList bindings bindingsa
    let outputMono ← translateLMonoTy bindings returna
    let funcType := Lambda.LMonoTy.mkArrow' outputMono inputs.values
    let bindingName := localFunctionBindingName bindings name
    -- Nodes built for the local function carry its declaration's location.
    let fnLoc := ExprSourceLoc.ofUriRange (← getUri) op.ann

    /-
    Translation argument:
      1. The concrete function parameters are in declaration order. Bind the
         body to de Bruijn variables in that same order, with the final
         parameter at index zero, as `translateLambda` does.
      2. Folding abstractions right over the parameters therefore gives the
         arrow type `inputs → output` while preserving every parameter lookup.
      3. Outer statement bindings remain free variables in the abstraction, so
         ordinary `init` evaluation provides the existing lexical capture.
      4. Registering the initialized name as a typed free variable makes every
         subsequent call an ordinary application of the Lambda-valued local.
      5. done: no special statement node or evaluator extension is needed.
    -/
    let n := inputs.size
    let paramBindings := List.toArray <|
      inputs.mapIdx (fun i _ => LExpr.bvar fnLoc (n - 1 - i))
    let bodyBindings :=
      { bindings with boundVars := bindings.boundVars ++ paramBindings }
    let body ← match bodya with
      | .option _ (.some bodyExpr) => translateExpr p bodyBindings bodyExpr
      | .option _ .none =>
        -- Not reachable from Core concrete syntax: `funcDecl_statement` requires
        -- `body : r`. This arm rejects a directly constructed CST value whose
        -- body is `Option.none`.
        TransM.error s!"local function '{name.name}': body is required"
      | _ => translateExpr p bodyBindings bodya
    let lambda := inputs.foldr
      (fun (param, ty) body => LExpr.abs fnLoc param.name (some ty) body)
      body

    let md ← getMetaDataWithAnn op annotsArg
    let funcBinding : Core.CoreExpr :=
      .read fnLoc bindingName (some funcType)
    let updatedBindings :=
      { bindings with boundVars := bindings.boundVars.push funcBinding }
    return ([.init bindingName (.forAll [] funcType) (.det lambda) md], updatedBindings)
  | q`Core.typeDecl_statement, #[_, _, _] =>
    let (tc, md) ← translateTypeDeclStatement op
    -- Add it to freeVars (same as program-level types), and its type parameters (not the type
    -- name itself) to boundTypeVars. This matches what the DDM parser does with declareType.
    let updatedBindings := { bindings with
      freeVars := bindings.freeVars.push (.type (.con tc) md),
      boundTypeVars := bindings.boundTypeVars ++ tc.params.toArray }
    -- Core has no local type declarations: the declaration becomes a program-level one, which
    -- `translateCoreDecls` places at the start of the program.
    return ([], updatedBindings)
  | name, args => TransM.error s!"Unexpected statement {name.fullName} with {args.size} arguments."

partial def translateBlock (p : Program) (bindings : TransBindings) (arg : Arg) :
  TransM ((List Core.Statement) × TransBindings) := do
  let args ← checkOpArg arg q`Core.block 1
  let .seq _ .newline stmts := args[0]!
    | TransM.error s!"Invalid block {repr args[0]!}"
  let (a, bindings) ← stmts.foldlM (init := (#[], bindings)) fun (a, b) s => do
      let (s, b) ← translateStmt p b s
      return (a.append s.toArray, b)
  return (a.toList, bindings)

partial def translateElse (p : Program) (bindings : TransBindings) (arg : Arg) :
  TransM ((List Core.Statement) × TransBindings) := do
  let .op op := arg
    | TransM.error s!"translateElse expected op {repr arg}"
  match op.name with
  | q`Core.else0 =>
    let _ ← checkOpArg arg q`Core.else0 0
    return ([], bindings)
  | q`Core.else1 =>
    let args ← checkOpArg arg q`Core.else1 1
    translateBlock p bindings args[0]!
  | _ => TransM.error s!"translateElse unimplemented for {repr arg}"

end

---------------------------------------------------------------------

def translateInitMkBinding (bindings : TransBindings) (op : Arg) :
  TransM (Core.CoreIdent × LMonoTy × BindingKind) := do
  let (opName, kind) := match op with
    | .op o =>
      if o.name == q`Core.casesBinding then (q`Core.casesBinding, BindingKind.cases)
      else if o.name == q`Core.outBinding then (q`Core.outBinding, BindingKind.out)
      else if o.name == q`Core.inoutBinding then (q`Core.inoutBinding, BindingKind.inout)
      else (q`Core.mkBinding, BindingKind.input)
    | _ => (q`Core.mkBinding, BindingKind.input)
  let bargs ← checkOpArg op opName 2
  let id ← translateIdent Core.CoreIdent bargs[0]!
  let tp ← translateLMonoTy bindings bargs[1]!
  return (id, tp, kind)

def translateInitMkBindings (bindings : TransBindings) (ops : Array Arg) :
  TransM (Array (Core.CoreIdent × LMonoTy × BindingKind)) := do
  ops.mapM (fun op => translateInitMkBinding bindings op)

def translateBindings (bindings : TransBindings) (op : Arg) :
  TransM (ListMap Core.CoreIdent LMonoTy) := do
  let bargs ← checkOpArg op q`Core.mkBindings 1
  match bargs[0]! with
  | .seq _ .comma args =>
    let arr ← translateInitMkBindings bindings args
    return arr.toList.map fun (id, ty, _) => (id, ty)
  | _ =>
    TransM.error s!"translateBindings expects a comma separated list: {repr op}"

/-- Like `translateBindings` but also returns the index of the `@[cases]` parameter, if any. -/
def translateBindingsWithCases (bindings : TransBindings) (op : Arg) :
  TransM (ListMap Core.CoreIdent LMonoTy × Option Nat) := do
  let bargs ← checkOpArg op q`Core.mkBindings 1
  match bargs[0]! with
  | .seq _ .comma args =>
    let arr ← translateInitMkBindings bindings args
    let sig := arr.toList.map fun (id, ty, _) => (id, ty)
    let casesCount := arr.toList.filter (fun x => x.2.2 == .cases) |>.length
    if casesCount > 1 then
      TransM.error s!"Only one @[cases] parameter is allowed, but {casesCount} were found"
    let casesIdx := arr.toList.findIdx? fun (_, _, c) => c == .cases
    return (sig, casesIdx)
  | _ =>
    TransM.error s!"translateBindingsWithCases expects a comma separated list: {repr op}"

def translateOptionFree (arg : Arg) : TransM Core.Procedure.CheckAttr := do
  let .option _ free := arg
    | TransM.error s!"translateOptionFree unexpected {repr arg}"
  match free with
  | some f =>
    let _ ← checkOpArg f q`Core.free 0
    return .Free
  | none => return .Default

def translateRequires (p : Program) (name : Core.CoreIdent) (count : Nat) (bindings : TransBindings) (arg : Arg) :
  TransM (ListMap Core.CoreLabel Core.Procedure.Check) := do
  let args ← checkOpArg arg q`Core.requires_spec 3
  let l ← translateOptionLabel s!"{name.name}_requires_{count}" args[0]!
  let free? ← translateOptionFree args[1]!
  let e ← translateExpr p bindings args[2]!
  let md ← getArgMetaData arg
  return [(l, { expr := e, attr := free?, md := md })]

def translateEnsures (p : Program) (name : Core.CoreIdent) (count : Nat) (bindings : TransBindings) (arg : Arg) :
  TransM (ListMap Core.CoreLabel Core.Procedure.Check) := do
  let args ← checkOpArg arg q`Core.ensures_spec 3
  let l ← translateOptionLabel s!"{name.name}_ensures_{count}" args[0]!
  let free? ← translateOptionFree args[1]!
  let e ← translateExpr p bindings args[2]!
  let md ← getArgMetaData arg
  return [(l, { expr := e, attr := free?, md := md })]

def translateSpecElem (p : Program) (name : Core.CoreIdent) (count : Nat) (bindings : TransBindings) (arg : Arg) :
  TransM (ListMap Core.CoreLabel Core.Procedure.Check × ListMap Core.CoreLabel Core.Procedure.Check) := do
  let .op op := arg
    | TransM.error s!"translateSpecElem expects an op {repr arg}"
  match op.name with
  | q`Core.requires_spec =>
    let elem ← translateRequires p name count bindings arg
    return (elem, [])
  | q`Core.ensures_spec =>
    let elem ← translateEnsures p name count bindings arg
    return ([], elem)
  | _ =>
    TransM.error s!"translateSpecElem unimplemented for {repr arg}"

/-- Translate the clauses of a `spec` block. -/
partial def translateSpecElts (p : Program) (name : Core.CoreIdent) (bindings : TransBindings)
    (elts : Arg) :
    TransM (ListMap Core.CoreLabel Core.Procedure.Check ×
      ListMap Core.CoreLabel Core.Procedure.Check) := do
  let .seq _ .none args := elts
    | TransM.error s!"Invalid specs {repr elts}"
  go 0 args.size args
  where go (count max : Nat) (args : Array Arg) := do
  match (max - count) with
  | 0 => return ([], [])
  | _ + 1 =>
    let arg := args[count]!
    let (reqs, ens) ← translateSpecElem p name count bindings arg
    let (restreqs, restens) ← go (count + 1) max args
    return (reqs ++ restreqs, ens ++ restens)

/-- Translate a `spec` block. -/
partial def translateSpec (p : Program) (name : Core.CoreIdent) (bindings : TransBindings)
    (arg : Arg) :
    TransM (ListMap Core.CoreLabel Core.Procedure.Check ×
      ListMap Core.CoreLabel Core.Procedure.Check) := do
  let sargs ← checkOpArg arg q`Core.spec_mk 1
  translateSpecElts p name bindings sargs[0]!

/-- Translate a procedure's `spec`. A `spec separation(h)` block, whose clauses read the inout
    heap `h : Map K (Option C)` as the fragment the procedure owns, is elaborated into the
    whole-heap contract `Core.SeparationSpec.separationSpec`. It is reported as a translation
    error, and its clauses kept as an ordinary contract, when `h` is not an inout
    `Map K (Option C)`, when the program declares no nullary `None()` into `Option`, when a
    clause is `free`, when a `requires` mentions `old(h)`, or when a `requires` reads an output
    that is not an input. The whole-heap postcondition reads the requires clauses again, with
    each inout parameter other than `h` read as its `old` value. An empty block, which says
    nothing about the heap, is translated to no clause. -/
partial def translateProcSpec (p : Program) (name : Core.CoreIdent)
    (sig ret : ListMap Core.CoreIdent LMonoTy) (bindings : TransBindings) (arg : Arg) :
    TransM (ListMap Core.CoreLabel Core.Procedure.Check ×
      ListMap Core.CoreLabel Core.Procedure.Check) := do
  let .op op := arg
    | TransM.error s!"translateProcSpec expects an op {repr arg}"
  if op.name != q`Core.spec_separation_mk then
    return ← translateSpec p name bindings arg
  let sargs ← checkOpArg arg q`Core.spec_separation_mk 2
  let h ← translateIdent Core.CoreIdent sargs[0]!
  let (reqs, ens) ← translateSpecElts p name bindings sargs[1]!
  -- Malformed user input is reported with `recordError`, and translation goes on with the
  -- clauses as an ordinary contract, so no whole-heap contract is built from them.
  let fail (msg : String) := TransM.recordError s!"spec separation({h.name}): {msg}" (reqs, ens)
  let some hty := sig.find? h
    | fail s!"`{h.name}` is not an input of {name.name}"
  if (ret.find? h) != some hty then
    return ← fail s!"`{h.name}` is not an inout parameter of {name.name}"
  let .tcons "Map" [K, V@(.tcons "Option" [_])] := hty
    | fail s!"`{h.name}` is not a `Map K (Option C)`"
  -- An unallocated cell holds `None()`, so the program must declare it: a nullary constructor of
  -- a datatype `Option`, or a nullary function into `Option`.
  let declaresNone := bindings.freeVars.any fun d => match d with
    | .type (.data block) _ => block.any fun dt => dt.name == "Option" &&
        dt.constrs.any fun c => c.name.name == "None" && c.args.isEmpty
    | .func f _ => f.name.name == "None" && f.inputs.isEmpty &&
        match f.output with
        | .tcons "Option" [_] => true
        | _ => false
    | _ => false
  if !declaresNone then
    return ← fail "the program declares no nullary `None()`"
  if (reqs ++ ens).any (fun (_, c) => c.attr != .Default) then
    return ← fail "free clauses are not supported"
  let oldH := Core.CoreIdent.mkOld h.name
  if reqs.any (fun (_, c) => (c.expr.freeVars.map (·.1)).contains oldH) then
    return ← fail s!"a requires clause mentions old({h.name})"
  -- The whole-heap postcondition reads the requires clauses again, with each inout parameter
  -- other than `h` read as its `old` value: each output named like an input, whose types the type
  -- checker requires to be equal up to aliases. Its `old` value is typed as a reference to it is.
  -- An output that is not an input has no entry value.
  let olds := ret.toList.filterMap fun (x, ty) =>
    if x == h || (sig.find? x).isNone then none
    else some (x, match bindings.var? x with | some (.read _ _ (some t)) => t | _ => ty)
  let outs := (ListMap.keys ret).filter fun x => sig.find? x == none
  if let some y := (reqs.flatMap fun (_, c) => c.expr.freeVars.map (·.1)).find?
      outs.contains then
    return ← fail s!"a requires clause reads the output `{y.name}` of {name.name}"
  -- An empty block says nothing about the heap: its whole-heap contract would hold of every
  -- run, so it is translated to no clause.
  if reqs.isEmpty && ens.isEmpty then
    return ([], [])
  let d : Core.Expression.Expr := .op translateLoc ⟨"None", ()⟩ (some V)
  let spec := Core.SeparationSpec.separationSpec translateLoc name.name h K V d reqs ens olds
  return (spec.preconditions, spec.postconditions)

/-- Translate a procedure's parameter bindings (the `mkBindings` arg `bop`) and
    push the body's variable scope.

    Returns the partitioned input/output signatures for the header, together with
    `bindings` extended by the parameter scope. The declaration-order invariant
    lives here: the body's de Bruijn indices are assigned against the *original
    textual order*, not the input/output partition, so the scope binds every
    parameter in declaration order. -/
def translateProcBindings (bindings : TransBindings) (bop : Arg) :
  TransM (ListMap Core.CoreIdent LMonoTy × ListMap Core.CoreIdent LMonoTy × TransBindings) := do
  let bargs ← checkOpArg bop q`Core.mkBindings 1
  let params ← match bargs[0]! with
    | .seq _ .comma args => translateInitMkBindings bindings args
    | _ => TransM.error s!"translateProcBindings expects a comma separated list: {repr bop}"
  let (inputs, outputs) := partitionBindings params.toList
  -- Body scope: bind every parameter once in original declaration order — the
  -- body's de Bruijn indices are assigned against that order, not the
  -- input/output partition.
  let param_bindings := params.map (fun (id, ty, _) =>
    LExpr.read translateLoc id ty)
  return (inputs, outputs, { bindings with boundVars := bindings.boundVars ++ param_bindings })

/-- The opaque flag of a procedure body: `true` when the optional `opaque` mark is present. -/
def translateOptionOpaque (arg : Arg) : TransM Bool := do
  let .option _ opq := arg
    | TransM.error s!"translateOptionOpaque unexpected {repr arg}"
  match opq with
  | some f =>
    let _ ← checkOpArg f q`Core.opaque_mark 0
    return true
  | none => return false

def translateProcedure (p : Program) (bindings : TransBindings) (op : Operation) :
  TransM (Core.Decl × TransBindings) := do
  let _ ← @checkOp (Core.Decl × TransBindings) op q`Core.command_procedure 7
  let annotsArg := op.args[0]!
  let pname ← translateIdent Core.CoreIdent op.args[1]!
  let typeArgs ← translateTypeArgs op.args[2]!
  let origBindings := bindings
  let (sig, ret, bindings) ← translateProcBindings bindings op.args[3]!
  let .option _ speca := op.args[4]!
    | TransM.error s!"translateProcedure spec. expected here: {repr op.args[4]!}"
  let (requires, ensures) ←
    if speca.isSome then translateProcSpec p pname sig ret bindings speca.get! else pure ([], [])
  let opq ← translateOptionOpaque op.args[5]!
  let .option _ bodya := op.args[6]!
    | TransM.error s!"translateProcedure body expected here: {repr op.args[6]!}"
  -- A procedure without a body is abstract, and so opaque, with or without the mark.
  let (body, bindings) ← if bodya.isSome then
      let (ss, bindings) ← translateBlock p bindings bodya.get!
      hoistTypeDecls pname.name bodya.get!
      pure (Imperative.Body.structured ss opq, bindings)
    else pure (.abstract, bindings)
  let origBindings := { origBindings with gen := bindings.gen }
  let md ← getMetaDataWithAnn op annotsArg
  return (.proc { header := { name := pname,
                              typeArgs := typeArgs.toList,
                              inputs := sig,
                              outputs := ret },
                  spec := { preconditions := requires,
                            postconditions := ensures },
                  body := body
                }
                md,
          origBindings)

---------------------------------------------------------------------

/-- Translate a top-level block command as a nameless parameterless procedure -/
def translateBlockCommand (p : Program) (bindings : TransBindings) (op : Operation) :
  TransM (Core.Decl × TransBindings) := do
  let _ ← @checkOp (Core.Decl × TransBindings) op q`Core.command_block 1
  -- Same scoping rule as the loop body above.
  let (body, blockBindings) ← translateBlock p bindings op.args[0]!
  hoistTypeDecls "" op.args[0]!
  let md ← getOpMetaData op
  return (.proc { header := { name := "",
                              typeArgs := [],
                              inputs := [],
                              outputs := [] },
                  spec := { preconditions := [],
                            postconditions := [] },
                  body := .structured body false
                }
                md,
          { bindings with gen := blockBindings.gen })

---------------------------------------------------------------------

/-- Translate a transfer command from the CFG syntax -/

private instance : Inhabited TransBindings := ⟨{}⟩
private instance : Inhabited (Imperative.TransferCmd String Core.Expression) := ⟨.finish .empty⟩
private instance : Inhabited (Imperative.BasicBlock String
    Core.Command Core.Expression) := ⟨{ cmds := [], transfer := .finish .empty }⟩
private instance : Inhabited (Imperative.CFG String (Imperative.BasicBlock String Core.Command Core.Expression)) := ⟨⟨"", []⟩⟩

partial def translateTransfer (p : Program) (bindings : TransBindings) (arg : Arg) :
  TransM (Imperative.TransferCmd String Core.Expression) := do
  let .op op := arg
    | TransM.error s!"translateTransfer expected op {repr arg}"
  let md ← getOpMetaData op
  match op.name with
  | q`Core.transfer_goto =>
    let label ← translateLabelName op.args[0]!
    return .condGoto (Lambda.LExpr.boolConst translateLoc Bool.true) label label md
  | q`Core.transfer_nondet_goto =>
    let label1 ← translateLabelName op.args[0]!
    let label2 ← translateLabelName op.args[1]!
    return .nondetGoto label1 label2 md
  | q`Core.transfer_cond_goto =>
    let cond ← translateExpr p bindings op.args[0]!
    let lt ← translateLabelName op.args[1]!
    let lf ← translateLabelName op.args[2]!
    return .condGoto cond lt lf md
  | q`Core.transfer_return =>
    return .finish md
  | _ => TransM.error s!"translateTransfer: unknown transfer {repr op.name}"

/-- Translate a single CFG block.

    The block's annotations become its metadata (`BasicBlock.md`). Only the
    explicit annotations are stored: unlike a statement, a block gets no derived
    `provenance` entry (its source location is on its transfer), so an
    unannotated block has empty metadata. Expression values are translated in the
    bindings in scope at the start of the block. -/
partial def translateCFGBlock (p : Program) (bindings : TransBindings) (arg : Arg) :
  TransM (String × Imperative.BasicBlock String
    Core.Command Core.Expression × TransBindings) := do
  let .op op := arg
    | TransM.error s!"translateCFGBlock expected op {repr arg}"
  let blockMd ← translateOptMetadataAnn op.args[0]! (some (translateExpr p bindings))
  let label ← translateLabelName op.args[1]!
  -- `cfg_cmds_nil` has no commands; `cfg_cmds` holds a non-empty sequence.
  let stmts : Array Arg ← match op.args[2]! with
    | .op cmdsOp =>
      match cmdsOp.name with
      | q`Core.cfg_cmds_nil => pure #[]
      | q`Core.cfg_cmds =>
        match cmdsOp.args[0]! with
        | .seq _ _ arr => pure arr
        | other => TransM.error s!"translateCFGBlock: expected command sequence, got {repr other}"
      | _ => TransM.error s!"translateCFGBlock: unknown commands op {repr cmdsOp.name}"
    | other => TransM.error s!"translateCFGBlock: expected commands op, got {repr other}"
  let mut cmds : Array Core.Command := #[]
  let mut bindings := bindings
  for s in stmts do
    -- Skip empty/null args
    if let .op _ := s then
      let (translated, bindings') ← translateStmt p bindings s
      bindings := bindings'
      for stmt in translated do
        match stmt with
        | .cmd c => cmds := cmds.push c
        | _ => TransM.error s!"translateCFGBlock: only commands allowed in CFG blocks, got statement"
  let transfer ← translateTransfer p bindings op.args[3]!
  return (label, { cmds := cmds.toList, transfer, md := blockMd }, bindings)

/-- Translate a list of CFG blocks -/
partial def translateCFGBlocks (p : Program) (bindings : TransBindings) (arg : Arg) :
  TransM (List (String × Imperative.BasicBlock String
    Core.Command Core.Expression) × TransBindings) := do
  let .op op := arg
    | TransM.error s!"translateCFGBlocks expected op {repr arg}"
  match op.name with
  | q`Core.cfg_blocks_one =>
    let (label, blk, bindings) ← translateCFGBlock p bindings op.args[0]!
    return ([(label, blk)], bindings)
  | q`Core.cfg_blocks_cons =>
    let (label, blk, bindings) ← translateCFGBlock p bindings op.args[0]!
    let (rest, bindings) ← translateCFGBlocks p bindings op.args[1]!
    return ((label, blk) :: rest, bindings)
  | _ => TransM.error s!"translateCFGBlocks: unknown {repr op.name}"

/-- Translate a CFG body -/
partial def translateCFGBody (p : Program) (bindings : TransBindings) (arg : Arg) :
  TransM (Imperative.CFG String (Imperative.BasicBlock String Core.Command Core.Expression) × TransBindings) := do
  let .op op := arg
    | TransM.error s!"translateCFGBody expected op {repr arg}"
  let entry ← translateLabelName op.args[0]!
  let (blocks, bindings) ← translateCFGBlocks p bindings op.args[1]!
  return ({ entry := entry, blocks := blocks }, bindings)

/-- Translate a procedure with CFG body -/
def translateCFGProcedure (p : Program) (bindings : TransBindings) (op : Operation) :
  TransM (Core.Decl × TransBindings) := do
  let _ ← @checkOp (Core.Decl × TransBindings) op q`Core.command_cfg_procedure 7
  let annotsArg := op.args[0]!
  let pname ← translateIdent Core.CoreIdent op.args[1]!
  let typeArgs ← translateTypeArgs op.args[2]!
  let origBindings := bindings
  let (sig, ret, bindings) ← translateProcBindings bindings op.args[3]!
  let .option _ speca := op.args[4]!
    | TransM.error s!"translateCFGProcedure spec expected: {repr op.args[4]!}"
  let (requires, ensures) ←
    if speca.isSome then translateProcSpec p pname sig ret bindings speca.get! else pure ([], [])
  let opq ← translateOptionOpaque op.args[5]!
  let (cfg, bindings) ← translateCFGBody p bindings op.args[6]!
  hoistTypeDecls pname.name op.args[6]!
  let origBindings := { origBindings with gen := bindings.gen }
  let md ← getMetaDataWithAnn op annotsArg
  return (.proc { header := { name := pname,
                              typeArgs := typeArgs.toList,
                              inputs := sig,
                              outputs := ret },
                  spec := { preconditions := requires,
                            postconditions := ensures },
                  body := .cfg cfg opq
                }
                md,
          origBindings)

/-- Translate a `command_recprocdefs` block into its members in order, each a procedure
    declaration translated as the procedure command it is written like, with its own annotations.
    Each member's metadata also gets the block's annotations and the block tag, the name of the
    first member. -/
private def translateProcBlock (p : Program) (bindings : TransBindings) (op : Operation) :
    TransM (Array Core.Decl × TransBindings) := do
  let _ ← @checkOp (Array Core.Decl × TransBindings) op q`Core.command_recprocdefs 2
  let annotsArg := op.args[0]!
  let .seq _ _ members := op.args[1]!
    | TransM.error s!"translateProcBlock expected sequence: {repr op.args[1]!}"
  if members.size == 0 then
    TransM.error "Procedure block must contain at least one procedure"
  let blockMd ← getMetaDataWithAnn op annotsArg
  let annots := blockMd.filter (·.fld != Imperative.MetaData.provenanceField)
  let mut bindings := bindings
  let mut procs : Array (Core.Procedure × Imperative.MetaData Core.Expression) := #[]
  for m in members do
    let .op mop := m
      | TransM.error s!"translateProcBlock expected a procedure: {repr m}"
    let asCommand (name : QualifiedIdent) : Operation := { mop with name := name }
    let before := (← StateT.get).hoistedTypeDecls
    (fun s => ((), { s with hoistedTypeDecls := [] }) : TransM Unit)
    let (decl, bindings') ← match mop.name with
      | q`Core.recproc_decl =>
        translateProcedure p bindings (asCommand q`Core.command_procedure)
      | q`Core.recproc_cfg_decl =>
        translateCFGProcedure p bindings (asCommand q`Core.command_cfg_procedure)
      | _ => TransM.error s!"translateProcBlock expected a procedure: {repr mop}"
    let .proc q md := decl
      | TransM.error s!"translateProcBlock expected a procedure: {repr mop}"
    fun s => ((), { s with hoistedTypeDecls := before ++ s.hoistedTypeDecls })
    procs := procs.push (q, md)
    bindings := bindings'
  let tag := match procs[0]? with
    | some (q, _) => q.header.name.name
    | none => ""
  return (procs.map fun (q, md) => (Core.Decl.proc q (md ++ annots)).withProcBlockTag tag,
    bindings)

---------------------------------------------------------------------

def translateOptionInline (arg : Arg) : TransM (Array Strata.DL.Util.FuncAttr) := do
  let .option _ inline := arg
    | TransM.error s!"translateOptionInline unexpected {repr arg}"
  match inline with
  | some f =>
    let _ ← checkOpArg f q`Core.inline 0
    return #[.inline]
  | none => return #[]

/-- Record a constant declaration, making its name available to the declarations
that follow. -/
private def constantDecl (decl : Core.Decl) (bindings : TransBindings) :
  Core.Decl × TransBindings :=
  (decl, { bindings with freeVars := bindings.freeVars.push decl })

/--
Translate `const x : T;`, a constant whose value is left unspecified.

It elaborates to a nullary function without a body, so `x` is constrained only
by whatever axioms mention it.
-/
def translateConstantDecl (bindings : TransBindings) (op : Operation) :
  TransM (Core.Decl × TransBindings) := do
  let _ ← @checkOp (Core.Decl × TransBindings) op q`Core.command_constdecl 3
  let annotsArg := op.args[0]!
  let cname ← translateIdent Core.CoreIdent op.args[1]!
  let ret ← translateLMonoTy bindings op.args[2]!
  let md ← getMetaDataWithAnn op annotsArg
  return constantDecl (.const cname ret (md := md)) bindings

/--
Translate `const x : T := v;`, a constant declared together with its value.

It elaborates to a nullary function whose body is `v`, so the value is available
to the type checker and to symbolic evaluation without an SMT-level axiom
relating `x` to `v`. As for a function definition, the body is substituted at
each use only when the declaration is marked `inline`.

Like `const x : T;`, this form takes no type arguments: a constant is
monomorphic. Write a polymorphic nullary value with `function` syntax instead.
-/
def translateConstantDef (p : Program) (bindings : TransBindings) (op : Operation) :
  TransM (Core.Decl × TransBindings) := do
  let _ ← @checkOp (Core.Decl × TransBindings) op q`Core.command_constdef 5
  let annotsArg := op.args[0]!
  let cname ← translateIdent Core.CoreIdent op.args[1]!
  let ret ← translateLMonoTy bindings op.args[2]!
  let body ← translateExpr p bindings op.args[3]!
  let attr ← translateOptionInline op.args[4]!
  let md ← getMetaDataWithAnn op annotsArg
  return constantDecl (.const cname ret (value := some body) (attr := attr) (md := md)) bindings

---------------------------------------------------------------------

def translateAxiom (p : Program) (bindings : TransBindings) (op : Operation) :
  TransM (Core.Decl × TransBindings) := do
  let _ ← @checkOp (Core.Decl × TransBindings) op q`Core.command_axiom 3
  let annotsArg := op.args[0]!
  let (l, bindings) ← nextLabel "axiom" .axiom_def op.args[1]! bindings
  let e ← translateExpr p bindings op.args[2]!
  let md ← getMetaDataWithAnn op annotsArg
  return (.ax (Core.Axiom.mk l e) md, bindings)

/-- Translate an optional `DeclLabel`, the name in front of a parameter list. -/
def translateOptionDeclLabel? (arg : Arg) : TransM (Option String) := do
  translateOption (fun maybe_arg => do
                    match maybe_arg with
                    | none => return none
                    | some lop => let args ← checkOpArg lop q`Core.declLabel 1
                                  return some (← translateIdent String args[0]!))
                  arg

/--
Translate the name and proposition of `axiom` or `lemma` written with a
parameter list, `[name] (x : T, ...) { triggers }: e`, into the name and
`forall x : T, ... :: { triggers } e`. `args` holds the label, the parameter
list, the triggers and the proposition, in that order.
-/
def translateParamsProposition (p : Program) (bindings : TransBindings)
    (namePrefix : String) (args : Array Arg) :
    TransM (String × Core.Expression.Expr × TransBindings) := do
  let defaultName := s!"{namePrefix}_{getGenCount .axiom_def bindings.gen}"
  let bindings := incrNum .axiom_def bindings
  let l := (← translateOptionDeclLabel? args[0]!).getD defaultName
  let triggers ← translateOption (fun t => pure t) args[2]!
  let e ← translateQuantifier .all p bindings args[1]! triggers args[3]!
  return (l, e, bindings)

def translateAxiomParams (p : Program) (bindings : TransBindings) (op : Operation) :
  TransM (Core.Decl × TransBindings) := do
  let _ ← @checkOp (Core.Decl × TransBindings) op q`Core.command_axiom_params 5
  let (l, e, bindings) ← translateParamsProposition p bindings "axiom" (op.args.extract 1 5)
  let md ← getMetaDataWithAnn op op.args[0]!
  return (.ax (Core.Axiom.mk l e) md, bindings)

def translateLemma (p : Program) (bindings : TransBindings) (op : Operation) :
  TransM (Core.Decl × TransBindings) := do
  let _ ← @checkOp (Core.Decl × TransBindings) op q`Core.command_lemma 3
  let (l, bindings) ← nextLabel "lemma" .axiom_def op.args[1]! bindings
  let e ← translateExpr p bindings op.args[2]!
  let md ← getMetaDataWithAnn op op.args[0]!
  return (.lemma { name := l, e } md, bindings)

def translateLemmaTypeArgs (p : Program) (bindings : TransBindings) (op : Operation) :
  TransM (Core.Decl × TransBindings) := do
  let _ ← @checkOp (Core.Decl × TransBindings) op q`Core.command_lemma_targs 4
  let defaultName := s!"lemma_{getGenCount .axiom_def bindings.gen}"
  let bindings := incrNum .axiom_def bindings
  let l := (← translateOptionDeclLabel? op.args[1]!).getD defaultName
  let typeArgs ← translateTypeArgs (.option default (some op.args[2]!))
  let e ← translateExpr p bindings op.args[3]!
  let md ← getMetaDataWithAnn op op.args[0]!
  return (.lemma { name := l, typeArgs := typeArgs.toList, e } md, bindings)

def translateLemmaParams (p : Program) (bindings : TransBindings) (op : Operation) :
  TransM (Core.Decl × TransBindings) := do
  let _ ← @checkOp (Core.Decl × TransBindings) op q`Core.command_lemma_params 6
  let typeArgs ← translateTypeArgs op.args[2]!
  let (l, e, bindings) ← translateParamsProposition p bindings "lemma"
    #[op.args[1]!, op.args[3]!, op.args[4]!, op.args[5]!]
  let md ← getMetaDataWithAnn op op.args[0]!
  return (.lemma { name := l, typeArgs := typeArgs.toList, e } md, bindings)

def translateDistinct (p : Program) (bindings : TransBindings) (op : Operation) :
  TransM (Core.Decl × TransBindings) := do
  let _ ← @checkOp (Core.Decl × TransBindings) op q`Core.command_distinct 3
  let annotsArg := op.args[0]!
  let (l, bindings) ← nextLabel "axiom_distinct" .axiom_def op.args[1]! bindings
  let es ← translateCommaSep (translateExpr p bindings) op.args[2]!
  if !(es.all LExpr.isOp) then
    TransM.error s!"arguments to `distinct` must all be constant names: {es}"
  let md ← getMetaDataWithAnn op annotsArg
  return (.distinct l es.toList md, bindings)

---------------------------------------------------------------------

inductive FnInterp where
  | Definition
  | Declaration
  deriving Repr

def translateFunction (status : FnInterp) (p : Program) (bindings : TransBindings) (op : Operation) :
  TransM (Core.Decl × TransBindings) := do
  let _ ←
    match status with
    | .Definition           => @checkOp (Core.Decl × TransBindings) op q`Core.command_fndef     8
    | .Declaration          => @checkOp (Core.Decl × TransBindings) op q`Core.command_fndecl    5
  let annotsArg := op.args[0]!
  let fname ← translateIdent Core.CoreIdent op.args[1]!
  let typeArgs ← translateTypeArgs op.args[2]!
  let sig ← translateBindings bindings op.args[3]!
  let ret ← translateLMonoTy bindings op.args[4]!
  let opLoc := ExprSourceLoc.ofUriRange (← getUri) op.ann
  let in_bindings := (sig.map (fun (v, ty) => (LExpr.read opLoc v ty))).toArray
  let orig_bbindings := bindings.boundVars
  let bbindings := bindings.boundVars ++ in_bindings
  let bindings := { bindings with boundVars := bbindings }
  let (preconds, body, inline?) ← match status with
    | .Definition =>
      let preconds ← translateFnPreconds p fname bindings op.args[5]!
      let e ← translateExpr p bindings op.args[6]!
      let inline? ← translateOptionInline op.args[7]!
      pure (preconds, some e, inline?)
    | .Declaration => pure ([], none, #[])
  let md ← getMetaDataWithAnn op annotsArg
  let decl := .func { name := fname,
                      typeArgs := typeArgs.toList,
                      isRecursive := false,
                      inputs := sig,
                      output := ret,
                      body := body,
                      attr := inline?,
                      preconditions := preconds } md
  return (decl,
          { bindings with
            boundVars := orig_bbindings,
            freeVars := bindings.freeVars.push decl })

---------------------------------------------------------------------
-- Mutual recursive function translation
-- Follows the same pattern as translateDatatypes:
-- 1. First pass: collect names, allocate placeholder fvars
-- 2. Second pass: translate bodies with all placeholders in scope
-- 3. Build combined recFuncBlock decl
-- 4. Set each function's fvar index to the combined decl

/--
Translate a single function within a mutual recursive block.
`fnOp` is a `recfn_decl` operation.
`preBindings` has placeholder fvars for all functions in the block.
`siblingExprs` contains the opExpr for each preceding sibling (for bvar resolution).
-/
partial def translateRecFnDecl (p : Program) (preBindings : TransBindings)
    (fnOp : Operation) (siblingExprs : Array Core.Expression.Expr) :
    TransM Core.Function := do
  let _ ← @checkOp Core.Function fnOp q`Core.recfn_decl 7
  let fname ← translateIdent Core.CoreIdent fnOp.args[0]!
  let typeArgs ← translateTypeArgs fnOp.args[1]!
  let (sig, casesIdx) ← translateBindingsWithCases preBindings fnOp.args[2]!
  let ret ← translateLMonoTy preBindings fnOp.args[3]!
  let fnLoc := ExprSourceLoc.ofUriRange (← getUri) fnOp.ann
  let in_bindings := (sig.map (fun (v, ty) => (LExpr.read fnLoc v ty))).toArray
  -- Build boundVars matching the DDM elaborator's typing context.
  -- @[declareFn] accumulates sibling bvars across NewlineSepBy children.
  -- Self-reference goes through fvar (from @[preRegisterFunctions]), not bvar.
  let tyArgPlaceholders := typeArgs.map fun (ta : TyIdentifier) =>
    LExpr.op fnLoc (ta : Core.CoreIdent) .none
  let bbindings := preBindings.boundVars ++ siblingExprs ++ tyArgPlaceholders ++ in_bindings
  let bodyBindings := { preBindings with boundVars := bbindings }
  let casesAttr := match casesIdx with
    | some i => #[Strata.DL.Util.FuncAttr.inlineIfConstr i]
    | none => #[Strata.DL.Util.FuncAttr.inlineIfAllValues]
  let preconds ← translateFnPreconds p fname bodyBindings fnOp.args[4]!
  let measure ← translateMeasure p bodyBindings fnOp.args[5]!
  let body ← translateExpr p bodyBindings fnOp.args[6]!
  return { name := fname, typeArgs := typeArgs.toList, isRecursive := true,
           inputs := sig, output := ret, body := some body,
           attr := casesAttr, preconditions := preconds,
           measure := measure }

/--
Translate a `command_recfndefs` block (one or more mutually recursive functions).
-/
partial def translateRecFuncBlock (p : Program) (bindings : TransBindings) (op : Operation) :
    TransM (Core.Decl × TransBindings) := do
  let _ ← @checkOp (Core.Decl × TransBindings) op q`Core.command_recfndefs 2
  let annotsArg := op.args[0]!

  let .seq _ _ declarations := op.args[1]!
    | TransM.error s!"translateRecFuncBlock expected sequence: {repr op.args[1]!}"

  let fnOps := declarations.filterMap fun arg =>
    match arg with
    | .op op => if op.name == q`Core.recfn_decl then some op else none
    | _ => none

  if fnOps.size == 0 then
    TransM.error "Recursive function block must contain at least one function"
  else
    -- First pass: allocate placeholder fvars
    let mut bindingsWithPlaceholders := bindings
    for fnOp in fnOps do
      let fname ← translateIdent Core.CoreIdent fnOp.args[0]!
      let sig ← translateBindings bindingsWithPlaceholders fnOp.args[2]!
      let ret ← translateLMonoTy bindingsWithPlaceholders fnOp.args[3]!
      let placeholder : Core.Function := {
        name := fname, typeArgs := [], inputs := sig, output := ret,
        body := none, isRecursive := true }
      let placeholderDecl := Core.Decl.recFuncBlock [placeholder] .empty
      bindingsWithPlaceholders := { bindingsWithPlaceholders with
        freeVars := bindingsWithPlaceholders.freeVars.push placeholderDecl }

    -- Second pass: translate each function body with all placeholders in scope.
    -- @[declareFn] accumulates bvars across siblings, so the i-th function's
    -- body sees the preceding i siblings as bvars.
    let (funcsRev, _) ← fnOps.foldlM (init := ([], #[])) fun (acc, siblings) fnOp => do
      let func ← translateRecFnDecl p bindingsWithPlaceholders fnOp siblings
      pure (func :: acc, siblings.push func.opExpr)
    let funcs := funcsRev.reverse

    let md ← getMetaDataWithAnn op annotsArg
    let decl := Core.Decl.recFuncBlock funcs md

    -- Replace placeholder freeVars with the real combined decl.
    let mut finalBindings := bindings
    for i in [:fnOps.size] do
      let idx := bindings.freeVars.size + i
      if idx < finalBindings.freeVars.size then
        finalBindings := { finalBindings with
          freeVars := finalBindings.freeVars.set! idx decl }
      else
        finalBindings := { finalBindings with
          freeVars := finalBindings.freeVars.push decl }

    return (decl, finalBindings)

---------------------------------------------------------------------

/--
Information about a single constructor extracted during translation.
This is the Strata Core-specific version of `ConstructorInfo` from AST.lean,
with types translated from `TypeExpr` to `LMonoTy`.
-/
structure TransConstructorInfo where
  /-- Constructor name -/
  name : Core.CoreIdent
  /-- Fields as (fieldName, fieldType) pairs with translated types -/
  fields : Array (Core.CoreIdent × LMonoTy)
  deriving Repr

/--
Translate constructor information from AST.ConstructorInfo to TransConstructorInfo.
-/
private def translateConstructorInfo (bindings : TransBindings) (info : ConstructorInfo) :
    TransM TransConstructorInfo := do
  let fields ← info.fields.mapM fun (fieldName, fieldType) => do
    let translatedType ← translateLMonoTy bindings (.type fieldType)
    return (fieldName, translatedType)
  return { name := info.name, fields := fields }

/--
Extract and translate constructor information from a constructor list argument.

**Parameters:**
- `p`: The DDM Program (provides dialect map for annotation lookup)
- `bindings`: Current translation bindings (for type variable resolution)
- `arg`: The constructor list argument from the parsed datatype command
-/
def translateConstructorList (p : Program) (bindings : TransBindings) (arg : Arg) :
    TransM (Array TransConstructorInfo) := do
  let constructorInfos ← match extractConstructorInfo p.dialects arg with
    | .ok info => pure info
    | .error e => TransM.error s!"Constructor extraction error: {e}"
  constructorInfos.mapM (translateConstructorInfo bindings)

---------------------------------------------------------------------
-- Common helpers for datatype translation

/--
Extract type arguments from a datatype's optional bindings argument.
-/
def translateDatatypeTypeArgs (bindings : TransBindings) (arg : Arg) (errorContext : String) :
    TransM (List TyIdentifier × TransBindings) :=
  translateOption
    (fun maybearg => do
      match maybearg with
      | none => pure ([], bindings)
      | some arg =>
        let bargs ← checkOpArg arg q`Core.mkBindings 1
        match bargs[0]! with
        | .seq _ .comma args =>
          let (arr, bindings) ← translateTypeBindings bindings args
          return (arr.toList, bindings)
        | _ => TransM.error s!"{errorContext} expects a comma separated list: {repr bargs[0]!}")
    arg

/--
Create a placeholder LDatatype for recursive type references.
-/
def mkPlaceholderLDatatype (name : String) (typeArgs : List TyIdentifier) : LDatatype Unit :=
  { name := name
    typeArgs := typeArgs
    constrs := [{ name := name, args := [], testerName := "" }]
    constrs_ne := by simp }

/--
Filter factory function declarations to extract constructor, tester, and field accessor decls
for a single datatype.
-/
def filterDatatypeDecls (ldatatype : LDatatype Unit) (funcDecls : List Core.Decl) :
    List Core.Decl × List Core.Decl × List Core.Decl × List Core.Decl :=
  let constructorNames := ldatatype.constrs.map fun c => c.name.name
  let testerNames := ldatatype.constrs.map fun c => c.testerName
  let fieldAccessorNames := ldatatype.constrs.foldl (fun acc c =>
    acc ++ (c.args.map fun (fieldName, _) => Lambda.destructorFuncName ldatatype fieldName)) []
  let unsafeFieldAccessorNames := ldatatype.constrs.foldl (fun acc c =>
    acc ++ (c.args.map fun (fieldName, _) => Lambda.unsafeDestructorFuncName ldatatype fieldName)) []

  let filterByNames (names : List String) := funcDecls.filter fun decl =>
    match decl with | .func f _ => names.contains f.name.name | _ => false

  (filterByNames constructorNames, filterByNames testerNames,
   filterByNames fieldAccessorNames, filterByNames unsafeFieldAccessorNames)

/--
Build LConstr list from TransConstructorInfo array.
-/
def buildLConstrs (datatypeName : String) (constructors : Array TransConstructorInfo) :
    List (LConstr Unit) :=
  let testerPattern : Array NamePatternPart := #[.datatype, .literal "..is", .constructor]
  constructors.toList.map fun constr =>
    let testerName := expandNamePattern testerPattern datatypeName (some constr.name.name)
    { name := constr.name
      args := constr.fields.toList.map fun (fieldName, fieldType) => (fieldName, fieldType)
      testerName := testerName }

/--
Generate factory function declarations from a list of LDatatypes.
-/
def genDatatypeFactory (ldatatypes : List (LDatatype Unit)) :
    TransM (List Core.Decl) := do
  let factory ← match genBlockFactory ldatatypes (T := Core.CoreLParams) with
    | .ok f => pure f
    | .error e => TransM.error s!"Failed to generate datatype factory: {e}"
  -- These decls exist for name resolution only; evaluation re-derives the
  -- factory (with concreteEval) from the `.data` decl via genBlockFactory,
  -- so projecting concreteEval away here loses nothing.
  return factory.toArray.toList.map fun func => Core.Decl.func func.toFunc .empty

---------------------------------------------------------------------

/--
Translate a datatype block (one or more datatype declarations).
The `@[preRegisterTypes]` metadata on `command_datatypes` ensures that
type names are pre-registered in the DDM GlobalContext before processing.
-/
def translateDatatypes (p : Program) (bindings : TransBindings) (op : Operation) :
    TransM (Core.Decl × TransBindings) := do
  let _ ← @checkOp (Core.Decls × TransBindings) op q`Core.command_datatypes 2
  let annotsArg := op.args[0]!

  let .seq _ _ declarations := op.args[1]!
    | TransM.error s!"translateDatatypes expected sequence: {repr op.args[1]!}"

  let datatypeOps := declarations.filterMap fun arg =>
    match arg with
    | .op op => if op.name == q`Core.datatype_decl then some op else none
    | _ => none

  if datatypeOps.size == 0 then
    TransM.error "Datatype block must contain at least one datatype"
  else
    -- First pass: collect all datatype names and type args, allocate placeholders
    let mut datatypeInfos : Array (String × List TyIdentifier × Nat) := #[]
    let mut bindingsWithPlaceholders := bindings

    for dtOp in datatypeOps do
      let datatypeName ← translateIdent String dtOp.args[0]!
      let (typeArgs, _) ← translateDatatypeTypeArgs bindings dtOp.args[1]! "translateDatatypes"

      let existingIdx := bindings.freeVars.findIdx? fun decl =>
        match decl with
        | .type t _ => t.names.contains datatypeName
        | _ => false

      let placeholderDecl := Core.Decl.type (.data [mkPlaceholderLDatatype datatypeName typeArgs]) .empty
      match existingIdx with
      | some i =>
        datatypeInfos := datatypeInfos.push (datatypeName, typeArgs, i)
        bindingsWithPlaceholders := { bindingsWithPlaceholders with
          freeVars := bindingsWithPlaceholders.freeVars.set! i placeholderDecl }
      | none =>
        let idx := bindingsWithPlaceholders.freeVars.size
        datatypeInfos := datatypeInfos.push (datatypeName, typeArgs, idx)
        bindingsWithPlaceholders := { bindingsWithPlaceholders with
          freeVars := bindingsWithPlaceholders.freeVars.push placeholderDecl }

    -- Second pass: translate all constructors with all placeholders in scope
    let ldatatypes ← (datatypeOps.zip datatypeInfos).toList.mapM fun (dtOp, (datatypeName, typeArgs, _idx)) => do
      -- Re-translate type args to populate boundTypeVars for this datatype.
      -- The first pass already translated them but only to collect names/args;
      -- we need per-datatype bindings here so constructors resolve type vars correctly.
      let (_, dtBindings) ← translateDatatypeTypeArgs bindingsWithPlaceholders dtOp.args[1]! "translateDatatypes"
      let constructors ← translateConstructorList p dtBindings dtOp.args[2]!
      if h : constructors.size == 0 then
        TransM.error s!"Datatype {datatypeName} must have at least one constructor"
      else
        let lConstrs := buildLConstrs datatypeName constructors
        have constrs_ne : lConstrs.length != 0 := by
          simp only [buildLConstrs, List.map_id_fun', id_eq, List.length_map, Array.length_toList, bne_iff_ne, ne_eq,
    Array.size_eq_zero_iff, lConstrs]
          intro heq; subst_vars; apply h; rfl
        pure { name := datatypeName, typeArgs := typeArgs, constrs := lConstrs, constrs_ne := constrs_ne }

    let allFuncDecls ← genDatatypeFactory ldatatypes

    let md ← getMetaDataWithAnn op annotsArg
    let typeDecl := Core.Decl.type (.data ldatatypes) md

    let mut finalBindings := bindings

    for (_datatypeName, _typeArgs, idx) in datatypeInfos do
      if idx < finalBindings.freeVars.size then
        finalBindings := { finalBindings with
          freeVars := finalBindings.freeVars.set! idx typeDecl }
      else
        finalBindings := { finalBindings with
          freeVars := finalBindings.freeVars.push typeDecl }

    for ldatatype in ldatatypes do
      let (constructorDecls, testerDecls, fieldAccessorDecls, unsafeFieldAccessorDecls) := filterDatatypeDecls ldatatype allFuncDecls
      for d in constructorDecls ++ testerDecls ++ fieldAccessorDecls ++ unsafeFieldAccessorDecls do
        finalBindings := { finalBindings with freeVars := finalBindings.freeVars.push d }

    return (typeDecl, finalBindings)

---------------------------------------------------------------------

partial def translateCoreDecls (p : Program) (bindings : TransBindings) :
  TransM Core.Decls := do
  let mut acc : Array Core.Decl := #[]
  let mut hoisted : Array Core.Decl := #[]
  let mut bindings := bindings
  for i in [:p.commands.size] do
    let op := p.commands[i]!
    (fun s => ((), { s with hoistedTypeDecls := [] }) : TransM Unit)
    if op.name == q`Core.command_recprocdefs then
      let (decls, bindings') ← translateProcBlock p bindings op
      hoisted := hoisted ++ (← StateT.get).hoistedTypeDecls.toArray
      acc := acc ++ decls
      bindings := bindings'
      continue
    let (decl, bindings') ←
      match op.name with
      | q`Core.command_datatypes =>
        translateDatatypes p bindings op
      | q`Core.command_constdecl =>
        translateConstantDecl bindings op
      | q`Core.command_constdef =>
        translateConstantDef p bindings op
      | q`Core.command_typedecl =>
        translateTypeDecl bindings op
      | q`Core.command_typesynonym =>
        translateTypeSynonym bindings op
      | q`Core.command_axiom =>
        translateAxiom p bindings op
      | q`Core.command_axiom_params =>
        translateAxiomParams p bindings op
      | q`Core.command_lemma =>
        translateLemma p bindings op
      | q`Core.command_lemma_params =>
        translateLemmaParams p bindings op
      | q`Core.command_lemma_targs =>
        translateLemmaTypeArgs p bindings op
      | q`Core.command_distinct =>
        translateDistinct p bindings op
      | q`Core.command_procedure =>
        translateProcedure p bindings op
      | q`Core.command_fndef =>
        translateFunction .Definition p bindings op
      | q`Core.command_fndecl =>
        translateFunction .Declaration p bindings op
      | q`Core.command_recfndefs =>
        translateRecFuncBlock p bindings op
      | q`Core.command_block =>
        translateBlockCommand p bindings op
      | q`Core.command_cfg_procedure =>
        translateCFGProcedure p bindings op
      | _ => TransM.error s!"translateCoreDecls unimplemented for {repr op}"
    -- The program-level declarations of the `type` declarations in the body of `decl` go at
    -- the start of the program, so that they precede every use, including uses that
    -- procedure inlining copies into a caller declared before `decl`.
    hoisted := hoisted ++ (← StateT.get).hoistedTypeDecls.toArray
    acc := acc.push decl
    bindings := bindings'
  return (hoisted ++ acc).toList

/-- The names of the types that the commands of `p` declare (`type`, synonym and `datatype`
    commands), declared before or after any procedure: a body type may reuse none of them. -/
def programTypeNames (p : Program) : List String :=
  let ident : Arg → List String
    | .ident _ n => [n]
    | _ => []
  p.commands.toList.flatMap fun op =>
    if op.name == q`Core.command_typedecl || op.name == q`Core.command_typesynonym then
      ident op.args[1]!
    else if op.name == q`Core.command_datatypes then
      match op.args[1]! with
      | .seq _ _ ds => ds.toList.flatMap fun
          | .op d => if d.name == q`Core.datatype_decl then ident d.args[0]! else []
          | _ => []
      | _ => []
    else []

def translateProgram (p : Program) : TransM Core.Program := do
  fun s => ((), { s with globalContext := p.globalContext,
                         declaredTypeNames := programTypeNames p })
  let decls ← translateCoreDecls p {}
  return { decls := decls }

---------------------------------------------------------------------

end -- public section

end Strata
