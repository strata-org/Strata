/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataLaurel.Implementation.LaurelToCoreSchemaPass
public import StrataLaurel.Implementation.MapStmtExpr
public import StrataLaurel.Implementation.LaurelTypes
public import StrataLaurel.Implementation.CoreDefinitionsForLaurel
public import Strata.Languages.Cortex.Module
public import Strata.Languages.Cortex.Semantics
public import Strata.Languages.Cortex.Liveness
import StrataLaurel.Implementation.FilterPrelude
public import StrataCortex.Implementation.FunctionalizeCortex
public import Strata.Languages.Cortex.TypeCheck
import StrataLaurel.Implementation.LabelledJumps

namespace Cortex.FromLaurel

open Strata Strata.Laurel
open Imperative Lambda
open Cortex (Expr IRCmd MD LBlock mkFvar CortexExpression)

public section

structure Blk where
  label : String
  cmds : Array IRCmd := #[]
  region : Option Nat := none

structure Frame where
  name : String
  start : String
  stop : String
  finDepth : Nat

structure Final where
  body : StmtExprMd
  outer : Option Nat

structure HInfo where
  id : Nat
  binder : String
  target : String

structure CState where
  sealed : Array (String × LBlock × Option Nat) := #[]
  cur : Blk
  fresh : Nat := 0
  frames : List Frame := []
  /-- The blocks that a jump from outside them can reach, by label: those whose label no other
      block of the body carries. -/
  labelled : Std.HashMap String Frame := {}
  finals : List Final := []
  handlers : Array HInfo := #[]
  invariants : Array Cortex.LoopInvariants := #[]
  invariantCount : Nat := 0
  locals : Array (String × LTy) := #[]
  retLabel : String := "$return"
  outputs : List String := []
  procNames : Std.HashSet String := {}
  prelude : Std.HashSet String := {}
  twins : Std.HashSet String := {}
  twinTypes : Std.HashMap String Lambda.LMonoTy := {}
  twinObligations : Std.HashMap String (List FunctionalizeCortex.Obligation) := {}
  preludeProcs : List Strata.Laurel.Procedure := []
  composites : List CompositeType := []
  /-- The program's global variables. A procedure body refers to a global by its name, and
      `LowerGlobals` finds a procedure's reads and writes of a global by that name. -/
  globals : List Identifier := []
  uncheck : Bool := true
  /-- Whether the expression being translated is the condition of a postcondition, an `assert`,
      an `assume` or a loop invariant, where `old` is accepted. -/
  oldOk : Bool := false

abbrev CM := StateT CState TranslateM

def unsupported (src : FileRange) (what : String) : CM Unit :=
  emitDiagnostic (diagnosticFromSource src s!"Cortex does not support {what}" MessageKind.notYetImplemented)

def freshLabel (base : String) : CM String := do
  let s ← get
  set { s with fresh := s.fresh + 1 }
  return s!"{base}${s.fresh}"

def emit (c : IRCmd) : CM Unit :=
  modify fun s => { s with cur := { s.cur with cmds := s.cur.cmds.push c } }

def astMd (e : StmtExprMd) : MD := Cortex.MetaData.ofCore (astNodeToCoreMd e)

def identMd (i : Identifier) : MD := Cortex.MetaData.ofCore (identifierToCoreMd i)

def sealWith (tr : TransferCmd Cortex.Label CortexExpression) (next : String) : CM Unit :=
  modify fun s =>
    let blk : LBlock := { cmds := s.cur.cmds.toList, transfer := tr }
    { s with sealed := s.sealed.push (s.cur.label, blk, s.cur.region),
             cur := { label := next, region := s.cur.region } }

def jumpTo (l : String) : CM Unit := do
  sealWith (.jump l) (← freshLabel "$dead")

def fallInto (l : String) : CM Unit := sealWith (.jump l) l

def switchTo (l : String) : CM Unit := sealWith (.finish .empty) l

def idents (l : List String) : List Core.Expression.Ident := l.map fun n => ⟨n, ()⟩

def deadEnd : CM Unit := do
  sealWith (.finish .empty) (← freshLabel "$dead")

def setRegion (r : Option Nat) : CM Unit := do
  let l ← freshLabel "$region"
  fallInto l
  modify fun s => { s with cur := { s.cur with region := r } }

/-- The labelled blocks in statement position of `e`, each with the number of `finally` blocks
    that enclose it: a jump to one of them from a block it does not enclose runs those of the
    jump's `finally` blocks that do not enclose the target. A jump may leave a `while` body or a
    `try` arm but not enter one, so the target lies in a region enclosing the jump. A `finally`
    block is translated once for each way out of its `try`, so its blocks get their own starts
    and ends each time (`withFinallyLabels`) and are not listed here. -/
partial def statementBlockDepths (depth : Nat) (e : StmtExprMd) : List (String × Nat) :=
  match e.val with
  | .Block ss label _ _ => label.toList.map (·, depth) ++ ss.flatMap (statementBlockDepths depth)
  | .IfThenElse _ t f => statementBlockDepths depth t ++ (f.toList.flatMap (statementBlockDepths depth))
  | .While _ _ _ b _ => statementBlockDepths depth b
  | .Try b cs f =>
    let inner := if f.isSome then depth + 1 else depth
    statementBlockDepths inner b ++ cs.flatMap (statementBlockDepths inner ·.body)
  | _ => []

/-- A fixed start and end for each block of `body` that a jump it does not enclose can reach:
    the blocks in statement position whose label no other block carries. -/
def labelledFrames (body : StmtExprMd) (depth : Nat := 0) : CM (Std.HashMap String Frame) := do
  let counts := labelCounts body
  let mut m : Std.HashMap String Frame := {}
  for (l, depth) in statementBlockDepths depth body do
    if counts.getD l 0 == 1 then
      m := m.insert l { name := l, start := ← freshLabel s!"{l}$start", stop := ← freshLabel s!"{l}$end",
                        finDepth := depth }
  return m

/-- Run `k`, which translates the `finally` block `f`, with fresh starts and ends for the blocks
    of `f` that a jump they do not enclose can reach. -/
def withFinallyLabels (f : StmtExprMd) (k : CM Unit) : CM Unit := do
  let saved := (← get).labelled
  let fresh ← labelledFrames f (← get).finals.length
  modify fun s => { s with labelled := fresh.fold (fun m l fr => m.insert l fr) saved }
  k
  modify fun s => { s with labelled := saved }

def isPrimName (n : String) : Bool :=
  n == "int" || n == "bool" || n == "string" || n == "real"

partial def substHigh (σ : List (String × HighTypeMd)) (t : HighTypeMd) : HighTypeMd :=
  match t.val with
  | .UserDefined n => (σ.lookup n.text).getD t
  | .TVar n => (σ.lookup n.text).getD t
  | .Applied b args => { t with val := .Applied (substHigh σ b) (args.map (substHigh σ)) }
  | .TSet e => { t with val := .TSet (substHigh σ e) }
  | .TMap k v => { t with val := .TMap (substHigh σ k) (substHigh σ v) }
  | _ => t

partial def unfoldAlias (model : SemanticModel) (t : HighTypeMd) (fuel : Nat := 32) : HighTypeMd :=
  match fuel with
  | 0 => t
  | fuel + 1 =>
  match t.val with
  | .UserDefined n =>
    match model.get? n with
    | some (.typeAlias a) => unfoldAlias model a.target fuel
    | _ => t
  | .Applied b args =>
    match b.val with
    | .UserDefined n =>
      match model.get? n with
      | some (.typeAlias a) =>
        unfoldAlias model (substHigh ((a.typeArgs.map (·.text)).zip args) a.target) fuel
      | _ => { t with val := .Applied b (args.map (unfoldAlias model · fuel)) }
    | _ => t
  | .TSet e => { t with val := .TSet (unfoldAlias model e fuel) }
  | .TMap k v => { t with val := .TMap (unfoldAlias model k fuel) (unfoldAlias model v fuel) }
  | _ => t

/-- `$AnyComposite`, the type of every raised value. -/
def anyCompositeTy (src : FileRange) : HighTypeMd := ⟨.UserDefined ⟨"$AnyComposite", none, src⟩, src⟩

partial def lty (t : HighTypeMd) : CM LTy := do
  let model := (← getThe TranslateState).model
  let t := unfoldAlias model t
  match t.val with
  | .UserDefined n =>
    if isPrimName n.text then return .forAll [] (← translateType t) else
    if n.text.startsWith "$Any" then return .forAll [] (.tcons n.text []) else
    match model.get? n with
    | some (.compositeType c) => return .forAll [] (.tcons c.name.text [])
    | some (.constrainedType c) => return .forAll [] (.tcons c.name.text [])
    | _ => return .forAll [] (← translateType t)
  | .Applied base _ =>
    match base.val with
    | .UserDefined n =>
      match model.get? n with
      | some (.compositeType _) =>
        unsupported t.source "generic composite types"
        return .forAll [] (.tcons n.text [])
      | _ => return .forAll [] (← translateType t)
    | _ => return .forAll [] (← translateType t)
  | .TArray elem =>
    match ← lty elem with
    | .forAll _ m => return .forAll [] (Cortex.arrayTy m)
  | _ => return .forAll [] (← translateType t)

def elemTyOf (arrayTy : HighTypeMd) (src : FileRange) : CM LTy := do
  match arrayTy.val with
  | .TArray elem => lty elem
  | _ =>
    unsupported src "an array whose element type is not known"
    return .forAll [] .int

def declLocal (name : String) (ty : LTy) : CM Unit := do
  let s ← get
  unless s.locals.any (·.1 == name) do
    set { s with locals := s.locals.push (name, ty) }

partial def baseHigh (model : SemanticModel) (t : HighTypeMd) (fuel : Nat := 16) : HighTypeMd :=
  match fuel, t.val with
  | 0, _ => t
  | fuel + 1, .UserDefined n =>
    match model.get? n with
    | some (.constrainedType c) => baseHigh model c.base fuel
    | some (.typeAlias a) => baseHigh model a.target fuel
    | _ => t
  | _, _ => t

def freshTemp (ty : HighTypeMd) (src : FileRange) : CM Identifier := do
  let ty := baseHigh (← getThe TranslateState).model ty
  let ts ← getThe TranslateState
  let id := ts.model.nextId
  let s ← get
  set { s with fresh := s.fresh + 1 }
  let ident : Identifier := { text := s!"$c{s.fresh}", uniqueId := some id, source := src }
  modifyThe TranslateState fun ts =>
    { ts with model := { ts.model with
        refToDef := ts.model.refToDef.insert id (.var ident ty), nextId := id + 1 } }
  declLocal ident.text (← lty ty)
  return ident

def varNode (i : Identifier) (src : FileRange) : StmtExprMd := { val := .Var (.Local i), source := src }

def isProcCallee (model : SemanticModel) (procNames : Std.HashSet String) (callee : Identifier) : Bool :=
  match model.get? callee with
  | some (.staticProcedure p) => procNames.contains p.name.text
  | some (.instanceProcedure _ _) => true
  | _ => false

def calleeInfo (callee : Identifier) : CM (String × List Parameter) := do
  match (← getThe TranslateState).model.get? callee with
  | some (.staticProcedure p) => return (p.name.text, p.outputs)
  | some (.instanceProcedure t p) => return (s!"{t.text}${p.name.text}", p.outputs)
  | _ => return (callee.text, [])

def preludePre? (model : SemanticModel) (prelude : Std.HashSet String) (callee : Identifier) :
    Option Strata.Laurel.Procedure :=
  match model.get? callee with
  | some (.staticProcedure p) =>
    if prelude.contains p.name.text && p.preconditions.any (·.mode != .Assume) then some p else none
  | _ => none

def headImpure (model : SemanticModel) (procNames : Std.HashSet String) (prelude : Std.HashSet String)
    (e : StmtExprMd) : Bool :=
  match e.val with
  | .Call none c _ _ => isProcCallee model procNames c || (preludePre? model prelude c).isSome
  | .New .. | .Var (.Field ..) | .Var (.Declare ..) | .IsType .. | .AsType .. | .Assign .. | .IncrDecr ..
  | .Var (.ArrayElement ..) | .NewArray .. | .ArrayLength ..
  | .CompoundAssign .. | .Block .. | .Hole .. | .Call (some _) .. | .Throw .. | .Return ..
  | .Goto .. | .While .. | .Try .. | .Assert .. | .Assume .. => true
  | _ => false

def fieldRefIn (model : SemanticModel) (fieldName : Identifier) : Cortex.FieldRef :=
  match model.get? fieldName with
  | some (.field t _) => { owner := t.text, field := fieldName.text }
  | _ => { owner := "", field := fieldName.text }

def fieldReadMarker : String := "$fieldRead#"

def markFieldReads (model : SemanticModel) (e : StmtExprMd) : StmtExprMd :=
  mapStmtExpr (fun n => match n.val with
    | .Var (.Field target f) =>
      let ref := fieldRefIn model f
      let text := s!"{fieldReadMarker}{ref.owner}#{ref.field}"
      let callee : Identifier := { text, uniqueId := none, source := n.source }
      { n with val := .Call none callee [target] [] }
    | _ => n) e

def markQuantifiedFieldReads (model : SemanticModel) (e : StmtExprMd) : StmtExprMd :=
  mapStmtExpr (fun n => match n.val with
    | .Quantifier .. => markFieldReads model n
    | _ => n) e

def hasFieldRead (e : StmtExprMd) : Bool :=
  anyStmtExpr (fun n => n.val matches .Var (.Field ..)) e

/-- The callee that stands for the read of an array element in a condition until the expression
    is a Cortex expression. -/
def elemReadMarker : String := "$elemRead#"

/-- `e` with each array element read `a[i]` replaced by a call of `elemReadMarker`. -/
def markElemReads (e : StmtExprMd) : StmtExprMd :=
  mapStmtExpr (fun n => match n.val with
    | .Var (.ArrayElement a i) =>
      let callee : Identifier := { text := elemReadMarker, uniqueId := none, source := n.source }
      { n with val := .Call none callee [a, i] [] }
    | _ => n) e

/-- `e` with the array element reads under a quantifier marked (`markElemReads`). -/
def markQuantifiedElemReads (e : StmtExprMd) : StmtExprMd :=
  mapStmtExpr (fun n => match n.val with
    | .Quantifier .. => markElemReads n
    | _ => n) e

/-- The callee that stands for an `old` until the expression is a Cortex expression. -/
def oldMarker : String := "$old#"

/-- `e` with each unlabeled `old v` replaced by a call of `oldMarker` on `v`, whose field and
    array element reads are marked, so that `purify` hoists nothing out of it. -/
def markOld (model : SemanticModel) (e : StmtExprMd) : StmtExprMd :=
  mapStmtExpr (fun n => match n.val with
    | .Old v none =>
      let callee : Identifier := { text := oldMarker, uniqueId := none, source := n.source }
      { n with val := .Call none callee [markElemReads (markFieldReads model v)] [] }
    | _ => n) e

def isImpure (e : StmtExprMd) : CM Bool := do
  let model := (← getThe TranslateState).model
  let procNames := (← get).procNames
  return anyStmtExpr (headImpure model procNames (← get).prelude) (markQuantifiedFieldReads model e)

def isImpureIgnoringPreconditions (e : StmtExprMd) : CM Bool := do
  let model := (← getThe TranslateState).model
  let procNames := (← get).procNames
  return anyStmtExpr (headImpure model procNames {}) (markQuantifiedFieldReads model e)

/-- Whether a constraint is impure: it calls a procedure, tests a type or has another impure
node, but for the reads of fields, which it may make. -/
def isImpureConstraint (e : StmtExprMd) : CM Bool := do
  let model := (← getThe TranslateState).model
  let procNames := (← get).procNames
  return anyStmtExpr (headImpure model procNames {}) (markFieldReads model e)

def isImpureInContract (e : StmtExprMd) : CM Bool := do
  let model := (← getThe TranslateState).model
  let twins := (← get).twins
  let procNames := (← get).procNames.filter (!twins.contains ·)
  return anyStmtExpr (headImpure model procNames {}) (markFieldReads model e)

def twinName (n : String) : String := s!"{n}$asFunction"

def isLiteral (e : StmtExprMd) : Bool :=
  match e.val with
  | .LiteralInt _ | .LiteralBool _ | .LiteralString _ | .LiteralDecimal _ | .LiteralBv .. => true
  | _ => false

def isAtom (e : StmtExprMd) : Bool :=
  match e.val with
  | .Var (.Local _) | .LiteralInt _ | .LiteralBool _ | .LiteralString _ | .LiteralDecimal _
  | .LiteralBv .. => true
  | _ => false

partial def wrapperBody (b : StmtExprMd) : Option StmtExprMd :=
  match b.val with
  | .Return [e] => some e
  | .Block [s] _ _ _ => wrapperBody s
  | .Block .. | .Return _ | .Assign .. | .IfThenElse _ _ none | .While .. => none
  | _ => some b

def substParams (σ : List (Nat × StmtExprMd)) (e : StmtExprMd) : StmtExprMd :=
  mapStmtExpr (fun n => match n.val with
    | .Var (.Local i) => match i.uniqueId with
      | some id => (σ.lookup id).getD n
      | none => n
    | _ => n) e

partial def inlineWrappers (model : SemanticModel) (prelude : Std.HashSet String)
    (e : StmtExprMd) (fuel : Nat := 16) : StmtExprMd :=
  if fuel == 0 then e else
  mapStmtExpr (fun n => match n.val with
    | .Call none callee args _ =>
      match model.get? callee with
      | some (.staticProcedure p) =>
        if !prelude.contains p.name.text then n else
        let body? := match p.body with
          | .Transparent b => wrapperBody b
          | .Opaque _ (some b) _ => wrapperBody b
          | _ => none
        match body? with
        | some b =>
          let σ := (p.inputs.zip args).filterMap fun (prm, a) => prm.name.uniqueId.map (·, a)
          let b' : StmtExprMd := { substParams σ b with source := n.source }
          inlineWrappers model prelude b' (fuel - 1)
        | none => n
      | _ => n
    | _ => n) e

def uncheckedIntOp : String → Option String
  | "Int.SafeDiv" => some "Int.Div"
  | "Int.SafeMod" => some "Int.Mod"
  | "Int.SafeDivT" => some "Int.DivT"
  | "Int.SafeModT" => some "Int.ModT"
  | _ => none

def fieldRefOfMarker? (name : String) : Option Cortex.FieldRef :=
  match (name.dropPrefix? fieldReadMarker).map (·.toString.splitOn "#") with
  | some [owner, field] => some { owner, field }
  | _ => none

partial def readMarkedFields (e : Expr) : Expr :=
  Cortex.mapExpr (fun
    | .app m (.op _ o _) recv =>
      (fieldRefOfMarker? o.name).map fun ref =>
        .read m (Cortex.Location.field (readMarkedFields recv) ref) none
    | .app m (.app _ (.op _ o _) a) i =>
      if o.name == elemReadMarker then
        some (.read m (Cortex.Location.elem (readMarkedFields a) (readMarkedFields i)) none)
      else none
    | _ => none) e

/-- The Cortex expression of an expression in which `markOld` marked each `old`: a marker
    becomes the location `stateAt … entry`. -/
partial def readOldMarkers (e : Expr) : Expr :=
  Cortex.mapExpr (fun
    | .app m (.op _ o _) x =>
      if o.name != oldMarker then none
      else some (.read m (.stateAt (readOldMarkers x) .entry) none)
    | _ => none) e

/-- Reports each `old` of `e` that Cortex does not accept: a labeled one, one outside the
    condition of a postcondition, an `assert`, an `assume` or a loop invariant, and one whose
    expression calls a procedure, allocates or tests a type. `twinsOk` says whether a call of a
    procedure that has a functional form (`twinName`) is accepted, as it is in a contract. -/
def checkOld (e : StmtExprMd) (twinsOk : Bool := true) : CM Unit := do
  let model := (← getThe TranslateState).model
  let twins := (← get).twins
  let procNames := (← get).procNames
  let procNames := if twinsOk then procNames.filter (!twins.contains ·) else procNames
  let impure := headImpure model procNames {}
  let oldOk := (← get).oldOk
  let _ ← mapStmtExprM (m := CM) (fun n => do
    match n.val with
    | .Old _ (some _) => unsupported n.source "a labeled old"
    | .Old v none =>
      if !oldOk then
        unsupported n.source "old outside the conditions of postconditions, asserts, assumes and \
          loop invariants"
      else if anyStmtExpr impure (markElemReads (markFieldReads model v)) then
        unsupported n.source
          "old of an expression that calls a procedure, allocates or tests a type"
    | _ => pure ()
    return n) e

/-- `Cortex.mapExpr f e`, rewriting also under the time binders of `e`. -/
partial def mapExprThrough (f : Expr → Option Expr) : Expr → Expr :=
  Cortex.mapExpr fun e => (f e).orElse fun _ => match e with
    | .read m (.stateAt x t) ty => some (.read m (.stateAt (mapExprThrough f x) t) ty)
    | _ => none

/-- The element type of the array that `a` reads, when its type is known: a variable annotated
    with an array type, or a field whose type `fieldTys` gives as an array type. -/
def arrayElemTy? (fieldTys : List ((String × String) × Lambda.LMonoTy)) :
    Expr → Option Lambda.LMonoTy
  | .read _ (.var _) (some (.tcons "Array" [t])) => some t
  | .read _ (.field _ r) _ => match fieldTys.lookup (r.owner, r.field) with
    | some (.tcons "Array" [t]) => some t
    | _ => none
  | _ => none

/-- `e` with each read of an array element that has no annotation annotated with the element type
    of its array (`arrayElemTy?`), under the time binders too: the route to Core types such a read at
    its annotation. -/
partial def annotElemReads (fieldTys : List ((String × String) × Lambda.LMonoTy)) (e : Expr) :
    Expr :=
  mapExprThrough (fun
    | .read m (.elem a i) ty =>
      let a := annotElemReads fieldTys a
      some (.read m (.elem a (annotElemReads fieldTys i)) (ty <|> arrayElemTy? fieldTys a))
    | _ => none) e

/-- The types of the fields `refs` of the composites, by owner and field name. -/
def fieldMonoTys (refs : List Cortex.FieldRef) : CM (List ((String × String) × Lambda.LMonoTy)) := do
  let mut out := []
  for c in (← get).composites do
    for fd in c.fields do
      if refs.any (fun r => r.owner == c.name.text && r.field == fd.name.text) then
        if let .forAll [] t ← lty fd.type then out := ((c.name.text, fd.name.text), t) :: out
  return out

def pureExpr (e : StmtExprMd) : CM Expr := do
  let model := (← getThe TranslateState).model
  if anyStmtExpr (fun n => n.val matches .Old ..) e then checkOld e
  let marked := markOld model (inlineWrappers model (← get).prelude e)
  let marked := markFieldReads model (if (← get).oldOk then markElemReads marked else marked)
  let r := readOldMarkers (readMarkedFields (Cortex.LocExpr.ofCore (← translateExpr marked)))
  let r ← if anyStmtExpr (fun n => match n.val with
      | .Var (.ArrayElement ..) => true
      | .Call none c .. => c.text == elemReadMarker
      | _ => false) e then
      pure (annotElemReads (← fieldMonoTys r.fieldRefs) r) else pure r
  let twins := (← get).twins
  let twinTypes := (← get).twinTypes
  let r := if twins.isEmpty then r else mapExprThrough (fun
    | .op m o ty => if twins.contains o.name then
        some (.op m ⟨twinName o.name, o.metadata⟩ ((twinTypes.get? o.name).orElse fun _ => ty)) else none
    | _ => none) r
  -- `translateExpr` renders a read of a global as an operator with the global's name, the way
  -- it renders a field name. Cortex reads a global as a variable, which is also what
  -- `LowerGlobals` looks for, so the operator is turned back into a variable here.
  -- `translateProgram` refuses a global that has the name of a composite field, so an
  -- operator with the name of a global is always a read of that global.
  let globals := (← get).globals
  if globals.isEmpty then return r
  return mapExprThrough (fun
    | .op _ o _ => if globals.any (·.text == o.name) then some (mkFvar o.name) else none
    | _ => none) r

def uncheckedExpr (e : StmtExprMd) : CM Expr := do
  let r ← pureExpr e
  if !(← get).uncheck then return r
  return mapExprThrough (fun
    | .op m o ty => (uncheckedIntOp o.name).map fun n => .op m ⟨n, o.metadata⟩ ty
    | _ => none) r

def obligationExpr (o : FunctionalizeCortex.Obligation) : StmtExprMd :=
  o.guards.foldr (fun (g, pol) acc =>
    let t : StmtExprMd := ⟨.LiteralBool true, acc.source⟩
    ⟨.IfThenElse g (if pol then acc else t) (some (if pol then t else acc)), acc.source⟩) o.cond

def contractClauses (what : String) (defaultSummary : String) (c : Condition) (free : Bool := false) :
    CM (List (Expr × MD)) := do
  let model := (← getThe TranslateState).model
  match FunctionalizeCortex.functionalize model (← get).prelude what c.condition (← get).twins
      (← get).twinObligations with
  | .error d =>
    unless free do unsupported c.condition.source d.message
    return []
  | .ok r =>
    if ← isImpureInContract r.expr then
      unless free do unsupported c.condition.source s!"{what} that reads the heap, calls a procedure or tests a type"
      return []
    let mut out : List (Expr × MD) := []
    let mut guards : List StmtExprMd := []
    for o in r.obligations do
      let md := (astMd o.site).pushElem Imperative.MetaData.propertySummary
        (.msg (o.summary.getD "precondition of a call in a contract"))
      let obligation := obligationExpr o
      if ← isImpureInContract obligation then
        unless free do unsupported o.site.source s!"{what} that calls a procedure whose precondition reads the heap, calls a procedure or tests a type"
        return []
      let osrc := obligation.source
      let guarded := guards.foldr (fun g acc => ⟨.IfThenElse g acc (some ⟨.LiteralBool true, osrc⟩), osrc⟩) obligation
      out := out ++ [(← pureExpr guarded, md)]
      guards := guards ++ [obligation]
    let md := (astMd c.condition).pushElem Imperative.MetaData.propertySummary
      (.msg (c.summary.getD defaultSummary))
    let src := r.expr.source
    let main : StmtExprMd := if guards.isEmpty then r.expr
      else guards.foldr (fun g acc => ⟨.IfThenElse g acc (some ⟨.LiteralBool true, src⟩), src⟩) r.expr
    let last := (← pureExpr main, md)
    return if free then [last] else out ++ [last]

/-- Runs `x` with `old` accepted. -/
def withOld (x : CM α) : CM α := do
  let saved := (← get).oldOk
  modify fun s => { s with oldOk := true }
  let r ← x
  modify fun s => { s with oldOk := saved }
  return r

def recordInvariants (header : String) (invs : List StmtExprMd) : CM Unit := do
  let mut entries : List ((String × Expr) × MD) := []
  for inv in invs do
    let c : Condition := { condition := inv }
    for (cond, md) in ← withOld (contractClauses "a loop invariant" "loop invariant" c) do
      let k := (← get).invariantCount
      modify fun s => { s with invariantCount := k + 1 }
      entries := entries ++ [((s!"invariant_{k}", cond), md)]
  unless entries.isEmpty do
    let li : Cortex.LoopInvariants :=
      { header, invariants := entries.map (·.1), mds := entries.map (·.2) }
    modify fun s => { s with invariants := s.invariants.push li }

def typeOf (e : StmtExprMd) : CM HighTypeMd := do
  return computeExprType (← getThe TranslateState).model e

def fieldRefOf (fieldName : Identifier) : CM Cortex.FieldRef := do
  return fieldRefIn (← getThe TranslateState).model fieldName

def compositeNameOf (t : HighTypeMd) : Option String :=
  match t.val with
  | .UserDefined n => some n.text
  | _ => none

def outTemps (outs : List Parameter) (src : FileRange) : CM (List Identifier) :=
  outs.mapM fun o => freshTemp o.type src

def resolveOperator (name : String) (ty : HighTypeMd) (src : FileRange) : CM Identifier := do
  let model := (← getThe TranslateState).model
  let want := baseHigh model ty
  match (← get).preludeProcs.find? fun p =>
      p.name.text == name && p.inputs.head?.any fun i => highEq (baseHigh model i.type) want with
  | some p => return p.name
  | none => return ⟨name, none, src⟩

mutual

partial def purify (e : StmtExprMd) : CM StmtExprMd := do
  unless ← isImpure e do return e
  if let .Quantifier .. := e.val then
    unless ← isImpureIgnoringPreconditions e do return e
  let md := astMd e
  let src := e.source
  match e.val with
  | .Call none callee args tyArgs =>
    let model := (← getThe TranslateState).model
    if isProcCallee model (← get).procNames callee then
      let args' ← purifyArgs args
      let (name, outs) ← calleeInfo callee
      let temps ← outTemps outs src
      emit (.call (idents (temps.map (·.text))) name (← args'.mapM pureExpr) md)
      match temps with
      | [t] => return varNode t src
      | _ =>
        unsupported src "a procedure call with other than one output in expression position"
        return e
    else if callee.text == "$andThen" || callee.text == "$orElse" || callee.text == "$implies" then
      match args with
      | [a, b] =>
        let a' ← purify a
        let r ← freshTemp ⟨.TBool, src⟩ src
        let rhs ← freshLabel "$sc_rhs"
        let short ← freshLabel "$sc_short"
        let join ← freshLabel "$sc_join"
        let ca ← pureExpr a'
        if callee.text == "$orElse" then
          sealWith (.condGoto ca short rhs md) short
          emit (.cmd (.set (.var ⟨r.text, ()⟩) (.det Cortex.tt) md))
        else if callee.text == "$andThen" then
          sealWith (.condGoto ca rhs short md) short
          emit (.cmd (.set (.var ⟨r.text, ()⟩) (.det Cortex.ff) md))
        else
          sealWith (.condGoto ca rhs short md) short
          emit (.cmd (.set (.var ⟨r.text, ()⟩) (.det Cortex.tt) md))
        jumpTo join
        switchTo rhs
        let cb ← expr b
        emit (.cmd (.set (.var ⟨r.text, ()⟩) (.det cb) md))
        fallInto join
        return varNode r src
      | _ => return e
    else
      let args' ← purifyArgs args
      if let some p := preludePre? model (← get).prelude callee then
        let σ := (p.inputs.zip args').filterMap fun (prm, a) => prm.name.uniqueId.map (·, a)
        let mut conds : Array Expr := #[]
        for c in p.preconditions do
          if c.mode == .Assume then continue
          let cond ← pureExpr { substParams σ c.condition with source := src }
          let md' := match c.summary with
            | some msg => md.pushElem Imperative.MetaData.propertySummary (.msg msg)
            | none => md.pushElem Imperative.MetaData.propertySummary (.msg "precondition")
          emit (.cmd (.check s!"pre_{(← get).fresh}" cond md'))
          modify fun s => { s with fresh := s.fresh + 1 }
          conds := conds.push cond
        let node : StmtExprMd := { e with val := .Call none callee args' tyArgs }
        let tmp ← freshTemp (← typeOf e) src
        let rhs ← uncheckedExpr node
        if (← get).uncheck || conds.isEmpty then
          emit (.cmd (.set (.var ⟨tmp.text, ()⟩) (.det rhs) md))
        else
          let unmet ← freshLabel "$pre_unmet"
          let join ← freshLabel "$pre_join"
          for cond in conds do
            let ok ← freshLabel "$pre_ok"
            sealWith (.condGoto cond ok unmet md) ok
          emit (.cmd (.set (.var ⟨tmp.text, ()⟩) (.det rhs) md))
          jumpTo join
          switchTo unmet
          emit (.cmd (.set (.var ⟨tmp.text, ()⟩) .nondet md))
          fallInto join
        return varNode tmp src
      return { e with val := .Call none callee args' tyArgs }
  | .ReferenceEquals a b =>
    match ← purifyArgs [a, b] with
    | [a', b'] => return { e with val := .ReferenceEquals a' b' }
    | _ => return e
  | .IfThenElse c t (some f) =>
    let c' ← purify c
    let r ← freshTemp (← typeOf e) src
    let lt ← freshLabel "$ite_then"
    let lf ← freshLabel "$ite_else"
    let join ← freshLabel "$ite_join"
    sealWith (.condGoto (← pureExpr c') lt lf md) lt
    let vt ← expr t
    emit (.cmd (.set (.var ⟨r.text, ()⟩) (.det vt) md))
    jumpTo join
    switchTo lf
    let vf ← expr f
    emit (.cmd (.set (.var ⟨r.text, ()⟩) (.det vf) md))
    fallInto join
    return varNode r src
  | .Var (.Field target fieldName) =>
    let o ← expr target
    let ref ← fieldRefOf fieldName
    let r ← freshTemp (← typeOf e) src
    emit (.readField ⟨r.text, ()⟩ o ref md)
    return varNode r src
  | .Var (.ArrayElement array index) =>
    let elemTy ← elemTyOf (← typeOf array) src
    let a ← expr array
    let i ← expr index
    let r ← freshTemp (← typeOf e) src
    emit (.readElem ⟨r.text, ()⟩ a i elemTy md)
    return varNode r src
  | .ArrayLength array =>
    let a ← expr array
    let r ← freshTemp ⟨.TInt, src⟩ src
    emit (.arrayLength ⟨r.text, ()⟩ a md)
    return varNode r src
  | .NewArray elementType length =>
    let elemTy ← lty elementType
    let n ← expr length
    let r ← freshTemp ⟨.TArray elementType, src⟩ src
    emit (.newArray ⟨r.text, ()⟩ elemTy n md)
    return varNode r src
  | .New ref tyArgs =>
    unless tyArgs.isEmpty do unsupported src "generic composite allocation"
    let r ← freshTemp ⟨.UserDefined ref, src⟩ src
    emit (.new ⟨r.text, ()⟩ ref.text [] md)
    return varNode r src
  | .IsType target ty =>
    let o ← expr target
    let r ← freshTemp ⟨.TBool, src⟩ src
    match compositeNameOf ty with
    | some n => emit (.instanceOf ⟨r.text, ()⟩ o (mono (tcon n)) md)
    | none => unsupported src "a type test against a non-composite type"
    return varNode r src
  | .AsType target ty =>
    let t' ← purify target
    let t' ← if isAtom t' then pure t' else do
      let tmp ← freshTemp (← typeOf target) src
      emit (.cmd (.set (.var ⟨tmp.text, ()⟩) (.det (← pureExpr t')) md))
      pure (varNode tmp src)
    match compositeNameOf ty with
    | some n =>
      let b ← freshTemp ⟨.TBool, src⟩ src
      emit (.instanceOf ⟨b.text, ()⟩ (← pureExpr t') (mono (tcon n)) md)
      emit (.cmd (.check "cast" (mkFvar b.text) md))
    | none => unsupported src "a cast to a non-composite type"
    return t'
  | .Block ss _ _ _ =>
    match ss.reverse with
    | [] => return e
    | last :: rest =>
      for s in rest.reverse do stmt s
      purify last
  | .Assign targets _ =>
    stmt e
    match targets with
    | [t] =>
      match t.val with
      | .Local i => return varNode i src
      | .Declare p => return varNode p.name src
      | .Field o f => return { e with val := .Var (.Field o f) } |> fun n => n
      | .ArrayElement a i => purify { e with val := .Var (.ArrayElement a i) }
      | .Stack _ =>
        unsupported src "a stack value"
        return e
    | _ =>
      unsupported src "a multi-target assignment in expression position"
      return e
  | .IncrDecr mode op target =>
    let old ← freshTemp (← typeOf e) src
    let cur ← readVar target
    emit (.cmd (.set (.var ⟨old.text, ()⟩) (.det cur) md))
    let newV := incrDecrExpr op (mkFvar old.text)
    writeVar target newV md
    match mode with
    | .Post => return varNode old src
    | .Pre =>
      let n ← freshTemp (← typeOf e) src
      emit (.cmd (.set (.var ⟨n.text, ()⟩) (.det newV) md))
      return varNode n src
  | .CompoundAssign op target rhs =>
    let cur ← readVar target
    let curT ← freshTemp (← typeOf e) src
    emit (.cmd (.set (.var ⟨curT.text, ()⟩) (.det cur) md))
    let rhs' ← purify rhs
    let tv : Identifier := curT
    let callee ← resolveOperator op.procName (← typeOf e) src
    let node : StmtExprMd := { e with val := .Call none callee [varNode tv src, rhs'] [] }
    let newV ← expr node
    let n ← freshTemp (← typeOf e) src
    emit (.cmd (.set (.var ⟨n.text, ()⟩) (.det newV) md))
    writeVar target (mkFvar n.text) md
    return varNode n src
  | .Hole _ ty =>
    let ty' := ty.getD (← typeOf e)
    let r ← freshTemp ty' src
    emit (.cmd (.set (.var ⟨r.text, ()⟩) .nondet md))
    return varNode r src
  | .Call (some target) callee args _ =>
    match ← virtualCallOf target callee args md src (some e) with
    | [t] => return varNode t src
    | _ =>
      unsupported src "an instance call with other than one output in expression position"
      return e
  | _ =>
    unsupported src "this construct in expression position"
    return e

partial def purifyArgs (args : List StmtExprMd) : CM (List StmtExprMd) := do
  let flags ← args.mapM isImpure
  let lastImpure := (flags.zipIdx.filter (·.1)).map (·.2) |>.getLast?
  match lastImpure with
  | none => return args
  | some k =>
    let mut out := #[]
    for (a, i) in args.zipIdx do
      let a' ← purify a
      if i < k && !isLiteral a' then
        let tmp ← freshTemp (← typeOf a) a.source
        emit (.cmd (.set (.var ⟨tmp.text, ()⟩) (.det (← pureExpr a')) (astMd a)))
        out := out.push (varNode tmp a.source)
      else
        out := out.push a'
    return out.toList

partial def expr (e : StmtExprMd) : CM Expr := do
  pureExpr (← purify e)

/-- The Cortex expression of the condition of an `assert` or an `assume`, where `old` is
    accepted. The expression of an `old` reads the entry state, so nothing is hoisted out of it. -/
partial def condExpr (e : StmtExprMd) : CM Expr := withOld do
  if anyStmtExpr (fun n => n.val matches .Old ..) e then checkOld e (twinsOk := false)
  pureExpr (← purify (markQuantifiedElemReads (markOld (← getThe TranslateState).model e)))

partial def readVar (v : AstNode Variable) : CM Expr := do
  match v.val with
  | .Local i => pureExpr (varNode i v.source)
  | .Field o f => expr { val := .Var (.Field o f), source := v.source }
  | .ArrayElement a i => expr { val := .Var (.ArrayElement a i), source := v.source }
  | .Declare p => return mkFvar p.name.text
  | .Stack _ =>
    unsupported v.source "a stack value"
    return mkFvar "$stack"

partial def writeVar (v : AstNode Variable) (val : Expr) (md : MD) : CM Unit := do
  match v.val with
  | .Local i => emit (.cmd (.set (.var ⟨i.text, ()⟩) (.det val) md))
  | .Declare p =>
    declLocal p.name.text (← lty (p.type.getD ⟨.Unknown, v.source⟩))
    emit (.cmd (.set (.var ⟨p.name.text, ()⟩) (.det val) md))
  | .Field o f =>
    let o' ← expr o
    emit (.writeField o' (← fieldRefOf f) val md)
  | .ArrayElement a i =>
    let elemTy ← elemTyOf (← typeOf a) v.source
    let a' ← expr a
    let i' ← expr i
    emit (.writeElem a' i' val elemTy md)
  | .Stack _ => unsupported v.source "a stack push"

partial def incrDecrExpr (op : IncrDecrOp) (x : Expr) : Expr :=
  match op with
  | .Incr => Cortex.mkApp (Cortex.LocExpr.ofCore Core.intAddOp) [x, Cortex.intLit 1]
  | .Decr => Cortex.mkApp (Cortex.LocExpr.ofCore Core.intSubOp) [x, Cortex.intLit 1]

partial def virtualCallOf (target : StmtExprMd) (callee : Identifier) (args : List StmtExprMd)
    (md : MD) (src : FileRange) (_whole : Option StmtExprMd) : CM (List Identifier) := do
  let recv ← purify target
  let recv ← if isAtom recv then pure recv else do
    let tmp ← freshTemp (← typeOf target) src
    emit (.cmd (.set (.var ⟨tmp.text, ()⟩) (.det (← pureExpr recv)) md))
    pure (varNode tmp src)
  let args' ← purifyArgs args
  let argEs ← (recv :: args').mapM pureExpr
  match (← getThe TranslateState).model.get? callee with
  | some (.instanceProcedure owner p) =>
    let temps ← outTemps p.outputs src
    let lhs := temps.map (·.text)
    emit (.virtualCall (idents lhs) owner.text p.name.text argEs md)
    return temps
  | _ =>
    unsupported src "an instance call that does not resolve to an instance procedure"
    return []

partial def callStmt (callee : Identifier) (args : List StmtExprMd) (lhs : Option (List String))
    (md : MD) (src : FileRange) : CM Unit := do
  let args' ← purifyArgs args
  let (name, outs) ← calleeInfo callee
  let lhs ← match lhs with
    | some l => pure l
    | none => (·.map (·.text)) <$> outTemps outs src
  emit (.call (idents lhs) name (← args'.mapM pureExpr) md)

partial def runFinals (stop : Nat) : CM Unit := do
  let s ← get
  let saved := s.finals
  let savedRegion := s.cur.region
  let rec go : List Final → Nat → CM Unit
    | [], _ => pure ()
    | f :: rest, n =>
      if n ≤ stop then pure () else do
        modify fun s => { s with finals := rest }
        setRegion f.outer
        withFinallyLabels f.body (stmt f.body)
        go rest (n - 1)
  go saved saved.length
  modify fun s => { s with finals := saved }
  setRegion savedRegion

partial def stmt (e : StmtExprMd) : CM Unit := do
  let md := astMd e
  let src := e.source
  match e.val with
  | .Block ss label invs dec =>
    unless dec.isNone do unsupported src "termination measures"
    if label.isNone && !invs.isEmpty then unsupported src "invariants of a block without a label"
    match label with
    | none => for s in ss do stmt s
    | some l =>
      let depth := (← get).finals.length
      let (start, stop) ← match (← get).labelled.get? l with
        | some f => pure (f.start, f.stop)
        | none => pure (← freshLabel s!"{l}$start", ← freshLabel s!"{l}$end")
      recordInvariants start invs
      fallInto start
      modify fun s => { s with frames := { name := l, start, stop, finDepth := depth } :: s.frames }
      for s in ss do stmt s
      modify fun s => { s with frames := s.frames.drop 1 }
      fallInto stop
  | .Goto target dest =>
    let st ← get
    match st.frames.find? (·.name == target) |>.orElse fun _ => st.labelled.get? target with
    | none => unsupported src s!"a goto to the unknown label '{target}'"
    | some f =>
      runFinals f.finDepth
      match dest with
      | .blockStart => jumpTo f.start
      | .blockEnd => jumpTo f.stop
  | .IfThenElse c t f =>
    let c' ← expr c
    let lt ← freshLabel "$then"
    let lf ← freshLabel "$else"
    let join ← freshLabel "$endif"
    sealWith (.condGoto c' lt lf md) lt
    stmt t
    jumpTo join
    switchTo lf
    if let some f := f then stmt f
    fallInto join
  | .While c invs dec body postTest =>
    unless dec.isNone do unsupported src "termination measures"
    let head ← freshLabel "$loop_head"
    let bodyL ← freshLabel "$loop_body"
    recordInvariants (if postTest then bodyL else head) invs
    let exit ← freshLabel "$loop_exit"
    if postTest then
      fallInto bodyL
      stmt body
      fallInto head
      let c' ← expr c
      sealWith (.condGoto c' bodyL exit md) exit
    else
      fallInto head
      let c' ← expr c
      sealWith (.condGoto c' bodyL exit md) bodyL
      stmt body
      jumpTo head
      switchTo exit
  | .Return vals =>
    let outs := (← get).outputs
    if vals.length != outs.length && !vals.isEmpty then
      unsupported src "a return whose value count differs from the output count"
    let es ← vals.mapM expr
    let temps ← if es.length > 1 then
        (vals.zip es).mapM fun (v, ev) => do
          let t ← freshTemp (← typeOf v) src
          emit (.cmd (.set (.var ⟨t.text, ()⟩) (.det ev) md))
          pure (mkFvar t.text)
      else pure es
    for (o, ev) in outs.zip temps do
      emit (.cmd (.set (.var ⟨o, ()⟩) (.det ev) md))
    runFinals 0
    jumpTo (← get).retLabel
  | .Assign targets value =>
    match targets, value.val with
    | [⟨.Local x, _⟩], .Hole _ _ =>
      emit (.cmd (.set (.var ⟨x.text, ()⟩) .nondet md))
    | _, _ =>
    match value.val with
    | .Call none callee args _ =>
      if isProcCallee (← getThe TranslateState).model (← get).procNames callee then
        assignCall targets md src fun lhs =>
          callStmt callee args (some lhs) (astMd value) value.source
      else assignValue targets value md src
    | .Call (some target) callee args _ =>
      let temps ← virtualCallOf target callee args (astMd value) src none
      for (t, tv) in targets.zip temps do
        writeVar t (mkFvar tv.text) md
    | _ => assignValue targets value md src
  | .Var (.Declare p) =>
    declLocal p.name.text (← lty (p.type.getD ⟨.Unknown, src⟩))
    emit (.cmd (.set (.var ⟨p.name.text, ()⟩) .nondet md))
  | .Call none callee args _ =>
    if isProcCallee (← getThe TranslateState).model (← get).procNames callee then
      callStmt callee args none md src
    else
      let _ ← purify e
  | .Call (some target) callee args _ =>
    let _ ← virtualCallOf target callee args md src none
  | .Throw v =>
    let ty ← typeOf v
    let v' ← expr v
    let md ← match compositeNameOf ty with
      | some n => pure (md.pushElem Imperative.MetaData.propertySummary (.msg s!"uncaught exception '{n}' is not thrown"))
      | none =>
        unsupported v.source "a non-composite thrown value"
        pure md
    emit (.throw v' md)
    deadEnd
  | .Assert c summary checkOnly =>
    let c' ← condExpr c
    let md' := match summary with
      | some msg => md.pushElem Imperative.MetaData.propertySummary (.msg msg)
      | none => md
    -- A check-only assert lowers to a check.
    let label := s!"assert_{(← get).fresh}"
    emit (.cmd (if checkOnly then .check label c' md' else .assert label c' md'))
    modify fun s => { s with fresh := s.fresh + 1 }
  | .Assume c =>
    let c' ← condExpr c
    emit (.cmd (.assume s!"assume_{(← get).fresh}" c' md))
    modify fun s => { s with fresh := s.fresh + 1 }
  | .Try body catches finally? => tryStmt body catches finally? md src
  | .IncrDecr .. | .CompoundAssign .. =>
    let _ ← purify e
  | _ =>
    if ← isImpure e then
      let _ ← purify e
    else pure ()

partial def assignCall (targets : List (AstNode Variable)) (md : MD) (src : FileRange)
    (k : List String → CM Unit) : CM Unit := do
  let direct := targets.all fun t => match t.val with
    | .Local _ | .Declare _ => true
    | _ => false
  if direct then
    let names ← targets.mapM fun t => match t.val with
      | .Local i => pure i.text
      | .Declare p => do
        declLocal p.name.text (← lty (p.type.getD ⟨.Unknown, src⟩))
        pure p.name.text
      | .Field _ f => pure f.text
      | .ArrayElement .. => pure "$arrayElement"
      | .Stack _ => pure "$stack"
    k names
  else
    let temps ← targets.mapM fun t => do
      let ty ← match t.val with
        | .Field o f => typeOf { val := .Var (.Field o f), source := t.source }
        | .ArrayElement a i => typeOf { val := .Var (.ArrayElement a i), source := t.source }
        | .Local i => typeOf (varNode i t.source)
        | .Declare p => pure (p.type.getD ⟨.Unknown, src⟩)
        | .Stack _ => pure ⟨.Unknown, src⟩
      freshTemp ty src
    k (temps.map (·.text))
    for (t, tv) in targets.zip temps do
      writeVar t (mkFvar tv.text) md

partial def assignValue (targets : List (AstNode Variable)) (value : StmtExprMd) (md : MD)
    (src : FileRange) : CM Unit := do
  match targets with
  | [t] =>
    match t.val with
    | .Field o f =>
      let o' ← purify o
      let o' ← if isAtom o' then pure o' else do
        let tmp ← freshTemp (← typeOf o) src
        emit (.cmd (.set (.var ⟨tmp.text, ()⟩) (.det (← pureExpr o')) md))
        pure (varNode tmp src)
      let v ← expr value
      emit (.writeField (← pureExpr o') (← fieldRefOf f) v md)
    | _ =>
      let v ← expr value
      writeVar t v md
  | _ => unsupported src "a multi-target assignment of a non-call value"

partial def tryStmt (body : StmtExprMd) (catches : List CatchClause) (finally? : Option StmtExprMd)
    (md : MD) (src : FileRange) : CM Unit := do
  let outer := (← get).cur.region
  let hid := (← get).handlers.size
  let finId := hid + 1
  let anyExn := anyCompositeTy src
  let excVar ← freshTemp anyExn src
  let dispatch ← freshLabel "$catch_dispatch"
  modify fun s => { s with handlers := s.handlers.push { id := hid, binder := excVar.text, target := dispatch } }
  let fexcVar ← freshTemp anyExn src
  let finHandler ← freshLabel "$finally_exn"
  let afterTry ← freshLabel "$try_end"
  let catchRegion := if finally?.isSome then some finId else outer
  if finally?.isSome then
    modify fun s => { s with handlers := s.handlers.push { id := finId, binder := fexcVar.text, target := finHandler } }
  if let some f := finally? then
    modify fun s => { s with finals := { body := f, outer := outer } :: s.finals }
  setRegion (some hid)
  stmt body
  setRegion catchRegion
  jumpTo afterTry
  switchTo dispatch
  for c in catches do
    declLocal c.binding.text (← lty c.bindingType)
    emit (.cmd (.set (.var ⟨c.binding.text, ()⟩) (.det (mkFvar excVar.text)) md))
    match c.predicate with
    | none =>
      stmt c.body
      jumpTo afterTry
    | some p =>
      let pv ← expr p
      let yes ← freshLabel "$catch"
      let no ← freshLabel "$catch_next"
      sealWith (.condGoto pv yes no md) yes
      stmt c.body
      jumpTo afterTry
      switchTo no
  emit (.throw (mkFvar excVar.text) md)
  deadEnd
  if let some f := finally? then
    modify fun s => { s with finals := s.finals.drop 1 }
    switchTo finHandler
    modify fun s => { s with cur := { s.cur with region := outer } }
    withFinallyLabels f (stmt f)
    emit (.throw (mkFvar fexcVar.text) md)
    deadEnd
    switchTo afterTry
    modify fun s => { s with cur := { s.cur with region := outer } }
    withFinallyLabels f (stmt f)
  else
    switchTo afterTry
    modify fun s => { s with cur := { s.cur with region := outer } }

end

def reachableLabels (entry : String) (blocks : Array (String × LBlock × Option Nat))
    (handlers : Array HInfo) : Std.HashSet String := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut work := [entry]
  let mut fuel := blocks.size * 4 + 8
  while fuel > 0 do
    fuel := fuel - 1
    match work with
    | [] => break
    | l :: rest =>
      work := rest
      if seen.contains l then continue
      seen := seen.insert l
      match blocks.find? (·.1 == l) with
      | none => pure ()
      | some (_, blk, region) =>
        let succs := match blk.transfer with
          | .condGoto _ lt lf _ | .nondetGoto lt lf _ => [lt, lf]
          | .finish _ => []
        let hsuccs := match region with
          | some r => (handlers.filter (·.id == r)).toList.map (·.target)
          | none => []
        work := succs ++ hsuccs ++ work
  return seen

def declaredIds (e : StmtExprMd) : List Identifier :=
  foldStmtExpr (fun n acc => match n.val with
    | .Var (.Declare p) => p.name :: acc
    | .Assign targets _ => targets.filterMap (fun t => match t.val with
        | .Declare p => some p.name
        | _ => none) ++ acc
    | .Try _ cs _ => cs.map (·.binding) ++ acc
    | _ => acc) [] e

def shadowRenames (params : List Identifier) (body : StmtExprMd) : Std.HashMap Nat String := Id.run do
  let mut owner : Std.HashMap String (Option Nat) := {}
  for p in params do owner := owner.insert p.text p.uniqueId
  let mut renames : Std.HashMap Nat String := {}
  for d in (declaredIds body).reverse do
    match owner.get? d.text, d.uniqueId with
    | none, _ => owner := owner.insert d.text d.uniqueId
    | some o, some u => if o != some u then renames := renames.insert u s!"{d.text}${u}"
    | some _, none => pure ()
  return renames

def renameId (r : Std.HashMap Nat String) (i : Identifier) : Identifier :=
  match i.uniqueId.bind r.get? with
  | some t => { i with text := t }
  | none => i

def renameVar (r : Std.HashMap Nat String) (v : AstNode Variable) : AstNode Variable :=
  match v.val with
  | .Local i => { v with val := .Local (renameId r i) }
  | .Declare p => { v with val := .Declare { p with name := renameId r p.name } }
  | .Field .. | .Stack _ | .ArrayElement .. => v

def renameShadowed (params : List Identifier) (body : StmtExprMd) : StmtExprMd :=
  let r := shadowRenames params body
  if r.isEmpty then body else
  mapStmtExpr (fun n => match n.val with
    | .Var v => { n with val := .Var (renameVar r ⟨v, n.source⟩).val }
    | .Assign ts v => { n with val := .Assign (ts.map (renameVar r)) v }
    | .IncrDecr m o t => { n with val := .IncrDecr m o (renameVar r t) }
    | .CompoundAssign o t v => { n with val := .CompoundAssign o (renameVar r t) v }
    | .Try b cs f => { n with val := .Try b (cs.map fun c => { c with binding := renameId r c.binding }) f }
    | _ => n) body

def translateBody (proc : Strata.Laurel.Procedure) (body : StmtExprMd) :
    CM Cortex.Body := do
  modify fun s => { s with
    sealed := #[], cur := { label := "$start" }, frames := [], finals := [], handlers := #[], invariants := #[], invariantCount := 0,
    locals := #[], outputs := proc.outputs.map (·.name.text) }
  let labelled ← labelledFrames body
  modify fun s => { s with labelled }
  -- A local declared with the name of a global is renamed like a local that shadows a
  -- parameter. Without this, `LowerGlobals`, which matches variables by name, would take
  -- every use of that local for a use of the global.
  stmt (renameShadowed ((← get).globals ++ (proc.inputs ++ proc.outputs).map (·.name)) body)
  jumpTo "$return"
  switchTo "$return"
  sealWith (.finish .empty) "$unused"
  let s ← get
  let inits : List IRCmd := s.locals.toList.filterMap fun (x, ty) =>
    if proc.inputs.any (·.name.text == x) || proc.outputs.any (·.name.text == x) then none
    else some (.cmd (.init ⟨x, ()⟩ ty .nondet .empty))
  let entryBlk : LBlock := { cmds := inits, transfer := .jump "$start" }
  let all := #[("$entry", entryBlk, (none : Option Nat))] ++ s.sealed
  let live := reachableLabels "$entry" all s.handlers
  let all := all.filter fun (l, _, _) => live.contains l
  let handlers : Cortex.ExnTable := s.handlers.toList.filterMap fun h =>
    let covered := (all.filter fun (_, _, r) => r == some h.id).toList.map (·.1)
    if covered.isEmpty then none
    else some { covered, catchType := none, binder := ⟨h.binder, ()⟩, target := h.target, md := .empty }
  let invariants := s.invariants.toList.filter fun inv => all.any fun (l, _, _) => l == inv.header
  return { cfg := { entry := "$entry", blocks := all.toList.map fun (l, b, _) => (l, b) }, handlers, invariants }

def translateParams (ps : List Parameter) : CM (List (Core.Expression.Ident × LTy)) :=
  ps.mapM fun p => do return (⟨p.name.text, ()⟩, ← lty p.type)

def hasContract (proc : Strata.Laurel.Procedure) : Bool :=
  !proc.throwsOn.isEmpty ||
  proc.preconditions.any (·.mode != .Assume) ||
  match proc.body with
  | .Opaque posts _ _ | .Abstract posts => posts.any (·.mode != .Assume)
  | _ => false

def frameUnbounded (model : SemanticModel) (p : Strata.Laurel.Procedure) : Bool :=
  p.name.uniqueId.any model.heapWriters.contains &&
  match p.body with
  | .Opaque _ _ gs => gs.any (!·.targets.isEmpty) || p.throwsOn.any (!·.modifies.isEmpty)
  | _ => true

def writesUnframed (model : SemanticModel) (cs : List CompositeType) (e : StmtExprMd) : Bool :=
  match e.val with
  | .Assign ts _ => ts.any fun t => (t.val matches .Field ..)
  | .IncrDecr _ _ t => (t.val matches .Field ..)
  | .CompoundAssign _ t _ => (t.val matches .Field ..)
  | .Call none c _ _ => match model.get? c with
    | some (.staticProcedure p) => frameUnbounded model p
    | _ => false
  | .Call (some _) c _ _ => match model.get? c with
    | some (.instanceProcedure _ p) => cs.any fun comp =>
      comp.instanceProcedures.any fun q => q.name.text == p.name.text && frameUnbounded model q
    | _ => true
  | _ => false

def hasFrame (model : SemanticModel) (cs : List CompositeType) (proc : Strata.Laurel.Procedure) : Bool :=
  proc.throwsOn.any (fun b => !b.modifies.isEmpty && !hasModifiesWildcard b.modifies) ||
  match proc.body with
  | .Opaque _ impl gs =>
    gs.any (fun g => !g.targets.isEmpty && !hasModifiesWildcard g.targets) ||
    (!gs.any (fun g => g.guard.isNone && hasModifiesWildcard g.targets) &&
      impl.any (anyStmtExpr (writesUnframed model cs)))
  | _ => false

def translateProcedure (cortexName : String) (proc : Strata.Laurel.Procedure) : CM Cortex.Procedure := do
  let impl := match proc.body with
    | .Transparent b => some b
    | .Opaque _ impl _ => impl
    | _ => none
  let interpreting := !(← get).uncheck && impl.isSome
  let runWithoutBody := !(← get).uncheck && impl.isNone && !(proc.body matches .External)

  let posts := match proc.body with
    | .Opaque posts _ _ => posts
    | _ => []
  let mut requires : List Cortex.Precondition := []
  let mut ensures : List Cortex.Postcondition := []
  if proc.throwsOn.isEmpty then
    for c in proc.preconditions do
      if c.mode == ConditionMode.Assert then
        unsupported c.condition.source s!"a checked precondition of procedure '{proc.name.text}'"
        continue
      let free := c.mode == ConditionMode.Assume
      for (cond, md) in ← contractClauses "a precondition" "precondition" c free do
        requires := requires ++ [({ cond, md, free } : Cortex.Precondition)]
    for c in posts do
      if c.mode == ConditionMode.Assert then
        unsupported c.condition.source s!"a checked postcondition of procedure '{proc.name.text}'"
        continue
      if proc.isInterpretEntry then
        unless c.mode == ConditionMode.Assume do
          unsupported c.condition.source s!"a postcondition of the entry procedure '{proc.name.text}'"
        continue
      let free := c.mode == ConditionMode.Assume
      for (cond, md) in ← withOld (contractClauses "a postcondition" "postcondition" c free) do
        ensures := ensures ++ [{ label := s!"ensures_{ensures.length}", cond, md, free }]
  else if hasContract proc then
    unsupported proc.name.source s!"the contract of procedure '{proc.name.text}'"
  if !interpreting && !runWithoutBody && hasFrame (← getThe TranslateState).model (← get).composites proc then
    unsupported proc.name.source s!"the frame of procedure '{proc.name.text}'"
  let throws ← match proc.throwsType with
    | none => pure none
    | some t => match compositeNameOf t with
      | some n => pure (some n)
      | none =>
        unsupported t.source "a non-composite throws type"
        pure none
  -- A parameter cannot be renamed without changing the procedure's signature, so one that
  -- hides a global is refused instead.
  for p in proc.inputs ++ proc.outputs do
    if (← get).globals.any (·.text == p.name.text) then
      unsupported p.name.source s!"the parameter '{p.name.text}', which has the name of a global variable"
  let inputs ← translateParams proc.inputs
  let outputs ← translateParams proc.outputs
  let body ← impl.mapM fun b => translateBody proc b
  let md := identMd proc.name
  let md := if proc.isInterpretEntry then md.pushElem Imperative.MetaData.interpretEntry (.switch true) else md
  return { name := cortexName, inputs, outputs, throws, throwsInferred := proc.throwsInferred, body, md,
           requires, ensures }

def translateComposite (c : CompositeType) : CM Cortex.CompositeDecl := do
  unless c.typeArgs.isEmpty do unsupported c.name.source "generic composite types"
  let fields ← c.fields.mapM fun f => do return ({ name := f.name.text, ty := ← lty f.type } : Cortex.FieldDecl)
  return { name := c.name.text, extending := c.extending.filterMap compositeNameOf, fields }

def translateConstrained (c : ConstrainedType) : CM Cortex.ConstrainedDecl := do
  -- The constraint and the witness read the binder at the constrained type's base type; the
  -- model of the resolved program does not type the binder, so it is registered here.
  if let some id := c.valueName.uniqueId then
    modifyThe TranslateState fun ts => { ts with model := { ts.model with
      refToDef := ts.model.refToDef.insert id (.quantifierVar c.valueName c.base) } }
  -- A constraint may read fields: the range of a quantifier over the type reads them in the heap
  -- at the quantifier (`Sem.quantRange`).
  let constraint ← if (← isImpureConstraint c.constraint) then do
      unsupported c.constraint.source
        s!"a constraint of '{c.name.text}' that calls a procedure or tests a type"
      pure Cortex.tt
    else pureExpr c.constraint
  let witness ← if hasFieldRead c.witness || (← isImpure c.witness) then pure none else some <$> pureExpr c.witness
  return { name := c.name.text, base := ← lty c.base, binder := ⟨c.valueName.text, ()⟩, constraint, witness }

/-- A Laurel global becomes a Cortex global with the same name, and its initializer becomes
    one `init` command of `globalInit`. `LowerGlobals` runs those commands at the start of an
    entry procedure only; every other procedure starts with an arbitrary value of the global.
    A global without an initializer, or with a hole as initializer, starts with an arbitrary
    value in an entry procedure too. -/
def translateGlobal (f : Field) : CM ((Core.Expression.Ident × LTy) × Imperative.Cmd CortexExpression) := do
  let ty ← lty f.type
  let x : Core.Expression.Ident := ⟨f.name.text, ()⟩
  let md := identMd f.name
  let init ← match f.initializer with
    | none => pure .nondet
    | some e =>
      if e.val matches .Hole .. then pure .nondet
      else if hasFieldRead e || (← isImpure e) then do
        unsupported e.source s!"an initializer of the global '{f.name.text}' that reads the heap, calls a procedure or tests a type"
        pure .nondet
      else (ExprOrNondet.det ·) <$> pureExpr e
  return ((x, ty), .init x ty init md)

def calleeNames (e : StmtExprMd) : List String :=
  collectStmtExprList (fun n => match n.val with
    | .Call _ callee _ _ => [callee.text]
    | _ => []) e

def procedureCallees (p : Strata.Laurel.Procedure) : List String :=
  ((foldProcedureExprsM (m := StateM (List String)) (fun e => modify (· ++ calleeNames e)) p).run []).2

/-- The names of the procedures that the entry procedures of `program` can reach through calls,
    including the instance procedures named by an instance call on any composite, and every
    procedure that a global initializer or a constraint calls. `none` when the program marks no
    entry procedure. -/
def reachableProcedures (program : LaurelProgram) : Option (Std.HashSet String) := Id.run do
  let entries := program.staticProcedures.filter (·.isInterpretEntry)
  if entries.isEmpty then return none
  let composites := program.types.filterMap fun | .Composite c => some c | _ => none
  let instanceProcs := composites.flatMap fun c =>
    c.instanceProcedures.map fun p => (p.name.text, s!"{c.name.text}${p.name.text}", p)
  let roots := entries.map (·.name.text) ++
    program.staticFields.flatMap (fun f => f.initializer.toList.flatMap calleeNames) ++
    program.types.flatMap (fun | .Constrained c => calleeNames c.constraint ++ calleeNames c.witness | _ => [])
  let mut seen : Std.HashSet String := {}
  let mut work := roots
  let mut steps := 0
  while !work.isEmpty && steps < 1000000 do
    steps := steps + 1
    match work with
    | [] => pure ()
    | n :: rest =>
      work := rest
      if seen.contains n then continue
      seen := seen.insert n
      for p in program.staticProcedures do
        if p.name.text == n then work := procedureCallees p ++ work
      for (short, full, p) in instanceProcs do
        if short == n || full == n then
          seen := seen.insert full
          work := procedureCallees p ++ work
  return some seen

def twinCallees (twins : Std.HashSet String) (e : StmtExprMd) : List String :=
  collectStmtExprList (fun n => match n.val with
    | .Call none c _ _ => if twins.contains c.text then [c.text] else []
    | _ => []) e

def reachesItself (calls : Std.HashMap String (List String)) (start : String) : Bool := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut todo := calls.getD start []
  let mut fuel := calls.fold (fun n _ cs => n + cs.length) 0 + 1
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => return false
    | n :: rest =>
      todo := rest
      if n == start then return true
      if seen.contains n then continue
      seen := seen.insert n
      todo := todo ++ calls.getD n []
  return false

def readsGlobal (globals : List Identifier) (e : StmtExprMd) : Bool :=
  (collectStmtExprList (fun n => match n.val with
    | .Var (.Local i) => [i.text]
    | _ => []) e).any fun x => globals.any (·.text == x)

def usesLoweredType (lowered : Std.HashSet String) (e : StmtExprMd) : Bool :=
  let mentions (t : HighTypeMd) : Bool :=
    anyHighType (fun | .UserDefined n => lowered.contains n.text | _ => false) t.val
  (collectStmtExprList (fun n => match n.val with
    | .Quantifier _ p _ _ => [mentions p.type]
    | .Assign targets _ => targets.filterMap fun t => match t.val with
      | .Declare p => p.type.map mentions
      | .Stack (some ty) => some (mentions ty)
      | _ => none
    | .AsType _ t | .IsType _ t | .NewArray t _ => [mentions t]
    | .New ref targs => lowered.contains ref.text :: targs.map mentions
    | .Hole _ (some t) => [mentions t]
    | _ => []) e).any id

def computeTwins (candidates : List Strata.Laurel.Procedure) (lowered : Std.HashSet String) :
    CM (List (Strata.Laurel.Procedure × StmtExprMd)) := do
  let model := (← getThe TranslateState).model
  let prelude := (← get).prelude
  let globals := (← get).globals
  let mut set : Std.HashSet String := candidates.foldl (fun s p => s.insert p.name.text) {}
  let mut fuel := candidates.length + 1
  let mut result : List (Strata.Laurel.Procedure × StmtExprMd) := []
  while fuel > 0 do
    fuel := fuel - 1
    modify fun s => { s with twins := set }
    let mut ok : List (Strata.Laurel.Procedure × StmtExprMd) := []
    for p in candidates do
      unless set.contains p.name.text do continue
      let .Transparent b := p.body | continue
      match FunctionalizeCortex.functionalizeBody model prelude set {} b with
      | .error _ => pure ()
      | .ok (e, _) => if !hasFieldRead e && !(← isImpureInContract e) && !readsGlobal globals e && !usesLoweredType lowered e then ok := ok ++ [(p, e)]
    let calls : Std.HashMap String (List String) :=
      ok.foldl (fun m (p, e) => m.insert p.name.text (twinCallees set e)) {}
    let kept := ok.filter fun (p, _) => !reachesItself calls p.name.text
    let set' : Std.HashSet String := kept.foldl (fun s (p, _) => s.insert p.name.text) {}
    result := kept
    if set'.size == set.size then break
    set := set'
  modify fun s => { s with twins := set }
  return result

def monoOf (t : LTy) : Option Lambda.LMonoTy :=
  match t with
  | .forAll [] m => some m
  | _ => none

partial def monoMentions (names : Std.HashSet String) : Lambda.LMonoTy → Bool
  | .tcons n args => names.contains n || args.any (monoMentions names)
  | _ => false

def twinSignatureOk (loweredTypes : Std.HashSet String) (p : Strata.Laurel.Procedure) : CM Bool := do
  let unsupported := loweredTypes.insert "Array"
  let some out := p.outputs.head? | return false
  for prm in p.inputs do
    let some m := monoOf (← lty prm.type) | return false
    if monoMentions unsupported m then return false
  let some outTy := monoOf (← lty out.type) | return false
  return !monoMentions unsupported outTy

def translateTwin (p : Strata.Laurel.Procedure) (e : StmtExprMd) : CM (Option (LFunc Core.CoreLParams)) := do
  let some out := p.outputs.head? | return none
  let mut inputs : List (Core.Expression.Ident × Lambda.LMonoTy) := []
  for prm in p.inputs do
    let some m := monoOf (← lty prm.type) | return none
    inputs := inputs ++ [(⟨prm.name.text, ()⟩, m)]
  let some outTy := monoOf (← lty out.type) | return none
  let some body := Cortex.LocExpr.toCore? (Cortex.mapExpr (fun
    | .op m o ty => (uncheckedIntOp o.name).map fun n => .op m ⟨n, o.metadata⟩ ty
    | _ => none) (← pureExpr e)) | return none
  let arrow := Lambda.LMonoTy.mkArrow' outTy (inputs.map Prod.snd)
  modify fun s => { s with twinTypes := s.twinTypes.insert p.name.text arrow }
  return some (LFuncG.mk ⟨twinName p.name.text, ()⟩ (inputs := inputs) (output := outTy) (body := some body)
    (attr := #[.inlineIfAllValues]))

def orderTwins (twins : List (Strata.Laurel.Procedure × StmtExprMd)) (set : Std.HashSet String) :
    List (Strata.Laurel.Procedure × StmtExprMd) := Id.run do
  let mut done : Std.HashSet String := {}
  let mut out := #[]
  let mut todo := twins
  let mut fuel := twins.length + 1
  while fuel > 0 && !todo.isEmpty do
    fuel := fuel - 1
    let (ready, rest) := todo.partition fun (_, e) => (twinCallees set e).all done.contains
    for (p, e) in ready do
      out := out.push (p, e)
      done := done.insert p.name.text
    todo := rest
  return out.toList ++ todo

def translateProgram (prelude : Std.HashSet String) (program : LaurelProgram) (reachableOnly : Bool) :
    CM Cortex.UnorderedProgram := do
  let reachable? := if reachableOnly then reachableProcedures program else none
  let isReachable (n : String) : Bool := reachable?.all (·.contains n)
  let program : LaurelProgram := { program with
    staticProcedures := program.staticProcedures.filter fun p =>
      prelude.contains p.name.text || isReachable p.name.text
    types := program.types.filterMap fun (t : TypeDefinition) => match t with
      | .Composite c =>
        if !c.typeArgs.isEmpty && reachable?.isSome then none
        else
          let keep := c.instanceProcedures.filter fun p => isReachable s!"{c.name.text}${p.name.text}"
          some (TypeDefinition.Composite { c with instanceProcedures := keep })
      | t => some t }
  for p in program.staticProcedures do
    if p.is_coroutine then unsupported p.name.source s!"the coroutine '{p.name.text}'"
  unless program.staticFunctions.isEmpty do unsupported .unknown "static functions"
  unless program.constants.isEmpty do unsupported .unknown "constants"
  let composites := program.types.filterMap fun | .Composite c => some c | _ => none
  let userProcs := program.staticProcedures.filter fun p => !prelude.contains p.name.text
  let procNames : Std.HashSet String := userProcs.foldl (fun s p => s.insert p.name.text) {}
  let preludeProcs := program.staticProcedures.filter fun p => prelude.contains p.name.text
  modify fun s => { s with composites, procNames, prelude, preludeProcs,
                           globals := program.staticFields.map (·.name) }
  for g in program.staticFields do
    if composites.any fun c => c.fields.any (·.name.text == g.name.text) then
      unsupported g.name.source s!"the global '{g.name.text}', which has the name of a composite field"
  let globals ← program.staticFields.mapM translateGlobal
  -- The types that the translated procedures and globals mention, directly or through other
  -- types. A type that none mentions is translated too, but the type translation's diagnostics
  -- on it do not refuse the program.
  let mentioned? : Option (Std.HashSet String) :=
    let user := { program with types := [],
                               staticProcedures := program.staticProcedures ++
                                 composites.flatMap (·.instanceProcedures) }
    match filterPrelude { staticProcedures := [], staticFields := [], types := program.types } user with
    | .ok p => some (p.types.foldl (fun s t => s.insert t.name.text) {})
    | .error _ => none
  let mut datatypes : Array (LDatatype Unit) := #[]
  let mut opaqueTypes : Array TypeConstructor := #[]
  let mut cdecls := #[]
  let mut constrained := #[]
  for t in program.types do
    let reported := (← getThe TranslateState).coreDiagnostics
    match t with
    | .Composite c => cdecls := cdecls.push (← translateComposite c)
    | .Constrained c => constrained := constrained.push (← translateConstrained c)
    | .Datatype dt =>
      let ldt ← translateDatatypeDefinition dt
      datatypes := datatypes.push ldt
    | .Opaque ot =>
      unless Core.KnownTypes.keywords.contains ot.name.text do
        opaqueTypes := opaqueTypes.push { name := ot.name.text, params := ot.typeArgs.map (·.text) }
    | .Alias _ => pure ()
    if !mentioned?.all (·.contains t.name.text) then
      modifyThe TranslateState fun ts => { ts with coreDiagnostics := reported }
  let loweredTypes : Std.HashSet String := program.types.foldl (fun s t => match t with
    | .Composite c => s.insert c.name.text
    | .Constrained c => s.insert c.name.text
    | _ => s) {}
  let mut twinCandidates := #[]
  for p in userProcs do
    if (p.body matches .Transparent _) && p.outputs.length == 1 && p.typeArgs.isEmpty
        && (← twinSignatureOk loweredTypes p) then
      twinCandidates := twinCandidates.push p
  let twins ← computeTwins twinCandidates.toList loweredTypes
  let twinSet := (← get).twins
  let mut functions := #[]
  let mut withTwin : Std.HashSet String := {}
  for (p, e) in orderTwins twins twinSet do
    if let some f ← translateTwin p e then
      functions := functions.push f
      withTwin := withTwin.insert p.name.text
  modify fun s => { s with twins := withTwin }
  let model := (← getThe TranslateState).model
  for (p, _) in orderTwins twins twinSet do
    if let .Transparent b := p.body then
      if withTwin.contains p.name.text then
        if let .ok (_, obligations) :=
            FunctionalizeCortex.functionalizeBody model prelude withTwin (← get).twinObligations b then
          modify fun s => { s with twinObligations := s.twinObligations.insert p.name.text obligations }
  let twinTypes := (← get).twinTypes
  let mut procs := #[]
  for p in userProcs do
    let cp ← translateProcedure p.name.text p
    let cp := if withTwin.contains p.name.text then
        match cp.outputs.head? with
        | some (out, _) =>
          let ty := twinTypes.get? p.name.text
          let call := Lambda.LExpr.mkApp Core.coreLoc (.op Core.coreLoc ⟨twinName p.name.text, ()⟩ ty)
            (cp.inputs.map fun (x, _) => mkFvar x.name)
          { cp with ensures := cp.ensures ++ [{ label := s!"asFunction_{p.name.text}", cond := .eq Core.coreLoc (mkFvar out.name) call, md := cp.md, free := true }] }
        | none => cp
      else cp
    procs := procs.push cp
  for c in composites do
    for p in c.instanceProcedures do
      procs := procs.push (← translateProcedure s!"{c.name.text}${p.name.text}" p)
  return { composites := cdecls.toList, constrained := constrained.toList,
           globals := globals.map (·.1), globalInit := globals.map (·.2),
           datatypes := datatypes.toList, opaqueTypes := opaqueTypes.toList,
           functions := functions.toList, procedures := procs.toList }

/-- The locals that `e` yields when every value it can yield is a read of a local: through the
branches of a conditional and the last statement of a block. -/
private partial def copiedLocals (e : StmtExprMd) : Option (List Nat) :=
  match e.val with
  | .Var (.Local y) => y.uniqueId.map ([·])
  | .IfThenElse _ t (some f) => return (← copiedLocals t) ++ (← copiedLocals f)
  | .Block stmts _ [] none => stmts.getLast?.bind copiedLocals
  | _ => none

/-- `model` and `program` with the type `$AnyComposite` of a raised value given to each `catch`
binding that resolution leaves untyped, and to the largest set of locals declared at `Unknown`
such that each local of the set is assigned at least one value other than a hole of no type, and
each such value yields only bindings and locals of the set: the stack slots a handler stores the
binding in, which stack elimination declares at the binding's type, and their copies, including
a copy assigned through itself. A hole of no type assigned to such a local takes the local's
type. A local that is
also assigned another value keeps `Unknown`, and the program is refused. -/
private def typeRaisedCopies (model : SemanticModel) (program : LaurelProgram) :
    SemanticModel × LaurelProgram := Id.run do
  let unknown (t : Option HighTypeMd) : Bool := t.all (·.val matches .Unknown)
  let untypedHole (v : StmtExprMd) : Bool := match v.val with
    | .Hole _ t => unknown t
    | _ => false
  -- The untyped bindings, the locals declared at `Unknown`, and each assignment of a local other
  -- than of a hole of no type, with the locals its value yields when it yields only locals.
  let scan (n : StmtExprMd) : StateM (List Nat × List Nat × List (Nat × Option (List Nat))) Unit := do
    match n.val with
    | .Try _ catches _ =>
      for c in catches do
        if let (true, some id) := (c.bindingType.val matches .Unknown, c.binding.uniqueId) then
          modify fun (b, d, a) => (id :: b, d, a)
    | .Var (.Declare p) =>
      if let (true, some id) := (unknown p.type, p.name.uniqueId) then
        modify fun (b, d, a) => (b, id :: d, a)
    | .Assign ts v =>
      let hole := ts.length == 1 && untypedHole v
      let read := if ts.length == 1 then copiedLocals v else none
      for t in ts do
        match t.val with
        | .Local x =>
          if let (false, some id) := (hole, x.uniqueId) then modify fun (b, d, a) => (b, d, (id, read) :: a)
        | .Declare p =>
          if let some id := p.name.uniqueId then
            modify fun (b, d, a) =>
              (b, if unknown p.type then id :: d else d, if hole then a else (id, read) :: a)
        | _ => pure ()
    | _ => pure ()
  let (_, (bound, declared, assigns)) :=
    (mapLaurelProgramProceduresM (mapProcedureBodiesM fun b => do foldStmtExprM scan b; pure b)
      program).run ([], [], [])
  if bound.isEmpty then return (model, program)
  -- The greatest fixed point: from every declared local whose values all yield only locals, each
  -- round but the last removes the locals with a value that yields a local outside the set.
  let sourcesOf (x : Nat) := assigns.filter (·.1 == x)
  let mut typed : Std.HashSet Nat := Std.HashSet.ofList bound
  let mut cand := declared.filter fun x =>
    !typed.contains x && !(sourcesOf x).isEmpty && (sourcesOf x).all (·.2.isSome)
  typed := cand.foldl (·.insert ·) typed
  for _ in declared do
    let out := cand.filter fun x => !(sourcesOf x).all (·.2.any (·.all typed.contains))
    if out.isEmpty then break
    typed := out.foldl (·.erase ·) typed
    cand := cand.filter (!out.contains ·)
  let refToDef := typed.fold (init := model.refToDef) fun m id =>
    match m.get? id with
    | some (.var n _) => m.insert id (.var n (anyCompositeTy n.source))
    | _ => m
  let retype (p : Parameter?) : Parameter? :=
    if p.name.uniqueId.any typed.contains then { p with type := some (anyCompositeTy p.name.source) } else p
  let program := mapLaurelProgramProcedures (mapProcedureBodiesM (m := Id) (mapStmtExpr fun n =>
    match n.val with
    | .Var (.Declare p) => ⟨.Var (.Declare (retype p)), n.source⟩
    | .Try body catches fin => ⟨.Try body (catches.map fun c =>
        if c.binding.uniqueId.any typed.contains then
          { c with bindingType := anyCompositeTy c.bindingType.source } else c) fin, n.source⟩
    | .Assign ts v =>
      let target := match ts with
        | [⟨.Local x, _⟩] => x.uniqueId
        | [⟨.Declare p, _⟩] => p.name.uniqueId
        | _ => none
      let v := match v.val with
        | .Hole d t =>
          if unknown t && target.any typed.contains then ⟨.Hole d (some (anyCompositeTy v.source)), v.source⟩
          else v
        | _ => v
      ⟨.Assign (ts.map fun t => match t.val with
        | .Declare p => ⟨.Declare (retype p), t.source⟩
        | _ => t) v, n.source⟩
    | _ => n)) program
  return ({ model with refToDef }, program)

/-! ## Atomic `new`

A `new x C(f := e, …)` sets the fields it lists in one step, and leaves every other field with an
arbitrary value of its type, as Laurel leaves a field that is not written (`Sem.listedFields`).
`atomicNews` folds the writes `y#f := e` of the new object that follow its `new` in the block,
through its copies `y := x`, into initializers, keeping the program's runs and the order of its
checks and assumptions: the `new` moves down to the last of them, past assignments to a variable
of a primitive type that do not name the object, assign no variable an initializer reads, and
apply no function (`movable`); a copy whose target an initializer reads is not folded. -/

namespace AtomicNew

open Cortex.Sem (newFields)

/-- The names a command reads or assigns. -/
def cmdNames (c : IRCmd) : List String := Cortex.assignedNames c ++ Cortex.Liveness.cmdUses c

/-- A primitive type, which no lowering gives a constraint: neither a constrained type, nor a
class or array type, whose variables get the constraint of their allocation over the heap API. -/
def plainTy : Core.Expression.Ty → Bool
  | .forAll [] (.tcons n []) => ["bool", "int", "real", "string"].contains n
  | _ => false

/-- The variables of `p` whose every declaration, as a parameter or by an `init`, has a primitive
type. -/
def plainVars (p : Cortex.Procedure) : List String :=
  let inits := p.body.elim [] fun b => b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.filterMap
    fun | .cmd (.init x t _ _) => some (x, t) | _ => none
  let ds := p.inputs ++ p.outputs ++ inits
  (ds.filter (plainTy ·.2)).map (·.1.name) |>.filter fun n =>
    !ds.any fun (y, t) => y.name == n && !plainTy t

/-- Whether an assigned value is arbitrary or an expression that applies no function and reads
no field or element. -/
def opFree : Imperative.ExprOrNondet CortexExpression → Bool
  | .nondet => true
  | .det e => (Lambda.LExpr.getOps e).isEmpty && !e.hasRead

/-- A command that a `new` can be moved past, `plain` being the variables of the procedure that
have a primitive type: an assignment to such a variable of an arbitrary value or of an expression
that applies no function, to which no lowering attaches a constraint check, an assumption or a
precondition check. The checks of the `new`'s initializers run at the `new`, so a command moved
above it runs before them: every other command can check, assume or block (an assertion, an
assumption, an assignment to a variable of a constrained, class or array type, a cast, a field
access, a checked `new`, a call), and stays after them. -/
def movable (plain : List String) : IRCmd → Bool
  | .cmd (.init _ t e _) => plainTy t && opFree e
  | .cmd (.set (.var x) e _) => plain.contains x.name && opFree e
  | _ => false

/-- The scan of the commands that follow a `new`. -/
structure Scan where
  /-- The new object's variable and its copies. -/
  al : List String
  /-- The variables of the procedure that have a primitive type (`plainVars`). -/
  plain : List String := []
  inits : List (FieldRef × Expr) := []
  /-- The variables the initializers read. -/
  vals : List String := []
  /-- The commands before the last initializer or copy, which go before the `new`. -/
  before : Array (Bool × IRCmd) := #[]
  /-- The copies, which go after the `new`. -/
  copies : Array (Bool × IRCmd) := #[]
  /-- The commands since the last initializer or copy, which stay after the `new`. -/
  pending : Array (Bool × IRCmd) := #[]

/-- Scans the commands that follow `new x C`, `fs` being the fields of `C`; returns the scan and
the commands after it. Each command carries whether its `new`, if any, is already folded. -/
partial def scan (fs : List FieldRef) (st : Scan) :
    List (Bool × IRCmd) → Scan × List (Bool × IRCmd)
  | [] => (st, [])
  | (d, c) :: rest =>
    let names := cmdNames c
    let named := names.any st.al.contains
    match c with
    | .cmd (.set (.var y) (.det (.read _ (.var z) _)) _) =>
      if st.al.contains z.name && !st.al.contains y.name && !st.vals.contains y.name then
        scan fs { st with al := y.name :: st.al, before := st.before ++ st.pending, pending := #[],
                          copies := st.copies.push (d, c) } rest
      else skip named d c rest
    | .writeField (.read _ (.var y) _) f e _ =>
      let ev := Cortex.Liveness.exprVars e
      if st.al.contains y.name && fs.contains f && !(st.inits.any (·.1 == f)) &&
          !ev.any st.al.contains then
        scan fs { st with inits := st.inits ++ [(f, e)], vals := st.vals ++ ev,
                          before := st.before ++ st.pending, pending := #[] } rest
      else skip named d c rest
    | _ => skip named d c rest
where
  skip (named : Bool) (d : Bool) (c : IRCmd) (rest : List (Bool × IRCmd)) :
      Scan × List (Bool × IRCmd) :=
    if !named && movable st.plain c && !(Cortex.assignedNames c).any st.vals.contains then
      scan fs { st with pending := st.pending.push (d, c) } rest
    else (st, (d, c) :: rest)

/-- Folds the field writes that follow each `new` of a block into its initializers, in the order
of `newFields`. -/
partial def foldCmds (Γ : UnorderedProgram) (plain : List String) (out : Array IRCmd) :
    List (Bool × IRCmd) → Array IRCmd
  | [] => out
  | (false, .new x c [] md) :: rest =>
    let fs := newFields Γ c
    let (st, after) := scan (fs.map Prod.fst) { al := [x.name], plain } rest
    if st.inits.isEmpty && st.copies.isEmpty then foldCmds Γ plain (out.push (.new x c [] md)) rest
    else
      let inits := fs.filterMap fun (r, _) => (st.inits.lookup r).map (r, ·)
      foldCmds Γ plain out
        (st.before.toList ++ [(true, .new x c inits md)] ++ st.copies.toList ++ st.pending.toList ++
          after)
  | (_, c) :: rest => foldCmds Γ plain (out.push c) rest

/-- `b` with the field writes after each `new` of each block folded into it. -/
def foldBody (Γ : UnorderedProgram) (plain : List String) (b : Body) : Body :=
  { b with cfg := { b.cfg with blocks := b.cfg.blocks.map fun (l, blk) =>
    (l, { blk with cmds := (foldCmds Γ plain #[] (blk.cmds.map (false, ·))).toList }) } }

/-- The program with the writes after each `new` folded into its initializers. -/
def atomicNews (Γ : UnorderedProgram) : UnorderedProgram :=
  Γ.mapProcedures fun p => { p with body := p.body.map (foldBody Γ (plainVars p)) }

end AtomicNew

/-- The Cortex program of a resolved Laurel program, the writes that follow each `new` folded into
its initializers (`AtomicNew.atomicNews`). Every operator and binder that the translation leaves
without a type annotation is annotated as the type checker annotates it (`TypeCheck.annotateOps`). -/
def run (model : SemanticModel) (program : LaurelProgram) (overflowChecks : Core.OverflowChecks := {})
    (uncheck : Bool := true) (reachableOnly : Bool := true) :
    Option Cortex.UnorderedProgram × List Message :=
  let prelude : Std.HashSet String :=
    coreDefinitionsForLaurel.staticProcedures.foldl (fun s p => s.insert p.name.text) {}
  let (model, program) := typeRaisedCopies model program
  let keptTypeNames := model.refToDef.fold (init := {}) fun (s : Std.HashSet String) _ n =>
    match n with
    | .compositeType c => s.insert c.name.text
    | .constrainedType c => s.insert c.name.text
    | _ => s
  let initState : TranslateState := { model, overflowChecks, keepUserTypes := true, keptTypeNames }
  let st : CState := { cur := { label := "$start" }, uncheck }
  let (res, ts) := runTranslateM initState ((translateProgram prelude program reachableOnly).run' st)
  -- The type translation reports a type it cannot translate as a core diagnostic and goes on
  -- with the type `LaurelResolutionErrorPlaceholder`, so the program is refused on any of them.
  -- An expression diagnostic is reported as both, and is kept once.
  let diags := ts.diagnostics.reverse
  let diags := diags ++ ts.coreDiagnostics.filter (!diags.contains ·)
  match res with
  | .error msg => (none, diags ++ [Message.fromString s!"Cortex translation failed: {msg}" MessageKind.strataBug])
  | .ok m =>
    if diags.any (·.kind != .warning) then (none, diags)
    else (some (TypeCheck.annotateOps (AtomicNew.atomicNews m).currentOutsideEntry), diags)

end

end Cortex.FromLaurel
