/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.ConcreteHeap
meta import Strata.Languages.Core.ConcreteHeapSupport
public import Strata.Transform.HeapLowering
public import Strata.Transform.HeapLowering.Hosted
import Strata.Transform.CFGLoopElim

/-! Source elaboration of the opt-in Core heap API. The declaration list returned here
    enters the verifier pipeline as the source program; the pipeline's own type check
    annotates it before any phase or semantics consumes type information. -/

namespace Core.Heap.Concrete
public section

open Lambda Imperative

def mapDeclExprs (rewrite : Expr → Expr) (d : Decl) : Decl :=
  let fn (f : Function) := { f with
    body := f.body.map rewrite, axioms := f.axioms.map rewrite,
    preconditions := f.preconditions.map (fun c => { c with expr := rewrite c.expr }),
    measure := f.measure.map rewrite }
  let md := d.metadata.mapExprs rewrite
  match d with
  | .type t _ => .type t md
  | .func f _ => .func (fn f) md
  | .recFuncBlock fs _ => .recFuncBlock (fs.map fn) md
  | .ax a _ => .ax { a with e := rewrite a.e } md
  | .lemma l _ => .lemma { l with e := rewrite l.e } md
  | .distinct n es _ => .distinct n (es.map rewrite) md
  | .proc p _ =>
    let q := p.mapExprs rewrite
    let body := match q.body with
      | .cfg g o => .cfg (Core.DetCFG.mapCmdsGuards g (Command.mapExpr rewrite) rewrite) o
      | other => other
    .proc { q with body } md

/-- The generated allocator contains a nondeterministic assignment, which not every
    pipeline mode accepts. Install its procedure only for programs that call it, so a
    program that never allocates keeps its full choice of pipelines. -/
private def fieldsBlock (fields : List FieldInfo) (p : Program) : List Decl :=
  let allocates := p.callSites.any (·.procName == heapNewProc.header.name.name)
  storageDecls fields ++ supportDeclsAfterHeap.filter fun d =>
    allocates || !d.getProc?.any isHeapNew

/-- Match the private datatype constructor, so user-defined types named Heap stay ordinary. -/
def isConcreteProgram (p : Program) : Bool := p.decls.any fun d => match d with
  | .type (.data ds) _ =>
    ds.any fun t => t.name == "Heap" && t.constrs.any (·.name.name == "$__heap.MkHeap")
  | _ => false

private def startsWithDecls (ds headDecls : List Decl) : Bool :=
  ds.length >= headDecls.length && (headDecls.zip ds).all fun (a,b) => matchesApiDecl a b

/-- Payload types must be available when the row type is declared. Their transitive type
    dependencies already precede them in the checked source. -/
private def splitSchemaTypes (fields : List FieldInfo) (ds : List Decl) : List Decl × List Decl :=
  let constructors (ts : List LMonoTy) := ts.flatMap fun t => t.getTyConstructors.map tyName
  let required := constructors (fields.map (·.ty))
  let (_, schema, client) := ds.foldr (init := (required, [], [])) fun d (needed, pre, rest) =>
    match d with
    | .type td _ =>
      if td.names.any (fun n => needed.contains n.name) then
        let deps := match td with
          | .syn s => [s.type]
          | .data ts => ts.flatMap fun t => t.constrs.flatMap fun c => c.args.map (·.2)
          | .con _ => []
        (constructors deps ++ needed, d :: pre, rest)
      else (needed, pre, d :: rest)
    | _ => (needed, pre, d :: rest)
  (schema, client)

/-- A call executes in its caller's factory. If a forward call crosses a payload datatype,
    hoisting its constructors would give the callee laws the original caller did not have.
    Any transitive path crossing the declaration includes such a direct edge. -/
private def checkPayloadScopes (types client : List Decl) : Except Strata.Message Unit := do
  for d in types do
    if let .type (.data _) _ := d then
      let (earlier, later) := client.span (fun other => other.name != d.name)
      let laterProcs := Std.HashSet.ofList
        (later.filterMap fun decl => decl.getProc?.map (·.header.name.name))
      for caller in earlier do
        if let some site :=
            caller.callSites.find? (fun site => laterProcs.contains site.procName) then
          throw (caller.metadata.toDiagnosticF f!"heap source: call from {caller.name.name} to \
            {site.procName} crosses field payload datatype {d.name.name}; declare the datatype \
            before the caller")

private def assemble (client : Program) : Except Strata.Message Program := do
  let info := HeapInfo.ofDecls client.decls
  let fields := info.fields
  let (types, ds) := splitSchemaTypes fields client.decls
  checkPayloadScopes types client.decls
  let ds := ds.map (mapDeclExprs (resolveFieldAccess fields))
  let out := { client with
    decls := supportDeclsBeforeHeap info ++ types ++ fieldsBlock fields client ++ ds }
  if let some n := outputNameConflict? out then
    throw (Strata.Message.fromString s!"heap source: duplicate name {n}")
  return out

/-- Core's normal pre-typecheck preparation lifts choice locals out of cyclic CFGs.
    Validate the same program a verifier will type check, retaining the source CFG. -/
def typeCheckWithChoices (p : Program) (moreFns : Lambda.Factory CoreLParams) :
    Except Strata.Message Program :=
  let ds := p.decls.map fun d => match d with
    | .proc q md => match q.body with
      | .cfg g origin =>
        if (CFG.cycleLabelsWith g.succMap [g.entry]).isEmpty then d
        else .proc { q with body := .cfg (Core.CFGLoopElim.hoistNondetChoices g) origin } md
      | _ => d
    | _ => d
  (Core.typeCheck .quiet { p with decls := ds } (moreFns := moreFns)).mapError fun err =>
    { err with message := s!"❌ Type checking error.\n{err.message}" }

private def checkClient (client : Program) (moreFns : Lambda.Factory CoreLParams) :
    Except Strata.Message Unit := do
  let surface ← typeCheckWithChoices { decls := publicApiDecls ++ client.decls } moreFns
  unless surface.decls.length == publicApiDecls.length + client.decls.length do
    throw (Strata.Message.fromString
      "heap source: internal: type checking changed the number of declarations")
  let errors := concreteClientErrors { decls := surface.decls.drop publicApiDecls.length }
  if let (md, _) :: _ := errors then
    throw (md.toDiagnosticF ("\n".intercalate (errors.map Prod.snd)))

/-- Admit the surface language using the public signatures only. In particular the
    checker cannot supply a heap law as a premise to an entry in the resulting Core program.
    Running under `--heap-api` reserves every API name for the API, whether the
    program uses the API or not: a declaration bearing one is refused outright.
    Verifying without the flag lets the program own the names, within what the
    grammar admits — the spellings remain grammar tokens, so declarations quote
    them (`|Ref.null|`) and calls keep the API arities. A program that never mentions
    the vocabulary passes through unchanged. -/
def elaborate (p : Program) (moreFns : Lambda.Factory CoreLParams := Lambda.Factory.default) :
    Except Strata.Message Program := do
  if isConcreteProgram p then return p
  -- Check every name a declaration introduces, datatype constructors and the
  -- members of a recursive block included — not just the head name.
  let reserved := declaredNames apiDecls
  if let some (d, n) := p.decls.findSome? fun d =>
      ((declaredNames [d]).find? reserved.contains).map (d, ·) then
    throw (d.metadata.toDiagnosticF f!"heap source: {n} collides with the hosted heap API")
  unless Hosting.hostedDetect p do return p
  checkClient p moreFns
  assemble p

/-- Recover public field syntax for the optional representation pass. Authenticate both
    generated segments and their original lexical positions before removing declarations. -/
def clientView (p : Program) (moreFns : Lambda.Factory CoreLParams := Lambda.Factory.default) :
    Except String (Option Program) := do
  if !isConcreteProgram p then return none
  let info := HeapInfo.ofDecls p.decls
  let pre := supportDeclsBeforeHeap info
  let block := fieldsBlock info.fields p
  let failMsg := "the generated concrete heap declarations must appear unmodified, in \
    their original positions; recover the client view before any transformation"
  unless startsWithDecls p.decls pre do throw failMsg
  let ds := p.decls.drop pre.length
  let cut := ds.findIdx (fun d => d.name == (block.headD default).name)
  unless startsWithDecls (ds.drop cut) block do
    -- The source keeps client field types as written, but Core expands payload aliases
    -- in the generated row and accessors. Compare against that checked form as well.
    let schemaDecls := pre ++ ds.take cut
    let checked ← (typeCheckWithChoices { decls := schemaDecls ++ block } moreFns).mapError toString
    unless checked.decls.length == schemaDecls.length + block.length do throw failMsg
    unless startsWithDecls (ds.drop cut) (checked.decls.drop schemaDecls.length) do throw failMsg
  let own := ds.take cut ++ ds.drop (cut + block.length)
  let client : Program := { decls := own.map (mapDeclExprs (restoreFieldAccess info.fields)) }
  (checkClient client moreFns).mapError toString
  let rebuilt ← (assemble client).mapError toString
  -- In particular an intervening change to client scope cannot relocate a type or a body.
  unless (rebuilt.decls.map (·.name)) == (p.decls.map (·.name)) do throw failMsg
  return some client

/-- In the prescribed allocator, a call's full transition from `old h` to `(h,r)`
    is exactly its two postconditions. Keep this check tied to the generated code:
    any change to its guard, assignment, signature or contract must justify the
    validation rule again. -/
private def allocatorHasExactPostconditions : Bool := Id.run do
  let some (.proc q _) := supportDeclsAfterHeap.find? (·.getProc?.any isHeapNew) | return false
  let .proc q _ := normDecl (.proc q #[]) | return false
  let .structured [.cmd (.cmd (.set r .nondet _)), .cmd (.cmd (.assume _ guard _)),
      .cmd (.cmd (.set h (.det mark) _))] false := q.body | return false
  let oldHeap := LExpr.fvar valueLoc (CoreIdent.mkOld h.name) none
  let atEntry (e : Expr) := e.substFvars [(h, oldHeap)]
  let v (id : CoreIdent) := LExpr.fvar valueLoc id none
  return q.header.typeArgs.isEmpty && q.header.lemmas.isEmpty &&
    q.header.inputs == [(h, heapTy), ("t", tagTy)] &&
    q.header.outputs == [(h, heapTy), (r, refTy)] &&
    (guard.collectFvarNames ++ mark.collectFvarNames).all ([h, "t", r].contains ·) &&
    q.spec.preconditions.isEmpty &&
    q.spec.postconditions.keys == ["Heap.new_freshFor", "Heap.new_mark"] &&
    q.spec.postconditions.values.all (·.attr == .Default) &&
    q.spec.postconditions.values.map (·.expr) == [atEntry guard, .eq valueLoc (v h) (atEntry mark)]

#guard allocatorHasExactPostconditions

end
end Core.Heap.Concrete
