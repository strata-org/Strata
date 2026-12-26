/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Pipeline.Messages

public import Strata.Languages.Core.AxiomType
public import Strata.Languages.Core.LemmaType
public import Strata.Languages.Core.DistinctType
public import Strata.Languages.Core.FunctionType
public import Strata.Languages.Core.RecFuncBlockType
public import Strata.Languages.Core.ProcedureType
public import Strata.DL.Lambda.LExprT
public import Strata.Languages.Core.Factory
public import Strata.Transform.SplitBlocks

public section

/-!
# Type checking Core programs

TODO: add the soundness theorem `Core.typeCheck_sound_output`: the program
the checker returns satisfies `ProgramWellTyped` and `ProgramNamesWF`.
-/

---------------------------------------------------------------------

namespace Core

open Std (ToFormat Format format)
open Lambda
open Strata (Message FileRange)

/-- The type context with the built-in functions and known types. -/
def initTyContext : Expression.TyContext :=
  { Lambda.LContext.default with
      functions := Core.Factory,
      knownTypes := Core.KnownTypes }

namespace Factory

/-- Check `func` against `C` at `Env`, with rigid constants that avoid the names of `scope`,
    returning the environment. -/
def checkFunction (scope : Thunk (Std.HashSet String)) (C : Expression.TyContext)
    (Env : Expression.TyEnv) (func : LFunc CoreLParams) : Except Format Expression.TyEnv := do
  let _ ← Function.typeCheckIn scope C Env func.toFunc
  .ok Env

/-- Check `func` of the factory of `C` against `C` at `Env`, with rigid constants that avoid
    the names of `scope`. The factory is used as given, so the type parameters of `func` must
    not start with a reserved prefix. -/
def checkFactoryFunction (scope : Thunk (Std.HashSet String)) (C : Expression.TyContext)
    (Env : Expression.TyEnv) (func : LFunc CoreLParams) : Except Format Expression.TyEnv := do
  checkTypeArgsAllowed s!"Factory function '{func.name.name}'" func.typeArgs
  checkFunction scope C Env func

/-- Check every function of `C` in order, threading the environment, with rigid constants that
    avoid the names of `scope`. -/
def typeCheckIn (scope : Thunk (Std.HashSet String)) (C : Expression.TyContext)
    (T : Expression.TyEnv) : Except Format Expression.TyEnv :=
  C.functions.toArray.foldlM (checkFactoryFunction scope C) T

/-- `typeCheckIn` against the set of the type names in scope in `C` and `T`, built at most once,
    when a function is polymorphic. -/
def typeCheck (C : Expression.TyContext) (T : Expression.TyEnv)
    : Except Format Expression.TyEnv :=
  typeCheckIn (scopeTyNameThunk C T) C T

/-- Check `func` against `C` at `Env`, with rigid constants that avoid the names of `S`, then
    add it to `C` with its reserved type parameters renamed, and add the type names of its
    signature to `S`. -/
def checkThenAddOne (Env : Expression.TyEnv)
    (acc : Expression.TyContext × Std.HashSet String) (func : LFunc CoreLParams) :
    Except Message (Expression.TyContext × Std.HashSet String) := do
  let (C, S) := acc
  let (renamed, _) ← Function.typeCheckIn (Thunk.pure S) C Env func.toFunc
    |>.mapError Message.fromFormat
  let func' := { func with toFunc := renamed }
  let functions ← C.functions.tryPush func'
  .ok ({ C with functions }, S.insertMany (funcSigTyNames func'))

/-- Check each function of `fns` in order at `Env` against `C` extended by the functions before
    it, adding each function once checked; `S` holds the type names in scope and grows with
    the signatures of the added functions. -/
def checkThenAddIn (S : Std.HashSet String) (C : Expression.TyContext) (Env : Expression.TyEnv)
    (fns : Array (LFunc CoreLParams)) :
    Except Message (Expression.TyContext × Std.HashSet String) :=
  fns.foldlM (checkThenAddOne Env) (C, S)

/-- `checkThenAddIn` started from the set of the type names in scope in `C` and `Env`, returning
    only the context. -/
def checkThenAdd (C : Expression.TyContext) (Env : Expression.TyEnv)
    (fns : Array (LFunc CoreLParams)) : Except Message Expression.TyContext :=
  Prod.fst <$> checkThenAddIn (scopeTyNameThunk C Env).get C Env fns

/-- The number of functions in the factory of `C`. Kept out of line so the size is read before a
    later call extends `C`'s factory, which can then extend it in place rather than copy it. -/
@[noinline] def numFunctions (C : Expression.TyContext) : Nat :=
  C.functions.toArray.size

end Factory

/-- The proposition check of an axiom or a lemma declaration against a set of the type names
    in scope, returning the checked declaration (a lemma comes back with its reserved type
    parameters renamed); `none` for other declarations. -/
def Decl.propCheck? (d : Decl) (C : Expression.TyContext) :
    Option (Std.HashSet String → Expression.TyEnv → Except Format (Decl × Expression.TyEnv)) :=
  match d with
  | .ax a md => some fun _ Env => do
    let (e, Env') ← Axiom.typeCheckIn C Env a
    .ok (.ax { a with e } md, Env')
  | .lemma l md => some fun S Env => do
    let (l', Env') ← Lemma.typeCheckIn (Thunk.pure S) C Env l
    .ok (.lemma l' md, Env')
  | _ => none

/-- Check an axiom or a lemma declaration against the set `S` of the type names in scope,
    returning it with its checked proposition; `none` for other declarations. -/
def Decl.routePropBeforeRegistration (d : Decl) (S : Std.HashSet String)
    (C : Expression.TyContext) (Env : Expression.TyEnv) (fileRange : FileRange) :
    Except Message (Option Decl × Expression.TyEnv) :=
  match d.propCheck? C with
  | some check => do
    let (d', Env') ← check S Env.pushEmptySubstScope
      |>.mapError (fun e => Message.withRange fileRange e)
    .ok (some d', Env'.popSubstScope)
  | none => .ok (none, Env)

/-- Check a distinct declaration, returning its checked expressions; `none` for other
    declarations. -/
def Decl.routeDistinctBeforeRegistration (d : Decl) (C : Expression.TyContext)
    (Env : Expression.TyEnv) (fileRange : FileRange) :
    Except Message (Option (List Expression.Expr) × Expression.TyEnv) :=
  match d with
  | .distinct name es _ => do
    let Env0 := Env
    let Env := Env.pushEmptyContext.pushEmptySubstScope
    let (es, Env) ← Distinct.typeCheck C Env name es
      |>.mapError (fun e => Message.withRange fileRange
        (hideUnifierGeneratedNames C.knownTypes (toString e)))
    let Env := Env.popSubstScope.popContext
    .ok (some es, Env.updateContext Env0.context)
  | _ => .ok (none, Env)

namespace Program

/-- Reject a call from a procedure of `program` to a procedure of `program` placed after it and
    outside its procedure block: a procedure calls only itself, the procedures placed before it,
    and the members of its own procedure block: the run of consecutive procedures with its block
    tag, so a callee placed later is a member only if every declaration from the caller to the
    callee carries that tag. A call to a name that is no procedure of `program` is left to the
    call checker. A procedure name stands for its first declaration.

    Also reject an axiom attached (`Decl.attachedBlock?`) to anything but a function block
    declared before it: to a procedure, to a name that no function of `program` has, to a member
    of a `rec` function block other than its first, or to a block declared after the axiom. -/
def checkProcedureScope (program : Program) : Except Message Unit := do
  let decls := program.decls.toArray
  let mut index : Std.HashMap String Nat := {}
  -- `blockOf[f]`: the first function of the function block that declares `f`, and the block's
  -- position.
  let mut blockOf : Std.HashMap String (String × Nat) := {}
  for h : i in [0:decls.size] do
    match decls[i] with
    | .proc p _ =>
      if !index.contains p.header.name.name then index := index.insert p.header.name.name i
    | .func f _ =>
      if !blockOf.contains f.name.name then blockOf := blockOf.insert f.name.name (f.name.name, i)
    | .recFuncBlock fs _ =>
      if let some f := fs.head? then
        for g in fs do
          if !blockOf.contains g.name.name then
            blockOf := blockOf.insert g.name.name (f.name.name, i)
    | _ => pure ()
  -- `runEnd[k]` is the last position `l ≥ k` such that the declarations `k` to `l` all carry
  -- the block tag of declaration `k`.
  let tags := decls.map (·.procBlockTag?)
  let mut runEnd : Array Nat := Array.replicate decls.size 0
  for k' in [0:decls.size] do
    let k := decls.size - 1 - k'
    let next := if tags[k + 1]? == some tags[k]! then runEnd[k + 1]! else k
    runEnd := runEnd.set! k next
  for h : a in [0:decls.size] do
    let decl := decls[a]
    if let some n := decl.attachedBlock? then
      let ax := decl.name.name
      if index.contains n then
        throw (decl.metadata.toDiagnosticF
          f!"Axiom '{ax}' is attached to procedure '{n}': axioms are attached to function \
             blocks only.")
      match blockOf.get? n with
      | none =>
        throw (decl.metadata.toDiagnosticF
          f!"Axiom '{ax}' is attached to '{n}', which names no function of the program: \
             axioms are attached to function blocks only.")
      | some (first, pos) =>
        if first != n then
          throw (decl.metadata.toDiagnosticF
            f!"Axiom '{ax}' is attached to '{n}', a member of the `rec` function block of \
               '{first}' other than its first: an axiom is attached to a `rec` function block \
               by the name of its first function, '{first}'.")
        if a < pos then
          throw (decl.metadata.toDiagnosticF
            f!"Axiom '{ax}' is attached to the function block of '{n}', which is declared \
               after it: an attached axiom is declared after its block.")
    let .proc proc md := decl | continue
    let caller := proc.header.name.name
    let tag := decl.procBlockTag?
    let some i := index.get? caller | continue
    for cs in proc.callSites do
      let some j := index.get? cs.procName | continue
      let sameBlock := tag.isSome && tags[i + 1]? == some tag && j ≤ runEnd[i + 1]!
      unless j ≤ i || sameBlock do
        let fileRange := Imperative.getFileRange md |>.getD FileRange.unknown
        throw ((cs.md.toDiagnosticF
          f!"Procedure '{caller}' calls procedure '{cs.procName}', which is declared later, \
             outside a common procedure block: place '{cs.procName}' before '{caller}', or put \
             both in one `rec procedure` block. A program written when calls to later procedures \
             were accepted can be migrated with `--migrate-decl-order`.").withRangeIfUnknown fileRange)

/-- The spans of the declarations `ds` that must be procedure blocks for `ds` to call no
    procedure placed later outside a block: the pairs `(s, e)` of positions, in order, of each
    minimal run of consecutive declarations, from the procedure `s` to the procedure `e`, that
    covers every call from a procedure to a procedure placed after it (the interval from caller
    to callee) and every existing procedure block it meets. A call to a name that is no
    procedure of `ds` is ignored, and a procedure name stands for its first declaration. The
    declarations of a span other than procedures, such as axioms and functions, must be moved
    out of it, before or after the block, to make its procedures one block. -/
def forwardCallSpans (ds : List Decl) : List (Nat × Nat) := Id.run do
  let decls := ds.toArray
  let mut index : Std.HashMap String Nat := {}
  for h : i in [0:decls.size] do
    if let .proc p _ := decls[i] then
      if !index.contains p.header.name.name then index := index.insert p.header.name.name i
  -- `reach i`: the last procedure that the procedure at `i` calls, or `i` if it calls none
  -- later; a member of a procedure block also reaches the next declaration when that is a
  -- member of the same block.
  let reach (i : Nat) : Nat := match decls[i]? with
    | some d@(.proc q _) =>
      let byCall := q.callSites.foldl (fun m cs => max m ((index.get? cs.procName).getD i)) i
      if d.procBlockTag?.isSome && (decls[i + 1]?.bind (·.procBlockTag?)) == d.procBlockTag?
      then max byCall (i + 1) else byCall
    | _ => i
  let mut spans : Array (Nat × Nat) := #[]
  let mut i := 0
  for _ in [0:decls.size] do
    if i ≥ decls.size then break
    let mut e := reach i
    if e > i then
      let mut j := i + 1
      for _ in [0:decls.size] do
        if j > e then break
        e := max e (reach j)
        j := j + 1
      spans := spans.push (i, e)
    i := e + 1
  return spans.toList

/-- Whether the declarations of `decls` from position `s` to position `e` are already one
    procedure block: all procedures, with one block tag, the tag of the declaration at `s`. -/
def spanIsProcBlock (decls : Array Decl) (s e : Nat) : Bool :=
  (decls.extract s (e + 1)).all fun d =>
    d.isProc && d.procBlockTag?.isSome && d.procBlockTag? == (decls[s]?.bind (·.procBlockTag?))

/-- The parameters of `f` that `e` reads free with a type annotation other than the parameter's
    own type, in the order of `f.inputs`. -/
def misannotatedParams (f : Function) (e : Expression.Expr) : List CoreIdent :=
  let free := LExpr.freeVars e
  (f.inputs.filter fun (x, τ) => free.any fun (y, ty?) => y == x && ty?.any (· != τ)).map (·.1)

/-- `e`, an own axiom of `f` (`Function.axioms`), quantified universally over the parameters of
    `f` it reads free, with their types, in the order of `f.inputs`, the first outermost
    (`Lemma.forallOver`), so that it is closed over them. `none` if `e`, or the type of such a
    parameter, mentions a type parameter of `f`, or if `e` reads such a parameter with a type
    annotation other than the parameter's type (`misannotatedParams`): `Lemma.forallOver` binds
    each occurrence of the parameter at the parameter's type, whatever its annotation. -/
def closeFuncAxiom (f : Function) (e : Expression.Expr) : Option Expression.Expr :=
  let free := (LExpr.freeVars e).map (·.1)
  let binders := f.inputs.filter (free.contains ·.1)
  let tyVars := annotTyVars e ++ binders.flatMap (LMonoTy.freeVars ·.2)
  if tyVars.any f.typeArgs.contains || !(misannotatedParams f e).isEmpty then none
  else some (Lemma.forallOver binders e)

/-- Move the axioms that the functions of `program` carry themselves (`Function.axioms`) out of
    them, into program axioms attached to their function block. Each axiom of a function
    becomes a `Decl.ax` placed right after the declaration of its function, or after the whole
    block for a member of a `rec` function block, in order: those of the first function first,
    each function's in its order. It is attached (`Decl.blockAxiomField`) to the block by the
    name of the function, or of the block's first function, and carries the source position of
    the function's declaration. The `i`-th axiom of the function `f` is named `f_axiom_i`, made
    fresh against the names of the program's declarations (`Decl.attachedFuncAxioms`).

    An own axiom may read the function's parameters free, which the semantics quantifies
    universally (`Lambda.FactoryG.AxiomsSatisfied`), while a program axiom must be closed. So
    each moved axiom is closed first (`closeFuncAxiom`). An own axiom that `closeFuncAxiom`
    cannot close is not moved: it stays in the function, with an error (kind `userError`, at the
    function's position) saying that it must be rewritten by hand. That is one that mentions a
    type parameter of its function, as a program axiom takes no type parameters
    (`Axiom.typeCheckIn`), or one that reads a parameter of its function with a type annotation
    other than the parameter's type, which closing it would silently drop.

    An own axiom may have been written with the function, or generated by a pipeline phase
    whose output an API caller passes in; either way it is moved. The second component holds,
    for each function, one error for each axiom not moved, then one warning for each moved
    axiom: it now holds for every declaration after its block, also those that do not use the
    function, and no longer inside the block, so the verdicts of the declarations after the
    block may change, and so may those inside it. A program whose functions carry no axioms
    comes back unchanged, with no message. -/
def liftFuncAxioms (program : Program) : Program × List Message := Id.run do
  unless program.decls.any (·.funcs.any (!·.axioms.isEmpty)) do return (program, [])
  let mut taken : Std.HashSet String :=
    Std.HashSet.ofList ((program.decls.flatMap (·.names)).map (·.name))
  let mut out : Array Decl := #[]
  let mut warnings : Array Message := #[]
  for d in program.decls do
    let some first := d.funcs.head? | out := out.push d; continue
    if d.funcs.all (·.axioms.isEmpty) then out := out.push d; continue
    -- The own axioms of `f` that stay in it: those that `closeFuncAxiom` cannot close.
    let kept (f : Function) := f.axioms.filter fun e => (closeFuncAxiom f e).isNone
    out := out.push <| match d with
      | .func f md => .func { f with axioms := kept f } md
      | .recFuncBlock fs md => .recFuncBlock (fs.map fun f => { f with axioms := kept f }) md
      | d => d
    let pos : Imperative.MetaData Expression :=
      (Imperative.getProvenance d.metadata).elim .empty Imperative.MetaData.ofProvenance
    for f in d.funcs do
      for (e, i) in f.axioms.zipIdx do
        if (closeFuncAxiom f e).isSome then continue
        let bad := misannotatedParams f e
        let why := if bad.isEmpty then
            f!"mentions a type parameter of the function ({", ".intercalate f.typeArgs}), and \
               a program axiom takes none"
          else
            f!"reads the parameter{if bad.length > 1 then "s" else ""} \
               {", ".intercalate (bad.map fun x => s!"'{x.name}'")} of the function with a \
               type annotation other than the parameter's type, which the program axiom would drop"
        warnings := warnings.push <| pos.toDiagnosticF
          f!"Axiom {i} of function '{f.name.name}' {why}, so it cannot be migrated: it stays in \
             the function. Rewrite it by hand as a program axiom." .userError
      let (axs, taken') := Decl.attachedFuncAxioms taken f.name.name first.name.name pos
        (f.axioms.zipIdx.filterMap fun (e, i) => (closeFuncAxiom f e).map (·, i))
      taken := taken'
      for ax in axs do
        out := out.push ax
        warnings := warnings.push <| ax.metadata.toDiagnosticF
          f!"Axiom '{ax.name.name}' of function '{f.name.name}' is moved out of the function \
             into a program axiom after its function block, attached to the block of \
             '{first.name.name}': it now holds for every declaration after the block, also those \
             that do not use the function, and no longer inside the block, so the verdicts of \
             the declarations after the block may change (for example from ❌ to ✅), and so \
             may those inside it." .warning
  return ({ program with decls := out.toList }, warnings.toList)

/-- The procedures of `procs` that have a name, in their order, as one run for
    `SplitBlocks.splitProcRun`: tagged with the first one's name when there are two or more,
    unchanged otherwise. -/
def namedRun (procs : List Decl) : List Decl :=
  let named := procs.filter (!·.name.name.isEmpty)
  match named with
  | d :: _ :: _ => named.map (·.withProcBlockTag d.name.name)
  | _ => named

/-- Migrate a program that may call procedures placed later to the ordered structure that the
    type checker requires. The procedures of each span of `forwardCallSpans` move to the end of
    the span: the declarations other than procedures that lie between them keep their order and
    now come before them. There they are split by the calls between them
    (`SplitBlocks.splitProcRun`), callees first: each strongly connected component of two or
    more procedures becomes a procedure block tagged with its first member's name, and each
    other procedure stands outside any block. The procedures without a name, which top-level
    block commands translate to and which no procedure calls, are kept out of the run that is
    split, because `SplitBlocks.splitProcRun` leaves a run with two members of one name
    unsplit: they come last, in their order, outside any block. Every other declaration keeps
    its position.

    Moving a procedure downwards adds to its obligations only the axioms and `distinct`
    declarations it moves past, since the verifier already gives a procedure every function.
    So the second component holds one warning for each procedure that moves past an axiom or a
    `distinct` declaration, naming them: such a procedure's verdicts may change, for example
    from ❌ to ✅. The warning says that a procedure moves next to the procedures it calls if it
    calls a procedure of its span, and to the end of its span otherwise, or for a block
    command. Moving past types, functions and lemmas gives no warning.

    A span that is already one procedure block, all of whose declarations are procedures with
    one block tag (`spanIsProcBlock`), is kept as it is, its tag included. So a program that
    calls no procedure placed later outside a block, and whose functions carry no axioms of
    their own, comes back unchanged, with no warning.

    First, the axioms that functions carry themselves become program axioms after their
    function blocks (`liftFuncAxioms`), whose messages come first. -/
def blockForwardCalls (program : Program) : Program × List Message := Id.run do
  let (program, axWarnings) := program.liftFuncAxioms
  let decls := program.decls.toArray
  let spans := forwardCallSpans program.decls
  let isBlock := spanIsProcBlock decls
  if spans.all fun (s, e) => isBlock s e then return (program, axWarnings)
  let mut out : Array Decl := #[]
  let mut warnings : List Message := axWarnings
  let mut next := 0
  for (s, e) in spans do
    out := out ++ decls.extract next s
    if isBlock s e then
      out := out ++ decls.extract s (e + 1)
      next := e + 1
      continue
    let span := (decls.extract s (e + 1)).toList
    let procs := span.filter (·.isProc)
    out := out ++ (span.filter (!·.isProc)).toArray ++
      (SplitBlocks.splitProcRun (Program.namedRun procs)).toArray ++
      (procs.filter (·.name.name.isEmpty)).toArray
    -- `passed`: the axioms and `distinct` declarations of the span after the current one.
    let mut passed : List Decl := []
    let mut moved : List Message := []
    for d in span.reverse do
      if d.isProc then
        unless passed.isEmpty do
          let names := ", ".intercalate <| passed.map fun d =>
            s!"{if d.kind == .ax then "axiom" else "distinct"} '{d.name.name}'"
          let callsInSpan := match d with
            | .proc q _ => q.callSites.any fun cs => procs.any (·.name.name == cs.procName)
            | _ => false
          let what := if d.name.name.isEmpty then "The block command"
            else s!"Procedure '{d.name.name}'"
          let dest := if callsInSpan && !d.name.name.isEmpty then
            "next to the procedures it calls" else "to the end of its span"
          moved := d.metadata.toDiagnosticF
            f!"{what} is moved after {names}, {dest}: its obligations now assume them, so \
               its verdicts may change (for example from ❌ to ✅)." .warning :: moved
      else if d.kind == .ax || d.kind == .distinct then passed := d :: passed
    warnings := warnings ++ moved
    next := e + 1
  out := out ++ decls.extract next decls.size
  return ({ program with decls := out.toList }, warnings)

/-- One iteration of `Program.typeCheck.goWith` on `decl`, continuing with `k` on its results
    and on the scope type-name set `S` extended with the type names `decl` adds to the scope;
    for a recursive function block, `k` receives the set its checker returns. The
    declaration checkers use `S` as the set of the type names in scope, and `PS` as the set
    of the type names of the procedure signatures. -/
def typeCheck.stepThen {α : Type} (program : Program) (PS : Thunk (Std.HashSet String))
    (S : Std.HashSet String) (C : Expression.TyContext) (Env : Expression.TyEnv) (decl : Decl)
    (k : Decl → Expression.TyContext → Expression.TyEnv → Std.HashSet String →
      Except Message α) :
    Except Message α := do
  let fileRange := Imperative.getFileRange decl.metadata |>.getD FileRange.unknown
  let (checkedProp, Env) ← decl.routePropBeforeRegistration S C Env fileRange
  let (checkedDistinct, Env) ← decl.routeDistinctBeforeRegistration C Env fileRange
  let idents ← C.idents.addListWithError decl.names (fun n =>
    Message.withRange fileRange
      f!"Error in {decl.kind} {n}: a declaration of this name already exists.")
  let C := {C with idents}
  let (decl', C, Env, S) ←
    match decl with
    | .type td md => try
        match td with
        | .con tc =>
          let C ← TypeConstructor.typeCheck tc C
          .ok (Decl.type td md, C, Env, S)
        | .syn ts =>
          let (ts', Env) ← TypeSynonym.typeCheck ts C Env
             |>.mapError (fun e => Message.withRange fileRange e)
          .ok (.type (.syn ts') md, C, Env,
            S.insertMany (ts'.name :: getTypeRefs ts'.type))
        | .data block =>
          let n := Factory.numFunctions C
          let (block, C, Env) ← MutualDatatype.typeCheck block C Env
          .ok (.type (.data block) md, C, Env,
            S.insertMany (Factory.tyNamesFrom n C.functions))
        catch e =>
          .error (e.withRangeIfUnknown fileRange)
    | .ax .. | .lemma .. =>
      .ok (checkedProp.getD decl, C, Env, S)
    | .distinct l es md =>
      .ok (Decl.distinct l (checkedDistinct.getD es) md, C, Env, S)
    | .proc proc md => try
      let Env := Env.pushEmptySubstScope
      let (proc', Env) ← Procedure.typeCheckIn (Thunk.pure S) PS C Env program proc md
      let Env := Env.popSubstScope
      .ok (Decl.proc proc' md, C, Env, S)
        catch e =>
          .error (e.withRangeIfUnknown fileRange)
    | .func func md => try
      if func.isRecursive then
        throw (Message.fromFormat
          f!"Decl.func does not allow recursive functions. Use recFuncBlock instead: \
             '{func.name}'")
      (Function.checkNameFresh C func).mapError Message.fromFormat
      let Env := Env.pushEmptySubstScope
      let (_, func') ←
        Function.typeCheckIn (Thunk.pure S) C Env func
        |>.mapError (fun e => Message.withRange fileRange e)
      let lfunc := func'.toLFunc
      let C := C.addFactoryFunction lfunc
      let Env := Env.popSubstScope
      .ok (Decl.func func' md, C, Env, S.insertMany (funcSigTyNames lfunc))
        catch e =>
          .error (e.withRangeIfUnknown fileRange)
    | .recFuncBlock funcs md => try
      let Env := Env.pushEmptySubstScope
      let (funcs', C, Env, S) ← RecFuncBlock.typeCheckIn S C Env funcs
        |>.mapError (fun e => Message.withRange fileRange e)
      let Env := Env.popSubstScope
      .ok (Decl.recFuncBlock funcs' md, C, Env, S)
        catch e =>
          .error (e.withRangeIfUnknown fileRange)
  k decl' C Env S

/-- Check the declarations `remaining` in order with `stepThen`, threading the context, the
    environment and the scope type-name set `S`. Returns `acc` reversed, followed by the
    checked declarations of `remaining`, and the final environment. The thunk `PS` is the set
    of the type names of the procedure signatures. -/
def typeCheck.goWith (program : Program) (PS : Thunk (Std.HashSet String))
    (S : Std.HashSet String) (C : Expression.TyContext) (Env : Expression.TyEnv) :
    List Decl → Decls → Except Message (Decls × Expression.TyEnv)
  | [], acc => .ok (acc.reverse, Env)
  | decl :: drest, acc =>
    stepThen program PS S C Env decl fun decl' C Env S =>
      goWith program PS S C Env drest (decl' :: acc)

/-- `Env` with its type substitution replaced by one empty scope, which holds the global type
    variables. -/
def typeCheck.startEnv (Env : Expression.TyEnv) : Expression.TyEnv :=
  Env.updateSubst { subst := Subst.empty.push (Strata.Util.HMap.empty : SubstOne),
                    isWF := SubstWF_of_pushEmptyScope _ SubstWF_of_empty }

/-- Run the declaration walk `walk` from `Env` with a pushed global type substitution scope,
    and return the program of the checked declarations with the final environment. -/
def typeCheck.withStart (Env : Expression.TyEnv)
    (walk : Expression.TyEnv → Except Message (Decls × Expression.TyEnv)) :
    Except Message (Program × Expression.TyEnv) := do
  let (decls, Env) ← walk (typeCheck.startEnv Env)
  .ok ({ decls }, Env)

/--
Type check the program. The function assumes that all functions registered to
C are already type checked.
-/
@[expose] def typeCheck (C: Core.Expression.TyContext) (Env : Core.Expression.TyEnv) (program : Program) :
  Except Message (Program × Core.Expression.TyEnv) := do
    checkProcedureScope program
    typeCheck.withStart Env fun Env => go C Env program.decls []

  where go C Env remaining acc : Except Message (Decls × Core.Expression.TyEnv) :=
    let PS := procSigTyNameThunk program
    typeCheck.goWith program PS (scopeTyNameThunk C Env).get C Env remaining acc

/-- `typeCheck` with `S` as the set of the type names in scope in `C` and `Env`. -/
def typeCheckIn (S : Std.HashSet String) (C : Expression.TyContext) (Env : Expression.TyEnv)
    (program : Program) : Except Message (Program × Expression.TyEnv) := do
  checkProcedureScope program
  typeCheck.withStart Env fun Env =>
    typeCheck.goWith program (procSigTyNameThunk program) S C Env program.decls []

end Program
end Core

end -- public section
