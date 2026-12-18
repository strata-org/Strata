/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Liveness

namespace Cortex.LowerCTE

open Imperative Lambda

public section

def ident (n : String) : Core.Expression.Ident := ⟨n, ()⟩


structure Ctx where
  cs : List ConstrainedDecl
  witnessHavoc : Bool := false
  /-- The classes whose type tests stay commands (`runTests`). -/
  nativeTests : List TypeName := []
  /-- Whether a type test against a type constrained over an array type runs the array-type
  test first, as a command, so that the interpreter checks the tested reference as it does for
  every type test (`liveRef`: a reference to no object stops the run) (`runTests`). -/
  nativeArrays : Bool := false
  vars : Std.HashMap String String
  procs : Std.HashMap String (List (Option String) × List (Option String))
  /-- The constrained declared type of each field, by the name of its field constant
  (`C.f`). -/
  fields : Std.HashMap String String := {}

def checkOf (ctx : Ctx) (assert : Bool) (t : String) (e : Expr) (md : MD) : List IRCmd :=
  match pred ctx.cs t e (checkedOnly := assert) with
  | none => []
  | some p =>
    if assert then [.cmd (.check s!"constraint_{t}" p (constraintMd ctx.cs t md))]
    else [.cmd (.assume s!"constraint_{t}" p md)]

def checkVar (ctx : Ctx) (assert : Bool) (x : String) (md : MD) : List IRCmd :=
  match ctx.vars.get? x with
  | some t => checkOf ctx assert t (mkFvar x) md
  | none => []

mutual
/-- The reads `(h, o, read)` of a field `Heap.read(h, o, C.f)` in `e`, outside the bodies of
binders (whose receivers may name bound variables). -/
def fieldReads : Expr → List (Expr × Expr × String × Expr)
  | e@(.app _ (.app _ (.app _ (.op _ ⟨"Heap.read", _⟩ _) h) o) (.op _ ⟨f, _⟩ _)) =>
    (h, o, f, e) :: (fieldReads h ++ fieldReads o)
  | .app _ f e => fieldReads f ++ fieldReads e
  | .ite _ c t e => fieldReads c ++ fieldReads t ++ fieldReads e
  | .eq _ a b => fieldReads a ++ fieldReads b
  | .read _ l _ => locReads l
  | _ => []
/-- `fieldReads` of the expressions of a location. -/
def locReads : Location → List (Expr × Expr × String × Expr)
  | .var _ => []
  | .field o _ => fieldReads o
  | .elem a i => fieldReads a ++ fieldReads i
  | .stateAt _ _ => []
end

/-- The assumptions of the reads of fields of constrained declared types in the expressions of
`c`: `Heap.allocated(h, o) ==> constraint(Heap.read(h, o, C.f))`, which the heap invariant (every
field of an allocated object holds a value of its declared type) makes true before `c`. A read
that a cast assigns is left out, as the cast assumes its constraint. -/
def readAssumes (ctx : Ctx) (c : IRCmd) : List IRCmd :=
  let es := match c with
    | .cast _ _ e _ _ => match e with
      | .app _ (.app _ (.app _ (.op _ ⟨"Heap.read", _⟩ _) h) o) _ => [h, o]
      | e => [e]
    | c => Liveness.cmdExprs c
  let md := match c with
    | .cmd (.init _ _ _ md) | .cmd (.set _ _ md) | .cmd (.event _ _ _ md)
    | .cast _ _ _ _ md => some md
    | _ => none
  match md with
  | none => []
  | some md => (es.flatMap fieldReads).filterMap fun (h, o, f, e) => do
    let t ← ctx.fields.get? f
    let p ← pred ctx.cs t e
    let alloc := mkApp (.op Core.coreLoc ⟨"Heap.allocated", ()⟩ none) [h, o]
    pure (.cmd (.assume s!"constraint_{t}" (mkOr (mkNot alloc) p) md))

def callChecks (ctx : Ctx) (c : IRCmd) (lhs : List Core.Expression.Ident) (p : ProcName)
    (args : List Expr) (md : MD) : List IRCmd :=
  let (ins, outs) := (ctx.procs.get? p).getD ([], [])
  let pre := (ins.zip args).flatMap fun (t?, a) => match t? with
    | some t => checkOf ctx true t a md
    | none => []
  let post := (outs.zip lhs).flatMap fun (t?, x) =>
    (match t? with
      | some t => checkOf ctx false t (mkFvar x.name) md
      | none => []) ++
    (if ctx.vars.get? x.name == t? then [] else checkVar ctx true x.name md)
  let thrown := "$callThrown"
  let guard : IRCmd → IRCmd := fun
    | .cmd (.assert l e md) => .cmd (.assert l (mkOr (mkFvar thrown) e) md)
    | .cmd (.check l e md) => .cmd (.check l (mkOr (mkFvar thrown) e) md)
    | .cmd (.assume l e md) => .cmd (.assume l (mkOr (mkFvar thrown) e) md)
    | c => c
  let post := if lhs.any (·.name == thrown) then post.map guard else post
  pre ++ [c] ++ post

/-- The constrained type `c` without the last conjunct `Heap.allocated($heap, _)` of its
constraint, the allocation conjunct that the route over the heap API conjoins to the
constraint of a class (`Sem.semConstrained`, `Pipeline.lowerCTEKeepingClasses`). A type test
reads the constraints without it, as `Sem.checkedCmd` does. -/
def testDecl (c : ConstrainedDecl) : ConstrainedDecl :=
  match c.constraint with
  | .app _ (.app _ (.op _ a _) e) (.app _ (.app _ (.op _ n _) (.read _ (.var h) _)) _) =>
    if a.name == "Bool.And" && n.name == "Heap.allocated" && h.name == "$heap" then
      { c with constraint := e }
    else c
  | _ => c

/-- The class that the constrained type `n` constrains, through other constrained types, when
`nativeTests` holds it (`runTests`). -/
def nativeClassOf? (ctx : Ctx) (n : String) : Option TypeName :=
  go (ctx.cs.length + 1) n
where
  go : Nat → String → Option TypeName
    | 0, _ => none
    | fuel + 1, n =>
      (ctx.cs.find? (·.name == n)).bind fun c => (conTyName? c.base).bind fun b =>
        if ctx.nativeTests.contains b then some b else go fuel b

/-- The array type that the constrained type `n` constrains, through other constrained types,
when `nativeArrays` holds. -/
def arrayBaseOf? (ctx : Ctx) (n : String) : Option LMonoTy :=
  if ctx.nativeArrays then go (ctx.cs.length + 1) n else none
where
  go : Nat → String → Option LMonoTy
    | 0, _ => none
    | fuel + 1, n =>
      (ctx.cs.find? (·.name == n)).bind fun c =>
        match LTy.toMonoType? c.base with
        | some b => if (arrayElem? b).isSome then some b else (conTyName? c.base).bind (go fuel)
        | none => (conTyName? c.base).bind (go fuel)

-- A type test, a heap read and an allocation write their target like a deterministic
-- assignment, so its value is checked against the target's constraint. A type test against an
-- array type stays a command, which tests the reference's tag, as `Sem.checkedCmd` keeps it.
def lowerCmd (ctx : Ctx) : IRCmd → List IRCmd
  | c@(.instanceOf x o t md) =>
    match (conTyName? t).filter fun _ => (LTy.toMonoType? t >>= arrayElem?).isNone with
    | some n =>
      if ctx.nativeTests.contains n then c :: checkVar ctx true x.name md else
      match pred (ctx.cs.map testDecl) n o, nativeClassOf? ctx n with
      -- A test against a type constrained over a class tests the class first, as a command
      -- that the interpreter runs on its heap, then the constraint.
      | some test, some cls =>
        [.instanceOf x o (mono (tcon cls)) md,
         .cmd (.set (.var x) (.det (.ite Core.coreLoc (mkFvar x.name) test ff)) md)] ++ checkVar ctx true x.name md
      | some test, none =>
        match arrayBaseOf? ctx n with
        -- A test against a type constrained over an array type is the constraint. The
        -- array-type test before it only makes the interpreter check `o` as it does for every
        -- type test (`liveRef`), so that a reference to no object stops the run; its answer is
        -- replaced by the constraint.
        | some arr =>
          [.instanceOf x o (mono arr) md, .cmd (.set (.var x) (.det test) md)] ++
            checkVar ctx true x.name md
        | none => .cmd (.set (.var x) (.det test) md) :: checkVar ctx true x.name md
      | none, _ => c :: checkVar ctx true x.name md
    | none => c :: checkVar ctx true x.name md
  | c@(.new x _ _ md) | c@(.newArray x _ _ md) => c :: checkVar ctx true x.name md
  | c@(.readElem x _ _ _ md) | c@(.arrayLength x _ md)
  | c@(.instanceOfComponent x _ _ md) => c :: checkVar ctx true x.name md
  | c@(.cmd (.init x _ (.det _) md)) | c@(.cmd (.set (.var x) (.det _) md)) => c :: checkVar ctx true x.name md
  | c@(.cmd (.init x _ .nondet md)) | c@(.cmd (.set (.var x) .nondet md)) =>
    match ctx.vars.get? x.name >>= fun t => ctx.cs.find? (·.name == t) >>= (·.witness) with
    | some w => if ctx.witnessHavoc then [c, .cmd (.set (.var x) (.det w) md)] else c :: checkVar ctx false x.name md
    | none => c :: checkVar ctx false x.name md
  | c@(.call lhs p args md) => callChecks ctx c lhs p args md
  | c@(.virtualCall lhs o meth args md) => callChecks ctx c lhs (implName o meth) args md
  | .cast x t e mode md =>
    let own := checkOf ctx (mode == .check) t (mkFvar x.name) md
    let toVar := if ctx.vars.get? x.name == some t then [] else checkVar ctx true x.name md
    .cmd (.set (.var x) (.det e) md) :: (own ++ toVar)
  | c => [c]

/-- `lowerCmd` after the assumptions of the field reads of `c` (`readAssumes`). -/
def lowerCmdReads (ctx : Ctx) (c : IRCmd) : List IRCmd := readAssumes ctx c ++ lowerCmd ctx c

/-- The variable that `c` gives an arbitrary value, as an `init` or a `set` without a value
does. -/
def nondetWrite? : IRCmd → Option String
  | .cmd (.init x _ .nondet _) | .cmd (.set (.var x) .nondet _) => some x.name
  | _ => none

/-- Whether the assumption `c` is about the variable `x` alone: it reads `x` and no other
variable than those that hold the heap, whose names start with `$heap` (`$heap`, or the next
reference `$heapNext` and the field maps `$heap$C.f` of the per-field heap). -/
def assumesOnly (x : String) : IRCmd → Bool
  | .cmd (.assume _ e _) =>
    ((Liveness.exprVars e).filter (!"$heap".isPrefixOf ·)).eraseDups == [x]
  | _ => false

/-- The commands `cs` as units: each command with the assumptions about its variable alone
(`assumesOnly`) that follow it when it is a nondeterministic write. -/
def units : List IRCmd → List (IRCmd × List IRCmd)
  | [] => []
  | c :: cs => match nondetWrite? c with
    | some x =>
      let tail := cs.takeWhile (assumesOnly x)
      (c, tail) :: units (cs.drop tail.length)
    | none => (c, []) :: units cs
termination_by cs => cs.length

/-- The commands of `b`, the body of `p`, with their checks (`lowerCmd`), but without the
assumptions about the arbitrary value of a dead local. A local is a variable that an `init` of
`b` declares and that is no parameter. After a nondeterministic write of a local, the
assumption of its constraint and the assumptions that follow the write and read only the local
and the heap (`assumesOnly`) are about its arbitrary value. When the local is dead after them
(every path from there assigns it before reading it, `Liveness`), they are left out: they
constrain no value a command reads, only that a value meeting them exists in the state. For a
class, after `HeapExplicit`, that is an object of the class allocated in `$heap`, a fact that
costs the solver work and that no check needs; for a constrained type that no value meets, the
assumption is false and every path through it would pass vacuously. Leaving an assumption out
keeps every run, so the result over-approximates the body with the assumptions. -/
def lowerLive (ctx : Ctx) (p : Procedure) (b : Body) : Body :=
  let params := (p.inputs ++ p.outputs).map (·.1.name)
  let locals : Std.HashSet String := Std.HashSet.ofList <| b.cfg.blocks.flatMap fun (_, blk) =>
    blk.cmds.filterMap fun
      | .cmd (.init x ..) => if params.contains x.name then none else some x.name
      | _ => none
  let heads := fun (b : Body) => { b with cfg := { b.cfg with
    blocks := b.cfg.blocks.map fun (l, blk) =>
      (l, { blk with cmds := (units blk.cmds).map (·.1) }) } }
  let info := Liveness.analyze p (heads b)
  { b with cfg := { b.cfg with blocks := b.cfg.blocks.map fun (l, blk) =>
    let us := units blk.cmds
    let after := Liveness.liveAfterCmds info.scope (info.handlerLiveOf l) (info.liveOutOf l)
      { blk with cmds := us.map (·.1) }
    let cmds := us.zipIdx.flatMap fun ((c, tail), i) =>
      match nondetWrite? c with
      | some x => if locals.contains x && !(after.getD i {}).contains x then [c]
        else lowerCmdReads ctx c ++ tail
      | none => lowerCmdReads ctx c ++ tail
    (l, { blk with cmds }) } }

def varTypes (cs : List ConstrainedDecl) (p : Procedure) : Std.HashMap String String :=
  let names : Std.HashSet String := Std.HashSet.ofList (cs.map (·.name))
  let isCon := fun (t : LTy) => (conTyName? t).filter names.contains
  let params := (p.inputs ++ p.outputs).foldl (fun m (x, t) =>
    match isCon t with | some n => m.insert x.name n | none => m) {}
  match p.body with
  | none => params
  | some b => b.cfg.blocks.foldl (fun m (_, blk) => blk.cmds.foldl (fun m c =>
      match c with
      | .cmd (.init x t _ _) => match isCon t with | some n => m.insert x.name n | none => m
      | _ => m) m) params

def numberLabels (blocks : List (Label × LBlock)) : List (Label × LBlock) :=
  let step := fun (n : Nat) (c : IRCmd) => match c with
    | .cmd (.assert l e md) => if l.startsWith "constraint_" then (n + 1, .cmd (.assert s!"{l}_{n}" e md)) else (n, c)
    | .cmd (.check l e md) =>
      if l.startsWith "constraint_" then (n + 1, .cmd (.check s!"{l}_{n}" e md)) else (n, c)
    | .cmd (.assume l e md) => if l.startsWith "constraint_" then (n + 1, .cmd (.assume s!"{l}_{n}" e md)) else (n, c)
    | c => (n, c)
  -- Accumulated in reverse, so that numbering a body is linear in its size.
  let (_, out) := blocks.foldl (fun (n, acc) (l, blk) =>
    let (n', cmds) := blk.cmds.foldl (fun (n, cs) c => let (n', c') := step n c; (n', c' :: cs)) (n, [])
    (n', (l, { blk with cmds := cmds.reverse }) :: acc)) (0, [])
  out.reverse

def lowerProcedure (witnessHavoc : Bool) (nativeTests : List TypeName) (nativeArrays : Bool)
    (cs : List ConstrainedDecl) (fields : Std.HashMap String String)
    (procs : Std.HashMap String (List (Option String) × List (Option String))) (p : Procedure) : Procedure :=
  let outNames := p.outputs.map (·.1.name)
  let allVars := varTypes cs p
  let ctx : Ctx :=
    { cs, witnessHavoc, nativeTests, nativeArrays,
      vars := allVars.filter fun x _ => !outNames.contains x, procs, fields }
  let outCtx : Ctx := { ctx with vars := allVars }
  let body := p.body.map fun b =>
    let b := if witnessHavoc then mapBody (lowerCmdReads ctx) id b else lowerLive ctx p b
    let thrown := p.outputs.any (·.1.name == "$thrown")
    let guardThrown : IRCmd → IRCmd := fun
      | .cmd (.assert l e md) => .cmd (.assert l (mkOr (mkFvar "$thrown") e) md)
      | .cmd (.check l e md) => .cmd (.check l (mkOr (mkFvar "$thrown") e) md)
      | c => c
    -- Located at the return where it has a location, else at the procedure.
    let outChecks (md : MD) : List IRCmd := p.outputs.flatMap fun (x, _) =>
      (checkVar outCtx true x.name (if (Imperative.getFileRange md).isSome then md else p.md)).map fun c =>
        if thrown then guardThrown c else c
    let blocks := b.cfg.blocks.map fun (l, blk) =>
      match blk.transfer with
      | .finish md => (l, { blk with cmds := blk.cmds ++ outChecks md })
      | _ => (l, blk)
    -- `outCtx`, not `ctx`: `ctx` leaves out every output name, and an input that is also an
    -- output (a parameter passed in and out, such as a global that the procedure writes)
    -- holds a value of its type on entry like any other input.
    let inChecks : List IRCmd := p.inputs.flatMap fun (x, _) => checkVar outCtx false x.name p.md
    let entry := "$cteEntry"
    let blocks := (entry, ({ cmds := inChecks, transfer := .jump b.cfg.entry } : LBlock)) :: blocks
    { b with cfg := { entry, blocks := numberLabels blocks } }
  { p with body }

/-- `baseOf` with the constrained types read from `m`, which holds the first constrained type of
each name. -/
private def baseOfBy (m : Std.HashMap String ConstrainedDecl) (name : String) :
    Nat → Option LMonoTy
  | 0 => none
  | fuel + 1 => match m[name]? with
    | none => none
    | some c => match c.base with
      | .forAll _ (.tcons b []) => (baseOfBy m b fuel).orElse fun _ => some (.tcons b [])
      | .forAll _ t => some t

mutual
/-- `valueTy` with the constrained types read from `m` (`baseOfBy`), in a time independent of
their number. -/
private def valueTyBy (m : Std.HashMap String ConstrainedDecl) (t : LMonoTy) : LMonoTy :=
  match t with
  | .tcons n [] => (baseOfBy m n 32).getD t
  | .tcons n args => if (arrayElem? t).isSome then t else .tcons n (valueTyListBy m args)
  | t => t

/-- `valueTyBy` on each type of a list. -/
private def valueTyListBy (m : Std.HashMap String ConstrainedDecl) : List LMonoTy → List LMonoTy
  | [] => []
  | t :: ts => valueTyBy m t :: valueTyListBy m ts
end

mutual
/-- The type names that `t` mentions inside the element type of an array type; `inElem` says
that `t` is itself part of one. -/
private def elemTyNames (inElem : Bool) (t : LMonoTy) : List String :=
  match t with
  | .tcons n [] => if inElem then [n] else []
  | .tcons _ args => elemTyNamesList (inElem || (arrayElem? t).isSome) args
  | _ => []

/-- `elemTyNames inElem` on each type of a list. -/
private def elemTyNamesList (inElem : Bool) : List LMonoTy → List String
  | [] => []
  | t :: ts => elemTyNames inElem t ++ elemTyNamesList inElem ts
end

/-- The type names that the declarations and commands of `p` mention inside the element type of
an array type or as the element type of an array command. -/
private def arrayElemTyNames (p : UnorderedProgram) : List String :=
  let ty := fun (t : LTy) => match t with | .forAll _ m => elemTyNames false m
  let elem := fun (t : LTy) => match t with | .forAll _ m => elemTyNames true m
  let params := fun (ps : List (Core.Expression.Ident × LTy)) => ps.flatMap (ty ·.2)
  let base : Cmd CortexExpression → List String := fun
    | .init _ t _ _ => ty t
    | _ => []
  let cmd : IRCmd → List String := fun
    | .cmd c => base c
    | .instanceOf _ _ t _ => ty t
    | .newArray _ t _ _ | .readElem _ _ _ t _ | .writeElem _ _ _ t _ => elem t
    | _ => []
  p.composites.flatMap (·.fields.flatMap (ty ·.ty)) ++ p.constrained.flatMap (ty ·.base)
    ++ p.datatypes.flatMap (·.constrs.flatMap (·.args.flatMap (elemTyNames false ·.2)))
    ++ params p.globals ++ p.globalInit.flatMap base
    ++ p.procedures.flatMap fun pr =>
      params pr.inputs ++ params pr.outputs
        ++ (pr.body.map (·.cfg.blocks.flatMap (·.2.cmds.flatMap cmd))).getD []

/-- `names` with the type names that the components of the constrained types it names mention
inside an array type (`ConstrainedDecl.component`), as deep as the chain of components goes.
Two array types whose element types have components are compared through the components
(`UnorderedProgram.isSubtypeTy`), so the constrained types the components name must stay
declared. -/
private def withComponentElemTys (p : UnorderedProgram) (names : Std.HashSet String) :
    Std.HashSet String :=
  go p.constrained.length names
where
  go : Nat → Std.HashSet String → Std.HashSet String
    | 0, names => names
    | fuel + 1, names =>
      let more := p.constrained.flatMap fun c =>
        if names.contains c.name then (c.component.map (elemTyNames false)).getD [] else []
      let more := more.filter (!names.contains ·)
      if more.isEmpty then names else go fuel (more.foldl (·.insert ·) names)

/-- Makes the checks of constrained types explicit and replaces each constrained type by its
base type. The element type of an array type stays as written, because it identifies the array
type (`valueTy`), and the constrained types that such element types name stay declared, with
the ones that their components name (`withComponentElemTys`). A program without array types
ends with no constrained type. With `nativeTests`, a type test against a class stays a command
and keeps the type it states, for the interpreter, which runs it on its heap. A test against a
type constrained over a class runs the class test first, then the constraint; one against a type
constrained over an array type runs the array-type test first, only for its check of the tested
reference (a reference to no object stops the run), and answers the constraint. Unless
`witnessHavoc`, the assumptions about dead locals are left out (`lowerLive`). -/
def runTests (witnessHavoc nativeTests : Bool) (p : UnorderedProgram) :
    Except String UnorderedProgram :=
  let cs := p.constrained
  if cs.isEmpty then .ok p else
  let names : Std.HashSet String := Std.HashSet.ofList (cs.map (·.name))
  let isCon := fun (t : LTy) => (conTyName? t).filter names.contains
  let byName : Std.HashMap String ConstrainedDecl := cs.foldr (fun c m => m.insert c.name c) {}
  let procs : Std.HashMap String (List (Option String) × List (Option String)) :=
    p.procedures.foldl (fun s pr => s.insert pr.name (pr.inputs.map (isCon ·.2), pr.outputs.map (isCon ·.2))) {}
  let classes := if nativeTests then p.composites.map (·.name) else []
  let fields : Std.HashMap String String := p.composites.foldl (fun m c => c.fields.foldl
    (fun m d => match isCon d.ty with | some n => m.insert s!"{c.name}.{d.name}" n | none => m) m) {}
  let q := p.mapProcedures (lowerProcedure witnessHavoc classes nativeTests cs fields procs)
  let q := q.mapMonoTys (valueTyBy byName) (elem := id)
    (test := if nativeTests then id else valueTyBy byName)
  let kept := withComponentElemTys q (Std.HashSet.ofList (arrayElemTyNames q))
  .ok { q with constrained := q.constrained.filter (kept.contains ·.name) }

/-- `runTests` with every type test against a constrained type lowered. -/
def runWith (witnessHavoc : Bool) (p : UnorderedProgram) : Except String UnorderedProgram :=
  runTests witnessHavoc false p

def run (p : UnorderedProgram) : Except String UnorderedProgram := runWith false p

/-- `run` on a program whose classes the translation to Core skips: the constrained types that
only the array types of class fields name are dropped too, since no declaration that reaches Core
names them. -/
def runSkippingClasses (p : UnorderedProgram) : Except String UnorderedProgram := do
  let q ← run p
  let kept : Std.HashSet String :=
    Std.HashSet.ofList (arrayElemTyNames { q with composites := [] })
  return { q with constrained := q.constrained.filter (kept.contains ·.name) }

def pass : Pass := Pass.onUnordered "LowerCTE" run

end

end Cortex.LowerCTE
