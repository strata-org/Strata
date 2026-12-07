/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Module

namespace Cortex.LowerCTE

open Imperative Lambda

public section

def ident (n : String) : Core.Expression.Ident := ⟨n, ()⟩

def summaryMd (md : MD) (_t : String) : MD := md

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

def checkOf (ctx : Ctx) (assert : Bool) (t : String) (e : Expr) (md : MD) : List IRCmd :=
  match pred ctx.cs t e (checkedOnly := assert) with
  | none => []
  | some p =>
    if assert then [.cmd (.assert s!"constraint_{t}" p (summaryMd md t))]
    else [.cmd (.assume s!"constraint_{t}" p md)]

def checkVar (ctx : Ctx) (assert : Bool) (x : String) (md : MD) : List IRCmd :=
  match ctx.vars.get? x with
  | some t => checkOf ctx assert t (mkFvar x) md
  | none => []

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
    | .cmd (.assert l e md) => .cmd (.assert l (mkCall "Bool.Or" [mkFvar thrown, e]) md)
    | .cmd (.assume l e md) => .cmd (.assume l (mkCall "Bool.Or" [mkFvar thrown, e]) md)
    | c => c
  let post := if lhs.any (·.name == thrown) then post.map guard else post
  pre ++ [c] ++ post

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
-- assignment, so its value is checked against the target's constraint.
def lowerCmd (ctx : Ctx) : IRCmd → List IRCmd
  | c@(.instanceOf x o t md) =>
    match conTyName? t with
    | some n =>
      if ctx.nativeTests.contains n then c :: checkVar ctx true x.name md else
      match pred ctx.cs n o, nativeClassOf? ctx n with
      -- A test against a type constrained over a class tests the class first, as a command
      -- that the interpreter runs on its heap, then the constraint.
      | some test, some cls =>
        [.instanceOf x o (mono (tcon cls)) md,
         .cmd (.set x (.det (.ite Core.coreLoc (mkFvar x.name) test ff)) md)] ++ checkVar ctx true x.name md
      | some test, none =>
        match arrayBaseOf? ctx n with
        -- A test against a type constrained over an array type is the constraint. The
        -- array-type test before it only makes the interpreter check `o` as it does for every
        -- type test (`liveRef`), so that a reference to no object stops the run; its answer is
        -- replaced by the constraint.
        | some arr =>
          [.instanceOf x o (mono arr) md, .cmd (.set x (.det test) md)] ++
            checkVar ctx true x.name md
        | none => .cmd (.set x (.det test) md) :: checkVar ctx true x.name md
      | none, _ => c :: checkVar ctx true x.name md
    | none => c :: checkVar ctx true x.name md
  | c@(.new x _ md) | c@(.newArray x _ _ md) => c :: checkVar ctx true x.name md
  | c@(.readField x _ _ md) | c@(.readElem x _ _ _ md) | c@(.arrayLength x _ md)
  | c@(.instanceOfComponent x _ _ md) => c :: checkVar ctx true x.name md
  | c@(.cmd (.init x _ (.det _) md)) | c@(.cmd (.set x (.det _) md)) => c :: checkVar ctx true x.name md
  | c@(.cmd (.init x _ .nondet md)) | c@(.cmd (.set x .nondet md)) =>
    match ctx.vars.get? x.name >>= fun t => ctx.cs.find? (·.name == t) >>= (·.witness) with
    | some w => if ctx.witnessHavoc then [c, .cmd (.set x (.det w) md)] else c :: checkVar ctx false x.name md
    | none => c :: checkVar ctx false x.name md
  | c@(.call lhs p args md) => callChecks ctx c lhs p args md
  | c@(.virtualCall lhs o meth args md) => callChecks ctx c lhs (implName o meth) args md
  | .cast x t e mode md =>
    let own := checkOf ctx (mode == .check) t (mkFvar x.name) md
    let toVar := if ctx.vars.get? x.name == some t then [] else checkVar ctx true x.name md
    .cmd (.set x (.det e) md) :: (own ++ toVar)
  | c => [c]

def varTypes (cs : List ConstrainedDecl) (p : Procedure) : Std.HashMap String String :=
  let isCon := fun (t : LTy) => (conTyName? t).filter fun n => cs.any (·.name == n)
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
    | .cmd (.assume l e md) => if l.startsWith "constraint_" then (n + 1, .cmd (.assume s!"{l}_{n}" e md)) else (n, c)
    | c => (n, c)
  let (_, out) := blocks.foldl (fun (n, acc) (l, blk) =>
    let (n', cmds) := blk.cmds.foldl (fun (n, cs) c => let (n', c') := step n c; (n', cs ++ [c'])) (n, [])
    (n', acc ++ [(l, { blk with cmds })])) (0, [])
  out

def lowerProcedure (witnessHavoc : Bool) (nativeTests : List TypeName) (nativeArrays : Bool)
    (cs : List ConstrainedDecl)
    (procs : Std.HashMap String (List (Option String) × List (Option String))) (p : Procedure) : Procedure :=
  let outNames := p.outputs.map (·.1.name)
  let allVars := varTypes cs p
  let ctx : Ctx :=
    { cs, witnessHavoc, nativeTests, nativeArrays,
      vars := allVars.filter fun x _ => !outNames.contains x, procs }
  let outCtx : Ctx := { ctx with vars := allVars }
  let body := p.body.map fun b =>
    let b := mapBody (lowerCmd ctx) id b
    let thrown := p.outputs.any (·.1.name == "$thrown")
    let guardThrown : IRCmd → IRCmd := fun
      | .cmd (.assert l e md) => .cmd (.assert l (mkCall "Bool.Or" [mkFvar "$thrown", e]) md)
      | c => c
    let outChecks : List IRCmd := p.outputs.flatMap fun (x, _) =>
      (checkVar outCtx true x.name p.md).map fun c => if thrown then guardThrown c else c
    let blocks := b.cfg.blocks.map fun (l, blk) =>
      match blk.transfer with
      | .finish _ => (l, { blk with cmds := blk.cmds ++ outChecks })
      | _ => (l, blk)
    -- `outCtx`, not `ctx`: `ctx` leaves out every output name, and an input that is also an
    -- output (a parameter passed in and out, such as a global that the procedure writes)
    -- holds a value of its type on entry like any other input.
    let inChecks : List IRCmd := p.inputs.flatMap fun (x, _) => checkVar outCtx false x.name p.md
    let entry := "$cteEntry"
    let blocks := (entry, ({ cmds := inChecks, transfer := .goto b.cfg.entry } : LBlock)) :: blocks
    { b with cfg := { entry, blocks := numberLabels blocks } }
  { p with body }

/-- The type names that `t` mentions inside the element type of an array type; `inElem` says
that `t` is itself part of one. -/
private partial def elemTyNames (inElem : Bool) (t : LMonoTy) : List String :=
  match t with
  | .tcons n [] => if inElem then [n] else []
  | .tcons _ args => args.flatMap (elemTyNames (inElem || (arrayElem? t).isSome))
  | _ => []

/-- The type names that the declarations and commands of `p` mention inside the element type of
an array type or as the element type of an array command. -/
private def arrayElemTyNames (p : UnorderedProgram) : List String :=
  let ty := fun (t : LTy) => match t with | .forAll _ m => elemTyNames false m
  let elem := fun (t : LTy) => match t with | .forAll _ m => elemTyNames true m
  let params := fun (ps : List (Core.Expression.Ident × LTy)) => ps.flatMap (ty ·.2)
  let base : Cmd Core.Expression → List String := fun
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
reference (a reference to no object stops the run), and answers the constraint. -/
def runTests (witnessHavoc nativeTests : Bool) (p : UnorderedProgram) :
    Except String UnorderedProgram :=
  let cs := p.constrained
  if cs.isEmpty then .ok p else
  let isCon := fun (t : LTy) => (conTyName? t).filter fun n => cs.any (·.name == n)
  let procs : Std.HashMap String (List (Option String) × List (Option String)) :=
    p.procedures.foldl (fun s pr => s.insert pr.name (pr.inputs.map (isCon ·.2), pr.outputs.map (isCon ·.2))) {}
  let classes := if nativeTests then p.composites.map (·.name) else []
  let q := p.mapProcedures (lowerProcedure witnessHavoc classes nativeTests cs procs)
  let q := q.mapMonoTys (valueTy cs) (elem := id) (test := if nativeTests then id else valueTy cs)
  let kept := withComponentElemTys q (Std.HashSet.ofList (arrayElemTyNames q))
  .ok { q with constrained := q.constrained.filter (kept.contains ·.name) }

/-- `runTests` with every type test against a constrained type lowered. -/
def runWith (witnessHavoc : Bool) (p : UnorderedProgram) : Except String UnorderedProgram :=
  runTests witnessHavoc false p

def run (p : UnorderedProgram) : Except String UnorderedProgram := runWith false p

def pass : Pass := Pass.onUnordered "LowerCTE" run

end

end Cortex.LowerCTE
