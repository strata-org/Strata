/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.ConcretizeRef
public import Strata.Languages.Cortex.Semantics

/-! # The reference vocabulary under the heap API's names

On the route over the heap API, after `LowerCompositesRef` and `LowerNullable`, in place of
`ConcretizeRef`: the internal reference vocabulary takes the names of the heap API block of Core.
`$Ref` becomes `Ref`, `$Tag` becomes `Tag`, `$Null` becomes `Null`, the tag constant `$Tag.C` of a
class `C` becomes `C$Tag` (`Sem.tagConst`), and the tag constant of an array type with the element
type `e` becomes `Array$Tag$…` (`Sem.arrayTagName e`), the tag that the relation gives a new array
(`moveArrayVocab`). Array types that become one type get one tag. The sort of class values
`$Composite` is erased through the isomorphism `$Ref ≅ $Null | $Ref.ofComposite($Composite)`:
`$Composite` becomes `Ref` and `$Ref.ofComposite(x)` becomes `x`, so that a value of a class type
becomes a reference that is not `Null`. The unwraps stay functions, over `Ref`: `$Ref.composite(x)`
is `x` when `x` is not `Null` and is not `Null` (`compositeAxioms`), so that the unsafe unwrap of
`Null` is an unknown object, and `$Ref.value(x)` keeps its precondition that `x` is not `Null`. The tag of a class value, `$Composite.tag(o)`,
becomes the tag of its reference, `Ref.tag(o)`, and the declaration of `$Composite.tag`, with its
axioms, the declaration of `Ref.tag`. Each class constraint and each constraint of an array type
states it: it becomes `!(o == Null) && tags`, over `Ref`, and the constrained type of an array
type is renamed with its element type (`moveArrayVocab`), so that `conTyName?` still names it.
The relation assumes a class or array constraint where a value of the type enters a procedure
(`entryChecks`, `callPostChecks`, the checks after a nondeterministic write and after a field or
element read, `checkedCmd`), so these assumptions are the free `!= Null` facts of the output,
which the isomorphism justifies.

- A declaration of the program whose name is a name of the heap API (a class `Tag`, a
  datatype constructor `Null`, a procedure `C.f` named like the field constant of a field `f` of
  a class `C`, a function `C$Tag` named like the tag constant of a class `C`, ...) is renamed to
  the name followed by `$user`, with every use, a use of a generic type with type arguments
  included. So is a variable (a global, a parameter, a local or a handler's binder) named like
  a function of the heap API, a field constant or a tag constant `C$Tag`, with every read,
  write and entry value `old x`. A renaming that would give a name twice, among the types,
  among the functions, constructors, testers, procedures and field constants, or among the
  variables of one scope (the globals, or the globals with one procedure's parameters, locals
  and handlers' binders), is refused.
- A type test against a class `C` becomes the test that the reference is not `Null` and that
  its tag is the tag of a subtype of `C`, the class constraint `!(o == Null) && tags`. A type
  test against an array type becomes the test that the reference is not `Null` and that its tag
  is the tag of an array type that is a subtype of it.
-/

namespace Cortex.ExposeRef

open Imperative Lambda
open Cortex.LowerComposites (arrayTypes arrayTag descendants)
open Cortex.ConcretizeRef (mapProgramExprs)

public section

/-- The type names of the heap API. -/
def apiTypeNames : List String := Sem.heapApiTypeNames

/-- The function and procedure names of the heap API. -/
def apiFuncNames : List String := Sem.heapApiFuncNames

/-- The names of the field constants `C.f` that `HeapExplicit` declares for the fields of the
classes of `p`, names of the heap API too. -/
def fieldConstNames (p : UnorderedProgram) : List String :=
  (Sem.programFields p).map fun (r, _) => Sem.fieldConstName r

/-- The name of a program's declaration that collides with a name of the heap API. -/
def userName (n : String) : String := s!"{n}$user"

mutual
/-- `t` with the name `n` of every type constructor renamed to `f n`, whatever its arguments. -/
@[expose] def renameTyCons (f : String → String) : LMonoTy → LMonoTy
  | .tcons n args => .tcons (f n) (renameTyConsList f args)
  | t => t

/-- `renameTyCons` on each type of a list. -/
@[expose] def renameTyConsList (f : String → String) : List LMonoTy → List LMonoTy
  | [] => []
  | t :: ts => renameTyCons f t :: renameTyConsList f ts
end

/-- `p` with every type name `n` of `ns` renamed to `userName n`, at every use. -/
def renameTypes (ns : List String) (p : UnorderedProgram) : UnorderedProgram :=
  let f (n : String) : String := if ns.contains n then userName n else n
  let q := p.mapMonoTys (renameTyCons f)
  let fr (r : FieldRef) : FieldRef := { r with owner := f r.owner }
  let cmd : IRCmd → IRCmd
    | .new x c is md => .new x (f c) (is.map fun (r, e) => ({ r with owner := f r.owner }, e)) md
    | .cast x c e m md => .cast x (f c) e m md
    | .readField x o r md => .readField x o (fr r) md
    | .writeField o r e md => .writeField o (fr r) e md
    | c => c
  { q with
    composites := q.composites.map fun c => { c with name := f c.name, extending := c.extending.map f }
    constrained := q.constrained.map fun c => { c with name := f c.name }
    arrayParents := q.arrayParents.map f
    datatypes := q.datatypes.map fun d => { d with name := f d.name }
    opaqueTypes := q.opaqueTypes.map fun t => { t with name := f t.name }
    procedures := q.procedures.map fun pr =>
      { pr with
        throws := pr.throws.map f
        body := pr.body.map fun b =>
          { b with
            cfg := { b.cfg with blocks := b.cfg.blocks.map fun (l, blk) =>
              (l, { blk with cmds := blk.cmds.map cmd }) }
            handlers := b.handlers.map fun h => { h with catchType := h.catchType.map f } } } }

/-- `e` with every operator named `n` renamed to `g n`. -/
def renameOpsIn (g : String → Option String) (e : Expr) : Expr :=
  mapExpr (fun
    | .op m n ty => (g n.name).map fun n' => .op m ⟨n', ()⟩ ty
    | _ => none) e

/-- `p` with every operator, function, constructor, tester and procedure named `n` renamed to
`g n` when that is some name. -/
def renameOps (g : String → Option String) (p : UnorderedProgram) : UnorderedProgram :=
  let h (n : String) : String := (g n).getD n
  let q := mapProgramExprs (renameOpsIn g) p
  let cmd : IRCmd → IRCmd
    | .call lhs n args md => .call lhs (h n) args md
    | c => c
  let renameC (c : LConstr Unit) : LConstr Unit :=
    { c with
      name := ⟨h c.name.name, ()⟩
      testerName := h c.testerName }
  let renameDt (d : LDatatype Unit) : LDatatype Unit :=
    { name := d.name, typeArgs := d.typeArgs, constrs := d.constrs.map renameC
      constrs_ne := by simpa using d.constrs_ne }
  { q with
    datatypes := q.datatypes.map renameDt
    functions := q.functions.map fun fn =>
      { mapFunctionExprs (renameOpsIn g) fn with name := ⟨h fn.name.name, ()⟩ }
    procedures := q.procedures.map fun pr =>
      { pr with
        name := h pr.name
        body := pr.body.map fun b =>
          { b with cfg := { b.cfg with blocks := b.cfg.blocks.map fun (l, blk) =>
            (l, { blk with cmds := blk.cmds.map cmd }) } } } }

/-- The renaming of the destructors of the datatypes of `p` named in `ns`, which `renameTypes`
renames: `X..f` and `X..f!` become `X$user..f` and `X$user..f!`. A tester keeps its name, which
the datatype stores. -/
def destructorRenames (ns : List String) (p : UnorderedProgram) : List (String × String) :=
  (p.datatypes.filter (ns.contains ·.name)).flatMap fun d => d.constrs.flatMap fun c =>
    c.args.flatMap fun (a, _) =>
      let n := Lambda.destructorFuncName d a
      let n' := userName d.name ++ Lambda.destructorSeparator ++ a.name
      [(n, n'), (n ++ Lambda.unsafeDestructorSuffix, n' ++ Lambda.unsafeDestructorSuffix)]

/-- The variable `x` renamed to `userName x` when its name is in `gs`, and the entry value
`old g` of such a variable renamed to `old (userName g)`. -/
def renameVar (gs : List String) (x : Core.Expression.Ident) : Core.Expression.Ident :=
  if gs.contains x.name then ⟨userName x.name, ()⟩
  else match gs.find? (fun g => x.name == (Core.CoreIdent.mkOld g).name) with
    | some g => ⟨(Core.CoreIdent.mkOld (userName g)).name, ()⟩
    | none => x

/-- `p` with every variable named in `gs`, a global, a parameter, a local or a handler's
binder, renamed to `userName g`: its declaration, a global's initialization, its reads, its
writes, its entry values `old g` and the `modifies` clauses. -/
def renameVars (gs : List String) (p : UnorderedProgram) : UnorderedProgram :=
  let v := renameVar gs
  let g : Expr → Expr := mapExpr fun
    | .fvar m x ty => some (.fvar m (v x) ty)
    | _ => none
  let base (c : Cmd Core.Expression) : Cmd Core.Expression :=
    match mapBaseCmd g id c with
    | .init x ty e md => .init (v x) ty e md
    | .set x e md => .set (v x) e md
    | c => c
  let lhs : IRCmd → IRCmd
    | .cmd c => .cmd (base c)
    | .cast x t e m md => .cast (v x) t (g e) m md
    | .new x t is md => .new (v x) t (is.map fun (r, e) => (r, g e)) md
    | .readField x o f md => .readField (v x) (g o) f md
    | .instanceOf x o t md => .instanceOf (v x) (g o) t md
    | .newArray x t l md => .newArray (v x) t (g l) md
    | .readElem x a i t md => .readElem (v x) (g a) (g i) t md
    | .arrayLength x a md => .arrayLength (v x) (g a) md
    | .instanceOfComponent x o a md => .instanceOfComponent (v x) (g o) (g a) md
    | .call ls q as md => .call (ls.map v) q (as.map g) md
    | .virtualCall ls o m as md => .virtualCall (ls.map v) o m (as.map g) md
    | .opaque x ty tag keys md => .opaque (v x) ty tag (keys.map fun (k, t) => (g k, t)) md
    | c => mapCmdExprs g id c
  { p with
    globals := p.globals.map fun (x, t) => (v x, t)
    globalInit := p.globalInit.map base
    procedures := p.procedures.map fun pr =>
      { pr with
        inputs := pr.inputs.map fun (x, t) => (v x, t)
        outputs := pr.outputs.map fun (x, t) => (v x, t)
        requires := pr.requires.map fun pre => { pre with cond := g pre.cond }
        ensures := pr.ensures.map fun post => { post with cond := g post.cond }
        modifies := pr.modifies.map (·.map v)
        body := pr.body.map fun b =>
          { mapBody (fun c => [lhs c]) g b with
            handlers := b.handlers.map fun h => { h with binder := v h.binder } } } }

/-- The variables a procedure declares: its parameters, locals and handlers' binders. -/
def procVarNames (pr : Procedure) : List String :=
  (pr.inputs ++ pr.outputs).map (·.1.name) ++ (pr.body.toList.flatMap fun b =>
    b.cfg.blocks.flatMap (fun (_, blk) => blk.cmds.filterMap fun
      | .cmd (.init x _ _ _) => some x.name
      | _ => none) ++ b.handlers.map (·.binder.name))

/-- The variables a program declares: its globals, and each procedure's parameters, locals and
handlers' binders. -/
def varNames (p : UnorderedProgram) : List String :=
  p.globals.map (·.1.name) ++ p.procedures.flatMap procVarNames

/-- The scopes of the variables of a program: the globals, and for each procedure the globals
with its parameters, locals and handlers' binders. -/
def varScopes (p : UnorderedProgram) : List (List String) :=
  let gs := p.globals.map (·.1.name)
  gs :: p.procedures.map fun pr => gs ++ procVarNames pr

/-- The names a program declares for its types, and for its functions, constructors, testers
and procedures. -/
def declaredNames (p : UnorderedProgram) : List String × List String :=
  (p.composites.map (·.name) ++ p.constrained.map (·.name) ++ p.datatypes.map (·.name) ++
    p.opaqueTypes.map (·.name),
   p.functions.map (·.name.name) ++
    p.datatypes.flatMap (fun d => d.constrs.flatMap fun c => [c.name.name, c.testerName]) ++
    p.procedures.map (·.name))

/-- The tags, as the relation's terms, of the array types of `arrays` that are subtypes of the
type `t` (`UnorderedProgram.isSubtypeTy`): `Sem.arrayTagT e` for the arrays of the element type
`e`. -/
def arrayTagsBelow (p : UnorderedProgram) (arrays : List LMonoTy) (t : LMonoTy) : List Expr :=
  (arrays.filter fun a => p.isSubtypeTy a t).filterMap fun a => (arrayElem? a).map Sem.arrayTagT

/-- The test that `o` is not `Null` and that its tag is one of `tags`. -/
def tagIn (o : Expr) (tags : List Expr) : Expr :=
  let tests := match tags.map
      (fun d => (Lambda.LExpr.eq Core.coreLoc (Sem.tagOfT o) d : Expr)) with
    | [] => ff
    | e :: es => es.foldl Sem.orT e
  Sem.andT (Sem.notT (Lambda.LExpr.eq Core.coreLoc o Sem.nullRef)) tests

/-- The test that `o` is not `Null` and has the tag of a subtype of the class `c`, built from the
relation's typed terms, so the relation evaluates it: a class tag `Sem.tagConst d` or an array
tag `Sem.arrayTagT e` (`arrayTagsBelow`). -/
def typeTest (p : UnorderedProgram) (arrays : List LMonoTy) (c : TypeName) (o : Expr) : Expr :=
  tagIn o ((p.composites.filter fun d => p.isSubtype d.name c).map (Sem.tagConst ·.name) ++
    arrayTagsBelow p arrays (tcon c))

/-- The exposed name of the internal tag constant `n` = `$Tag.C`: `C$Tag`, or `C$user$Tag` when
the class `C` is renamed because it is in `clashing`. -/
def exposedTag? (clashing : List String) (n : String) : Option String :=
  let tagPfx := "$Tag."
  if tagPfx.isPrefixOf n then
    let c := (n.drop tagPfx.length).toString
    some s!"{if clashing.contains c then userName c else c}$Tag"
  else none

/-- `e` with `$Ref.ofComposite(x)` as `x`: the isomorphism
`$Ref ≅ $Null | $Ref.ofComposite($Composite)` read as an identity on the non-null references. -/
partial def eraseCompositeExpr (e : Expr) : Expr :=
  mapExpr (fun
    | .app _ (.op _ n _) a =>
      if n.name == LowerCompositesRef.refOfCompositeName then some (eraseCompositeExpr a)
      else none
    | _ => none) e

/-- The axioms of the unsafe unwrap once `$Composite` is `$Ref`:
`forall r : $Ref :: !(r == $Null) ==> $Ref.composite(r) == r` and
`forall r : $Ref :: !($Ref.composite(r) == $Null)`. -/
def compositeAxioms : List Expr :=
  let m := Core.coreLoc
  let null := LowerCompositesRef.typedOp LowerCompositesRef.nullName (tcon LowerCompositesRef.refTy)
  let r : Expr := .bvar m 0
  let unwrap := LowerCompositesRef.refCompositeOf r
  [.quant m .all "r" (some (tcon LowerCompositesRef.refTy)) (LExpr.noTrigger m)
     (Sem.impliesT (Sem.notT (.eq m r null)) (.eq m unwrap r)),
   .quant m .all "r" (some (tcon LowerCompositesRef.refTy)) (LExpr.noTrigger m)
     (Sem.notT (.eq m unwrap null))]

/-- `p` with `eraseCompositeExpr` applied to every expression, the functions' bodies and axioms
included, and the axioms of `$Ref.composite` replaced by `compositeAxioms`. -/
def eraseComposite (p : UnorderedProgram) : UnorderedProgram :=
  let q := mapProgramExprs eraseCompositeExpr p
  { q with functions := q.functions.map fun fn =>
      if fn.name.name == LowerCompositesRef.refCompositeName then
        { fn with axioms := compositeAxioms }
      else
        { fn with body := fn.body.map eraseCompositeExpr,
                  axioms := fn.axioms.map eraseCompositeExpr } }

def run (p : UnorderedProgram) : Except String UnorderedProgram := do
  let arrays₀ := arrayTypes p
  let (tys, fns) := declaredNames p
  let clashing := tys.filter apiTypeNames.contains
  let dtors := destructorRenames clashing p
  let p := renameOps (fun n => dtors.lookup n) (renameTypes clashing p)
  let internalTy (n : String) : Option LMonoTy :=
    if n == LowerCompositesRef.refTy || n == LowerComposites.compositeTy then some (tcon "Ref")
    else if n == LowerCompositesRef.tagTy then some (tcon "Tag") else none
  let exposeTy (t : LMonoTy) : LMonoTy :=
    mapMonoTy internalTy (renameTyCons (fun n => if clashing.contains n then userName n else n) t)
  let arrayTag? (a : LMonoTy) : Option String := (arrayElem? a).map Sem.arrayTagName
  let tagConsts := (p.functions.map (·.name.name)).filterMap (exposedTag? clashing) ++
    arrays₀.filterMap (arrayTag? ∘ exposeTy)
  let api := apiFuncNames ++ fieldConstNames p ++ tagConsts
  let p := renameOps (fun n => if fns.contains n && api.contains n then
    some (userName n) else none) p
  let p := LowerCompositesRef.moveArrayVocab arrays₀ exposeTy arrayTag? p
  let p := eraseComposite p
  let p := p.mapTys internalTy
  let p := renameOps (fun n =>
    if n == LowerCompositesRef.nullName then some "Null"
    else if n == LowerCompositesRef.compositeTagName then some "Ref.tag"
    else exposedTag? clashing n) p
  -- A variable named like a function of the heap API, a field constant, `Null` or a tag
  -- constant is renamed, unless a variable of one of its scopes already has the new name.
  let vars := (varNames p).eraseDups.filter api.contains
  if let some n := vars.find? fun n =>
      (varScopes p).any fun vs => vs.contains n && vs.contains (userName n) then
    .error s!"renaming a variable that collides with the heap API gives the name '{userName n}' twice"
  else
  let p := renameVars vars p
  let arrays := arrayTypes p
  -- Types and functions have separate namespaces. Among types, a class and its constraint share a
  -- name; any other name repeated within a namespace is a collision.
  let classes := p.composites.map (·.name)
  let tyNames := classes ++ (p.constrained.map (·.name)).filter (!classes.contains ·) ++
    p.datatypes.map (·.name) ++ p.opaqueTypes.map (·.name)
  let repeated (ns : List String) := ns.find? (fun n => ns.count n > 1)
  if let some n := repeated tyNames <|> repeated ((declaredNames p).2 ++ fieldConstNames p) <|>
      repeated (p.globals.map (·.1.name)) then
    .error s!"renaming a declaration that collides with the heap API gives the name '{n}' twice"
  else
  let cmd : IRCmd → IRCmd
    | .instanceOf x o (.forAll [] (.tcons c [])) md =>
      if p.composites.any (·.name == c) then .cmd (.set x (.det (typeTest p arrays c o)) md)
      else .instanceOf x o (.forAll [] (.tcons c [])) md
    | .instanceOf x o (.forAll [] a@(.tcons "Array" [_])) md =>
      .cmd (.set x (.det (tagIn o (arrayTagsBelow p arrays a))) md)
    | c => c
  let classes := p.composites.map (·.name)
  .ok { p with
    constrained := p.constrained.map (fun c =>
      if classes.contains c.name || Sem.isArrayName c.name then
        let nn := Sem.notT (Lambda.LExpr.eq Core.coreLoc (mkFvar c.binder.name) Sem.nullRef)
        { c with constraint := Sem.andT nn c.constraint }
      else c)
    functions := p.functions.filter (·.name.name != LowerCompositesRef.refOfCompositeName)

    opaqueTypes := (p.opaqueTypes.filter (·.name != LowerComposites.compositeTy)).map fun t =>
      { t with name := ((internalTy t.name).map fun _ =>
          if t.name == LowerCompositesRef.refTy then "Ref" else "Tag").getD t.name }
    procedures := p.procedures.map fun pr =>
      { pr with body := pr.body.map fun b =>
        { b with cfg := { b.cfg with blocks := b.cfg.blocks.map fun (l, blk) =>
          (l, { blk with cmds := blk.cmds.map cmd }) } } } }

def pass : Pass := Pass.onUnordered "ExposeRef" run

end

end Cortex.ExposeRef
