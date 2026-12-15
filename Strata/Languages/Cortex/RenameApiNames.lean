/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Pipeline

/-! # Renaming the names of the heap API

Every route to Core refuses a program that declares or uses a name of the heap API
(`ExposeRef.refuseApiNames`, `HeapExplicit.run`). A front end may produce a program that names
its types, procedures, functions, globals or variables so; `renameApiNames` renames each such
name to a fresh one, as the front ends do with every name the routes reserve.
-/

namespace Cortex

open Strata

public section

section ApiTypeRenaming

open Lambda

/-- The type names that a Cortex program may not declare, because every route to Core declares
them or names its operations after them: the type names of the heap API
(`ExposeRef.apiTypeNames`), and the part before the first `.` of the names of its operations
(`Heap` of `Heap.read`), which the field constant `C.f` of a field `f` of a composite `C` would
also take. -/
def apiTypeClashes : List String :=
  ExposeRef.apiTypeNames ++ (Sem.heapApiFuncNames ++ Core.Heap.publicOpNames ++
    Core.Heap.privateApiFuncs.map (·.name.name) ++ [HeapExplicit.arrayTypesName]).filterMap
      fun n => match n.splitOn "." with
        | o :: _ :: _ => some o
        | _ => none

/-- The names a program declares at the top level: its types, the constructors of its
datatypes, its functions, procedures and globals. -/
private def topNames (p : UnorderedProgram) : List String :=
  p.composites.map (·.name) ++ p.constrained.map (·.name) ++ p.datatypes.map (·.name) ++
    p.datatypes.flatMap (·.constrs.map (·.name.name)) ++ p.opaqueTypes.map (·.name) ++
    p.functions.map (·.name.name) ++ p.procedures.map (·.name) ++ p.globals.map (·.1.name)

/-- The value-level names that every route to Core refuses a program to declare
(`ExposeRef.refuseApiNames`): a type name of the heap API, or a name of its operations, field
constants `C.f`, tag constants `C$Tag` and the other names of `ExposeRef.isApiName`, tested by
`api`, the test `ExposeRef.isApiNameIn` over the set `ExposeRef.apiNameSet p` built once. -/
private def isApiValueName (api : String → Bool) (n : String) : Bool :=
  ExposeRef.apiTypeNames.contains n || api n

/-- The number of names that `isApiValueName` accepts for `p` besides those of the prefixes
`Array$Tag$` and `Array$elems$`: the sizes of the lists of names that `ExposeRef.apiTypeNames` and
`ExposeRef.apiNameSet` compare a name with, and its three single names. -/
private def apiValueNameCount (p : UnorderedProgram) : Nat :=
  ExposeRef.apiTypeNames.length + Sem.heapApiFuncNames.length + Core.Heap.publicOpNames.length +
    (Sem.programFields p).length + (Sem.refTagNames p).length + 3 +
    Core.Heap.privateApiFuncs.length

/-- The first of `n_1`, `user_1_n`, `n_2`, `user_2_n`, … that `taken` does not accept
(`Name.firstUntaken`), the search ending at `user_(bound+1)_n`. When `taken` accepts at most
`bound` of the names `user_k_n`, one of `user_1_n`, …, `user_(bound+1)_n` is not taken, so neither
is the result. -/
private def freshAlt (taken : String → Bool) (bound : Nat) (n : String) : String :=
  Name.firstUntaken taken
    (fun i => if i % 2 == 0 then s!"{n}_{i / 2 + 1}" else s!"user_{i / 2 + 1}_{n}")
    (2 * bound + 1) 0

/-- A fresh name for the type `n` of `p` (`freshAlt`): no name of `names`, and no name that a name
of `names` starts with followed by `$` (a method `c$m`, a tag constant `c$Tag`) or `.` (a field
constant `c.f`, a selector `c..f`), no name of `apiTypeClashes` and no name that the routes refuse
(`isApiValueName`). A name `user_k_n` has none of the prefixes `Array$Tag$` and `Array$elems$`, and
each name of `names`, of `apiTypeClashes` and of those `apiValueNameCount` counts excludes at most
one of them, so their number bounds the names `user_k_n` taken. -/
private def freshTypeName (p : UnorderedProgram) (api : String → Bool) (names : List String)
    (n : String) : String :=
  freshAlt (fun c => apiTypeClashes.contains c || isApiValueName api c ||
    names.any fun s => s == c || s.startsWith (c ++ "$") || s.startsWith (c ++ "."))
    (names.length + apiTypeClashes.length + apiValueNameCount p) n

/-- The types that `p` declares. -/
private def declaredTypes (p : UnorderedProgram) : List String :=
  p.composites.map (·.name) ++ p.constrained.map (·.name) ++ p.datatypes.map (·.name) ++
    p.opaqueTypes.map (·.name)

/-- The renaming of the declared types of `p` named in `apiTypeClashes` or named like a name the
routes refuse (`ExposeRef.isApiName`, such as the tag constant `C$Tag` of a class `C`), each to a
fresh name (`freshTypeName`). -/
def apiTypeRenaming (p : UnorderedProgram) : List (String × String) :=
  let api := ExposeRef.isApiNameIn (ExposeRef.apiNameSet p)
  ((declaredTypes p).filter fun n => apiTypeClashes.contains n || api n).eraseDups.foldl
    (fun ren n => ren ++ [(n, freshTypeName p api (topNames p ++ ren.map (·.2)) n)]) []

/-- `n` renamed by `ren`. -/
private def renName (ren : List (String × String)) (n : String) : String := (ren.lookup n).getD n

/-- The longest name `o` of `owners` that `n` starts with followed by `sep`: the longest prefix
`o` of `n` in `owners` that `sep` follows in `n`. -/
private def longestOwner (owners : Std.HashSet String) (sep : String) (n : String) :
    Option String :=
  (List.range (n.length + 1)).reverse.findSome? fun i =>
    let o := (n.take i).toString
    if owners.contains o && (n.drop i).toString.startsWith sep then some o else none

/-- `n` with the prefix `o ++ sep` renamed to `o' ++ sep`, for the longest name `o` of `owners`
that `n` starts with followed by `sep` (`longestOwner`), when `ren` renames `o` to `o'`. A name
whose longest such `o` is not renamed keeps its name: a selector `D$E..f` of a datatype `D$E` stays
with `D$E` when `D` is renamed. -/
private def renPrefixed (owners : Std.HashSet String) (ren : List (String × String)) (sep : String)
    (n : String) : String :=
  match longestOwner owners sep n with
  | some o => match ren.lookup o with
    | some o' => o' ++ sep ++ (n.drop (o.length + sep.length)).toString
    | none => n
  | none => n

/-- The commands of the bodies of `p`. -/
private def cmdsOfBodies (p : UnorderedProgram) : List IRCmd :=
  p.procedures.flatMap fun pr =>
    (pr.body.map fun b => b.cfg.blocks.flatMap fun (_, blk) => blk.cmds).getD []

/-- The virtual calls of `p`, each as the composite and the method it names, once. -/
private def virtualCalls (p : UnorderedProgram) : List (TypeName × String) :=
  Util.OrderedSet.eraseDups
    ((cmdsOfBodies p).filterMap fun | .virtualCall _ o m _ _ => some (o, m) | _ => none)

/-- Each composite of `p` with its ancestors. -/
private def compAncestors (p : UnorderedProgram) : List (TypeName × List TypeName) :=
  p.composites.map fun c => (c.name, p.ancestors c.name)

/-- The composites of a program and its virtual calls, indexed for `dispatchReadings`: each
composite name with the position and the ancestors of each composite of that name, and each method
of a virtual call with the composites its virtual calls name. -/
private structure ReadingIndex where
  comps : Std.HashMap TypeName (List (Nat × List TypeName))
  callers : Std.HashMap String (List TypeName)

/-- The index of the composites with their ancestors `ancs` and of the virtual calls `calls`. -/
private def readingIndex (ancs : List (TypeName × List TypeName))
    (calls : List (TypeName × String)) : ReadingIndex :=
  { comps := ancs.zipIdx.foldl (fun ix ((x, as), i) => ix.insert x (ix.getD x [] ++ [(i, as)])) {}
    callers := calls.foldl (fun ix (o, k) => ix.insert k (o :: ix.getD k [])) {} }

/-- The readings of the procedure name `n` as the method `m` of a composite `X`, `n = X$m`, that
dispatch uses: some virtual call names the method `m` and `X` or an ancestor of `X`, in the order
of the composites. Only such a reading decides which procedure a virtual call runs
(`UnorderedProgram.dispatchTargets`, `UnorderedProgram.dispatch`). The composites `X` with
`n = X$m` are the prefixes of `n` before one of its `$`, looked up in the index `ix`. -/
private def dispatchReadings (ix : ReadingIndex) (n : String) : List (TypeName × String) :=
  let parts := n.splitOn "$"
  let hits := (List.range (parts.length - 1)).flatMap fun i =>
    let x := "$".intercalate (parts.take (i + 1))
    let m := (n.drop (x.length + 1)).toString
    let os := ix.callers.getD m []
    (ix.comps.getD x []).filterMap fun (j, as) =>
      if os.any fun o => o == x || as.contains o then some (j, x, m) else none
  (hits.mergeSort fun a b => a.1 ≤ b.1).map (·.2)

/-- The procedure names of `p` that a renaming of its procedures maps: the names of its procedures,
of those its commands call and of the entries of its dispatch tables, and the name `X$m` of each
reading that dispatch uses (`dispatchReadings`), declared or not, once each. -/
private def procNameSpace (p : UnorderedProgram) (ancs : List (TypeName × List TypeName))
    (calls : List (TypeName × String)) : List String :=
  Util.OrderedSet.eraseDups (p.procedures.map (·.name) ++
    ((cmdsOfBodies p).filterMap fun | .call _ q _ _ => some q | _ => none) ++
    p.composites.flatMap (fun c => c.selects.flatMap fun (a, b) => [a, b]) ++
    calls.flatMap fun (o, m) =>
      (ancs.filter fun (x, as) => x == o || as.contains o).map (implName ·.1 m))

/-- The new name that every reading `(X, m, n')` of the procedure name `n` that dispatch uses
gives it, `n'`, or `none` without such a reading; an error naming `n` and two readings when they
give different new names, as no single new name of `n` keeps both. -/
private def agreeingName (n : String) :
    List (TypeName × String × String) → Except String (Option String)
  | [] => .ok none
  | (x, m, n') :: rs => match rs.find? (·.2.2 != n') with
    | some (y, k, k') => .error s!"cannot rename the names of the heap API: the procedure '{n}' \
        implements both the method '{m}' of '{x}' and the method '{k}' of '{y}', which need the \
        different new names '{n'}' and '{k'}'; rename the procedure or one of the two types"
    | none => .ok (some n')

/-- The pairs of `pairs` that change their name, when the new names of distinct names are
distinct; an error naming two names with the same new name otherwise. -/
private def injectiveRenaming (pairs : List (String × String)) :
    Except String (List (String × String)) := do
  let mut seen : Std.HashMap String String := {}
  for (a, a') in pairs do
    match seen[a']? with
    | some b => if b != a then
        throw s!"cannot rename the names of the heap API: the renaming names both procedures \
          '{b}' and '{a}' '{a'}'; rename one of them"
    | none => seen := seen.insert a' a
  return pairs.filter fun (a, a') => a != a'

/-- The renaming of the procedure names of `p` (`procNameSpace`) when `ren` renames its types: a
name that dispatch reads as the method `m` of a composite `X` (`dispatchReadings`) to
`X'$m`, `X'` the new name of `X`, which every such reading must give (`agreeingName`); another name
with its longest composite renamed (`renPrefixed`). The renaming is refused when two names get the
same new name (`injectiveRenaming`), so that each virtual call runs the procedure it ran,
renamed. -/
def apiProcTypeRenaming (p : UnorderedProgram) (ren : List (String × String)) :
    Except String (List (String × String)) := do
  let ancs := compAncestors p
  let calls := virtualCalls p
  let ix := readingIndex ancs calls
  let comps := Std.HashSet.ofList (p.composites.map (·.name))
  let pairs ← (procNameSpace p ancs calls).mapM fun n => do
    let rs := (dispatchReadings ix n).map fun (x, m) => (x, m, implName (renName ren x) m)
    pure (n, (← agreeingName n rs).getD (renPrefixed comps ren "$" n))
  injectiveRenaming pairs

/-- The type `t` with every type constructor named in `ren` renamed. -/
private partial def renMonoTy (ren : List (String × String)) : LMonoTy → LMonoTy
  | .tcons n args => .tcons (renName ren n) (args.map (renMonoTy ren))
  | t => t

/-- A field reference whose composite is renamed by `ren`. -/
private def renField (ren : List (String × String)) (r : FieldRef) : FieldRef :=
  { r with owner := renName ren r.owner }

/-- The expression `e` with its type annotations, the selectors `D..f` of the datatypes and the
composites of the fields it reads renamed by `ren`. -/
private def renExpr (owners : Std.HashSet String) (ren : List (String × String)) (e : Expr) :
    Expr :=
  LocExpr.mapFieldRefs (renField ren) (mapExpr (fun
    | .op md o ty => some (.op md ⟨renPrefixed owners ren ".." o.name, o.metadata⟩ ty)
    | _ => none) (mapExprMonoTys (renMonoTy ren) e))

/-- The command `c` with its types, type names, field references and expressions renamed by
`ren`, and its callee by `procs`. -/
private def renCmd (owners : Std.HashSet String) (ren procs : List (String × String)) (c : IRCmd) :
    IRCmd :=
  let g := renExpr owners ren
  let t := mapLTyTys (renMonoTy ren)
  match mapCmd g t t t c with
  | .cast x ty e m md => .cast x (renName ren ty) e m md
  | .new x ty is md => .new x (renName ren ty) (is.map fun (r, e) => (renField ren r, e)) md
  | .cmd (.set (.field o f) v md) => .cmd (.set (.field o (renField ren f)) v md)
  | .call lhs q args md => .call lhs (renName procs q) args md
  | .virtualCall lhs o m args md => .virtualCall lhs (renName ren o) m args md
  | c => c

/-- `p` with each type renamed by `ren`: its declarations, every type and type test, the
composites of field references, `new`s, casts, virtual calls, handlers and `throws` clauses, and
the selectors `D..f`; and each procedure name renamed by `procs`, at its declaration, its calls and
the dispatch tables. -/
def renameTypes (ren procs : List (String × String)) (p : UnorderedProgram) : UnorderedProgram :=
  if ren.isEmpty then p else
  let owners := Std.HashSet.ofList (declaredTypes p)
  let g := renExpr owners ren
  let m := renMonoTy ren
  let t := mapLTyTys m
  let params := fun (ps : List (Core.Expression.Ident × LTy)) => ps.map fun (x, ty) => (x, t ty)
  { p with
    composites := p.composites.map fun c =>
      { c with name := renName ren c.name, extending := c.extending.map (renName ren)
               fields := c.fields.map fun fd => { fd with ty := t fd.ty }
               selects := c.selects.map fun (a, b) =>
                 (renName procs a, renName procs b) }
    arrayParents := p.arrayParents.map (renName ren)
    constrained := p.constrained.map fun c =>
      { c with name := renName ren c.name, base := t c.base, constraint := g c.constraint,
               witness := c.witness.map g, component := c.component.map m }
    globals := params p.globals
    globalInit := p.globalInit.map (mapBaseCmd g t)
    datatypes := p.datatypes.map fun d =>
      let d' := mapDatatypeTys m d
      { d' with name := renName ren d.name
                constrs := d'.constrs.map (fun c =>
                  { c with testerName := renPrefixed owners ren ".." c.testerName })
                constrs_ne := by simpa using d'.constrs_ne }
    opaqueTypes := p.opaqueTypes.map fun o => { o with name := renName ren o.name }
    functions := p.functions.map fun f =>
      { mapFunctionExprs (viaLoc g) f with
        inputs := f.inputs.map fun (x, ty) => (x, m ty), output := m f.output }
    procedures := p.procedures.map fun pr =>
      { pr with
        name := renName procs pr.name
        inputs := params pr.inputs
        outputs := params pr.outputs
        throws := pr.throws.map (renName ren)
        requires := pr.requires.map fun pre => { pre with cond := g pre.cond }
        ensures := pr.ensures.map fun post => { post with cond := g post.cond }
        body := pr.body.map fun b =>
          { mapBody (fun c => [renCmd owners ren procs c]) g b with
            handlers := b.handlers.map fun h =>
              { h with catchType := h.catchType.map (renName ren) } } } }

/-- `p` with its types named like the heap API (`apiTypeClashes`) renamed to fresh names
(`apiTypeRenaming`). Every route to Core refuses a program that declares a name of the heap API
(`ExposeRef.refuseApiNames`, `HeapExplicit.run`); a Laurel program may name a type so, and the
translation renames it, as the front ends do with every name the routes reserve, with the
procedure names (`apiProcTypeRenaming`), which may refuse the program. -/
def renameApiTypes (p : UnorderedProgram) : Except String UnorderedProgram := do
  let ren := apiTypeRenaming p
  if ren.isEmpty then return p
  return renameTypes ren (← apiProcTypeRenaming p ren) p

/-- The value-level names a program declares: its procedures, functions and globals, the
constructors of its datatypes and their testers, and the parameters, locals and handler binders of
its procedures. -/
private def valueNames (p : UnorderedProgram) : List String :=
  p.procedures.map (·.name) ++ p.functions.map (·.name.name) ++
    p.datatypes.flatMap (fun d => d.constrs.flatMap fun c => [c.name.name, c.testerName]) ++
    ExposeRef.varNames p

/-- A name for `n` that is no name of `names`, no name the routes refuse (`isApiValueName`) and has
no reserved prefix (`isReservedName`), as `freshAlt` finds it, `count` the length of the list
whose names `names` holds. The names `n_k` may all have a reserved prefix or a prefix of
`isApiValueName`, as `n` may; no such prefix starts with `user_`, so each name of `names` and each
name `apiValueNameCount` counts excludes at most one name `user_k_n`. -/
private def freshValueName (p : UnorderedProgram) (api : String → Bool) (names : Std.HashSet String)
    (count : Nat) (n : String) : String :=
  freshAlt (fun c => names.contains c || isApiValueName api c || isReservedName c)
    (count + apiValueNameCount p) n

/-- Every name of `p` that a fresh name must avoid: the names it declares at the top level, its
value-level names, the operator and type names it uses, and the variables of its procedures. -/
private def allNames (p : UnorderedProgram) : List String :=
  topNames p ++ valueNames p ++ ProgramNames.used p ++
    p.procedures.flatMap HeapExplicit.procVarNames

/-- The value-level names of `p` that the routes refuse (`isApiValueName`), each once. -/
private def valueClashes (p : UnorderedProgram) (api : String → Bool) : List String :=
  Util.OrderedSet.eraseDups ((valueNames p).filter (isApiValueName api))

/-- A fresh name `c` for the method `m` of `p` (`freshAlt`): no method of a virtual call of `p`
(`called`), so that the virtual calls of distinct methods stay apart; for each composite `X` of
`p`, the procedure name `X$c` is no name of `names` (the names of a list of length `count`), so
that the renamed method gains no implementation; and for each composite `X` of `owners`, whose
implementation `X$m` is renamed, `X$c` is no name the routes refuse (`isApiValueName`). Each method
of `called` excludes at most one name `user_k_m`. For each composite `X`, each name of `names`
excludes at most one name `X$user_k_m`, and so does each name `apiValueNameCount` counts for an
owner. A name `X$user_k_m` has a reserved prefix, or the prefix `Array$Tag$` or `Array$elems$`, only
if `X$` has it, as none of these prefixes continues after a `$` with a text that agrees with
`user_`: the routes then refuse `X$m` under every name of the method. -/
private def freshMethodName (p : UnorderedProgram) (api : String → Bool)
    (names : Std.HashSet String) (count : Nat) (owners called : List String) (m : String) :
    String :=
  let comps := p.composites.map (·.name)
  freshAlt (fun c => called.contains c || comps.any (fun x => names.contains (implName x c)) ||
      owners.any fun x => isApiValueName api (implName x c))
    (called.length + count * comps.length + apiValueNameCount p * owners.length) m

/-- The renaming of the methods `m` of `p` such that a procedure `X$m` the routes refuse
(`valueClashes`) is read by dispatch as the method `m` of a composite `X` (`dispatchReadings`),
such as a method `Tag` of a class `C` called virtually, whose implementation `C$Tag` is the tag
constant of `C`: each to a fresh name (`freshMethodName`). A virtual call names the method, and
the procedure `X$m` of each composite `X` implements it, so the whole method is renamed, every
implementation with it (`apiValueRenaming`). Each method is fresh against every name of the
program (`allNames`) and the implementations `X$m'` of the new names `m'` before it. -/
def apiMethodRenaming (p : UnorderedProgram) : List (String × String) :=
  let api := ExposeRef.isApiNameIn (ExposeRef.apiNameSet p)
  let clashes := valueClashes p api
  if clashes.isEmpty then [] else
  let ancs := compAncestors p
  let calls := virtualCalls p
  let ix := readingIndex ancs calls
  let procs := Std.HashSet.ofList (p.procedures.map (·.name))
  let methods := (clashes.flatMap fun n =>
    if procs.contains n then (dispatchReadings ix n).map (·.2) else []).eraseDups
  let comps := p.composites.map (·.name)
  let names := allNames p
  (methods.foldl (fun (ren, taken, count) m =>
    let owners := comps.filter fun x => procs.contains (implName x m)
    let m' := freshMethodName p api taken count owners (calls.map (·.2)) m
    let impls := comps.map (implName · m')
    (ren ++ [(m, m')], taken.insertMany impls, count + impls.length))
    ([], Std.HashSet.ofList names, names.length)).1

/-- The renaming of the value-level names of `p` that the routes refuse (`isApiValueName`), with
the procedure names it needs so that each virtual call runs the procedure it ran, renamed. A
procedure name that dispatch reads as the method `m` of a composite `X` (`dispatchReadings`) is
renamed to `X$m'`, `m'` the new name of `m` (`apiMethodRenaming`), which every such reading must
give (`agreeingName`); each other name the routes refuse gets a fresh name (`freshValueName`),
fresh against every name of the program (`allNames`), its procedure names (`procNameSpace`) and
the new names before it. The renaming is refused when a reading disagrees, or when two procedure
names get the same new name (`injectiveRenaming`). A program with no such name gets the empty
renaming at once: with no method renamed, each reading gives its procedure name back. -/
def apiValueRenaming (p : UnorderedProgram) : Except String (List (String × String)) := do
  let api := ExposeRef.isApiNameIn (ExposeRef.apiNameSet p)
  let clashes := valueClashes p api
  if clashes.isEmpty then return []
  let methods := apiMethodRenaming p
  let ancs := compAncestors p
  let calls := virtualCalls p
  let ix := readingIndex ancs calls
  let space := procNameSpace p ancs calls
  let read ← space.filterMapM fun n => do
    let rs := (dispatchReadings ix n).map fun (x, m) => (x, m, implName x (renName methods m))
    return (← agreeingName n rs).map (n, ·)
  let readNames := Std.HashSet.ofList (read.map (·.1))
  let taken := allNames p ++ space ++ read.map (·.2)
  let others := ((clashes.filter fun n => !readNames.contains n).foldl
    (fun (ren, names, count) n =>
      let n' := freshValueName p api names count n
      (ren ++ [(n, n')], names.insert n', count + 1))
    ([], Std.HashSet.ofList taken, taken.length)).1
  let ren := read.filter (fun (a, a') => a != a') ++ others
  let renMap : Std.HashMap String String := ren.foldl (fun m (a, a') => m.insertIfNew a a') {}
  let procs ← injectiveRenaming (space.map fun n => (n, renMap.getD n n))
  let spaceNames := Std.HashSet.ofList space
  return procs ++ others.filter fun (n, _) => !spaceNames.contains n

/-- A variable renamed by `ren`, its entry value `old x` with it. -/
private def renVarName (ren : List (String × String)) (n : String) : String :=
  let old := Core.CoreIdent.oldStr
  if old.isPrefixOf n then
    match ren.lookup (n.drop old.length).toString with
    | some n' => old ++ n'
    | none => n
  else renName ren n

/-- An identifier renamed by `ren` (`renVarName`). -/
private def renId (ren : List (String × String)) (x : Core.Expression.Ident) :
    Core.Expression.Ident :=
  ⟨renVarName ren x.name, x.metadata⟩

/-- The expression `e` with its free variables and its operators renamed by `ren`. -/
private def renValExpr (ren : List (String × String)) (e : Expr) : Expr :=
  mapExpr (fun
    | .read md (.var x) ty => some (.read md (.var (renId ren x)) ty)
    | .op md o ty => some (.op md ⟨renName ren o.name, o.metadata⟩ ty)
    | _ => none) e

/-- A base command with its variables renamed by `ren`. -/
private def renValBaseCmd (ren : List (String × String)) (c : Imperative.Cmd CortexExpression) :
    Imperative.Cmd CortexExpression :=
  match mapBaseCmd (renValExpr ren) id c with
  | .init x t e md => .init (renId ren x) t e md
  | .set (.var x) e md => .set (.var (renId ren x)) e md
  | c => c

/-- The command `c` with its variables, its callee and its expressions renamed by `ren`, and the
method of a virtual call by `methods`. -/
private def renValCmd (ren methods : List (String × String)) (c : IRCmd) : IRCmd :=
  let x' := renId ren
  match mapCmd (renValExpr ren) id id id c with
  | .cmd c => .cmd (renValBaseCmd ren c)
  | .cast x ty e m md => .cast (x' x) ty e m md
  | .new x ty is md => .new (x' x) ty is md
  | .instanceOf x o ty md => .instanceOf (x' x) o ty md
  | .newArray x ty n md => .newArray (x' x) ty n md
  | .readElem x a i ty md => .readElem (x' x) a i ty md
  | .arrayLength x a md => .arrayLength (x' x) a md
  | .instanceOfComponent x o a md => .instanceOfComponent (x' x) o a md
  | .call lhs q args md => .call (lhs.map x') (renName ren q) args md
  | .virtualCall lhs o m args md => .virtualCall (lhs.map x') o (renName methods m) args md
  | .opaque x ty tag keys md => .opaque (x' x) ty tag keys md
  | c => c

/-- `p` with each procedure, function, global, datatype constructor and tester, parameter, local
and handler binder renamed by `ren`, at its declaration and at each of its uses, and the method of
each virtual call renamed by `methods`. -/
def renameValues (ren : List (String × String)) (methods : List (String × String) := [])
    (p : UnorderedProgram) : UnorderedProgram :=
  if ren.isEmpty && methods.isEmpty then p else
  let g := renValExpr ren
  let params := fun (ps : List (Core.Expression.Ident × LTy)) =>
    ps.map fun (x, ty) => (renId ren x, ty)
  { p with
    composites := p.composites.map fun c =>
      { c with selects := c.selects.map fun (a, b) => (renName ren a, renName ren b) }
    constrained := p.constrained.map fun c =>
      { c with binder := renId ren c.binder, constraint := g c.constraint,
               witness := c.witness.map g }
    globals := params p.globals
    globalInit := p.globalInit.map (renValBaseCmd ren)
    datatypes := p.datatypes.map fun d =>
      { d with
        constrs := d.constrs.map fun c =>
          { c with name := ⟨renName ren c.name.name, c.name.metadata⟩
                   testerName := renName ren c.testerName }
        constrs_ne := by simpa using d.constrs_ne }
    functions := p.functions.map fun f =>
      { mapFunctionExprs (viaLoc g) f with name := ⟨renName ren f.name.name, f.name.metadata⟩
                                           inputs := f.inputs.map fun (x, ty) => (renId ren x, ty) }
    procedures := p.procedures.map fun pr =>
      { pr with
        name := renName ren pr.name
        inputs := params pr.inputs
        outputs := params pr.outputs
        modifies := pr.modifies.map (·.map (renId ren))
        requires := pr.requires.map fun pre => { pre with cond := g pre.cond }
        ensures := pr.ensures.map fun post => { post with cond := g post.cond }
        body := pr.body.map fun b =>
          { mapBody (fun c => [renValCmd ren methods c]) g b with
            handlers := b.handlers.map fun h => { h with binder := renId ren h.binder } } } }

/-- The renaming of the fields of the composite `c` whose names contain `.`, which every route to
Core refuses (`HeapExplicit.fieldsDotFree`): each to its name with every `.` replaced by `_`, or
the first of that name followed by `_1`, `_2`, … that is no field of `c` and no new name before
it (`Name.freshNamesBy`). -/
def dottedFieldRenaming (c : CompositeDecl) : List (String × String) :=
  let names := c.fields.map (·.name)
  let ds := names.filter (·.contains '.')
  ds.zip (Name.freshNamesBy names.contains names.length
    (ds.map (·.map fun ch => if ch == '.' then '_' else ch)))

/-- A field reference whose field is renamed by the renaming of its composite in `rens`. -/
private def renDotted (rens : List (String × List (String × String))) (r : FieldRef) : FieldRef :=
  match rens.lookup r.owner with
  | some ren => { r with field := renName ren r.field }
  | none => r

/-- `p` with each field whose name contains `.` renamed (`dottedFieldRenaming`), at its
declaration and at each field access and initializer of a `new`. -/
def renameDottedFields (p : UnorderedProgram) : UnorderedProgram :=
  let rens := (p.composites.map fun c => (c.name, dottedFieldRenaming c)).filter (!·.2.isEmpty)
  if rens.isEmpty then p else
  let cmd : IRCmd → IRCmd
    | .new x ty is md => .new x ty (is.map fun (r, e) => (renDotted rens r, e)) md
    | .cmd (.set (.field o f) v md) => .cmd (.set (.field o (renDotted rens f)) v md)
    | c => c
  let q := p.mapExprs (LocExpr.mapFieldRefs (renDotted rens))
  { q with
    composites := q.composites.map fun c => match rens.lookup c.name with
      | some ren =>
        { c with fields := c.fields.map fun fd => { fd with name := renName ren fd.name } }
      | none => c
    procedures := q.procedures.map fun pr =>
      { pr with body := pr.body.map (mapBody (fun c => [cmd c]) id) } }

/-- `p` with its names that the routes to Core refuse as names of the heap API renamed to fresh
names: its types first (`renameApiTypes`), its fields whose names contain `.`
(`renameDottedFields`), then its methods (`apiMethodRenaming`) and its
procedures, functions, globals, datatype constructors and testers, parameters, locals and handler
binders (`apiValueRenaming`), against the composites and fields of the result.
Every route to Core refuses a program that declares a name of the heap API
(`ExposeRef.refuseApiNames`, `HeapExplicit.run`); the front ends rename such names, as they do
with every name the routes reserve. The error says why a program's names cannot be renamed so
that each virtual call runs the procedure it ran (`apiProcTypeRenaming`, `apiValueRenaming`). -/
def renameApiNames (p : UnorderedProgram) : Except String UnorderedProgram := do
  let q := renameDottedFields (← renameApiTypes p)
  return renameValues (← apiValueRenaming q) (apiMethodRenaming q) q

end ApiTypeRenaming

end

end Cortex
