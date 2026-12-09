/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Statement
public import Strata.Languages.Core.Procedure
public import Strata.Languages.Core.Function
public import Strata.DL.Lambda.LExprWF
public import Strata.DL.Lambda.LExprTypeEnv
public import Strata.Util.HMaps
public import Strata.DL.Lambda.LConstData

/-! ## Definitions shared by the typing relation and the typing rules of `ProgramTypeSpec`

Variable scopes (with `TypeScopes.addInits`, `addCFGInits`, `monoType?`, `ScopeExtends` and
`ScopesAddFresh`), the extension of contexts (`ContextExtends`), and
the procedure scopes built from `oldInoutSig`. Also the variable typing
`TypeScopes.instVarTyping`, the conditions on expression annotations, and the condition on
factory extensions. -/

public section

namespace Core

open Lambda Imperative

/-- The scope binding each formal at the trivial scheme over its own type. -/
abbrev formalsScope (sigR : @LMonoTySignature Unit) : Strata.Util.HMap CoreIdent LTy :=
  Strata.Util.HMap.ofList (sigR.map (fun q => (q.1, LTy.forAll [] q.2)))

namespace TypeSpec

open LExpr

/-- The stack of variable scopes of a type scope. -/
abbrev TypeScopes := Strata.Util.HMaps (Lambda.Identifier Unit) LTy

/-- `vt` with the variable `x` of type `ty` added to the newest scope. -/
def TypeScopes.addInit (vt : TypeScopes) (x : Expression.Ident) (ty : LTy) : TypeScopes :=
  vt.pop.push (vt.newest.insert x ty)

/-- `vt` with each variable an `init` of `ss` declares added to the newest scope. -/
def TypeScopes.addInits (vt : TypeScopes) (ss : List Statement) :
    TypeScopes :=
  ss.foldl (init := vt) fun vt s =>
    match s with
    | .init x ty _ _ => vt.addInit x ty
    | _ => vt

/-- `vt` with each variable an `init` command of any block of `g` declares added to the newest
    scope. A CFG has no nested scopes, and its checker rejects a local declared at two types or
    with the name of a header variable, so the one flat scope gives each variable exactly its
    declared type. -/
def TypeScopes.addCFGInits (vt : TypeScopes) (g : DetCFG) : TypeScopes :=
  g.blocks.foldl (init := vt) fun vt (_, b) =>
    b.cmds.foldl (init := vt) fun vt c =>
      match c with
      | .cmd (.init x ty _ _) => vt.addInit x ty
      | _ => vt

/-- The variable typing given by the scopes `ts` after applying the type substitution `S` to
    every declared type. A procedure body is typed in scopes `ts`; a run of its instance at `S`
    runs the body with `S` applied, so its stores conform to `ts.instVarTyping S`. -/
@[expose] def TypeScopes.instVarTyping (S : Subst) (ts : TypeScopes) : VarTyping Expression :=
  fun x => (ts.find? x).map (mapLTyTys (LMonoTy.subst S))

/-- The variable scopes `ts` with the type substitution `S` applied to every declared type: the
    scopes whose lookups are `ts.instVarTyping S`. -/
@[expose] def TypeScopes.substTys (S : Subst) (ts : TypeScopes) : TypeScopes :=
  ts.mapValues (mapLTyTys (LMonoTy.subst S))

/-- Every declaration of `ts` is also a declaration of `ts'`, at the same type. -/
@[expose] def ScopeExtends (ts ts' : TypeScopes) : Prop :=
  ∀ x ty, ts.find? x = some ty → ts'.find? x = some ty

/-- `ts₂` is `ts₁` with the variable `x`, which `ts₁` does not declare, declared at `ty`. -/
structure ScopesAddFresh (ts₁ ts₂ : TypeScopes) (x : Expression.Ident) (ty : LTy) : Prop where
  /-- `ts₁` does not declare `x`. -/
  fresh : ts₁.find? x = none
  /-- `ts₂` declares `x` at `ty`. -/
  found : ts₂.find? x = some ty
  /-- `ts₂` declares every other variable as `ts₁` does. -/
  others : ∀ y, y ≠ x → ts₂.find? y = ts₁.find? y

/-- `C'` keeps the functions of `C` under their names and registers the types of `C` at their
    arities. -/
structure ContextExtends (C C' : LContext CoreLParams) : Prop where
  /-- Every function of `C` is a function of `C'` under the same name. -/
  functions : ∀ (nm : String) (f : LFunc CoreLParams), C.functions[nm]? = some f →
    C'.functions[nm]? = some f
  /-- Every type `C` registers is registered in `C'` at the same arity. -/
  knownTypes : KnownTypesExtends C.knownTypes C'.knownTypes

/-- The monotype `vt` declares for the variable `x`. -/
def TypeScopes.monoType? (vt : TypeScopes) (x : Expression.Ident) :
    Option Lambda.LMonoTy :=
  (vt.find? x).bind Lambda.LTy.toMonoType?

/-- The binder and operator annotations of `e` apply only type constructors registered at their
    arity. -/
structure AnnotsKnown (C : LContext CoreLParams) (e : Expression.Expr) : Prop where
  /-- Every binder annotation is an instance of the known types. -/
  binder : ∀ t ∈ LExpr.binderAnnotations e, LMonoTy.knownInstance t C.knownTypes = true
  /-- Every operator annotation is an instance of the known types. -/
  op : ∀ o t, (o, t) ∈ LExpr.opAnnots e → LMonoTy.knownInstance t C.knownTypes = true

/-- The annotations of `e` agree with the variable scopes `ts` and the function table of `C`, and
    so do its datatype values. -/
structure ScopesAnnotAgree (C : LContext CoreLParams) (ts : TypeScopes) (e : Expression.Expr) :
    Prop where
  /-- Every annotated free variable is declared in `ts` at its annotation. -/
  fvarsDeclared : ∀ x ann, (x, some ann) ∈ LExpr.freeVars e →
    ts.find? x = some (.forAll [] ann)
  /-- Every operator annotation is an instance of the body of its function's type scheme. -/
  opsInstantiate : ∀ o ty, (o, ty) ∈ LExpr.opAnnots e →
    ∃ f xs body, C.functions[o.name]? = some f ∧ f.type = .ok (.forAll xs body) ∧
      ∃ τ, ty = LMonoTy.subst τ body
  /-- Every operator names a function of `C`. -/
  opsKnown : ∀ o ∈ LExpr.getOps e, (C.functions[o.name]?).isSome
  /-- Every datatype value in a constant of `e` names a constructor of `C` at its signature
      (`LExpr.CtorsIn`). Source programs hold no datatype value, since the type checker rejects
      them; datatype values appear once evaluation folds constructor applications into
      constants, so a phase that folds must keep this field. -/
  ctorsKnown : LExpr.CtorsIn C.functions e

/-- The variable scopes `ts` with one new scope binding each input parameter to its type. -/
def procInputScopes (ts : TypeScopes) (proc : Procedure) : TypeScopes :=
  ts.push (formalsScope proc.header.inputs)

/-- The `old` copies of in-out parameters, as a signature. -/
def oldInoutSig (G : List (CoreIdent × LMonoTy)) : @LMonoTySignature Unit :=
  G.map (fun q => (CoreIdent.mkOld q.1.name, q.2))

/-- The variable scopes `ts` with one new scope binding the inputs, outputs and `old` in-outs. -/
def procBodyScopes (ts : TypeScopes) (proc : Procedure) : TypeScopes :=
  ts.push (formalsScope
    (oldInoutSig proc.header.getInoutParams.toList ++ proc.header.outputs ++ proc.header.inputs))

/-- The variable scopes `ts` with one new scope binding each formal to its declared monotype. -/
def funcScopes (ts : TypeScopes) (func : Function) : TypeScopes :=
  ts.push (formalsScope func.inputs)

/--
`C'` is `C` with, for each function in `newFuncs`, an entry under its name that `agrees` with it;
old entries and other fields are unchanged and no other names appear.

The extension is stated declaratively rather than as the fold that adds `newFuncs` to `C`, so
proofs about it need no induction over the fold.
-/
structure FactoryExtendedBy (agrees : LFunc CoreLParams → LFunc CoreLParams → Prop)
    (C C' : LContext CoreLParams) (newFuncs : List (LFunc CoreLParams)) : Prop where
  -- Every field except `functions` is unchanged.
  knownTypes_eq : C'.knownTypes = C.knownTypes
  datatypes_eq : C'.datatypes = C.datatypes
  idents_eq : C'.idents = C.idents
  rigidTypeVars_eq : C'.rigidTypeVars = C.rigidTypeVars
  /-- Every entry of `C`'s factory is unchanged. -/
  preserves_old : ∀ (nm : String) (g : LFunc CoreLParams),
      C.functions[nm]? = some g → C'.functions[nm]? = some g
  /-- Each new function's name holds an entry that `agrees` with the function. -/
  contains_new : ∀ f ∈ newFuncs, ∃ g, C'.functions[f.name.name]? = some g ∧ agrees f g
  /-- No name is present in `C'` unless it was in `C` or is one of the new
      functions. -/
  no_other : ∀ nm ∈ C'.functions, nm ∈ C.functions ∨ nm ∈ newFuncs.map (·.name.name)

/-- `ren` renames distinct type parameters among `typeArgs` to distinct new names, none of
    them among `mentioned`, the type variables of the declaration. So the renamed declaration
    means the same, and no type parameter turns into another type variable of the
    declaration. -/
def TyArgRenamingCore (typeArgs mentioned : List String) (ren : List (String × String)) : Prop :=
  (ren.map Prod.fst).Nodup ∧ (ren.map Prod.snd).Nodup ∧
    ∀ p ∈ ren, p.1 ∈ typeArgs ∧ p.2 ∉ mentioned

/-- An injective renaming of type parameters to names the declaration does not
    mention (`TyArgRenamingCore`) that renames only type parameters with a
    reserved prefix, to names that are neither rigid in `C` nor free in the type
    of a variable of `Γ`. -/
def TyArgRenaming (C : LContext CoreLParams) (Γ : TContext Unit)
    (typeArgs mentioned : List String) (ren : List (String × String)) : Prop :=
  TyArgRenamingCore typeArgs mentioned ren ∧
    ∀ p ∈ ren, isAllowedName p.1 = false ∧ p.2 ∉ C.rigidTypeVars ∧
      TContext.isFresh (T := CoreLParams) p.2 Γ

end TypeSpec

end Core

end -- public section
