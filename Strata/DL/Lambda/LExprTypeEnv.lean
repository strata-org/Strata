/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Pipeline.Messages

import all Strata.DL.Lambda.LTyUnify
import Strata.DL.Lambda.LTyProps
public import Strata.DL.Lambda.TypeFactory
import Strata.Util.StringProps
public import Strata.Util.ListMapsProps

/-! ## Type Environment

Data structures and utilities for type inference/checking of Lambda expressions.
Also see `Strata.DL.Lambda.LExprT`.

Key theorems:

- `TContext.hasKnownTypeVar_iff` — the freshness test of `TGenEnv.genTyVar`, which scans the
  context without building a list, decides membership in `TContext.knownTypeVars`.
-/

---------------------------------------------------------------------

namespace Lambda
open Std (ToFormat Format format)
open LExpr
open Strata
open Strata.Util (HMap HMaps)

public section

---------------------------------------------------------------------

/--
A type alias is syntactic sugar for a type definition. E.g.,
`∀α. FooAlias α := Foo α` is represented in `TypeAlias` as follows; note that
`α` is common to both the alias and its definition.
```
{
  name := "FooAlias"
  typeArgs := ["α"]
  type := LMonoTy.tcons "Foo" [.ftvar "α"]
}
```

IMPORTANT: we expect the type definition to not be an alias itself, to avoid any
cycles. See function `TEnv.addTypeAlias` for a canonical way of adding
well-formed type aliases to the context.
-/
structure TypeAlias where
  name : String
  typeArgs : List TyIdentifier
  type : LMonoTy
  deriving DecidableEq, Repr, Inhabited

/-- A type alias is well formed when its type arguments are distinct and are exactly the free
    variables of its body. -/
structure TypeAlias.WF (a : TypeAlias) : Prop where
  fvs_eq : ∀ tv, tv ∈ LMonoTy.freeVars a.type ↔ tv ∈ a.typeArgs
  typeArgs_nodup : a.typeArgs.Nodup

/-- In a well-formed type alias, every free variable of the body is a type argument. -/
theorem TypeAlias.WF.fvs_closed {a : TypeAlias} (h : a.WF) :
    ∀ tv, tv ∈ LMonoTy.freeVars a.type → tv ∈ a.typeArgs := fun tv => (h.fvs_eq tv).mp

/-- In a well-formed type alias, every type argument occurs free in the body. -/
theorem TypeAlias.WF.typeArgs_used {a : TypeAlias} (h : a.WF) :
    ∀ tv ∈ a.typeArgs, tv ∈ LMonoTy.freeVars a.type := fun tv => (h.fvs_eq tv).mpr

mutual
/-- Replace free type variables in `mty` according to a positional mapping
    from `vars` to `vals`. Variables not in `vars` are unchanged. -/
def LMonoTy.openVars (vars : List TyIdentifier) (vals : LMonoTys) (mty : LMonoTy) : LMonoTy :=
  match mty with
  | .ftvar x =>
    match List.zip vars vals |>.find? (fun p => p.1 == x) with
    | some (_, v) => v
    | none => .ftvar x
  | .bitvec n => .bitvec n
  | .tcons name args => .tcons name (LMonoTys.openVars vars vals args)

/-- Apply `openVars` to a list of monotypes. -/
def LMonoTys.openVars (vars : List TyIdentifier) (vals : LMonoTys) (mtys : LMonoTys) : LMonoTys :=
  match mtys with
  | [] => []
  | mty :: rest => LMonoTy.openVars vars vals mty :: LMonoTys.openVars vars vals rest
end

/-- `openVars` preserves list length. -/
theorem openVars_length (vars : List TyIdentifier) (vals : LMonoTys)
    (mtys : LMonoTys) :
    (LMonoTys.openVars vars vals mtys).length = mtys.length := by
  induction mtys with
  | nil => simp [LMonoTys.openVars]
  | cons hd tl ih => simp [LMonoTys.openVars, ih]

/-- Pure alias expansion: substitute `args` for `a.typeArgs` in `a.type`. -/
def TypeAlias.expand (a : TypeAlias) (args : LMonoTys) : LMonoTy :=
  LMonoTy.openVars a.typeArgs args a.type

/-- There exists an alias in `aliases` that expands `tcons name args` to `mty`. -/
def TypeAlias.expandsTo (aliases : List TypeAlias) (name : String) (args : LMonoTys) (mty : LMonoTy) : Prop :=
  ∃ alias ∈ aliases,
    alias.name = name ∧
    alias.typeArgs.length = args.length ∧
    mty = alias.expand args

/-- `sup` is `sub` with entries of names new to `sub` prepended. -/
def TypeAlias.FreshExtension (sub sup : List TypeAlias) : Prop :=
  ∃ new, sup = new ++ sub ∧ ∀ a ∈ new, ∀ b ∈ sub, a.name ≠ b.name

mutual
/-- Two monotypes are alias-equivalent if one can be obtained from the other
    by expanding (or collapsing) type aliases, including inside subtrees. -/
inductive AliasEquiv (aliases : List TypeAlias) : LMonoTy → LMonoTy → Prop where
  /-- Every type is alias-equivalent to itself. -/
  | refl : AliasEquiv aliases mty mty
  /-- Single-step alias expansion at the top level. -/
  | expand : TypeAlias.expandsTo aliases name args mty →
      AliasEquiv aliases (.tcons name args) mty
  /-- Single-step alias collapse at the top level (reverse of expand). -/
  | collapse : TypeAlias.expandsTo aliases name args mty →
      AliasEquiv aliases mty (.tcons name args)
  /-- Congruence: alias-equivalent argument lists give alias-equivalent tcons types. -/
  | cong_tcons : AliasEquivList aliases args args' →
      AliasEquiv aliases (.tcons name args) (.tcons name args')
  /-- Transitivity. -/
  | trans : AliasEquiv aliases mty₁ mty₂ → AliasEquiv aliases mty₂ mty₃ →
      AliasEquiv aliases mty₁ mty₃

/-- Pointwise alias-equivalence on lists of monotypes. -/
inductive AliasEquivList (aliases : List TypeAlias) : LMonoTys → LMonoTys → Prop where
  | nil : AliasEquivList aliases [] []
  | cons : AliasEquiv aliases hd hd' → AliasEquivList aliases tl tl' →
      AliasEquivList aliases (hd :: tl) (hd' :: tl')
end

def TypeAlias.toAliasLTy (a : TypeAlias) : LTy :=
  .forAll a.typeArgs (.tcons a.name (a.typeArgs.map (fun i => .ftvar i)))

instance : ToFormat TypeAlias where
  format t := f!"{t.toAliasLTy} := {t.type}"

variable {T : LExprParams} [DecidableEq T.IDMeta] [Hashable T.IDMeta]
  [ToFormat T.Metadata] [ToFormat T.IDMeta]

/--
A type context describing the types of free variables and the mappings of type
aliases.
-/
structure TContext (IDMeta : Type) [DecidableEq IDMeta] [Hashable IDMeta] where

  /-- A map from free variables in expressions (i.e., `LExpr.read`s) to their
  type schemes. This is essentially a stack to account for variable scopes.  -/
  types   : HMaps (Identifier IDMeta) LTy := []

  /-- A map from type synonym names to their corresponding type definitions.  We
  expect these type definitions to not be aliases themselves, to avoid any
  cycles in the map (see `TEnv.addTypeAlias`).  -/
  aliases : List TypeAlias := []

  deriving Inhabited

variable {IDMeta : Type} [DecidableEq IDMeta] [Hashable IDMeta]

/-- Render the scope stack, sorting entries within each scope by key name so the
    output is deterministic. -/
def TContext.formatTypes [ToFormat IDMeta] (types : HMaps (Identifier IDMeta) LTy) : Format :=
  Maps.format' (types.map (fun m =>
    ((m.toList.mergeSort (fun a b => a.1.name ≤ b.1.name)) : Map (Identifier IDMeta) LTy)))

/-- All type aliases in a context are well-formed. -/
def TContext.AliasesWF (Γ : TContext IDMeta) : Prop :=
  ∀ a, a ∈ Γ.aliases → a.WF

mutual
/-- A monotype is alias-free w.r.t. an alias list: none of its `.tcons`
    constructors match an alias by both name and parameter-list length.
    This relies on the assumption that alias names do not overlap with
    non-alias type constructor names. -/
def LMonoTy.aliasFree (aliases : List TypeAlias) (mty : LMonoTy) : Prop :=
  match mty with
  | .ftvar _ => True
  | .bitvec _ => True
  | .tcons name args =>
    (aliases.find? (fun a => a.name == name && a.typeArgs.length == args.length) = none) ∧
    LMonoTys.aliasFree aliases args

/-- All types in a list are alias-free. -/
def LMonoTys.aliasFree (aliases : List TypeAlias) (mtys : LMonoTys) : Prop :=
  match mtys with
  | [] => True
  | mty :: rest => LMonoTy.aliasFree aliases mty ∧ LMonoTys.aliasFree aliases rest
end

/-- All alias bodies in the context are fully resolved: they do not reference other alias names. -/
def TContext.AliasesResolved (Γ : TContext IDMeta) : Prop :=
  ∀ a, a ∈ Γ.aliases → LMonoTy.aliasFree Γ.aliases a.type

instance [ToFormat IDMeta] : ToFormat (TContext IDMeta) where
  format ctx :=
    f!"types:   {TContext.formatTypes ctx.types}\n\
       aliases: {ctx.aliases}"

/-- All known variables (`LExpr.read`s) in the typing context. -/
def TContext.knownVars (ctx : TContext IDMeta) : List (Identifier IDMeta) :=
  ctx.types.keys

/-- Per-scope collector for known type variables. -/
def TContext.knownTypeVars (ctx : TContext IDMeta) : List TyIdentifier :=
  ctx.types.values.flatMap LTy.freeVars

/-- Whether `x` is a known type variable of `ctx` (`TContext.knownTypeVars`), without building
    the list. -/
def TContext.hasKnownTypeVar (ctx : TContext IDMeta) (x : TyIdentifier) : Bool :=
  ctx.types.any fun m => !m.all fun _ ty => !ty.hasFreeVar x

/-- `TContext.hasKnownTypeVar` decides membership in `TContext.knownTypeVars`. -/
theorem TContext.hasKnownTypeVar_iff (ctx : TContext IDMeta) (x : TyIdentifier) :
    ctx.hasKnownTypeVar x = true ↔ x ∈ ctx.knownTypeVars := by
  simp only [hasKnownTypeVar, knownTypeVars, List.any_eq_true, List.mem_flatMap,
    HMaps.mem_values_iff_exists_scope, Bool.not_eq_true']
  constructor
  · rintro ⟨m, hm, hall⟩
    refine Classical.byContradiction fun hne => ?_
    have h_all : m.all (fun _ ty => !ty.hasFreeVar x) = true := HMap.all_of_values fun ty hty => by
      simp only [Bool.not_eq_true']
      cases h : ty.hasFreeVar x
      · rfl
      · exact absurd ⟨ty, ⟨m, hm, hty⟩, (LTy.hasFreeVar_iff x ty).mp h⟩ hne
    rw [h_all] at hall
    exact Bool.noConfusion hall
  · rintro ⟨ty, ⟨m, hm, hty⟩, hx⟩
    refine ⟨m, hm, ?_⟩
    cases hall : m.all (fun _ ty => !ty.hasFreeVar x)
    · rfl
    · obtain ⟨k, hk⟩ := (HMap.mem_values_iff_find? m ty).mp hty
      have h_entry := HMap.all_of_find? hall hk
      simp [(LTy.hasFreeVar_iff x ty).mpr hx] at h_entry

/--
Is `x` is a fresh type variable w.r.t. the context?
-/
def TContext.isFresh (tx : TyIdentifier) (Γ : TContext T.IDMeta) : Prop :=
  ∀ (x : T.Identifier) (ty : LTy),
    Γ.types.find? x = some ty → tx ∉ (LTy.freeVars ty)

/--
Are `xs` fresh type variables w.r.t. the context?
-/
def TContext.allFreshVars (xs : List TyIdentifier) (Γ : TContext T.IDMeta) : Prop :=
  match xs with
  | [] => True
  | x :: rest => (TContext.isFresh x Γ) ∧ (TContext.allFreshVars rest Γ)

/-- Apply a substitution `S` to every type scheme in the context (per scope). -/
def TContext.types.subst (types : HMaps (Identifier IDMeta) LTy) (S : Subst) :
    HMaps (Identifier IDMeta) LTy :=
  types.mapValues (fun ty => LTy.subst S ty)

/--
Apply a substitution `S` to the context.
-/
def TContext.subst (ctx : TContext IDMeta) (S : Subst) : TContext IDMeta :=
  { ctx with types := TContext.types.subst ctx.types S }

/-- `TContext.subst` preserves aliases. -/
theorem TContext.subst_aliases (ctx : TContext IDMeta) (S : Subst) :
    (TContext.subst ctx S).aliases = ctx.aliases := by
  simp [TContext.subst]

/-- Looking up in substituted types gives the substituted type. -/
theorem TContext_types_subst_find
    (types : HMaps (Identifier IDMeta) LTy) (S : Subst) (x : Identifier IDMeta) (ty : LTy)
    (h : HMaps.find? types x = some ty) :
    HMaps.find? (TContext.types.subst types S) x = some (LTy.subst S ty) := by
  simp only [TContext.types.subst, HMaps.find?_mapValues, h, Option.map_some]

/-- Reverse of `TContext_types_subst_find`: a hit in the substituted types comes
    from a hit in the original types, with the value substituted. -/
theorem TContext_types_subst_find_reverse
    (types : HMaps (Identifier IDMeta) LTy) (S : Subst) (x : Identifier IDMeta) (ty : LTy)
    (h : HMaps.find? (TContext.types.subst types S) x = some ty) :
    ∃ ty_orig, HMaps.find? types x = some ty_orig ∧ ty = LTy.subst S ty_orig := by
  simp only [TContext.types.subst, HMaps.find?_mapValues] at h
  cases h_orig : HMaps.find? types x with
  | none => rw [h_orig] at h; simp at h
  | some ty_orig =>
    rw [h_orig] at h; simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨ty_orig, rfl, h.symm⟩

/-- `LTy.subst` preserves bound variables. -/
theorem LTy_subst_boundVars (S : Subst) (ty : LTy) :
    (LTy.subst S ty).boundVars = ty.boundVars := by
  cases ty with | forAll xs body => simp [LTy.subst, LTy.boundVars]

---------------------------------------------------------------------

/--
The state of a generator used by typing.
-/
structure TState where
  tyGen : Nat := 0
  exprGen : Nat := 0
deriving Repr, Inhabited

def TState.init : TState := {}

def TState.incTyGen (state : TState) : TState :=
  { state with tyGen := state.tyGen + 1 }

def TState.genTySym (state : TState) : TyIdentifier × TState :=
  let new_idx := state.tyGen
  let state := state.incTyGen
  let new_var := TState.tyPrefix ++ toString new_idx
  (new_var, state)

def TState.incExprGen (state : TState) : TState :=
  { state with exprGen := state.exprGen + 1 }

def TState.genExprSym (state : TState) : String × TState :=
  let new_idx := state.exprGen
  let state := state.incExprGen
  let new_var := TState.exprPrefix ++ toString new_idx
  (new_var, state)

---------------------------------------------------------------------

/-- Name and arity of a registered type. -/
abbrev KnownType := Identifier Nat

def KnownType.arity (k: KnownType) := k.metadata

def KnownType.toLTy (k : KnownType) : LTy :=
  let bvars := (List.range k.arity).map (fun a => toString a)
  let args := bvars.map (fun b => .ftvar b)
  .forAll bvars (.tcons k.name args)

def LTy.toKnownType! (lty : LTy) : KnownType :=
  match lty with
  | .forAll _ (.tcons name args) => { name, metadata := args.length }
  | .forAll [] (.bitvec _) => { name := "bitvec", metadata := 1 }
  | _ => panic! s!"Unsupported known type: {lty}"

instance : ToFormat KnownType where
  format k := f!"{k.toLTy}"

/-- Registered types. -/
abbrev KnownTypes := Identifiers Nat

def makeKnownTypes (l: List KnownType) : KnownTypes :=
  Std.HashMap.ofList (l.map (fun x => (x.name, x.arity)))

def KnownTypes.keywords (ks : KnownTypes) : List String :=
  ks.keys

def KnownTypes.toList (ks: KnownTypes) : List KnownType :=
  (Std.HashMap.toList ks).map (fun x => ⟨x.1, x.2⟩)

def KnownTypes.addWithError (ks: KnownTypes) (x: KnownType) (f: Message) : Except Message KnownTypes :=
  Identifiers.addWithError ks ⟨x.name, x.arity⟩ f

def KnownTypes.contains (ks: KnownTypes) (x: KnownType) : Bool :=
  Identifiers.contains ks ⟨x.name, x.arity⟩

def KnownTypes.containsName (ks: KnownTypes) (x: String) : Bool :=
  Std.HashMap.contains ks x

instance : ToFormat KnownTypes where
  format ks := format (ks.toList)

/-- Generator environment. -/
structure TGenEnv (IDMeta : Type) [DecidableEq IDMeta] [Hashable IDMeta] where
  context : TContext IDMeta
  genState : TState
deriving Inhabited

def LDatatype.toKnownType (d: LDatatype IDMeta) : KnownType :=
  { name := d.name, metadata := d.typeArgs.length}

/--
A type environment `TEnv` contains
- genEnv: `TGenEnv` to track the generator state as well as the typing context
  (mapping from variables to their types, type aliases, etc)
- stateSubstInfo: `SubstInfo` to track type substitution info.
This is the top-level data structure that is used by type inference functions
such as LExpr.annotate.
-/
structure TEnv (IDMeta : Type) [DecidableEq IDMeta] [Hashable IDMeta] where
  genEnv : TGenEnv IDMeta
  stateSubstInfo : SubstInfo := SubstInfo.empty
deriving Inhabited

/--
Context data for type checking: a factory of user-specified functions and
data structures for ensuring unique names of types and functions.

This context is typically constant during expression type checking, but may
be extended during program type checking (for example, a type declaration adds
a new type).

Invariant: all functions defined in `TypeFactory.genFactory`
for `datatypes` should be in `functions`.
-/
structure LContext (T: LExprParams) where
  /-- Descriptions of all built-in functions. -/
  functions : Factory T
  /-- Descriptions of all built-in datatypes. -/
  datatypes : @TypeFactory T.IDMeta
  /-- A list of known built-in types. -/
  knownTypes : KnownTypes
  /-- The set of identifiers that have been seen or generated so far. -/
  idents : Identifiers T.IDMeta
  /-- Type variables that are rigid (skolemized) in the current scope. -/
  rigidTypeVars : List TyIdentifier := []
deriving Inhabited

/-- Every name registered in the known-types table satisfies `p`. -/
def LContext.KnownTypesAll {T : LExprParams} (p : String → Prop) (C : LContext T) : Prop :=
  ∀ n : String, n ∈ C.knownTypes → p n

def LContext.empty {T : LExprParams} : LContext T :=
  { functions := .default
    datatypes := #[]
    knownTypes := {}
    idents := {} }

instance {T : LExprParams} : EmptyCollection (LContext T) where
  emptyCollection := LContext.empty

def TEnv.context (T : TEnv IDMeta) : TContext IDMeta :=
  T.genEnv.context

/-- Render a `Subst`, sorting entries within each scope by key so the output is
    deterministic. -/
def Subst.format' (S : Subst) : Format :=
  Maps.format' (S.map (fun m =>
    ((m.toList.mergeSort (fun a b => a.1 ≤ b.1)) : Map TyIdentifier LMonoTy)))

def TEnv.updateContext (T : TEnv IDMeta) (C : TContext IDMeta) : TEnv IDMeta :=
  { T with genEnv := { T.genEnv with context := C } }

/--
Lift stateful computations over `TGenEnv` to stateful computations over `TEnv`
-/
def liftGenEnv {α : Type} (f : TGenEnv IDMeta → Except Format (α × TGenEnv IDMeta))
    (T : TEnv IDMeta) : Except Format (α × TEnv IDMeta) :=
  match f T.genEnv with
  | .error e => .error e
  | .ok (a, T') => .ok (a, { T with genEnv := T' })

def KnownTypes.default : KnownTypes :=
  open LTy.Syntax in
  makeKnownTypes ([t[∀a b. %a → %b],
   t[bool],
   t[int],
   t[string]].map (fun k => k.toKnownType!))

def TGenEnv.default : TGenEnv IDMeta :=
  { context := {},
    genState := TState.init,
  }

def TEnv.default : TEnv IDMeta :=
  let g := {context := {}, genState := TState.init}
  { genEnv := g}

def LContext.default (functions : Factory T := .default) : LContext T :=
  { functions := functions,
    datatypes := #[],
    knownTypes := KnownTypes.default,
    idents := Identifiers.default }

instance [ToFormat IDMeta] : ToFormat (TEnv IDMeta) where
  format s :=
    let g := s.genEnv.genState
    f!"context:{Format.line}{s.context}\
       {Format.line}\
       state:{Format.line}\
       tyGen: {g.tyGen}{Format.line}\
       tyPrefix: {TState.tyPrefix}{Format.line}\
       exprGen: {g.exprGen}{Format.line}\
       exprPrefix: {TState.exprPrefix}{Format.line}\
       subst: {Subst.format' s.stateSubstInfo.subst}"

instance : ToFormat (LContext T) where
  format s := f!" known types:{Format.line}{s.knownTypes}\n\
                 identifiers:{Format.line}{s.idents}"


@[expose]
def LContext.addKnownTypeWithError (C : LContext T) (k : KnownType) (f: Message) : Except Message (LContext T) := do
  .ok {C with knownTypes := (← C.knownTypes.addWithError k f)}

def LContext.addKnownTypes (C : LContext T) (k : KnownTypes) : Except Message (LContext T) := do
  k.foldM (fun T k n => T.addKnownTypeWithError ⟨k, n⟩ (Message.fromFormat f!"Error: type {k} already known")) C

def LContext.addIdentWithError (C : LContext T) (i: T.Identifier) (f: Message) : Except Message (LContext T) := do
  let i ← C.idents.addWithError i f
  .ok {C with idents := i}

@[expose]
def LContext.addFactoryFunction (C : LContext T) (fn : LFunc T) : LContext T :=
  if h : fn.name.name ∈ C.functions then
    C
  else
    { C with functions := C.functions.push fn h }

/--
Add a mutual block of datatypes `block` to an `LContext` `C`.
This adds all types to `C.datatypes` and `C.knownTypes`,
adds the derived functions (e.g. eliminators, testers),
and performs error checking for name clashes.
-/
@[expose]
def LContext.addMutualBlock [Inhabited T.IDMeta] [Inhabited T.Metadata] [ToFormat T.IDMeta]
  (C: LContext T) (block: MutualDatatype T.IDMeta) : Except Message (LContext T) := do
  -- Check for name clashes with known types
  for d in block do
    if C.knownTypes.containsName d.name then
      throw <| Message.fromFormat f!"Cannot name datatype same as known type!\n{d}\nKnownTypes' names:\n{C.knownTypes.keywords}"
  let ds ← C.datatypes.addMutualBlock block C.knownTypes
  -- Add factory functions, checking for name clashes
  let f ← genBlockFactory block
  let fs ← C.functions.addFactory f
  -- Add datatype names to knownTypes
  let ks ← block.foldlM (fun ks d => ks.add d.toKnownType) C.knownTypes
  .ok {C with datatypes := ds, functions := fs, knownTypes := ks}

def LContext.addTypeFactory [Inhabited T.IDMeta] [Inhabited T.Metadata] (C: LContext T) (f: @TypeFactory T.IDMeta) : Except Message (LContext T) :=
  f.foldlM (fun C block => C.addMutualBlock block) C

/--
Replace the global substitution in `T.state.subst` with `S`.
-/
def TEnv.updateSubst (Env : TEnv IDMeta) (S : SubstInfo) : TEnv IDMeta :=
  { Env with stateSubstInfo := S }

/-- Push an empty substitution scope. -/
def TEnv.pushEmptySubstScope (Env : TEnv IDMeta) : TEnv IDMeta :=
  let newS := { subst := Env.stateSubstInfo.subst.push (HMap.empty : SubstOne),
                isWF := SubstWF_of_pushEmptyScope _ Env.stateSubstInfo.isWF }
  { Env with stateSubstInfo := newS }

/-- Pop the newest substitution scope. -/
def TEnv.popSubstScope (Env : TEnv IDMeta) : TEnv IDMeta :=
  let newS := { subst := Env.stateSubstInfo.subst.pop,
                isWF := SubstWF_of_popScope _ Env.stateSubstInfo.isWF }
  { Env with stateSubstInfo := newS }

/-! ### Scope operations -/

def TEnv.pushEmptyContext (T : TEnv IDMeta) : TEnv IDMeta :=
  let ctx := T.context
  T.updateContext { ctx with types := ctx.types.push .empty }

def TEnv.popContext (Env : (TEnv IDMeta)) : (TEnv IDMeta) :=
  let ctx := Env.context
  let ctx' := { ctx with types := ctx.types.pop }
  Env.updateContext ctx'

/--
Insert each element in `map` in the newest `T.context`.
-/
def TEnv.addInNewestContext (Env : TEnv T.IDMeta) (map : HMap T.Identifier LTy) : TEnv T.IDMeta :=
  let ctx := Env.context
  let types := ctx.types.addInNewest map
  let ctx' := { ctx with types := types }
  Env.updateContext ctx'

/--
Erase entry for `x` from `T.context`.
-/
def TEnv.eraseFromContext (Env : TEnv T.IDMeta) (x : T.Identifier) : TEnv T.IDMeta :=
  let ctx := Env.context
  let ctx' := { ctx with types := ctx.types.remove x }
  Env.updateContext ctx'

/-! The two functions above read `Env.context` while `Env` still holds it, so the newest
scope's map is shared when `addInNewest`/`remove` update it, and every update copies the
whole scope. -/

def TEnv.addInNewestContextImpl (Env : TEnv T.IDMeta) (map : HMap T.Identifier LTy) :
    TEnv T.IDMeta :=
  let ctx := Env.context
  let Env := Env.updateContext { ctx with types := [] }
  Env.updateContext { ctx with types := ctx.types.addInNewest map }

/-- `addInNewestContextImpl`, which takes the scopes out of `Env` before updating them,
    computes the same environment as `addInNewestContext`. Through `@[csimp]` the compiler
    runs the in-place version, while proofs keep the original definition. Public because
    `@[csimp]` requires it. -/
@[csimp] theorem TEnv.addInNewestContext_eq_impl :
    @TEnv.addInNewestContext = @TEnv.addInNewestContextImpl := by
  funext; simp only [TEnv.addInNewestContext, TEnv.addInNewestContextImpl, TEnv.updateContext]

def TEnv.eraseFromContextImpl (Env : TEnv T.IDMeta) (x : T.Identifier) : TEnv T.IDMeta :=
  let ctx := Env.context
  let Env := Env.updateContext { ctx with types := [] }
  Env.updateContext { ctx with types := ctx.types.remove x }

/-- `eraseFromContextImpl`, which takes the scopes out of `Env` before erasing from them,
    computes the same environment as `eraseFromContext`. Through `@[csimp]` the compiler runs
    the in-place version, while proofs keep the original definition. Public because
    `@[csimp]` requires it. -/
@[csimp] theorem TEnv.eraseFromContext_eq_impl :
    @TEnv.eraseFromContext = @TEnv.eraseFromContextImpl := by
  funext; simp only [TEnv.eraseFromContext, TEnv.eraseFromContextImpl, TEnv.updateContext]

/-- The rejection of an expression by `TEnv.freeVarCheckE`: the free variables the environment
    does not bind, and the error message. -/
structure TEnv.FreeVarError (IDMeta : Type) where
  vars : List (Identifier IDMeta)
  msg : Format

/-- Reject `e` if it has a free variable `Env` does not bind, with those variables; `msg` is the
    error-message prefix, built only on failure. -/
def TEnv.freeVarCheckE [DecidableEq T.IDMeta] (Env : TEnv T.IDMeta) (e : LExprM T)
    (msg : Unit → Format) : Except (TEnv.FreeVarError T.IDMeta) Unit :=
  let efv := (LExpr.freeVars e).map Prod.fst
  let freeVars := efv.filter (fun v => (Env.context.types.find? v).isNone)
  match freeVars with
  | [] => .ok ()
  | _ =>
    .error ⟨freeVars, f!"{msg ()} No free variables are allowed here!\
              {Format.line}\
              Free Variables: {freeVars}"⟩

/-- `TEnv.freeVarCheckE` with only the error message. -/
def TEnv.freeVarCheck [DecidableEq T.IDMeta] (Env : TEnv T.IDMeta) (e : LExprM T)
    (msg : Unit → Format) : Except Format Unit :=
  (Env.freeVarCheckE e msg).mapError (·.msg)

/-- `TEnv.freeVarCheckE` on each of `es` in order, failing on the first rejected one. -/
def TEnv.freeVarChecksE [DecidableEq T.IDMeta] (Env : TEnv T.IDMeta) (es : List (LExprM T)) :
    Except (TEnv.FreeVarError T.IDMeta) Unit :=
  es.forM (fun e => Env.freeVarCheckE e (fun _ => f!"[{e}]"))

/-- `TEnv.freeVarChecksE` with only the error message. -/
def TEnv.freeVarChecks [DecidableEq T.IDMeta] (Env : TEnv T.IDMeta) (es : List (LExprM T)) :
    Except Format Unit :=
  (Env.freeVarChecksE es).mapError (·.msg)

/--
Variable Generator. `genVar avoid Env` produces a variable that is neither a
known variable of the context nor one of the names in `avoid`. The type checker
passes the free variables of a binder's body as `avoid`, so opening the binder
with the generated variable never captures a free variable of the body.
-/
class HasGen (IDMeta : Type) [DecidableEq IDMeta] [Hashable IDMeta] where
  genVar : List (Identifier IDMeta) → TGenEnv IDMeta → Except Format (Identifier IDMeta × TGenEnv IDMeta)
  /-- `genVar` never decreases the type-variable generator counter. -/
  genVar_tyGen_mono : ∀ (avoid : List (Identifier IDMeta)) (Env : TGenEnv IDMeta)
    (xv : Identifier IDMeta) (Env' : TGenEnv IDMeta),
    genVar avoid Env = .ok (xv, Env') → Env'.genState.tyGen ≥ Env.genState.tyGen
  /-- `genVar` preserves the context. -/
  genVar_context : ∀ (avoid : List (Identifier IDMeta)) (Env : TGenEnv IDMeta)
    (xv : Identifier IDMeta) (Env' : TGenEnv IDMeta),
    genVar avoid Env = .ok (xv, Env') → Env'.context = Env.context
  /-- `genVar` produces a variable not in knownVars. -/
  genVar_fresh : ∀ (avoid : List (Identifier IDMeta)) (Env : TGenEnv IDMeta)
    (xv : Identifier IDMeta) (Env' : TGenEnv IDMeta),
    genVar avoid Env = .ok (xv, Env') → xv ∉ TContext.knownVars Env.context
  /-- `genVar` produces a variable not in `avoid`. -/
  genVar_avoid : ∀ (avoid : List (Identifier IDMeta)) (Env : TGenEnv IDMeta)
    (xv : Identifier IDMeta) (Env' : TGenEnv IDMeta),
    genVar avoid Env = .ok (xv, Env') → xv ∉ avoid

/--
Draw names from the expression-variable counter until one is not `taken`,
trying at most `fuel` names. The counter yields a different name at each step,
so one more try than the number of taken names always suffices.
-/
def TState.genExprSymAvoiding (taken : Identifier Unit → Bool) :
    Nat → TState → Option (Identifier Unit × TState)
  | 0, _ => none
  | fuel + 1, state =>
    let (new_var, state) := state.genExprSym
    let xv : Identifier Unit := ⟨new_var, ()⟩
    if taken xv then TState.genExprSymAvoiding taken fuel state
    else some (xv, state)

/-- A name `genExprSymAvoiding` returns is never `taken`. -/
private theorem TState.genExprSymAvoiding_not_taken {taken : Identifier Unit → Bool} :
    ∀ {fuel : Nat} {state state' : TState} {xv : Identifier Unit},
    TState.genExprSymAvoiding taken fuel state = some (xv, state') → taken xv = false
  | 0, _, _, _, h => by simp [TState.genExprSymAvoiding] at h
  | _ + 1, _, _, _, h => by
    simp only [TState.genExprSymAvoiding] at h
    split at h
    · exact TState.genExprSymAvoiding_not_taken h
    · rename_i h_not
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h_xv, _⟩ := h
      subst h_xv
      exact Bool.eq_false_iff.mpr h_not

/-- `genExprSymAvoiding` leaves the type-variable counter unchanged. -/
private theorem TState.genExprSymAvoiding_tyGen {taken : Identifier Unit → Bool} :
    ∀ {fuel : Nat} {state state' : TState} {xv : Identifier Unit},
    TState.genExprSymAvoiding taken fuel state = some (xv, state') → state'.tyGen = state.tyGen
  | 0, _, _, _, h => by simp [TState.genExprSymAvoiding] at h
  | _ + 1, _, _, _, h => by
    simp only [TState.genExprSymAvoiding] at h
    split at h
    · rw [TState.genExprSymAvoiding_tyGen h]
      simp [TState.genExprSym, TState.incExprGen]
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, h_state⟩ := h
      subst h_state
      simp [TState.genExprSym, TState.incExprGen]

/-- A name drawn by one of two `genExprSymAvoiding` attempts is never `taken`,
    and the draw leaves the type-variable counter unchanged. -/
private theorem TState.genExprSymAvoiding_orElse {taken : Identifier Unit → Bool}
    {state state' : TState} {xv : Identifier Unit} {fuel₁ : Nat} {fuel₂ : Unit → Nat}
    (h : (state.genExprSymAvoiding taken fuel₁).orElse
          (fun u => state.genExprSymAvoiding taken (fuel₂ u)) = some (xv, state')) :
    taken xv = false ∧ state'.tyGen = state.tyGen := by
  cases h1 : state.genExprSymAvoiding taken fuel₁ with
  | some r =>
    rw [h1] at h; simp only [Option.orElse, Option.some.injEq] at h; subst h
    exact ⟨TState.genExprSymAvoiding_not_taken h1, TState.genExprSymAvoiding_tyGen h1⟩
  | none =>
    rw [h1] at h; simp only [Option.orElse] at h
    exact ⟨TState.genExprSymAvoiding_not_taken h, TState.genExprSymAvoiding_tyGen h⟩

/--
Generate a fresh variable (`LExpr.read`). This is needed to open the body of an
`LExpr.abs` expression -- i.e., turn the bound variable into a fresh free
variable using `LExpr.varOpen` -- during type inference.

This function is the canonical way of obtaining fresh variables during type
checking. Its names start with `TState.exprPrefix` (`$__var`), which a program
may also use, and it skips every name that is a known variable of the context
or is in `avoid`.
-/
def TEnv.genExprVar (avoid : List (Identifier Unit)) (Env : TGenEnv Unit) :
    Except Format (Identifier Unit × TGenEnv Unit) :=
  let taken := fun xv => xv ∈ avoid || (Env.context.types.find? xv).isSome
  -- A first attempt bounded by `avoid` alone succeeds unless the context binds
  -- generated names, so the context's variables are counted only when it fails.
  let first := Env.genState.genExprSymAvoiding taken (avoid.length + 1)
  let drawn := first.orElse fun _ =>
    Env.genState.genExprSymAvoiding taken
      (avoid.length + (TContext.knownVars Env.context).length + 1)
  match drawn with
  | none =>
    .error f!"[TEnv.genExprVar] No generated variable avoids {avoid}!\n\
              Context: {format Env.context}"
  | some (new_var, state) => .ok (new_var, { Env with genState := state })

instance : HasGen Unit where
  genVar := TEnv.genExprVar
  genVar_tyGen_mono := by
    intro avoid Env xv Env' h
    simp only [TEnv.genExprVar] at h
    split at h
    · simp at h
    · rename_i h_sym
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, h_env⟩ := h
      rw [← h_env]
      exact Nat.le_of_eq (TState.genExprSymAvoiding_orElse h_sym).2.symm
  genVar_context := by
    intro avoid Env xv Env' h
    simp only [TEnv.genExprVar] at h
    split at h
    · simp at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h_env⟩ := h; rw [← h_env]
  genVar_fresh := by
    intro avoid Env xv Env' h
    simp only [TEnv.genExprVar] at h
    split at h
    · simp at h
    · rename_i h_sym
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨h_xv, _⟩ := h
      subst h_xv
      have h_none := (TState.genExprSymAvoiding_orElse h_sym).1
      simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h_none
      exact Strata.Util.HMaps.find?_of_not_mem_values _ h_none.2
  genVar_avoid := by
    intro avoid Env xv Env' h
    simp only [TEnv.genExprVar] at h
    split at h
    · simp at h
    · rename_i h_sym
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨h_xv, _⟩ := h
      subst h_xv
      have h_none := (TState.genExprSymAvoiding_orElse h_sym).1
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h_none
      exact h_none.1

/-- `liftGenEnv` preserves the context. -/
theorem liftGenEnv_context [HasGen IDMeta] [ToFormat IDMeta] {avoid : List (Identifier IDMeta)}
    (Env : TEnv IDMeta) (xv : Identifier IDMeta) (Env' : TEnv IDMeta)
    (h : liftGenEnv (HasGen.genVar avoid) Env = .ok (xv, Env')) :
    Env'.context = Env.context := by
  simp only [liftGenEnv] at h
  generalize h_gen : HasGen.genVar avoid Env.genEnv = res at h
  match res with
  | .error _ => simp at h
  | .ok (xv_inner, Env_g) =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h2⟩ := h; rw [← h2]; simp only [TEnv.context]
    exact HasGen.genVar_context avoid Env.genEnv xv_inner Env_g h_gen

/-- `liftGenEnv HasGen.genVar` produces a fresh variable. -/
theorem liftGenEnv_genVar_fresh [HasGen IDMeta] [ToFormat IDMeta] {avoid : List (Identifier IDMeta)}
    (Env : TEnv IDMeta) (xv : Identifier IDMeta) (Env' : TEnv IDMeta)
    (h : liftGenEnv (HasGen.genVar avoid) Env = .ok (xv, Env')) :
    xv ∉ TContext.knownVars Env.context := by
  simp only [liftGenEnv] at h
  generalize h_gen : HasGen.genVar avoid Env.genEnv = res at h
  match res with
  | .error _ => simp at h
  | .ok (xv_inner, Env_g) =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨h_xv, _⟩ := h; rw [← h_xv]
    exact HasGen.genVar_fresh avoid Env.genEnv xv_inner Env_g h_gen

/-- `liftGenEnv HasGen.genVar` produces a variable outside `avoid`. -/
theorem liftGenEnv_genVar_avoid [HasGen IDMeta] [ToFormat IDMeta] {avoid : List (Identifier IDMeta)}
    (Env : TEnv IDMeta) (xv : Identifier IDMeta) (Env' : TEnv IDMeta)
    (h : liftGenEnv (HasGen.genVar avoid) Env = .ok (xv, Env')) :
    xv ∉ avoid := by
  simp only [liftGenEnv] at h
  generalize h_gen : HasGen.genVar avoid Env.genEnv = res at h
  match res with
  | .error _ => simp at h
  | .ok (xv_inner, Env_g) =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨h_xv, _⟩ := h; rw [← h_xv]
    exact HasGen.genVar_avoid avoid Env.genEnv xv_inner Env_g h_gen

/--
Generate a fresh type variable (`ftvar`).

This function is the canonical way of obtaining fresh type variables. This --
along with the restriction that all `ftvar`s in an annotation are implicitly
universally quantified -- ensures that we always get a fresh type variable when
we use `TEnv.genTyVar`.
-/
def TGenEnv.genTyVar [ToFormat IDMeta] (Env : TGenEnv IDMeta) : Except Format (TyIdentifier × (TGenEnv IDMeta)) :=
  let (new_var, state) := Env.genState.genTySym
  let Env := { Env with genState := state }
  if Env.context.hasKnownTypeVar new_var then
    .error f!"[TEnv.genTyVar] Generated type variable {new_var} is not fresh!\n\
              Context: {format Env.context}"
  else
    .ok (new_var, Env)

def TEnv.genTyVar [ToFormat IDMeta] (T : TEnv IDMeta) : Except Format (TyIdentifier × (TEnv IDMeta)) :=
  match TGenEnv.genTyVar T.genEnv with
  | .error e => .error e
  | .ok (a, genEnv') => .ok (a, { T with genEnv := genEnv' })

/--
Generate `n` fresh type variables (`ftvar`s).
-/
def TGenEnv.genTyVars [ToFormat IDMeta] (n : Nat) (Env : TGenEnv IDMeta) : Except Format (List TyIdentifier × (TGenEnv IDMeta)) :=
  match n with
  | 0 => .ok ([], Env)
  | n' + 1 => do
    let (ty, Env) ← TGenEnv.genTyVar Env
    let (rest_ty, Env) ← TGenEnv.genTyVars n' Env
    .ok (ty :: rest_ty, Env)

/--
Consistently instantiate type variables `ids` in `mtys`.
-/
def LMonoTys.instantiate [ToFormat IDMeta] (ids : List TyIdentifier) (mtys : LMonoTys) (T : TGenEnv IDMeta) :
  Except Format (LMonoTys × (TGenEnv IDMeta)) := do
  let (freshtvs, T) ← TGenEnv.genTyVars ids.length T
  let S := List.zip ids (List.map (fun tv => (LMonoTy.ftvar tv)) freshtvs)
  .ok (LMonoTys.subst (Strata.Util.HMaps.ofScopes [S]) mtys, T)

def LMonoTys.instantiateEnv [ToFormat IDMeta] (ids : List TyIdentifier) (mtys : LMonoTys) (T : (TEnv IDMeta)) :
  Except Format (LMonoTys × (TEnv IDMeta)) :=
  match LMonoTys.instantiate ids mtys T.genEnv with
  | .error e => .error e
  | .ok (a, genEnv') => .ok (a, { T with genEnv := genEnv' })

theorem LMonoTys.instantiate_length [ToFormat IDMeta]
    (ids : List TyIdentifier) (mty : LMonoTys) (Env : TGenEnv IDMeta)
    (mtys' : LMonoTys) (Env' : TGenEnv IDMeta)
    (h : LMonoTys.instantiate ids mty Env = .ok (mtys', Env')) :
    mtys'.length = mty.length := by
  simp only [instantiate, bind, Except.bind] at h
  split at h
  · simp at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, _⟩ := h
    rw [← h1, LMonoTys.subst_eq_map]
    exact List.length_map _

theorem LMonoTys.instantiateEnv_length [ToFormat IDMeta]
    (ids : List TyIdentifier) (mty : LMonoTys) (Env : TEnv IDMeta)
    (mtys' : LMonoTys) (Env' : TEnv IDMeta)
    (h : LMonoTys.instantiateEnv ids mty Env = .ok (mtys', Env')) :
    mtys'.length = mty.length := by
  unfold instantiateEnv at h
  generalize h_inst : instantiate ids mty Env.genEnv = result at h
  match result, h_inst with
  | .error _, _ => simp at h
  | .ok (a, gE), h_inst =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨h1, _⟩ := h
    rw [← h1]
    exact LMonoTys.instantiate_length ids mty Env.genEnv a gE h_inst

/--
Instantiate the scheme `ty` by filling in fresh type variables for all
the variables bound by the universal quantifier.

Note: we do not check whether `ty` is a type alias here. See
`LTy.instantiateWithCheck`, which incorporates this check (using
`LTy.resolveAliases`) as well as verifies whether the type is a previously registered
one.
-/
def LTy.instantiate [ToFormat IDMeta] (ty : LTy) (Env : TGenEnv IDMeta) : Except Format (LMonoTy × (TGenEnv IDMeta)) :=
  match ty with
  | .forAll [] mty' => .ok (mty', Env)
  | .forAll xs lty' => do
    let (freshtvs, Env) ← TGenEnv.genTyVars xs.length Env
    let S := List.zip xs (List.map (fun tv => (.ftvar tv)) freshtvs)
    .ok (LMonoTy.subst (Strata.Util.HMaps.ofScopes [S]) lty', Env)

/-- `LTy.subst S ty` can be instantiated with the same `genEnv` as `ty`,
    producing the same `genEnv'` (same fresh variables are generated).
    The resulting mono type differs only in the substituted body. -/
theorem LTy_subst_instantiate [ToFormat IDMeta]
    (S : Subst) (ty : LTy)
    (genEnv : TGenEnv IDMeta) (mty : LMonoTy) (genEnv' : TGenEnv IDMeta)
    (h : LTy.instantiate ty genEnv = .ok (mty, genEnv')) :
    ∃ mty', LTy.instantiate (LTy.subst S ty) genEnv = .ok (mty', genEnv') := by
  cases ty with
  | forAll xs body =>
    cases xs with
    | nil =>
      simp only [LTy.instantiate, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨h_eq, h_env⟩ := h; subst h_eq; subst h_env
      exact ⟨LMonoTy.subst S body, by simp [LTy.subst, LTy.subst.go, LTy.instantiate]⟩
    | cons x rest =>
      simp only [LTy.instantiate, Bind.bind, Except.bind] at h
      split at h; · simp at h
      rename_i v1 h_gen; obtain ⟨freshtvs, genEnv1⟩ := v1; simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨h_mty, h_env⟩ := h; subst h_mty; subst h_env
      refine ⟨LMonoTy.subst (Strata.Util.HMaps.ofScopes [List.zip (x :: rest) (List.map LMonoTy.ftvar freshtvs)])
        (LMonoTy.subst (LTy.subst.go (x :: rest) S) body), ?_⟩
      simp only [LTy.subst, LTy.instantiate, Bind.bind, Except.bind]
      rw [h_gen]

/--
Return the instantiated definition of `.tcons name args` if it is a registered
type alias.

This function does not descend into the subtrees of types in `args`, nor does it
check whether the de-aliased types are registered/known.
-/
def LMonoTy.tconsAlias [ToFormat IDMeta] (name : String) (args : LMonoTys)
    (Env : TEnv IDMeta) : Except Format (LMonoTy × TEnv IDMeta) := do
  let inputMty := .tcons name args
  -- Look for a matching alias with same name and arity.
  let matchingAlias := Env.context.aliases.find?
                        (fun a => a.name == name && a.typeArgs.length == args.length)
  match matchingAlias with
  | none => return (inputMty, Env)
  | some alias =>
    -- Create instantiation pair: [alias pattern, alias definition].
    -- The alias pattern and definition share the same type variables here.
    let aliasPattern := .tcons name (alias.typeArgs.map .ftvar)
    let typesToInstantiate := [aliasPattern, alias.type]
    -- Instantiate both types with fresh variables.
    match LMonoTys.instantiateEnv alias.typeArgs typesToInstantiate Env with
    | .error e => .error e
    | .ok (instantiatedTypes, updatedEnv) =>
    -- Extract the instantiated pattern and definition using getD to avoid
    -- dependent indexing in proofs. The default is never used since
    -- instantiateEnv preserves length (output has 2 elements).
    let instantiatedPattern := instantiatedTypes.getD 0 inputMty
    let instantiatedDefinition := instantiatedTypes.getD 1 inputMty
    -- Unify the input type with the instantiated alias pattern.
    match Constraints.unify [(inputMty, instantiatedPattern)] updatedEnv.stateSubstInfo with
    | .error e =>
      -- We don't expect this unification to fail; after all,
      -- `instantiatedPattern` is more general than `.tcons name args`.
      .error f!"🚨 Implementation error: \
                 Unification failed in LMonoTy.tconsAlias: {e}"
    | .ok substInfo =>
      -- Apply the substitution to get the final definition.
      let finalDefinition := instantiatedDefinition.subst substInfo.subst
      return (finalDefinition, updatedEnv.updateSubst substInfo)

/-- Simplified alias expansion: directly applies `TypeAlias.expand` without
    going through fresh variable instantiation and unification. Justified by
    `tconsAlias_eq_simple` which proves the two produce the same result under
    the final substitution for well-formed aliases. -/
def LMonoTy.tconsAliasSimple (name : String) (args : LMonoTys)
    (aliases : List TypeAlias) : LMonoTy :=
  let matchingAlias := aliases.find?
    (fun a => a.name == name && a.typeArgs.length == args.length)
  match matchingAlias with
  | none => .tcons name args
  | some alias => alias.expand args

/--
Return the instantiated definition of `mty` if it is a registered
type alias.

This function does not descend into any subtrees of types in `args`, nor does it
check whether the de-aliased types are registered/known.
-/
def LMonoTy.aliasDef? [ToFormat IDMeta] (mty : LMonoTy) (Env : TEnv IDMeta)
    : Except Format (LMonoTy × TEnv IDMeta) := do
  match mty with
  | .tcons name args => return (LMonoTy.tconsAliasSimple name args Env.context.aliases, Env)
  | .bitvec _ | .ftvar _ => return (mty, Env)

mutual
/--
De-alias `mty`, including at the subtrees.
-/
def LMonoTy.resolveAliases [ToFormat IDMeta] (mty : LMonoTy) (Env : TEnv IDMeta) :
    Except Format (LMonoTy × TEnv IDMeta) := do
  match mty with
  | .ftvar _ =>
    -- Free variables cannot be type aliases (would unify with every type).
    return (mty, Env)
  | .bitvec _ =>
    -- Bitvectors cannot be type aliases.
    return (mty, Env)
  | .tcons name args =>
    let (args', Env) ← LMonoTys.resolveAliases args Env
    let mty' := LMonoTy.tconsAliasSimple name args' Env.context.aliases
    return (mty', Env)

/--
De-alias `mtys`, including at the subtrees.
-/
def LMonoTys.resolveAliases [ToFormat IDMeta] (mtys : LMonoTys)
    (Env : (TEnv IDMeta)) : Except Format (LMonoTys × (TEnv IDMeta)) := do
  match mtys with
  | [] => return ([], Env)
  | mty :: mrest =>
    let (mty', Env) ← LMonoTy.resolveAliases mty Env
    let (mrest', Env) ← LMonoTys.resolveAliases mrest Env
    return (mty' :: mrest', Env)
end

/--
Resolve type aliases in a list of constructors.
-/
def LConstrs.resolveAliases [ToFormat IDMeta]
    (constrs : List (LConstr IDMeta)) (Env : TEnv IDMeta) :
    Except Format (List (LConstr IDMeta) × TEnv IDMeta) := do
  constrs.foldrM (fun c (acc, Env) => do
    let (args', Env) ← go c.args Env
    return ({ c with args := args' } :: acc, Env)) ([], Env)
  where go args Env := do
    let names := args.map (·.fst)
    let tys := args.map (·.snd)
    let (tys', Env) ← LMonoTys.resolveAliases tys Env
    let args' := names.zip tys'
    return (args', Env)

theorem LConstrs.resolveAliases_length [ToFormat IDMeta]
    (constrs : List (LConstr IDMeta)) (Env : TEnv IDMeta)
    (result : List (LConstr IDMeta) × TEnv IDMeta)
    (h : LConstrs.resolveAliases constrs Env = .ok result) :
    result.fst.length = constrs.length := by
  simp only [LConstrs.resolveAliases] at h
  induction constrs generalizing result with
  | nil => simp_all [List.foldrM, pure, Except.pure]; grind
  | cons hd tl ih =>
    simp [List.foldrM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at h ih
    split at h
    case h_1 => simp_all
    case h_2 x v heq =>
      have ih' := @ih v.fst v.snd heq
      grind

/--
Resolve type aliases in constructor argument types within a mutual datatype block.
-/
def MutualDatatype.resolveAliases [ToFormat IDMeta] (block : MutualDatatype IDMeta) (Env : TEnv IDMeta) :
    Except Format (MutualDatatype IDMeta × TEnv IDMeta) := do
  block.foldrM (fun d (acc, Env) =>
    match h: LConstrs.resolveAliases d.constrs Env with
    | .error e => .error e
    | .ok (constrs', Env) =>
      have h : constrs'.length != 0 := by
        rename_i E
        have Hlen := LConstrs.resolveAliases_length d.constrs E
        rw[h] at Hlen
        cases d; grind
      return ({ d with constrs := constrs', constrs_ne := h } :: acc, Env)) ([], Env)

/--
Instantiate and de-alias `ty`, including at the subtrees.
-/
def LTy.resolveAliases [ToFormat IDMeta] (ty : LTy) (Env : TEnv IDMeta) :
    Except Format (LMonoTy × TEnv IDMeta) := do
  let (mty, genEnv') ← ty.instantiate Env.genEnv
  let Env := { Env with genEnv := genEnv' }
  LMonoTy.resolveAliases mty Env

/-- The alias resolution of `mty` against the aliases of `Γ`. -/
def TContext.resolveTy {IDMeta : Type} [DecidableEq IDMeta] [Hashable IDMeta]
    [ToFormat IDMeta] (Γ : TContext IDMeta) (mty : LMonoTy) : LMonoTy :=
  match LMonoTy.resolveAliases mty
      ({ genEnv := { context := Γ, genState := TState.init } } : TEnv IDMeta) with
  | .ok (r, _) => r
  | .error _ => mty

/-- A type scheme with its body alias-resolved against the aliases of `Γ`. -/
def TContext.resolveScheme {IDMeta : Type} [DecidableEq IDMeta] [Hashable IDMeta]
    [ToFormat IDMeta] (Γ : TContext IDMeta) : LTy → LTy :=
  mapLTyTys Γ.resolveTy

/-- `Γ` with every type scheme alias-resolved. -/
def TContext.resolveTypes {IDMeta : Type} [DecidableEq IDMeta] [Hashable IDMeta]
    [ToFormat IDMeta] (Γ : TContext IDMeta) : TContext IDMeta :=
  { Γ with types := Γ.types.mapValues Γ.resolveScheme }

/-- `Γ` with every type scheme alias-resolved and no aliases. -/
@[expose] def TContext.dealias {IDMeta : Type} [DecidableEq IDMeta] [Hashable IDMeta]
    [ToFormat IDMeta] (Γ : TContext IDMeta) : TContext IDMeta :=
  { Γ.resolveTypes with aliases := [] }

/-- `sig` with every type alias-resolved against `Γ`. -/
def TContext.resolveSig {IDMeta : Type} [DecidableEq IDMeta] [Hashable IDMeta]
    [ToFormat IDMeta] {α : Type} (Γ : TContext IDMeta) (sig : ListMap α LMonoTy) :
    ListMap α LMonoTy :=
  sig.keys.zip (sig.values.map Γ.resolveTy)

/-- `f` with its input and output types alias-resolved against `Γ`. -/
def LFuncG.resolveSig {T : LExprParams} [DecidableEq T.IDMeta] [Hashable T.IDMeta]
    [ToFormat T.IDMeta] (Γ : TContext T.IDMeta) (f : LFunc T) : LFunc T :=
  { f with inputs := Γ.resolveSig f.inputs, output := Γ.resolveTy f.output }

/-- `C` with every function signature alias-resolved against `aliases`. -/
def LContext.resolveTable {T : LExprParams} [DecidableEq T.IDMeta] [Hashable T.IDMeta]
    [ToFormat T.IDMeta] (aliases : List TypeAlias) (C : LContext T) : LContext T :=
  let Γ : TContext T.IDMeta := { aliases := aliases }
  { C with functions := C.functions.map (LFuncG.resolveSig Γ) (fun _ => rfl) }

/-- A policy deciding which free type-variable names are permitted in a type position. -/
public abbrev TyVarAdmissibility : Type := TyIdentifier → Bool

/-- The policy that permits every free type variable. -/
public def TyVarAdmissibility.all : TyVarAdmissibility := fun _ => true

/-- The policy for user-written types: it rejects names in the generator
    (`$__ty*`) and rigid (`skolemPrefix`) namespaces. -/
public def TyVarAdmissibility.notGeneratedOrRigid : TyVarAdmissibility :=
  fun v => !(genTyPrefix.toList.isPrefixOf v.toList) &&
    !(skolemPrefix.toList.isPrefixOf v.toList)

/-- The single-scope substitution sending each free type variable of `m` to `g` of it. -/
def restrictTo (g : TyIdentifier → LMonoTy) (m : LMonoTy) : SubstOne :=
  LExpr.buildSubstFromFunction (LMonoTy.freeVars m) g

/-- `readTyVar Δ v` is `Δ`'s binding of `v` when `v` is user-writable and bound, otherwise `v`
    itself. -/
def readTyVar (Δ : TyIdentifier → Option LMonoTy) (v : TyIdentifier) :
    LMonoTy :=
  if TyVarAdmissibility.notGeneratedOrRigid v then (Δ v).getD (.ftvar v) else .ftvar v

mutual
/--
Is `ty` an instance of a known type in `ks`? We expect `ty` to be
de-aliased.
-/
def LMonoTy.knownInstance (ty : LMonoTy) (ks : KnownTypes) : Bool :=
  match ty with
  | .ftvar _ | .bitvec _ => true
  | .tcons name args =>
    (ks.contains { name := name, metadata := args.length }) &&
    LMonoTys.knownInstances args ks

/--
Are `tys` instances of some known type in `ks`? We expect all types in
`tys` to be de-aliased.
-/
def LMonoTys.knownInstances (tys : LMonoTys) (ks : KnownTypes) : Bool :=
  match tys with
  | [] => true
  | ty :: trest =>
    if LMonoTy.knownInstance ty ks then LMonoTys.knownInstances trest ks else false
end

def isInstanceOfKnownType {T : LExprParams} (ty : LMonoTy) (C : LContext T) : Bool :=
  LMonoTy.knownInstance ty C.knownTypes

mutual
/-- Describes an application in `ty` of an alias or registered type to the wrong number of
    arguments, if there is one. -/
def LMonoTy.arityMismatch? (ty : LMonoTy) (aliases : List TypeAlias) (ks : KnownTypes) :
    Option Format :=
  match ty with
  | .ftvar _ | .bitvec _ => none
  | .tcons name args =>
    match aliases.find? (·.name == name), ks.get? name with
    | some alias, _ =>
      if alias.typeArgs.length != args.length then
        some (arityMismatchMsg "Type alias" name alias.typeArgs.length args.length)
      else LMonoTys.arityMismatch? args aliases ks
    | none, some arity =>
      if arity != args.length then
        some (arityMismatchMsg "Type constructor" name arity args.length)
      else LMonoTys.arityMismatch? args aliases ks
    | none, none => LMonoTys.arityMismatch? args aliases ks

/-- The first arity mismatch among `tys`. -/
def LMonoTys.arityMismatch? (tys : LMonoTys) (aliases : List TypeAlias) (ks : KnownTypes) :
    Option Format :=
  match tys with
  | [] => none
  | ty :: rest =>
    (LMonoTy.arityMismatch? ty aliases ks).or (LMonoTys.arityMismatch? rest aliases ks)
end

/-- The error for a written type `shown`, with monotype `ty`, that is not an instance of a
    registered type; it reports any arity mismatch. -/
def unregisteredTypeError (shown : Format) (ty : LMonoTy) (aliases : List TypeAlias)
    (ks : KnownTypes) : Format :=
  match LMonoTy.arityMismatch? ty aliases ks with
  | some reason => f!"Type {shown} is not an instance of a previously registered type: {reason}"
  | none => f!"Type {shown} is not an instance of a previously registered type!\n\
                 Known Types: {ks}"

/--
Well-kindedness of `ty` under an arity assignment: every type-constructor
reference in `ty` is applied at the arity `arity` assigns to it.
-/
def LMonoTy.WellKinded (arity : String → Option Nat) (ty : LMonoTy) : Prop :=
  ∀ ref n, (ref, n) ∈ getTypeConsArities ty → arity ref = some n

/-- `LMonoTy.WellKinded` against the arities registered in `C`'s known types. -/
def LContext.WellKindedTy (C : LContext T) (ty : LMonoTy) : Prop :=
  LMonoTy.WellKinded (fun n => C.knownTypes[n]?) ty

/-- Every type registration in `ks` occurs with the same arity in `ks'`. -/
@[expose] def KnownTypesExtends (ks ks' : KnownTypes) : Prop :=
  ∀ (n : String) (a : Nat), ks[n]? = some a → ks'[n]? = some a

/-- Every monotype in a substitution's range uses only constructors registered
    in `ks`, at their recorded arities. -/
@[expose] def Subst.RangeKnown (S : Subst) (ks : KnownTypes) : Prop :=
  ∀ mty ∈ HMaps.values S, LMonoTy.knownInstance mty ks = true

/-- Both sides of `c` use only type constructors that `ks` registers, each at
    its recorded arity. -/
@[expose] def Constraint.Known (c : Constraint) (ks : KnownTypes) : Prop :=
  LMonoTy.knownInstance c.1 ks = true ∧ LMonoTy.knownInstance c.2 ks = true

/-- A constraint list is registered when each of its constraints is. -/
@[expose] def Constraints.Known (cs : Constraints) (ks : KnownTypes) : Prop :=
  ∀ c ∈ cs, Constraint.Known c ks

/-- `ks` registers `arrow` at arity 2, and every input and output type of every
    function of `F` is an instance of the types `ks` registers. -/
@[expose] def FactorySigsKnown {T : LExprParams} (ks : KnownTypes)
    (F : Factory T) : Prop :=
  ks["arrow"]? = some 2 ∧
    ∀ f ∈ F.toArray, ∀ ty ∈ f.output :: f.inputs.values,
      LMonoTy.knownInstance ty ks = true

/-- Every datatype of `C` is registered in `C.knownTypes` at its
    number of type parameters. -/
@[expose] def LContext.DatatypesKnown {T : LExprParams}
    (C : LContext T) : Prop :=
  ∀ d ∈ C.datatypes.allDatatypes,
    C.knownTypes[d.name]? = some d.typeArgs.length

/-- Check whether a type variable name looks like a generated name (`tyPrefix ++ toString n`)
    with `n ≥ tyGen`. Returns `true` if the name is a "future" generated name that should
    not appear in a type at this point.

    Uses `List.isPrefixOf` on `Char` lists instead of `String.startsWith` so that
    the prefix-detection and suffix-parsing properties are provable with standard
    `List` lemmas (see `LExprTypeSpec.lean`). -/
def TState.isFutureGenVar (state : TState) (v : TyIdentifier) : Bool :=
  let pfx := TState.tyPrefix.toList
  if pfx.isPrefixOf v.toList then
    match listCharToNat? (v.toList.drop pfx.length) with
    | some n => n >= state.tyGen
    | none => false
  else false

/-- Check that no free variable in `mty` is a future generated name. -/
def LMonoTy.checkNoFutureGenVars (mty : LMonoTy) (state : TState) : Bool :=
  mty.freeVars.all (fun v => !state.isFutureGenVar v)

/--
Instantiate `mty` by replacing all free type variables with fresh ones, and then
perform resolution of type aliases and subsequent checks for registered types.
-/
def LMonoTy.instantiateWithCheck (mty : LMonoTy) (C: LContext T) (Env : TEnv T.IDMeta) :
    Except Format (LMonoTy × (TEnv T.IDMeta)) := do
  let ftvs := mty.freeVars
  match h_inst : LMonoTys.instantiateEnv ftvs [mty] Env with
  | .error e => .error e
  | .ok (instTypes, Env) =>
  have : 0 < instTypes.length := by
    have := LMonoTys.instantiateEnv_length _ _ _ _ _ h_inst; simp at this; omega
  let mtyi := instTypes[0]'(by omega)
  let (mtyi, Env) ← mtyi.resolveAliases Env
  if !LMonoTy.checkNoFutureGenVars mtyi Env.genEnv.genState then
    .error f!"Type {mtyi} contains a type variable that collides with the \
              generator namespace ({TState.tyPrefix}*). This is not allowed."
  else if isInstanceOfKnownType mtyi C
  then return (mtyi, Env)
  else .error (unregisteredTypeError (format mty) mty Env.context.aliases C.knownTypes)

omit [ToFormat T.Metadata] in
/-- Decompose `LMonoTy.instantiateWithCheck` into its two main steps:
    `instantiateEnv` (which renames free vars to fresh generated names)
    followed by `resolveAliases` (which expands type aliases). -/
theorem LMonoTy.instantiateWithCheck_decompose
    (mty : LMonoTy) (C : LContext T) (Env : TEnv T.IDMeta)
    (result : LMonoTy) (Env' : TEnv T.IDMeta)
    (h : LMonoTy.instantiateWithCheck mty C Env = .ok (result, Env')) :
    ∃ (mty_ie : LMonoTy) (Env_ie Env_ra : TEnv T.IDMeta),
      LMonoTys.instantiateEnv (mty.freeVars) [mty] Env = .ok ([mty_ie], Env_ie) ∧
      LMonoTy.resolveAliases mty_ie Env_ie = .ok (result, Env_ra) := by
  -- Use dsimp to avoid simp's structure decomposition
  dsimp only [LMonoTy.instantiateWithCheck, bind, Except.instMonad, Except.bind] at h
  -- First split: on the instantiateEnv result
  split at h
  · simp at h  -- instantiateEnv error
  · -- instantiateEnv succeeded
    rename_i instTypes Env_ie h_ie
    have h_len : instTypes.length = 1 := by
      have := LMonoTys.instantiateEnv_length _ _ _ _ _ h_ie; simp only [List.length_cons, List.length_nil, Nat.zero_add] at this ; exact this
    obtain ⟨mty_ie, rfl⟩ : ∃ m, instTypes = [m] := by
      match instTypes, h_len with | [x], _ => exact ⟨x, rfl⟩
    -- Second split: on the resolveAliases result
    split at h
    · simp at h  -- resolveAliases error
    · rename_i mty_ra Env_ra h_ra
      -- Third split: checkNoFutureGenVars
      split at h
      · simp at h
      · -- Fourth split: isInstanceOfKnownType
        split at h
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨h1, _⟩ := h
          subst h1
          exact ⟨mty_ie, _, _, h_ie, h_ra⟩
        · simp at h

/--
Instantiate `ty`, with resolution of type aliases to type definitions and checks
for registered types.
-/
def LTy.instantiateWithCheck [ToFormat T.IDMeta] (ty : LTy) (C: LContext T) (Env : TEnv T.IDMeta) :
    Except Format (LMonoTy × TEnv T.IDMeta) := do
  let (mty, Env) ← ty.resolveAliases Env
  if !LMonoTy.checkNoFutureGenVars mty Env.genEnv.genState then
    .error f!"Type {mty} contains a type variable that collides with the \
              generator namespace ({TState.tyPrefix}*). This is not allowed."
  else if isInstanceOfKnownType mty C
  then return (mty, Env)
  else .error (unregisteredTypeError (format ty) ty.toMonoTypeUnsafe Env.context.aliases
    C.knownTypes)

/--
Instantiate the scheme `ty` and apply the global substitution `Env.state.subst` to
it.
-/
def LTy.instantiateAndSubst (ty : LTy) (C: LContext T) (Env : TEnv T.IDMeta)
    : Except Format (LMonoTy × TEnv T.IDMeta) := do
  let (mty, Env) ← LTy.instantiateWithCheck ty C Env
  let mty := LMonoTy.subst Env.stateSubstInfo.subst mty
  return (mty, Env)

/--
Get the monotype of variable corresponding to identifier `x` by instantiating
the type and then applying the global substitution.
-/
def Identifier.instantiateAndSubst (x : T.Identifier) (C: LContext T) (Env : TEnv T.IDMeta) :
  Except Format (Option (LMonoTy × TEnv T.IDMeta)) := do
  match Env.context.types.find? x with
  | some ty => LTy.instantiateAndSubst ty C Env
  | none => return none

/-- Instantiate-and-subst a list of identifiers, failing softly (returning
    `none`) if any is unknown. -/
def Identifier.instantiateAndSubsts (xs : List T.Identifier) (C : LContext T) (Env : TEnv T.IDMeta) :
    Except Format (Option (List LMonoTy × (TEnv T.IDMeta))) := do
  match xs with
  | [] => return some ([], Env)
  | x :: xrest =>
    let ans ← Identifier.instantiateAndSubst x C Env
    match ans with
    | none => return none
    | some (xty, Env) =>
      let ans ← Identifier.instantiateAndSubsts xrest C Env
      match ans with
      | none => return none
      | some (xtys, Env) => return ((xty :: xtys), Env)

/--
Instantiate the scheme `∀tyArgs. s` by _consistently_ filling in fresh type
variables for all the variables bound by the universal quantifier.

E.g., the instantiation of `∀a. (x : a) (y : int) (z : a)` must be something
like `(x : _ty0) (y : int) (z : _ty0)`, and not `(x : _ty0) (y : int) (z : _ty1)`.
-/
def LMonoTySignature.instantiate (C: LContext T)  (Env : TEnv T.IDMeta) (tyArgs : List TyIdentifier) (sig : @LMonoTySignature T.IDMeta) :
  Except Format ((@LMonoTySignature T.IDMeta) × TEnv T.IDMeta) := do
  let (mtys, Env) ← LMonoTys.instantiateEnv tyArgs sig.values Env
  let tys := mtys.map (fun mty => (LTy.forAll [] mty))
  let (newtys, Env) ← go Env tys
  .ok ((sig.keys.zip newtys), Env)
  where go (Env : TEnv T.IDMeta) (tys : LTys) : Except Format (LMonoTys × TEnv T.IDMeta) :=
    match tys with
    | [] => .ok ([], Env)
    | t :: trest => do
      let (mt, Env) ← LTy.instantiateWithCheck t C Env
      let (mtrest, Env) ← go Env trest
      .ok (mt :: mtrest, Env)

/--
Trivial conversion of a `MonoTySignature` to a `TySignature`, with an empty list
of universally quantified type variables.
-/
def LMonoTySignature.toTrivialLTy (s : @LMonoTySignature IDMeta) : @LTySignature IDMeta :=
  s.map (fun (x, ty) => (x, .forAll [] ty))


---------------------------------------------------------------------

/-! ### Context preservation and freshness lemmas -/

/--
`genTyVar` preserves the context.
-/
theorem TGenEnv.genTyVar_context {IDMeta : Type} [DecidableEq IDMeta] [Hashable IDMeta] [ToFormat IDMeta]
    (Env : TGenEnv IDMeta) (tv : TyIdentifier) (Env' : TGenEnv IDMeta)
    (h : TGenEnv.genTyVar Env = .ok (tv, Env')) :
    Env'.context = Env.context := by
  simp only [genTyVar] at h
  split at h
  · simp at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h2⟩ := h; rw [← h2]

/-- `genTyVars` preserves the context. -/
theorem TGenEnv.genTyVars_context {IDMeta : Type} [DecidableEq IDMeta] [Hashable IDMeta] [ToFormat IDMeta]
    (n : Nat) (Env : TGenEnv IDMeta)
    (tvs : List TyIdentifier) (Env' : TGenEnv IDMeta)
    (h : TGenEnv.genTyVars n Env = .ok (tvs, Env')) :
    Env'.context = Env.context := by
  induction n generalizing Env tvs Env' with
  | zero =>
    simp only [genTyVars, Except.ok.injEq, Prod.mk.injEq, List.nil_eq] at h
    obtain ⟨_, h2⟩ := h; rw [← h2]
  | succ n ih =>
    simp only [genTyVars, bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i v1 h_gen
      obtain ⟨tv, Env1⟩ := v1; simp only at h h_gen
      split at h
      · simp at h
      · rename_i v2 h_rest
        obtain ⟨tvs', Env2⟩ := v2; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, h2⟩ := h; rw [← h2]
        rw [ih Env1 tvs' Env2 h_rest, TGenEnv.genTyVar_context Env tv Env1 h_gen]

/-- If `find?` returns a type `ty` from the context, then `freeVars ty ⊆ knownTypeVars`. -/
theorem TContext.mem_knownTypeVars_of_find {T : LExprParams} [DecidableEq T.IDMeta]
    [Hashable T.IDMeta]
    {Γ : TContext T.IDMeta} {x : T.Identifier} {ty : LTy} {tx : TyIdentifier}
    (h_find : Γ.types.find? x = some ty) (h_mem : tx ∈ LTy.freeVars ty) :
    tx ∈ TContext.knownTypeVars Γ := by
  simp only [TContext.knownTypeVars, List.mem_flatMap]
  exact ⟨ty, HMaps.find?_mem_values Γ.types h_find, h_mem⟩

/-- If `tx ∉ knownTypeVars Γ`, then `tx` is fresh w.r.t. `Γ`. -/
theorem TContext.isFresh_of_not_mem_knownTypeVars {T : LExprParams} [DecidableEq T.IDMeta]
    [Hashable T.IDMeta]
    {tx : TyIdentifier} {Γ : TContext T.IDMeta}
    (h : tx ∉ TContext.knownTypeVars Γ) :
    TContext.isFresh (T := T) tx Γ := by
  intro x ty h_find h_mem
  exact h (TContext.mem_knownTypeVars_of_find h_find h_mem)

/-- `TEnv.genTyVar` preserves the context. -/
theorem TEnv.genTyVar_context {IDMeta : Type} [DecidableEq IDMeta] [Hashable IDMeta] [ToFormat IDMeta]
    (Env : TEnv IDMeta) (tv : TyIdentifier) (Env' : TEnv IDMeta)
    (h : TEnv.genTyVar Env = .ok (tv, Env')) :
    Env'.context = Env.context := by
  simp only [TEnv.genTyVar] at h
  split at h
  · simp at h
  · rename_i v genEnv' h_gen
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, h2⟩ := h; rw [← h2]
    simp only [TEnv.context]
    exact TGenEnv.genTyVar_context Env.genEnv _ genEnv' h_gen

/-- `TEnv.genTyVar` preserves the substitution. -/
theorem TEnv.genTyVar_subst {IDMeta : Type} [DecidableEq IDMeta] [Hashable IDMeta] [ToFormat IDMeta]
    (Env : TEnv IDMeta) (tv : TyIdentifier) (Env' : TEnv IDMeta)
    (h : TEnv.genTyVar Env = .ok (tv, Env')) :
    Env'.stateSubstInfo = Env.stateSubstInfo := by
  simp only [TEnv.genTyVar] at h
  split at h
  · simp at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h2⟩ := h; rw [← h2]

/-- `genTyVar` produces a variable not in `knownTypeVars`. -/
theorem TGenEnv.genTyVar_not_mem_knownTypeVars [ToFormat IDMeta]
    (Env : TGenEnv IDMeta) (tv : TyIdentifier) (Env' : TGenEnv IDMeta)
    (h : TGenEnv.genTyVar Env = .ok (tv, Env')) :
    tv ∉ TContext.knownTypeVars Env.context := by
  simp only [genTyVar] at h
  split at h
  · simp at h
  · rename_i h_not_in; simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨h_tv, _⟩ := h; subst h_tv
    exact mt (TContext.hasKnownTypeVar_iff _ _).mpr h_not_in

/-- `genTyVars` produces variables each not in `knownTypeVars` of the initial environment. -/
theorem TGenEnv.genTyVars_not_mem_knownTypeVars [ToFormat IDMeta]
    (n : Nat) (Env : TGenEnv IDMeta)
    (tvs : List TyIdentifier) (Env' : TGenEnv IDMeta)
    (h : TGenEnv.genTyVars n Env = .ok (tvs, Env')) :
    ∀ tv, tv ∈ tvs → tv ∉ TContext.knownTypeVars Env.context := by
  induction n generalizing Env tvs Env' with
  | zero =>
    simp only [genTyVars, Except.ok.injEq, Prod.mk.injEq, List.nil_eq] at h
    obtain ⟨h1, _⟩ := h; subst h1
    intro tv hm; exact absurd hm List.not_mem_nil
  | succ n ih =>
    simp only [genTyVars, bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i v1 h_gen1
      obtain ⟨hd, Env1⟩ := v1; simp only at h h_gen1
      split at h
      · simp at h
      · rename_i v2 h_rest
        obtain ⟨tl, Env2⟩ := v2; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨h_tvs, _⟩ := h; subst h_tvs
        have h_ctx := TGenEnv.genTyVar_context Env hd Env1 h_gen1
        have h_hd_not := TGenEnv.genTyVar_not_mem_knownTypeVars Env hd Env1 h_gen1
        have h_tl_not := ih Env1 tl Env2 h_rest
        intro tv h_mem
        cases List.mem_cons.mp h_mem with
        | inl h_eq => subst h_eq; exact h_hd_not
        | inr h_rest_mem => rw [h_ctx] at h_tl_not; exact h_tl_not tv h_rest_mem

/-- `genTyVars n` produces exactly `n` fresh type variables. -/
theorem TGenEnv.genTyVars_length {IDMeta : Type} [ToFormat IDMeta] [DecidableEq IDMeta]
    [Hashable IDMeta]
    (n : Nat) (Env : TGenEnv IDMeta)
    (tvs : List TyIdentifier) (Env' : TGenEnv IDMeta)
    (h : TGenEnv.genTyVars n Env = .ok (tvs, Env')) :
    tvs.length = n := by
  induction n generalizing Env tvs Env' with
  | zero =>
    simp only [genTyVars, Except.ok.injEq, Prod.mk.injEq, List.nil_eq] at h
    obtain ⟨h1, _⟩ := h; subst h1; simp
  | succ n ih =>
    simp only [genTyVars, bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i v1 h_gen
      obtain ⟨tv, Env1⟩ := v1; simp only at h h_gen
      split at h
      · simp at h
      · rename_i v2 h_rest
        obtain ⟨tvs', Env2⟩ := v2; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨h1, _⟩ := h; subst h1
        simp [ih Env1 tvs' Env2 h_rest]

/-- All type variables produced by `genTyVars` are fresh in the context. -/
theorem TGenEnv.genTyVars_allFresh {T : LExprParams} [DecidableEq T.IDMeta]
    [ToFormat T.IDMeta] [Hashable T.IDMeta]
    (n : Nat) (Env : TGenEnv T.IDMeta)
    (tvs : List TyIdentifier) (Env' : TGenEnv T.IDMeta)
    (h : TGenEnv.genTyVars n Env = .ok (tvs, Env')) :
    ∀ tv, tv ∈ tvs → TContext.isFresh (T := T) tv Env.context := by
  intro tv h_mem
  exact TContext.isFresh_of_not_mem_knownTypeVars
    (TGenEnv.genTyVars_not_mem_knownTypeVars n Env tvs Env' h tv h_mem)

---------------------------------------------------------------------
-- tyGen monotonicity lemmas
---------------------------------------------------------------------

variable {T : LExprParams} [ToString T.IDMeta] [DecidableEq T.IDMeta] [Hashable T.IDMeta]
  [Std.ToFormat T.IDMeta] [HasGen T.IDMeta] [Std.ToFormat (LFunc T)] [Std.ToFormat T.Metadata]

section TyGenMono

omit [ToString T.IDMeta] [HasGen T.IDMeta] [Std.ToFormat (LFunc T)] [Std.ToFormat T.Metadata] in
/-- `TEnv.genTyVar` produces the name `tyPrefix ++ toString tyGen`. -/
theorem genTyVar_name_eq (Env : TEnv T.IDMeta) (tv : TyIdentifier) (Env' : TEnv T.IDMeta)
    (h : TEnv.genTyVar Env = .ok (tv, Env')) :
    tv = TState.tyPrefix ++ toString Env.genEnv.genState.tyGen := by
  -- Step 1: Decompose TEnv.genTyVar into TGenEnv.genTyVar
  simp only [TEnv.genTyVar] at h
  split at h
  · simp at h
  · rename_i v h_gen_env
    obtain ⟨a, genEnv'⟩ := v
    simp only [Except.ok.injEq, Prod.mk.injEq] at h ; rw [← h.1]
    -- Step 2: Decompose TGenEnv.genTyVar: it returns genTySym's name
    simp only [TGenEnv.genTyVar] at h_gen_env
    split at h_gen_env
    · simp at h_gen_env
    · simp only [Except.ok.injEq, Prod.mk.injEq, TGenEnv.mk.injEq] at h_gen_env; rw [← h_gen_env.1]
      -- Step 3: genTySym.1 = tyPrefix ++ toString tyGen
      simp [TState.genTySym, TState.incTyGen]

omit [ToString T.IDMeta] [HasGen T.IDMeta] [Std.ToFormat (LFunc T)] [Std.ToFormat T.Metadata] in
/-- `genTyVar` increments `tyGen` by exactly 1. -/
theorem genTyVar_tyGen (Env : TEnv T.IDMeta) (tv : TyIdentifier) (Env' : TEnv T.IDMeta)
    (h : TEnv.genTyVar Env = .ok (tv, Env')) :
    Env'.genEnv.genState.tyGen = Env.genEnv.genState.tyGen + 1 := by
  -- Step 1: Decompose TEnv.genTyVar into TGenEnv.genTyVar
  simp only [TEnv.genTyVar] at h
  split at h
  · simp at h
  · rename_i v h_gen_env
    obtain ⟨a, genEnv'⟩ := v
    simp only [Except.ok.injEq, Prod.mk.injEq] at h ; rw [← h.2]
    -- Step 2: Decompose TGenEnv.genTyVar
    simp only [TGenEnv.genTyVar] at h_gen_env
    split at h_gen_env
    · simp at h_gen_env
    · simp only [Except.ok.injEq, Prod.mk.injEq, TGenEnv.mk.injEq] at h_gen_env; rw [← h_gen_env.2.2]
      -- Step 3: genTySym increments tyGen by 1
      simp [TState.genTySym, TState.incTyGen]

/-- `genTyVars n` never decreases `tyGen`. -/
theorem genTyVars_tyGen_mono {IDMeta : Type} [DecidableEq IDMeta] [Hashable IDMeta] [ToFormat IDMeta]
    (n : Nat) (Env : TGenEnv IDMeta)
    (tvs : List TyIdentifier) (Env' : TGenEnv IDMeta)
    (h : TGenEnv.genTyVars n Env = .ok (tvs, Env')) :
    Env'.genState.tyGen ≥ Env.genState.tyGen := by
  induction n generalizing Env tvs Env' with
  | zero =>
    simp only [TGenEnv.genTyVars, Except.ok.injEq, Prod.mk.injEq, List.nil_eq] at h
    obtain ⟨_, h2⟩ := h; subst h2; omega
  | succ n ih =>
    simp only [TGenEnv.genTyVars, bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i v1 h_gen
      obtain ⟨tv, Env1⟩ := v1; simp only at h h_gen
      split at h
      · simp at h
      · rename_i v2 h_rest
        obtain ⟨tvs', Env2⟩ := v2; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, h2⟩ := h; rw [← h2]
        -- Env.genState.tyGen ≤ Env1.genState.tyGen ≤ Env2.genState.tyGen
        have h1 : Env1.genState.tyGen ≥ Env.genState.tyGen := by
          simp only [TGenEnv.genTyVar] at h_gen
          split at h_gen
          · simp at h_gen
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h_gen; rw [← h_gen.2]
            simp [TState.genTySym, TState.incTyGen]
        exact Nat.le_trans h1 (ih Env1 tvs' Env2 h_rest)

/-- `LMonoTys.instantiate` never decreases `tyGen`. -/
theorem LMonoTys.instantiate_tyGen_mono {IDMeta : Type} [DecidableEq IDMeta] [Hashable IDMeta] [ToFormat IDMeta]
    (ids : List TyIdentifier) (mtys : LMonoTys) (Env : TGenEnv IDMeta)
    (result : LMonoTys) (Env' : TGenEnv IDMeta)
    (h : LMonoTys.instantiate ids mtys Env = .ok (result, Env')) :
    Env'.genState.tyGen ≥ Env.genState.tyGen := by
  simp only [instantiate, bind, Except.bind] at h
  split at h
  · simp at h
  · rename_i v1 h_gen
    obtain ⟨freshtvs, Env1⟩ := v1; simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, h2⟩ := h; rw [← h2]
    exact genTyVars_tyGen_mono ids.length Env freshtvs Env1 h_gen

/-- `LMonoTys.instantiateEnv` never decreases `tyGen`. -/
theorem LMonoTys.instantiateEnv_tyGen_mono {IDMeta : Type} [DecidableEq IDMeta] [Hashable IDMeta] [ToFormat IDMeta]
    (ids : List TyIdentifier) (mtys : LMonoTys) (Env : TEnv IDMeta)
    (result : LMonoTys) (Env' : TEnv IDMeta)
    (h : LMonoTys.instantiateEnv ids mtys Env = .ok (result, Env')) :
    Env'.genEnv.genState.tyGen ≥ Env.genEnv.genState.tyGen := by
  unfold LMonoTys.instantiateEnv at h
  generalize h_inst : LMonoTys.instantiate ids mtys Env.genEnv = r at h
  match r, h_inst with
  | .error _, _ => simp at h
  | .ok (a, gE), h_inst =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h2⟩ := h; rw [← h2]; simp only [ge_iff_le]
    exact LMonoTys.instantiate_tyGen_mono ids mtys Env.genEnv a gE h_inst

/-- `LTy.instantiate` never decreases `tyGen`. -/
theorem LTy.instantiate_tyGen_mono {IDMeta : Type} [DecidableEq IDMeta] [Hashable IDMeta] [ToFormat IDMeta]
    (ty : LTy) (Env : TGenEnv IDMeta)
    (mty : LMonoTy) (Env' : TGenEnv IDMeta)
    (h : LTy.instantiate ty Env = .ok (mty, Env')) :
    Env'.genState.tyGen ≥ Env.genState.tyGen := by
  cases ty with
  | forAll vars body =>
    cases vars with
    | nil =>
      simp only [instantiate, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, h2⟩ := h; subst h2; omega
    | cons v vs =>
      simp only [instantiate, bind, Except.bind, List.length_cons] at h
      split at h
      · simp at h
      · rename_i v1 h_gen
        obtain ⟨freshtvs, Env1⟩ := v1; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, h2⟩ := h; rw [← h2]
        exact genTyVars_tyGen_mono (v :: vs).length Env freshtvs Env1 h_gen

omit [ToString T.IDMeta] [HasGen T.IDMeta] [Std.ToFormat (LFunc T)] [Std.ToFormat T.Metadata] in
/-- `tconsAlias` never decreases `tyGen`.
    It calls `instantiateEnv` (which may increment tyGen) then `unify` + `updateSubst`
    (which preserve genEnv). -/
theorem tconsAlias_tyGen_mono
    (name : String) (args : LMonoTys) (Env : TEnv T.IDMeta)
    (mty : LMonoTy) (Env' : TEnv T.IDMeta)
    (h : LMonoTy.tconsAlias name args Env = .ok (mty, Env')) :
    Env'.genEnv.genState.tyGen ≥ Env.genEnv.genState.tyGen := by
  simp only [LMonoTy.tconsAlias] at h
  -- Case split on whether a matching alias is found
  split at h
  case h_1 =>
    -- No matching alias: Env' = Env
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h ; obtain ⟨_, h2⟩ := h; subst h2; omega
  case h_2 alias_val =>
    -- Matching alias found: calls instantiateEnv then unify + updateSubst
    split at h
    · simp at h
    · rename_i instTypes Env1 h_inst
      -- unify + updateSubst only change stateSubstInfo, not genEnv
      split at h
      · simp at h
      · simp only [pure, Except.pure, List.getD_eq_getElem?_getD, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h2⟩ := h; subst h2
        simp only [TEnv.updateSubst, ge_iff_le]
        exact LMonoTys.instantiateEnv_tyGen_mono _ _ Env instTypes Env1 h_inst

omit [ToString T.IDMeta] [HasGen T.IDMeta] [Std.ToFormat (LFunc T)] [Std.ToFormat T.Metadata] in
/-- `LMonoTy.aliasDef?` never decreases `tyGen`. -/
theorem aliasDef_tyGen_mono
    (mty : LMonoTy) (Env : TEnv T.IDMeta)
    (mty' : LMonoTy) (Env' : TEnv T.IDMeta)
    (h : LMonoTy.aliasDef? mty Env = .ok (mty', Env')) :
    Env'.genEnv.genState.tyGen ≥ Env.genEnv.genState.tyGen := by
  simp only [LMonoTy.aliasDef?] at h
  split at h
  · -- tconsAliasSimple doesn't change Env
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h ; obtain ⟨_, h2⟩ := h; subst h2; omega
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h ; obtain ⟨_, h2⟩ := h; subst h2; omega
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h2⟩ := h; subst h2; omega

omit [ToString T.IDMeta] [HasGen T.IDMeta] [Std.ToFormat (LFunc T)] [Std.ToFormat T.Metadata] in
mutual
/-- `LMonoTy.resolveAliases` never decreases `tyGen`. -/
theorem LMonoTy_resolveAliases_tyGen_mono
    (mty : LMonoTy) (Env : TEnv T.IDMeta)
    (mty' : LMonoTy) (Env' : TEnv T.IDMeta)
    (h : LMonoTy.resolveAliases mty Env = .ok (mty', Env')) :
    Env'.genEnv.genState.tyGen ≥ Env.genEnv.genState.tyGen := by
  match mty with
  | .ftvar _ =>
    simp only [LMonoTy.resolveAliases, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, h2⟩ := h; subst h2; omega
  | .bitvec _ =>
    simp only [LMonoTy.resolveAliases, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, h2⟩ := h; subst h2; omega
  | .tcons name args =>
    simp only [LMonoTy.resolveAliases, Bind.bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i v1 h_args
      obtain ⟨args', Env1⟩ := v1; simp only at h h_args
      -- tconsAliasSimple doesn't change Env, so Env' = Env1
      simp only [LMonoTy.tconsAliasSimple, Pure.pure, Except.pure] at h
      split at h <;> simp only [Except.ok.injEq, Prod.mk.injEq] at h <;> obtain ⟨_, h_env⟩ := h <;> subst h_env
      all_goals exact LMonoTys_resolveAliases_tyGen_mono args Env args' Env1 h_args

theorem LMonoTys_resolveAliases_tyGen_mono
    (mtys : LMonoTys) (Env : TEnv T.IDMeta)
    (mtys' : LMonoTys) (Env' : TEnv T.IDMeta)
    (h : LMonoTys.resolveAliases mtys Env = .ok (mtys', Env')) :
    Env'.genEnv.genState.tyGen ≥ Env.genEnv.genState.tyGen := by
  match mtys with
  | [] =>
    simp only [LMonoTys.resolveAliases, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, List.nil_eq] at h
    obtain ⟨_, h2⟩ := h; subst h2; omega
  | mty :: mrest =>
    simp only [LMonoTys.resolveAliases, Bind.bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i v1 h_one
      obtain ⟨mty'', Env1⟩ := v1; simp only at h h_one
      split at h
      · simp at h
      · rename_i v2 h_rest
        obtain ⟨mrest', Env2⟩ := v2; simp only at h h_rest
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, h_env⟩ := h; subst h_env
        exact Nat.le_trans
          (LMonoTy_resolveAliases_tyGen_mono mty Env mty'' Env1 h_one)
          (LMonoTys_resolveAliases_tyGen_mono mrest Env1 mrest' Env2 h_rest)
end

omit [ToString T.IDMeta] [HasGen T.IDMeta] [Std.ToFormat (LFunc T)] [Std.ToFormat T.Metadata] in
/-- `LTy.resolveAliases` never decreases `tyGen`. -/
theorem LTy_resolveAliases_tyGen_mono
    (ty : LTy) (Env : TEnv T.IDMeta)
    (mty : LMonoTy) (Env' : TEnv T.IDMeta)
    (h : LTy.resolveAliases ty Env = .ok (mty, Env')) :
    Env'.genEnv.genState.tyGen ≥ Env.genEnv.genState.tyGen := by
  -- LTy.resolveAliases = LTy.instantiate on genEnv, then LMonoTy.resolveAliases
  simp only [LTy.resolveAliases, Bind.bind, Except.bind] at h
  split at h
  · simp at h
  · rename_i v1 h_inst
    obtain ⟨mty_mid, genEnv1⟩ := v1; simp only at h h_inst
    -- h : mty_mid.resolveAliases {genEnv := genEnv1, stateSubstInfo := Env.stateSubstInfo} = .ok (mty, Env')
    have h1 : genEnv1.genState.tyGen ≥ Env.genEnv.genState.tyGen :=
      LTy.instantiate_tyGen_mono ty Env.genEnv mty_mid genEnv1 h_inst
    have h2 : Env'.genEnv.genState.tyGen ≥ genEnv1.genState.tyGen := by
      have := LMonoTy_resolveAliases_tyGen_mono mty_mid
        { Env with genEnv := genEnv1 } mty Env' h
      simp only [ge_iff_le] at this; exact this
    exact Nat.le_trans h1 h2

omit [ToString T.IDMeta] [HasGen T.IDMeta] [Std.ToFormat (LFunc T)] [Std.ToFormat T.Metadata] in
theorem LTy_instantiateWithCheck_tyGen_mono
    (ty : LTy) (C : LContext T) (Env : TEnv T.IDMeta) (mty : LMonoTy) (Env' : TEnv T.IDMeta)
    (h : LTy.instantiateWithCheck ty C Env = .ok (mty, Env')) :
    Env'.genEnv.genState.tyGen ≥ Env.genEnv.genState.tyGen := by
  -- LTy.instantiateWithCheck = resolveAliases then checkNoFutureGenVars then isInstanceOfKnownType
  simp only [LTy.instantiateWithCheck, Bind.bind, Except.bind] at h
  split at h
  · simp at h
  · rename_i v1 h_resolve
    obtain ⟨mty_res, Env1⟩ := v1; simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h h_resolve
    split at h  -- checkNoFutureGenVars
    · simp at h
    · split at h  -- isInstanceOfKnownType
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h_env⟩ := h; subst h_env
        exact LTy_resolveAliases_tyGen_mono ty Env mty_res Env1 h_resolve
      · simp at h

omit [ToString T.IDMeta] [HasGen T.IDMeta] [Std.ToFormat (LFunc T)] [Std.ToFormat T.Metadata] in
theorem LMonoTy_instantiateWithCheck_tyGen_mono
    (mty_in : LMonoTy) (C : LContext T) (Env : TEnv T.IDMeta) (mty : LMonoTy) (Env' : TEnv T.IDMeta)
    (h : LMonoTy.instantiateWithCheck mty_in C Env = .ok (mty, Env')) :
    Env'.genEnv.genState.tyGen ≥ Env.genEnv.genState.tyGen := by
  -- LMonoTy.instantiateWithCheck = instantiateEnv then resolveAliases then check
  simp only [LMonoTy.instantiateWithCheck, Bind.bind, Except.bind] at h
  split at h
  · simp at h
  · rename_i instTypes Env1 h_inst
    -- h now has match on resolveAliases
    split at h
    · simp at h
    · rename_i v2 h_resolve
      obtain ⟨mty_res, Env2⟩ := v2; simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h h_resolve
      split at h  -- checkNoFutureGenVars
      · simp at h
      · split at h  -- isInstanceOfKnownType
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h_env⟩ := h; subst h_env
          exact Nat.le_trans
            (LMonoTys.instantiateEnv_tyGen_mono _ _ Env instTypes Env1 h_inst)
            (LMonoTy_resolveAliases_tyGen_mono _ Env1 mty_res Env2 h_resolve)
        · simp at h

end TyGenMono

end -- public section
end Lambda
