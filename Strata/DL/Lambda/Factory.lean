/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Pipeline.Messages

public import Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExpr
public import Strata.DL.Lambda.LTyUnify
import all Strata.DL.Lambda.LTyUnify
public import Strata.DL.Util.Func
import Strata.Util.ListUtilsProps
import Std.Data.HashMap.Lemmas

/-!
## Lambda's Factory

This module formalizes Lambda's _factory_, which is a mechanism to extend the
type checker (see `Strata.DL.Lambda.LExprT`) and partial evaluator (see
`Strata.DL.Lambda.LExprEval`) by providing a map from operations to their types
and optionally, denotations. The factory allows adding type checking and
evaluation support for new operations without modifying the implementation of
either or any core ASTs.

Also see `Strata.DL.Lambda.IntBoolFactory` for a concrete example of a factory.
-/


namespace Lambda
open Strata
open Std (ToFormat Format format)

public section

---------------------------------------------------------------------

open LTy.Syntax

section Factory

/--
A signature is a map from variable identifiers to types.
-/
abbrev Signature (IDMeta : Type) (Ty : Type) := ListMap (Identifier IDMeta) Ty

def Signature.format (ty : Signature IDMeta Ty) [Std.ToFormat Ty] : Std.Format :=
  match ty with
  | [] => ""
  | [(k, v)] => f!"({k} : {v})"
  | (k, v) :: rest =>
    f!"({k} : {v}) " ++ Signature.format rest

abbrev LMonoTySignature {IDMeta : Type} := Signature IDMeta LMonoTy

abbrev LTySignature {IDMeta : Type} := Signature IDMeta LTy

-- Re-export Func from Util for backward compatibility
open Strata.DL.Util (Func FuncPrecondition TyIdentifier)

/--
A concrete evaluator for a factory function (see `LFunc.concreteEval`). It takes
the metadata to attach to the result, the type annotation of the function's
operator at the call (`none` when the operator is not annotated), and the
arguments of the call. It returns the result of the call, or `none` when it does
not apply (e.g. the arguments are not literals). The operator's type gives the
evaluator the instantiation of the function's type parameters, which it needs to
build a literal of a type that is not determined by the arguments (e.g. the empty
sequence).

The soundness obligations on an evaluator (`LFunc.InterpConsistentEval`,
`Factory.EvalWellTyped`, `LFunc.EvalSound`) constrain its result only when the
annotation is the function's type instantiated by the call's type substitution
(`LFunc.instTy`), which is the annotation of the operator of a well-typed call. No
theorem covers its result at other annotations: `none`, which `LExpr.eval` passes
for an unannotated operator and Core's model (`gatherEval`) always passes, or a type
with type variables. So an evaluator that reads the annotation returns `none`
unless the annotation is a ground type; an evaluator that ignores the annotation is
covered at every annotation.
-/
abbrev ConcreteEval (T : LExprParams) :=
  T.Metadata → Option LMonoTy → List (LExpr T.mono) → Option (LExpr T.mono)

/-- The type annotation of an operator, and `none` for any other expression. -/
@[expose] def LExpr.opTy? {T : LExprParamsT} : LExpr T → Option T.TypeType
  | .op _ _ ty => ty
  | _ => none

/--
The AST-facing Lambda function structure - instantiation of the base `Func` for
Lambda expressions. It is used for functions that appear in the Strata AST
(e.g. `Core.Function`), and carries only plain data — the base
`Func` excludes the function-typed `concreteEval`, so it has decidable equality.

Universally quantified type identifiers, if any, appear before this signature and can
quantify over the type identifiers in it.
-/
abbrev LFuncDefined (T : LExprParams) := Func (T.Identifier) (LExpr T.mono) LMonoTy T.Metadata

/--
A Lambda factory function - the full, evaluator/factory-facing function
structure. It extends the AST-facing `Func` with the partial-evaluator hook
`concreteEval`. All other fields live on the base `Func`.

A optional evaluation function can be provided in the `concreteEval` field for
each factory function to allow the partial evaluator to do constant propagation
when all the arguments of a function are concrete; its type is `ConcreteEval`.
Here's an example of a `concreteEval` function for `Int.Add`:

```
(fun md _ args => match args with
  | [e1, e2] =>
    match LExpr.denoteInt e1, LExpr.denoteInt e2 with
    | some x, some y => some (.intConst md (x + y))
    | _, _ => none
  | _ => none)
```

Note that if there is an arity mismatch or if the arguments are not
concrete/constants, this fails and it returns .none.
If LFunc already has body, it must not have concreteEval, and vice versa.
-/
structure LFunc (T : LExprParams) extends
    Func (T.Identifier) (LExpr T.mono) LMonoTy T.Metadata where
  mk' ::
  -- The Metadata argument is attached to the resulting expression of
  -- concreteEval if evaluation was successful.
  concreteEval : Option (ConcreteEval T) := .none

/-- The type of the function `f` instantiated by the type substitution `S`: the arrow from its
    input types to its output type, each under `S`. The operator of a call of `f` well typed at
    the instance `S` is annotated with it, and the soundness obligations on concrete evaluators
    are stated at it (see `ConcreteEval`). -/
@[expose] def LFunc.instTy {T : LExprParams} (f : LFunc T) (S : Subst) : LMonoTy :=
  LMonoTy.mkArrow' (LMonoTy.subst S f.output) ((f.inputs.map Prod.snd).map (LMonoTy.subst S))

/--
Helper constructor for LFunc to maintain backward compatibility.
-/
@[expose] def LFunc.mk {T : LExprParams} (name : T.Identifier) (typeArgs : List TyIdentifier := [])
    (isConstr : Bool := false) (isRecursive : Bool := false)
    (inputs : ListMap T.Identifier LMonoTy) (output : LMonoTy)
    (body : Option (LExpr T.mono) := .none) (attr : Array Strata.DL.Util.FuncAttr := #[])
    (concreteEval : Option (ConcreteEval T) := .none)
    (axioms : List (LExpr T.mono) := [])
    (preconditions : List (FuncPrecondition (LExpr T.mono) T.Metadata) := [])
    (measure : Option (LExpr T.mono) := .none) : LFunc T :=
  { name, typeArgs, isConstr, isRecursive, inputs, output, body, attr,
    axioms, preconditions, measure, concreteEval }

/-- Lift an AST-facing `LFuncDefined` (base `Func`) into the full `LFunc`,
    optionally attaching `concreteEval` at the evaluator boundary. All other
    data carries over unchanged via `toFunc`. -/
@[expose] def LFuncDefined.toLFunc {T : LExprParams} (f : LFuncDefined T)
    (concreteEval : Option (ConcreteEval T) := .none) : LFunc T :=
  { toFunc := f, concreteEval }

instance [Inhabited T.Metadata] [Inhabited T.IDMeta] : Inhabited (LFunc T) where
  default := { name := Inhabited.default, inputs := [], output := LMonoTy.bool }

-- Take `[ToFormat (LExpr T.mono)]` as an instance argument so a more specific
-- expression formatter (e.g. the Core CST pretty-printer for `Expression.Expr`)
-- is chosen at concrete instantiations rather than the generic `LExpr` one.
instance [ToFormat T.IDMeta] [Inhabited T.Metadata] [ToFormat (LExpr T.mono)] :
    ToFormat (LFunc T) where
  format f := Func.format f.toFunc

@[expose]
def LFuncDefined.type [DecidableEq T.IDMeta] (f : (LFuncDefined T)) : Except Format LTy := do
  if !(decide f.inputs.keys.Nodup) then
    .error f!"[{f.name}] Duplicates found in the formals!\
              {Format.line}\
              {f.inputs}"
  else if !(decide f.typeArgs.Nodup) then
    .error f!"[{f.name}] Duplicates found in the universally \
              quantified type identifiers!\
              {Format.line}\
              {f.typeArgs}"
  let input_tys := f.inputs.values
  let output_tys := Lambda.LMonoTy.destructArrow f.output
  match input_tys with
  | [] => .ok (.forAll f.typeArgs f.output)
  | ity :: irest =>
    .ok (.forAll f.typeArgs (Lambda.LMonoTy.mkArrow ity (irest ++ output_tys)))

theorem LFuncDefined.type_inputs_nodup {T : LExprParams} [DecidableEq T.IDMeta] (f : LFuncDefined T) (ty : LTy) :
    f.type = .ok ty → f.inputs.keys.Nodup := by
  intro h
  simp only [LFuncDefined.type, bind, Except.bind] at h
  -- At this point grind is possible if this proof needs maintenance
  split at h <;> try contradiction
  simp_all

@[expose] def LFuncDefined.opExpr [Inhabited T.Metadata] (f: LFuncDefined T) : LExpr T.mono :=
  let input_tys := f.inputs.values
  let output_tys := Lambda.LMonoTy.destructArrow f.output
  let ty := match input_tys with
            | [] => f.output
            | ity :: irest => Lambda.LMonoTy.mkArrow ity (irest ++ output_tys)
  .op (default : T.Metadata) f.name (some ty)

def LFuncDefined.inputPolyTypes (f : (LFuncDefined T)) : @LTySignature T.IDMeta :=
  f.inputs.map (fun (id, mty) => (id, .forAll f.typeArgs mty))

def LFuncDefined.inputMonoSignature (f : (LFuncDefined T)) : @LTySignature T.IDMeta :=
  f.inputs.map (fun (id, mty) => (id, .forAll [] mty))

def LFuncDefined.outputPolyType (f : (LFuncDefined T)) : LTy :=
  .forAll f.typeArgs f.output

/-- `g` applied to every expression of `f`: its body, axioms, preconditions and measure, the
    expressions `LFunc.exprs` lists. -/
@[expose] def LFuncDefined.mapExprs (g : LExpr T.mono → LExpr T.mono) (f : LFuncDefined T) :
    LFuncDefined T :=
  { f with
    body := f.body.map g,
    axioms := f.axioms.map g,
    preconditions := f.preconditions.map fun p => { p with expr := g p.expr },
    measure := f.measure.map g }

def LFuncDefined.eraseTypes (f : LFuncDefined T) : LFuncDefined T :=
  f.mapExprs LExpr.eraseTypes

/-- Every expression `f` carries: its body, its axioms, its preconditions and
    its measure. The `LFunc` fields it reads are `Func`'s, so this is that
    function's list. -/
@[expose] def LFunc.exprs (f : LFunc T) : List (LExpr T.mono) :=
  f.toFunc.exprs

@[expose] def LFunc.type [DecidableEq T.IDMeta] (f : (LFunc T)) : Except Format LTy :=
  LFuncDefined.type f.toFunc

@[expose] def LFunc.opExpr [Inhabited T.Metadata] (f: LFunc T) : LExpr T.mono :=
  LFuncDefined.opExpr f.toFunc

def LFunc.inputPolyTypes (f : (LFunc T)) : @LTySignature T.IDMeta :=
  LFuncDefined.inputPolyTypes f.toFunc

def LFunc.inputMonoSignature (f : (LFunc T)) : @LTySignature T.IDMeta :=
  LFuncDefined.inputMonoSignature f.toFunc

def LFunc.outputPolyType (f : (LFunc T)) : LTy :=
  LFuncDefined.outputPolyType f.toFunc

def LFunc.eraseTypes (f : LFunc T) : LFunc T :=
  { f with toFunc := LFuncDefined.eraseTypes f.toFunc }

/--
The type checker and partial evaluator for Lambda is parameterizable by
a user-provided `Factory`.

We don't have any "built-in" functions like `+`, `-`, etc. in `(LExpr
IDMeta)` -- lambdas are our only tool. `Factory` gives us a way to add
support for concrete/symbolic evaluation and type checking for `FunFactory`
functions without actually modifying any core logic or the ASTs.
-/
structure Factory (T : LExprParams) where
  /-- The underlying array of factory functions. -/
  toArray : Array (LFunc T)
  /-- Maps function names to their index in `toArray` for O(1) lookup. -/
  private nameMap : Std.HashMap String Nat
  /-- Every array element's name is mapped to its index in `nameMap`. -/
  private toArrayDefined : ∀ (i : Fin toArray.size), nameMap[toArray[i].name.name]? = some i
  /-- Every key in `nameMap` maps to a valid index in `toArray`. -/
  private nameMapValid : ∀{k : String} (p : k ∈ nameMap), nameMap[k] < toArray.size
  /-- Every key in `nameMap` is the name of the element it points to. -/
  private nameMapConsistent : ∀ {k : String} (p : k ∈ nameMap), (toArray[nameMap[k]]'(nameMapValid p)).name.name = k

namespace Factory

protected def mem {T} (f : Factory T) (name : String) := name ∈ f.nameMap

def instMemDecidable {T} (f : Factory T) (name : String) : Decidable (f.mem name) :=
  (inferInstance : Decidable (name ∈ f.nameMap))

instance instMem {T} : Membership String (Factory T) where
  mem := Factory.mem

instance instMembershipDecidable {T} (f : Factory T) (name : String) : Decidable (name ∈ f) :=
  f.instMemDecidable name

def get {T} (f : Factory T) (name : String) (p : name ∈ f): LFunc T :=
  let idx := f.nameMap[name]
  have idx_lt : idx < f.toArray.size := f.nameMapValid p
  f.toArray[idx]

def get? {T} (f : Factory T) (name : String) : Option (LFunc T) :=
  match h : f.nameMap[name]? with
  | none =>
    none
  | some idx =>
    have idx_lt : idx < f.toArray.size := by
      simp only [Std.HashMap.getElem?_eq_some_iff] at h
      have ⟨e, em⟩ := h
      simp only [←em]
      apply f.nameMapValid
    f.toArray[idx]

instance instGetElem? {T} : GetElem? (Factory T) String (LFunc T) Membership.mem where
  getElem := Factory.get
  getElem? := Factory.get?

protected def default {T} : Factory T := {
  toArray := #[]
  nameMap := {}
  toArrayDefined := by intro ⟨i, hi⟩; exact absurd hi (by simp [Array.size])
  nameMapValid := by intro k km; grind
  nameMapConsistent := by intro k km; grind
}

theorem default_empty {T} (x : String) : ¬(x ∈ (Factory.default : Factory T)) := by
  simp +instances [instMem, Factory.mem, Factory.default]

instance {T} : Inhabited (Factory T) where
  default := Factory.default

def push {T} (F : Factory T) (fn : LFunc T) (is_new : ¬(fn.name.name ∈ F)) : Factory T :=
  let idx := F.toArray.size
  { toArray := F.toArray.push fn
    nameMap := F.nameMap.insert fn.name.name idx
    toArrayDefined := by
      intro ⟨i, hi⟩
      if heq : i < F.toArray.size then
        unfold instMem at is_new
        simp only [Factory.mem] at is_new
        have r := F.toArrayDefined ⟨i, heq⟩
        grind
      else
        grind
    nameMapValid := by
      intro nm nm_mem
      have p := @F.nameMapValid
      grind
    nameMapConsistent := by
      intro k km
      simp +instances only [instMem, Factory.mem] at is_new
      if heq : k = fn.name.name then
        grind
      else
        have km' : k ∈ F.nameMap := by grind
        have := F.nameMapConsistent km'
        grind
  }

/-- Insert `fn` into the factory if no function with the same name already exists. -/
def pushIfNew {T} (f : Factory T) (fn : LFunc T) : Factory T :=
  if p : fn.name.name ∈ f then
    f
  else
    f.push fn p

def append {T} (F : Factory T) (a : Array (LFunc T)) : Factory T :=
  a.foldl (init := F) pushIfNew

def ofArray {T} (a : Array (LFunc T)) : Factory T :=
  .default |>.append a

def getFunctionNames {T} (F : Factory T) : Array T.Identifier :=
  F.toArray.map (fun f => f.name)

/-- `F` with every function `f` replaced by `g f`, for a `g` that keeps function names. -/
def map {T} (F : Factory T) (g : LFunc T → LFunc T)
    (hg : ∀ f, (g f).name.name = f.name.name) : Factory T where
  toArray := F.toArray.map g
  nameMap := F.nameMap
  toArrayDefined := by
    intro ⟨i, hi⟩
    have hi' : i < F.toArray.size := by simpa only [Array.size_map] using hi
    have h := F.toArrayDefined ⟨i, hi'⟩
    simp only [Fin.getElem_fin, Array.getElem_map, hg] at h ⊢
    simpa using h
  nameMapValid := by
    intro k hk
    simpa only [Array.size_map] using F.nameMapValid hk
  nameMapConsistent := by
    intro k hk
    simp only [Array.getElem_map, hg]
    exact F.nameMapConsistent hk

section
variable  {T : LExprParams} [Inhabited T.Metadata] [ToFormat T.IDMeta]

/--
Add a function `func` to the factory `F`. Redefinitions are not allowed.
-/
def tryPush {T} [Inhabited T.Metadata] [ToFormat T.IDMeta] (F : Factory T) (func : LFunc T) : Except Message (Factory T) :=
  if h : func.name.name ∈ F then
    let func' := F[func.name.name]
    .error <| Message.fromFormat f!"A function of name {func.name} already exists! \
              Redefinitions are not allowed.\n\
              Existing Function: {func'}\n\
              New Function:{func}"
  else
    .ok (F.push func h)

/--
Append a factory `newF` to an existing factory `F`, checking for redefinitions
along the way.
-/
def tryAddAll (F : Factory T) (newF : Array (LFunc T)) : Except Message (Factory T) :=
  newF.foldlM (·.tryPush ·) (init := F)

/--
Append a factory `newF` to an existing factory `F`, checking for redefinitions
along the way.
-/
def addFactory (F newF : Factory T) : Except Message (Factory T) :=
  F.tryAddAll newF.toArray

end

end Factory

@[expose] def getLFuncCall {GenericTy} (e : LExpr ⟨T, GenericTy⟩) : LExpr ⟨T, GenericTy⟩ × List (LExpr ⟨T, GenericTy⟩) :=
  go e []
  where go e (acc : List (LExpr ⟨T, GenericTy⟩)) :=
  match e with
  | .app _ (.app _ e' arg1) arg2 =>  go e' ([arg1, arg2] ++ acc)
  | .app _ (.op m fn  fnty) arg1 =>  ((.op m fn fnty), ([arg1] ++ acc))
  | _ => (e, acc)

def getConcreteLFuncCall (e : LExpr ⟨T, GenericTy⟩) : LExpr ⟨T, GenericTy⟩ × List (LExpr ⟨T, GenericTy⟩) :=
  let (op, args) := getLFuncCall e
  if args.all (@LExpr.isConst ⟨T, GenericTy⟩) then (op, args) else (e, [])

/--
If `e` is a call of a factory function, get the operator (`.op`), a list
of all the actuals, and the `(LFunc IDMeta)`.
-/
def Factory.callOfLFunc {GenericTy} (F : Factory T) (e : LExpr ⟨T, GenericTy⟩)
    (allowPartialApp := false)
    : Option (LExpr ⟨T, GenericTy⟩ × List (LExpr ⟨T, GenericTy⟩) × LFunc T) :=
  let (op, args) := getLFuncCall e
  match op with
  | .op _ name _ =>
    match F[name.name]? with
    | none => none
    | some func =>
      -- Note that we don't do any type or well-formedness checking here; this
      -- is just a simple arity check.
      let matchesArg:Bool :=
        if allowPartialApp then Nat.ble args.length func.inputs.length
        else args.length == func.inputs.length
      match matchesArg with
      | true => (op, args, func) | false => none
  | _ => none

/-- **The expressions of `F`'s functions mention only functions of `F`**: every operator an
    expression of a function of `F` mentions (`LFunc.exprs`: body, axioms, preconditions and
    measure), and every constructor of a datatype value in it (`LConst.dataOps`), names a
    function of `F`. `Factory.OpsClosed` reads the bodies and concrete evaluators instead. -/
@[expose] def Factory.ExprsClosed (F : Factory T) : Prop :=
  ∀ (n : String) (f : LFunc T), F[n]? = some f → ∀ e ∈ f.exprs,
    (∀ o ∈ e.getOps, o.name ∈ F) ∧ ∀ c ∈ e.getConsts, ∀ d ∈ c.dataOps, d.1 ∈ F

/-- **The type variables of `F`'s functions are their type parameters**: each type parameter
    of a function of `F` occurs in its signature, and each operator annotation in its
    expressions (`LFunc.exprs`: body, axioms, preconditions and measure) mentions only its type
    parameters. A use of a function is then instantiated at ground types whenever its
    annotation is ground, and so are the uses inside a copy of a function at ground types. -/
@[expose] def Factory.TypeParamsScoped (F : Factory T) : Prop :=
  ∀ f ∈ F.toArray,
    (∀ a ∈ f.typeArgs, a ∈ (LMonoTy.mkArrow' f.output f.inputs.values).freeVars) ∧
    ∀ e ∈ f.exprs, ∀ ot ∈ e.opAnnots, ∀ v ∈ ot.2.freeVars, v ∈ f.typeArgs

end Factory

end -- public section
end Lambda

---------------------------------------------------------------------
