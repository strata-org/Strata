/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Pipeline.Messages
import all Strata.DL.Lambda.LTyProps

import all Strata.DL.Lambda.LTy
public import Strata.DL.Lambda.Factory
import all Strata.Util.Tactics

/-!
## Lambda's Type Factory

This module contains Lambda's _type factory_, a mechanism for expressing
inductive datatypes (sum and product types). It synthesizes the corresponding
constructors and eliminators as `LFunc`. It currently does not allow
non-uniform or mutually inductive types.
-/


namespace Lambda

open Strata
open Std (ToFormat Format format)

public section

---------------------------------------------------------------------

open LTy.Syntax

variable {IDMeta : Type} [DecidableEq IDMeta] [Inhabited IDMeta]

/--
A type constructor description. The free type variables in `args` must be a
subset of the `typeArgs` of the corresponding datatype.
-/
structure LConstr (IDMeta : Type) where
  name : Identifier IDMeta
  args : List (Identifier IDMeta × LMonoTy)
  testerName : String := "is" ++ name.name
deriving Repr, DecidableEq

instance [Inhabited IDMeta] : Inhabited (LConstr IDMeta) where
  default := { name := default, args := [] }

instance: ToFormat (LConstr IDMeta) where
  format c := f!"Name:{Format.line}{c.name}{Format.line}\
                 Args:{Format.line}{c.args}{Format.line}\
                 Tester:{Format.line}{c.testerName}{Format.line}"

/--
A datatype description. `typeArgs` contains the free type variables of the
given datatype.
-/
structure LDatatype (IDMeta : Type) where
  name : String
  typeArgs : List TyIdentifier
  constrs: List (@LConstr IDMeta)
  constrs_ne : constrs.length != 0
deriving Repr, DecidableEq

instance [Inhabited IDMeta] : Inhabited (LDatatype IDMeta) where
  default := { name := "", typeArgs := [], constrs := [default], constrs_ne := rfl }

instance : ToFormat (LDatatype IDMeta) where
  format d := f!"type:{Format.line}{d.name}{Format.line}\
              Type Arguments:{Format.line}{d.typeArgs}{Format.line}\
              Constructors:{Format.line}{d.constrs}{Format.line}"

/--
A datatype applied to arguments
-/
@[expose] def data (d: LDatatype IDMeta) (args: List LMonoTy) : LMonoTy :=
  .tcons d.name args

/--
The default type application for a datatype. E.g. for datatype
`type List α = | Nil | Cons α (List α)`, produces LMonoTy `List α`.
-/
@[expose] def dataDefault (d: LDatatype IDMeta) : LMonoTy :=
  data d (d.typeArgs.map .ftvar)

/-- The field types of constructor `c` of datatype `d` at the instance `data d args`: each
    declared field type with `d`'s type parameters replaced by `args`. E.g. for `Cons` of
    `List α` at `[int]`, produces `[int, List int]`. -/
def LConstr.instFieldTys (d : LDatatype IDMeta) (c : LConstr IDMeta) (args : List LMonoTy) :
    List LMonoTy :=
  let S := Subst.ofZip d.typeArgs args
  c.args.map fun (_, ty) => LMonoTy.subst S ty

/-- The type of constructor `c` of datatype `d` at the instance `data d args`: the arrow from
    its field types at that instance to `data d args`. E.g. for `Cons` of `List α` at `[int]`,
    produces `int → List int → List int`. -/
def LConstr.instTy (d : LDatatype IDMeta) (c : LConstr IDMeta) (args : List LMonoTy) : LMonoTy :=
  (c.instFieldTys d args).foldr .arrow (data d args)

/-- A group of mutually recursive datatypes. -/
abbrev MutualDatatype (IDMeta : Type) := List (LDatatype IDMeta)

instance [DecidableEq IDMeta] : DecidableEq (MutualDatatype IDMeta) :=
  inferInstance

---------------------------------------------------------------------

-- Typechecking

/--
Determines whether type name `n` appear in type `t`
-/
def tyNameAppearsIn (n: String) (t: LMonoTy) : Bool :=
  match t with
  | .tcons n1 args => n == n1 || List.any (List.map (tyNameAppearsIn n) args) id
  | _ => false

/--
Determines whether all occurences of type name `n` within type `t` have
arguments `args`. `c` appears only for error message information.
-/
def checkUniform (c: Format) (n: String) (args: List LMonoTy) (t: LMonoTy) : Except Message Unit :=
  match t with
  | .tcons n1 args1 => if n == n1 && args == args1 then .ok ()
    else if n == n1 then .error <| Message.fromFormat f!"Error in constructor {c}: Non-uniform occurrence of {n}, which is applied to {args1} when it should be applied to {args}"
    else List.foldrM (fun t u => do
      let _ ← checkUniform c n args t
      .ok u
      ) () args1
  | _ => .ok ()

/--
Check that no datatypes in mutual block `block` appear nested inside another
type constructor's arguments.
The format `c` appears only for error message information.
-/
def checkNotNested (c: Format) (block: MutualDatatype IDMeta) (t: LMonoTy) :
Except Message Unit :=
  match t with
  | .arrow t1 t2 => do
    checkNotNested c block t1
    checkNotNested c block t2
  | .tcons n1 args1 =>
    if n1 ∈ block.map (·.name) then .ok ()
    else
      match block.find? (fun d => args1.any (tyNameAppearsIn d.name)) with
      | some d =>
        .error <| Message.fromFormat
        f!"Error in constructor {c}: Datatype {d.name} appears nested inside {t}. Nested datatypes are not supported in Strata Core."
      | none => List.foldlM (fun _ => checkNotNested c block) () args1
  | _ => .ok ()


/--
Check for strict positivity and uniformity of all datatypes in a mutual block
within type `ty`. `c` appears only for error message information.
-/
def checkStrictPosUnifTy (c: Format) (block: MutualDatatype IDMeta) (ty: LMonoTy) : Except Message Unit :=
  match ty with
  | .arrow t1 t2 =>
    -- Check that no datatype in the block appears in the left side of an arrow
    match block.find? (fun d => tyNameAppearsIn d.name t1) with
    | some d => .error <| Message.fromFormat f!"Error in constructor {c}: Non-strictly positive occurrence of {d.name} in type {ty}"
    | none => checkStrictPosUnifTy c block t2
  | _ =>
    -- Check uniformity for all datatypes in the block
    block.foldlM (fun _ d => checkUniform c d.name (d.typeArgs.map .ftvar) ty) ()

/--
Check strict positivity, uniformity, and non-nesting of constructor arguments
 across a mutual block of datatypes
-/
def checkConstructorArgsWF (block: MutualDatatype IDMeta) : Except Message Unit :=
  block.foldlM (fun _ d =>
    d.constrs.foldlM (fun _ ⟨name, args, _⟩ =>
      args.foldlM (fun _ ⟨_, ty⟩ => do
        checkNotNested name.name block ty
        checkStrictPosUnifTy name.name block ty
      ) ()
    ) ()
  ) ()

/--
Check that every free type variable of a constructor argument is in its datatype's `typeArgs`.
-/
def checkConstructorArgVarsScoped (block: MutualDatatype IDMeta) : Except Message Unit :=
  block.foldlM (fun _ d =>
    d.constrs.foldlM (fun _ c =>
      c.args.foldlM (fun _ ⟨_, ty⟩ =>
        (LMonoTy.freeVars ty).foldlM (fun _ v =>
          if v ∈ d.typeArgs then .ok ()
          else .error <| Message.fromFormat
            f!"Datatype '{d.name}': constructor '{c.name.name}' uses type variable \
               '{v}' not in its type arguments") ()
      ) ()
    ) ()
  ) ()

/-- Whether two type parameter lists declare the same parameters, ignoring order. -/
private def sameTypeParams (l1 l2 : List TyIdentifier) : Bool :=
  l1.mergeSort (· ≤ ·) == l2.mergeSort (· ≤ ·)

/-- Check that all datatypes in a mutual block declare the same type parameters, ignoring
    order. -/
def checkTypeParamsAgree (block : MutualDatatype IDMeta) : Except Message Unit :=
  match block with
  | [] => .ok ()
  | d :: rest =>
    match rest.find? (fun d' => !sameTypeParams d'.typeArgs d.typeArgs) with
    | none => .ok ()
    | some bad => .error <| Message.fromFormat
        f!"Datatypes in a mutual block must declare the same type parameters, but \
           {d.name} declares {d.typeArgs} and {bad.name} declares {bad.typeArgs}. \
           If these datatypes are not mutually recursive, declare them in separate blocks."

/-- Check that each datatype in a mutual block declares distinct type parameters. -/
def checkTypeParamsNodup (block : MutualDatatype IDMeta) : Except Message Unit :=
  block.foldlM (fun _ d =>
    if d.typeArgs.Nodup then .ok ()
    else .error <| Message.fromFormat
      f!"Datatype '{d.name}': duplicates found in the type arguments!\n\
         Type Arguments: {d.typeArgs}") ()

/-- Check that no datatype in a mutual block declares a type parameter with a reserved
    prefix. -/
def checkTypeParamsNotReserved (block : MutualDatatype IDMeta) : Except Message Unit :=
  block.foldlM (fun _ d =>
    match d.typeArgs.find? (fun v => !isAllowedName v) with
    | none => .ok ()
    | some bad => .error <| Message.fromFormat
        f!"Datatype '{d.name}': type parameter '{bad}' is a reserved name") ()

/-- Check that a mutual datatype block contains at least one datatype. -/
def checkMutualBlockNonempty (block : MutualDatatype IDMeta) : Except Message Unit :=
  if block.isEmpty then
    .error <| Message.fromFormat f!"Error: Empty mutual block is not allowed"
  else
    .ok ()

/-- Check that the datatype names in a mutual block are pairwise distinct. -/
def checkDatatypeNamesNodup (block : MutualDatatype IDMeta) : Except Message Unit :=
  match (block.foldl (fun (o, names) d =>
    if d.name ∈ names then (some d, names) else (o, Std.HashSet.insert names d.name)) (none, ∅)).1 with
  | some dup => .error <| Message.fromFormat f!"Duplicate datatype name in mutual block: {dup}"
  | none => .ok ()

/-- Validate a mutual block: non-empty, distinct datatype names, and type parameters that are
    duplicate-free, unreserved, and the same across the block. -/
def validateMutualBlock (block: MutualDatatype IDMeta) : Except Message Unit := do
  checkMutualBlockNonempty block
  checkDatatypeNamesNodup block
  checkTypeParamsNodup block
  checkTypeParamsNotReserved block
  checkTypeParamsAgree block

---------------------------------------------------------------------

-- Generating constructors and eliminators

/--
The `LFunc` corresponding to constructor `c` of datatype `d`. Constructor
functions do not have bodies or `concreteEval` functions, as they are values
when applied to value arguments.
-/
@[expose] def constrFunc (c: LConstr T.IDMeta) (d: LDatatype T.IDMeta) : LFunc T :=
  { name := c.name, typeArgs := d.typeArgs, inputs := c.args, output := dataDefault d, isConstr := true }

/--
Generate `n` strings for argument names for the eliminator. Since there is no
body, these strings do not need to be used.
-/
private def genArgNames (n: Nat) : List (Identifier IDMeta) :=
  (List.range n).map (fun i => ⟨exprPrefix ++ toString i, Inhabited.default⟩)

private def genArgName : Identifier IDMeta :=
  have H: genArgNames 1 ≠ [] := by unfold genArgNames; grind
  List.head (genArgNames 1) H

/--
Find `n` `elimTyPrefix` type arguments not in `l` by enumeration. Inefficient on large inputs.
-/
def freshTypeArgs (n: Nat) (l: List TyIdentifier) : List TyIdentifier :=
  -- Generate n + |l| names to ensure enough unique ones
  let candidates := List.map (fun n => elimTyPrefix ++ toString n) (List.range (l.length + n));
  List.take n (List.filter (fun t => ¬ t ∈ l) candidates)

/--
Find a fresh type argument not present in `l` by enumeration. Relies on the fact
that `freshTypeArgs n` gives a list of exactly `n` fresh type arguments.
-/
def freshTypeArg (l: List TyIdentifier) : TyIdentifier :=
  match freshTypeArgs 1 l with
  | t :: _ => t
  | _ => ""

---------------------------------------------------------------------

-- Mutual block eliminator generation

/-
In the following, we will use 3 examples to demonstrate different parts:
1. `List α = | Nil | Cons α (List α)` should generate an eliminator of
type `list α → β → (α → List α → β → β) → β` with rules
`List$Elim Nil e1 e2 = e1` and
`List$Elim (x :: xs) e1 e2 = e2 x xs (List$Elim xs e1 e2)`
2. `tree = | T (int -> tree)` should generate an eliminator of type
`tree → ((int → tree) → (int → β)) → β with rule
`Tree$Elim (T f) e = e f (fun (x: int) => Tree$Elim (f x) e)`
3. `RoseTree = R (Forest) with Forest = FNil | FCons RoseTree Forest`
should generate two eliminators:
`RoseTree$Elim : RoseTree → (Forest → β → α) → β → (RoseTree → Forest → α → β → β) → α`
`Forest$Elim : Forest → (Forest → β → α) → β → (RoseTree → Forest → α → β → β) → β`
with behavior:
`RoseTree$Elim (R x) r1 f1 f2 = r1 x (Forest$Elim x r1 f1 f2)`
`Forest$Elim FNil r1 f1 f2 = f1`
`Forest$Elim (Fcons r f) r1 f1 f2 = f2 r f (Rose$Elim r r1 f1 f2) (Forest$Elim f r1 f1 f2)`
-/

/--
Construct a recursive type argument for the eliminator.
Specifically, determine if a type `ty` contains a strictly positive, uniform
occurrence of a datatype in `block`, if so,
replace this occurence with the corresponding variable from `retTyVars`.

Examples:
Single datatype: given `ty` (int -> (int -> List α)), datatype List,
and `retTys` [β], gives (int -> (int -> β))
Mutually recursive type: given `ty` (int -> (int -> RoseTree)) and
`retTys` `[β₁, β₂]`, gives (int -> (int -> β₁))
-/
def genRecTy (block : MutualDatatype IDMeta) (retTyVars : List TyIdentifier) (ty : LMonoTy) : Option LMonoTy :=
  match block.findIdx? (fun d => ty == dataDefault d) with
  | some idx => retTyVars[idx]? |>.map LMonoTy.ftvar
  | none =>
    match ty with
    | .arrow t1 t2 => (genRecTy block retTyVars t2).map (fun r => .arrow t1 r)
    | _ => none

/-- Find which datatype in a mutual block a recursive type refers to. -/
def findRecTy (block : MutualDatatype IDMeta) (ty : LMonoTy) : Option (LDatatype IDMeta) :=
  match ty with
  | .arrow _ t2 => findRecTy block t2
  | _ => block.find? (fun d => ty == dataDefault d)

/-- Check if a type is recursive within a mutual block. -/
def isRecTy (block : MutualDatatype IDMeta) (ty : LMonoTy) : Bool :=
  (findRecTy block ty).isSome

/-- The datatype of `block` that `ty` is. Unlike `findRecTy`, a function type
    whose result is a datatype of `block` is not one. -/
def findDirectRecTy (block : MutualDatatype IDMeta) (ty : LMonoTy) : Option (LDatatype IDMeta) :=
  block.find? (dataDefault · == ty)
/-- No constructor of the block has an argument whose type is one of the block's
    datatypes, possibly under arrows (`isRecTy`). On such a block the eliminators'
    evaluators make no recursive call. -/
@[expose] def MutualDatatype.NoRecursive (block : MutualDatatype IDMeta) : Bool :=
  block.all fun d => d.constrs.all fun c => c.args.all fun (_, ty) => !isRecTy block ty

/-- The shape of a datatype the proofs about its generated functions cover: distinct type
    parameters with no type-checker prefix, constructors with distinct names whose
    arguments have distinct names and types over the type parameters, and a name other
    than the arrow type's. -/
@[expose] def LDatatype.argsWF (d : LDatatype IDMeta) : Bool :=
  decide d.typeArgs.Nodup &&
  d.typeArgs.all (fun ta => !(genTyPrefix.toList.isPrefixOf ta.toList)) &&
  decide (d.constrs.map (·.name.name)).Nodup &&
  d.constrs.all (fun c => decide (c.args.map (·.1.name)).Nodup &&
    c.args.all fun a => a.2.freeVars.all (· ∈ d.typeArgs)) &&
  d.name != "arrow"



/--
Generate types for eliminator arguments.
The types are functions taking in 1) each argument of constructor `c` of
each datatype in the block `block` (in order) and
2) recursive results for each recursive argument of `c`
It returns an element of type `retTyVars[dtIdx]`, where `dtIdx` is the
index of this constructor in the mutual block

Examples:
1. For `Cons`, the eliminator type argument is `α → List α → β → β`
2. For `FCons`, the eliminator type argument is `RoseTree → Forest → α → β → β`
-/
def elimTy (block : MutualDatatype IDMeta) (retTyVars : List TyIdentifier)
    (dtIdx : Nat) (c : LConstr IDMeta) : LMonoTy :=
  let outputType := retTyVars[dtIdx]? |>.map LMonoTy.ftvar |>.getD (.ftvar "")
  match c.args with
  | [] => outputType
  | _ :: _ =>
    let recTypes := c.args.filterMap fun (_, ty) => genRecTy block retTyVars ty
    LMonoTy.mkArrow' outputType (c.args.map Prod.snd ++ recTypes)

/-- The total number of constructors of the datatypes in a mutual block. -/
def blockConstrCount (block : MutualDatatype IDMeta) : Nat :=
  block.foldl (fun acc d => acc + d.constrs.length) 0

/-- Compute global constructor index within a mutual block.
  E.g. if we have a mutual type with types A, B, C, with constructors
  A1, A2, B1, B2, B3, C1, the global index of B3 is 4. -/
def blockConstrIdx (block : MutualDatatype IDMeta) (dtIdx : Nat) (constrIdx : Nat) : Nat :=
  let prevCount := (block.take dtIdx).foldl (fun acc d => acc + d.constrs.length) 0
  prevCount + constrIdx

/--
Simulates pattern matching on operator o.
-/
def LExpr.matchOp {T: LExprParams} [BEq T.Identifier] (e: LExpr T.mono) (o: T.Identifier) : Option (List (LExpr T.mono)) :=
  match getLFuncCall e with
  | (.op _ o1 _, args) => if o == o1 then .some args else .none
  | _ => .none

/--
Determine the constructor, index, and arguments for a constructor application.
E.g. `Cons x l` gives `Cons`, constructor index `1`, and `[x, l]`.
-/
def datatypeGetConstr {T: LExprParams} [BEq T.Identifier] (d: LDatatype T.IDMeta) (x: LExpr T.mono) : Option (LConstr T.IDMeta × Nat × List (LExpr T.mono)) :=
  List.foldr (fun (c, i) acc =>
    match x.matchOp c.name with
    | .some args =>
      .some (c, i, args)
    | .none => acc) .none (List.zip d.constrs (List.range d.constrs.length))


/--
Determine which datatype and constructor, if any, a datatype instance
belongs to and get the arguments. Also gives the index in the block and
constructor list as well as the recursive arguments

For example, expression `Cons x l` gives constructor `Cons`, datatype
index `0`, constructor index `1` (cons is the second constructor),
arguments `[x, l]`, and recursive argument `[(l, List α)]`
-/
def matchConstr {T: LExprParams} [BEq T.Identifier] (block : MutualDatatype T.IDMeta) (x : LExpr T.mono)
    : Option (Nat × Nat × LConstr T.IDMeta × List (LExpr T.mono) × List (LExpr T.mono × LMonoTy)) :=
  List.zip block (List.range block.length) |>.findSome? fun (d, dtIdx) =>
    (datatypeGetConstr d x).map fun (c, constrIdx, args) =>
      let recs := (List.zip args (c.args.map Prod.snd)).filter (
        fun (_, ty) => isRecTy block ty)
      (dtIdx, constrIdx, c, args, recs)

def elimFuncName (d: LDatatype IDMeta) : Identifier IDMeta :=
  d.name ++ "$Elim"

/--
Determines which category a recursive type argument falls in: either `d
(typeArgs)` or `τ₁ → ... → τₙ → d(typeArgs)`.
In the later case, returns the `τ` list
-/
def recTyStructure (d: LDatatype IDMeta) (recTy: LMonoTy) : Unit ⊕ (List LMonoTy) :=
  if recTy == dataDefault d then .inl () else .inr (recTy.getArrowArgs)

/--
Finds the lambda `bvar` arguments, in order, given an iterated lambda with `n`
binders
-/
private def getBVars {T: LExprParams} (m: T.Metadata) (n: Nat) : List (LExpr T.mono) :=
  (List.range n).reverse.map (.bvar m)

/-- The type variables of the results of the eliminators of `block`, one per datatype. -/
def elimRetTyVars (block : MutualDatatype IDMeta) : List TyIdentifier :=
  freshTypeArgs block.length ((block.head?.map (·.typeArgs)).getD [])

/-- The constructors of `block` in order, each with the index of its datatype. -/
def blockConstrs (block : MutualDatatype IDMeta) : List (Nat × LConstr IDMeta) :=
  (block.mapIdx (fun dtIdx d => d.constrs.map (dtIdx, ·))).flatten

/-- The types of the case functions of the eliminators of `block`, one per constructor. -/
def elimCaseTypes (block : MutualDatatype IDMeta) : List LMonoTy :=
  (blockConstrs block).map fun q => elimTy block (elimRetTyVars block) q.1 q.2

/-- The type of the eliminator of `d`, the `dtIdx`th datatype of `block`, as `elimFuncs`
declares it: from `d` and one case function per constructor of the block to the `dtIdx`th
result type variable. -/
def elimFuncTy (block : MutualDatatype IDMeta) (dtIdx : Nat) (d : LDatatype IDMeta) : LMonoTy :=
  LMonoTy.mkArrow' (.ftvar ((elimRetTyVars block)[dtIdx]?.getD ""))
    (dataDefault d :: elimCaseTypes block)

/-- The type substitution that turns the type of the eliminator of the `dtIdx`th datatype of
`block` into `opTy`, the annotation of a call of it. `none` when `opTy` is `none` or not an
instance of that type. -/
def elimCallSubst (block : MutualDatatype IDMeta) (opTy : Option LMonoTy) (dtIdx : Nat) :
    Option Subst := do
  (elimFuncTy block dtIdx (← block[dtIdx]?)).matchSubst (← opTy)

/-- The type of the eliminator of the datatype `d` of `block` under the type substitution `S`. -/
def elimInstTy (block : MutualDatatype IDMeta) (S : Subst) (d : LDatatype IDMeta) :
    Option LMonoTy :=
  (block.findIdx? (dataDefault d == dataDefault ·)).map fun j =>
    LMonoTy.subst S (elimFuncTy block j d)

/--
Construct recursive call of eliminator. Specifically, `recs` are the recursive
arguments, in order, while `elimArgs` are the eliminator cases (e.g. for a
binary tree with constructor `Node x l r`, where `l` and `r` are subtrees,
`recs` is `[l, r]`)

Invariant: `recTy` must either have the form `d(typeArgs)` or `τ₁ → ... → τₙ → d
(typeArgs)`. This is enforced by `dataTypeGetConstr`

`S` is the type substitution of the eliminator call being evaluated (`elimCallSubst`). The
recursive call is annotated with its eliminator's type under `S`, and the binders of a
function-typed field with their types under `S`, so that the result has a type. With `S` =
`none` the call is not annotated.
-/
def elimRecCall {T: LExprParams} [Inhabited T.IDMeta] (block : MutualDatatype T.IDMeta) (recArg : LExpr T.mono)
    (recTy : LMonoTy) (elimArgs : List (LExpr T.mono)) (S : Option Subst) (m : T.Metadata) :
    Option (LExpr T.mono) :=
    (findRecTy block recTy).map fun d =>
      let elimOp := LExpr.op m (elimFuncName d) (S.bind (elimInstTy block · d))
      match recTyStructure d recTy with
      | .inl _ => -- Generate eliminator call directly
        elimOp.mkApp m (recArg :: elimArgs)
      | .inr funArgs =>
        let binderTys := match S with
          | some S => funArgs.map (LMonoTy.subst S)
          | none => funArgs
        LExpr.absMulti m binderTys (elimOp.mkApp m (recArg.mkApp m (getBVars m funArgs.length) :: elimArgs))

/--
Generate eliminator concrete evaluator. Idea: match on 1st argument (e.g.
`x : List α`) to determine constructor and corresponding arguments. If it
matches the `n`th constructor, return `n+1`st element of input list applied to
constructor arguments and recursive calls.

Examples:
1. For `List α`, the generated function behaves as follows:
`List$Elim Nil e1 e2 = e1` and
`List$Elim (x :: xs) e1 e2 = e2 x xs (List$Elim xs e1 e2)`
2. For `tree = | T (int -> tree)`, the generated function is:
`Tree$Elim (T f) e = e f (fun (x: int) => Tree$Elim (f x) e)`
3. For `RoseTree = R (Forest) with Forest = FNil | FCons RoseTree Forest`,
the generated functions are:
`RoseTree$Elim (R x) r1 f1 f2 = r1 x (Forest$Elim x r1 f1 f2)`
`Forest$Elim FNil r1 f1 f2 = f1`
`Forest$Elim (Fcons r f) r1 f1 f2 = f2 r f (Rose$Elim r r1 f1 f2) (Forest$Elim f r1 f1 f2)`

The evaluator returns `none` unless given a scrutinee and one case function per
constructor of the block. `dtIdx` is the eliminator's datatype in the block; a
scrutinee built by another datatype's constructor gives `none`. The recursive calls are annotated
with their eliminator's type at the instance of the evaluated call (see `elimRecCall`), so that
the result has a type.
-/
def elimConcreteEval {T: LExprParams} [BEq T.Identifier] [Inhabited T.IDMeta] (block : MutualDatatype T.IDMeta)
    (dtIdx : Nat) (m : T.Metadata) : ConcreteEval T :=
  fun _ opTy args =>
    if args.length != blockConstrCount block + 1 then none else
    match args with
    | x :: xs =>
      match matchConstr block x with
      | some (xIdx, constrIdx, _, a, recs) =>
        if xIdx != dtIdx then none else
        let gIdx := blockConstrIdx block dtIdx constrIdx
        let S := elimCallSubst block opTy dtIdx
        xs[gIdx]?.bind fun f =>
          some (f.mkApp m (a ++ recs.filterMap (fun (r, rty) => elimRecCall block r rty xs S m)))
      | none => none
    | _ => none

/--
Generate eliminators for all datatypes in a mutual block.
Each datatype gets its own eliminator, but they share case function arguments
for all constructors across the block.
For example,
`RoseTree$Elim : RoseTree → (Forest → β → α) → β → (RoseTree → Forest → α → β → β) → α`
`Forest$Elim : Forest → (Forest → β → α) → β → (RoseTree → Forest → α → β → β) → β`
The eliminator of the `i`th datatype `d` has the type `elimFuncTy block i d`.
-/
def elimFuncs [Inhabited T.IDMeta] [BEq T.Identifier] (block : MutualDatatype T.IDMeta) (m : T.Metadata)
    : List (LFunc T) :=
  let retTyVars := elimRetTyVars block
  let caseTypes := elimCaseTypes block
  block.mapIdx fun dtIdx d =>
    { name := elimFuncName d
      typeArgs := retTyVars ++ d.typeArgs
      inputs := List.zip (genArgNames ((blockConstrs block).length + 1)) (dataDefault d :: caseTypes)
      output := .ftvar (retTyVars[dtIdx]?.getD "")
      concreteEval := elimConcreteEval block dtIdx m
      attr := #[.evalIfConstr 0] }

---------------------------------------------------------------------

-- Generating testers and destructors

/-- The substitution sending every result type variable of the eliminators of `block` to
`bool`: the instance of the eliminators' types at which the testers call them. -/
def elimBoolSubst (block : MutualDatatype IDMeta) : Subst :=
  Subst.ofZip (elimRetTyVars block) ((elimRetTyVars block).map fun _ => LMonoTy.bool)

/--
Generate tester body for mutual blocks: the eliminator of `d`, annotated with its type under
`elimBoolSubst` (all result types `bool`), applied to `input` and to one case function per
constructor of the block (`blockConstrs`). The case function of `c1` is the constant function
that is `true` exactly when `c1` is `c`, over the argument types of `c1`'s case type (`elimTy`)
under `elimBoolSubst`.
-/
def testerFuncBody {T : LExprParams} [Inhabited T.IDMeta] (block: MutualDatatype T.IDMeta)
    (d: LDatatype T.IDMeta) (c: LConstr T.IDMeta) (input: LExpr T.mono) (m: T.Metadata) : LExpr T.mono :=
  let S := elimBoolSubst block
  let cases := (blockConstrs block).map fun p =>
    LExpr.absMulti m
      ((p.2.args.map Prod.snd ++
        p.2.args.filterMap fun a => genRecTy block (elimRetTyVars block) a.2).map (LMonoTy.subst S))
      (.boolConst m (c.name.name == p.2.name.name))
  .mkApp m (.op m (elimFuncName d) (elimInstTy block S d)) (input :: cases)

/--
Generate tester function for a constructor in a mutual block.
-/
def testerFunc {T} [Inhabited T.IDMeta] (block: MutualDatatype T.IDMeta)
    (d: LDatatype T.IDMeta) (c: LConstr T.IDMeta) (m: T.Metadata) : LFunc T :=
  let arg := genArgName
  {name := c.testerName,
   typeArgs := d.typeArgs,
   inputs := [(arg, dataDefault d)],
   output := .bool,
   body := testerFuncBody block d c (.fvar m arg (some (dataDefault d))) m,
   attr := #[.inlineIfConstr 0]
  }

/--
Concrete evaluator for destructor: if given instance of the constructor,
the `i`th projection retrieves the `i`th argument of the application
-/
def destructorConcreteEval {T: LExprParams} [BEq T.Identifier] (d: LDatatype T.IDMeta) (c: LConstr T.IDMeta) (idx: Nat) :
  List (LExpr T.mono) → Option (LExpr T.mono) :=
  fun args =>
    match args with
    | [x] =>
      (datatypeGetConstr d x).bind (fun (c1, _, a) =>
        if c1.name.name == c.name.name
        then a[idx]? else none)
    | _ => none

def destructorSeparator := ".."

def destructorFuncName {IDMeta} (d: LDatatype IDMeta) (name: Identifier IDMeta) := d.name ++ destructorSeparator ++ name.name

def unsafeDestructorSuffix := "!"

/-- Check whether a name is a destructor or tester name (contains the `..` separator). -/
def isSelectorName (name : String) : Bool :=
  (name.splitOn destructorSeparator).length == 2

/-- Check whether a name is a tester name (e.g. `IntList..isCons`). -/
def isTesterName (name : String) : Bool :=
  match name.splitOn destructorSeparator with
  | [_, suffix] => suffix.startsWith "is"
  | _ => false

/-- Check whether a name is a destructor name (e.g. `IntList..head` or `IntList..head!`). -/
def isDestructorName (name : String) : Bool :=
  isSelectorName name && !isTesterName name

def unsafeDestructorFuncName {IDMeta} (d: LDatatype IDMeta)
  (name: Identifier IDMeta) :=
  destructorFuncName d name ++ unsafeDestructorSuffix

/-- Strip the unsafe destructor suffix to recover the safe (SMT-canonical) name. -/
def stripUnsafeDestructorSuffix (name : String) : String :=
  if name.endsWith unsafeDestructorSuffix then
  (name.dropEnd unsafeDestructorSuffix.length).toString else name

private def mkDestructorFunc {T} [BEq T.Identifier] [Inhabited T.IDMeta]
  [Inhabited T.Metadata] (d : LDatatype T.IDMeta) (c : LConstr T.IDMeta)
  (i : Nat) (name : Identifier T.IDMeta) (ty : LMonoTy) (safe : Bool) :
  LFunc T :=
  let arg := genArgName
  let argExpr : LExpr T.mono := .fvar default arg (some (dataDefault d))
  let testerExpr : LExpr T.mono :=
    .app default (.op default c.testerName (some (.arrow (dataDefault d) .bool))) argExpr
  { name :=
    if safe then destructorFuncName d name else unsafeDestructorFuncName d name,
    typeArgs := d.typeArgs,
    inputs := [(arg, dataDefault d)],
    output := ty,
    concreteEval := some (fun _ _ => destructorConcreteEval d c i),
    attr := #[.evalIfConstr 0],
    -- With one constructor the tester follows from exhaustiveness, so a
    -- precondition would only add a vacuously true obligation at every use site.
    preconditions := if safe && d.constrs.length > 1 then [⟨testerExpr, default⟩] else [] }

/--
Generate destructor functions. When the datatype has two or more constructors, each
destructor carries a precondition that the corresponding tester holds, e.g.
`List..head(x)` requires `List..isCons(x)`. For a single-constructor datatype the
tester holds for every value of the type, so no precondition is attached.
-/
def destructorFuncs {T} [BEq T.Identifier] [Inhabited T.IDMeta]
  [Inhabited T.Metadata] (d: LDatatype T.IDMeta) (c: LConstr T.IDMeta) :
  List (LFunc T) :=
  c.args.mapIdx (fun i (name, ty) => mkDestructorFunc d c i name ty true)

/--
Generate unsafe destructor functions (with `!` suffix) without preconditions, e.g.
`List..head!(x)` is partial — `List..head!(Nil)` is undefined.
-/
def unsafeDestructorFuncs {T} [BEq T.Identifier] [Inhabited T.IDMeta] [Inhabited T.Metadata] (d: LDatatype T.IDMeta) (c: LConstr T.IDMeta) : List (LFunc T) :=
  c.args.mapIdx (fun i (name, ty) => mkDestructorFunc d c i name ty false)


---------------------------------------------------------------------

-- Type Factories

/-- A TypeFactory stores datatypes grouped by mutual recursion. -/
@[expose] def TypeFactory := Array (MutualDatatype IDMeta)

instance [DecidableEq IDMeta] : DecidableEq (@TypeFactory IDMeta) :=
  show DecidableEq (Array (MutualDatatype IDMeta)) from inferInstance

instance: ToFormat (@TypeFactory IDMeta) where
  format f :=
    let formatBlock (block : MutualDatatype IDMeta) : Format :=
      match block with
      | [d] => format d
      | ds => f!"mutual {Std.Format.joinSep (ds.map format) Format.line} end"
    Std.Format.joinSep (f.toList.map formatBlock) f!"{Format.line}"

instance [Repr IDMeta] : Repr (@TypeFactory IDMeta) where
  reprPrec f n := reprPrec f.toList n

instance : Inhabited (@TypeFactory IDMeta) where
  default := #[]

def TypeFactory.default : @TypeFactory IDMeta := #[]

/-- Get all datatypes in the TypeFactory as a flat list. -/
def TypeFactory.allDatatypes (t : @TypeFactory IDMeta) : List (LDatatype IDMeta) :=
  t.toList.flatten

/-- Find a datatype by name in the TypeFactory. -/
def TypeFactory.getType (F : @TypeFactory IDMeta) (name : String) : Option (LDatatype IDMeta) :=
  F.allDatatypes.find? (fun d => d.name == name)

/-- The mutual block that declares the datatype `name` in the TypeFactory. -/
def TypeFactory.getBlock? (F : @TypeFactory IDMeta) (name : String) :
    Option (MutualDatatype IDMeta) :=
  F.toList.find? (·.any (·.name == name))

/-- Get all datatype names in the TypeFactory. -/
def TypeFactory.allTypeNames (t : @TypeFactory IDMeta) : List String :=
  t.allDatatypes.map (·.name)

/--
Get all type constructor names referenced in a type.
-/
def getTypeRefs (ty: LMonoTy) : List String :=
  match ty with
  | .tcons n args => n :: args.flatMap getTypeRefs
  | _ => []

/-- Does every type-constructor name in `mty` satisfy `p`? -/
@[expose] def mtyAllTyConsNames (p : String → Bool) (mty : LMonoTy) : Bool :=
  (getTypeRefs mty).all p

/-- Does every type-constructor name in `mtys` satisfy `p`? -/
def mtysAllTyConsNames (p : String → Bool) (mtys : LMonoTys) : Bool :=
  mtys.all (mtyAllTyConsNames p)

/-- The type constructor names in the types of `d`'s constructor fields. -/
def LDatatype.fieldTypeRefs (d : LDatatype IDMeta) : List String :=
  d.constrs.flatMap fun c => c.args.flatMap fun (_, ty) => getTypeRefs ty

/--
Every type-constructor reference in a type, paired with the argument count at
that occurrence.
-/
def getTypeConsArities (ty : LMonoTy) : List (String × Nat) :=
  match ty with
  | .tcons n args => (n, args.length) :: args.flatMap getTypeConsArities
  | .ftvar _ | .bitvec _ => []

/-- Says that `what` `name` (e.g. type constructor `Map`) expects `expected` type arguments but
    was given `actual`. -/
def arityMismatchMsg (what name : String) (expected actual : Nat) : Format :=
  f!"{what} '{name}' expects {expected} type argument(s) but was given {actual}"

/--
Ensures every type referenced in a constructor is a known type, a previously
defined type, or a type in the same mutual block, applied at its declared arity.

`knownArities` maps known type-constructor names to arities; a datatype's arity
is its number of `typeArgs`.
-/
def TypeFactory.validateTypeReferences (t : @TypeFactory IDMeta) (block : MutualDatatype IDMeta) (knownArities : Std.HashMap String Nat) : Except Message Unit := do
  let arities : Std.HashMap String Nat :=
    (t.allDatatypes ++ block).foldl
      (fun acc d => acc.insert d.name d.typeArgs.length) knownArities
  for d in block do
    for c in d.constrs do
      for (_, ty) in c.args do
        for (ref, appliedArity) in getTypeConsArities ty do
          match arities[ref]? with
          | none =>
            throw <| Message.fromFormat f!"Error in datatype {d.name}, constructor {c.name.name}: Undefined type '{ref}'"
          | some declaredArity =>
            if appliedArity != declaredArity then
              throw <| Message.fromFormat f!"Error in datatype {d.name}, constructor {c.name.name}: \
                {arityMismatchMsg "Type constructor" ref declaredArity appliedArity}"

---------------------------------------------------------------------

-- Inhabited types

/-
Because we generate destructors, it is vital to ensure that every datatype
is inhabited. Otherwise, we can have the following:
```
type Empty :=.
type List := Nil | Cons (hd: Empty) (tl: List)
```
The only element of `List` is `Nil`, but we also create the destructor
`hd : List → Empty`, which means `hd Nil` has type `Empty`, contradicting the
fact that `Empty` is uninhabited.

However, checking type inhabitation is complicated for several reasons:
1. Datatypes can refer to other datatypes. E.g. `type Bad = B(x: Empty)` is
uninhabited
2. These dependencies need not be linear. For example,
the following datatypes are uninhabited:
```
type Bad1 := B1(x: Bad2)
type Bad2 := B2(x: Bad1)
```
3. Instantiated type parameters matter: `List Empty` is
inhabited, but `Either Empty Empty` is not. Our check is conservative and will
not allow either of these types.

We determine if all types in a TypeFactory are inhabited simultaneously,
memoizing the results.
-/

/-- Stores whether a type is known to be inhabited -/
abbrev inhabMap : Type := Map String Bool

/-
The termination argument follows from the fact that each time a type symbol
is evaluated, it is added to the `seen` set, which by assumption is a subset
of `adts` (which has no duplicates). Therefore, `adts.size - seen.length`
decreases. `ty_inhab` does not change this value but is
structurally recursive over the type arguments. Thus, we use the lexicographic
measure `(adts.size - seen.length, t.size)`.
-/

/--
A constructor is inhabited if `inhab` accepts all of its argument types.
-/
def constr_inhab (inhab : LMonoTy → StateM inhabMap Bool)
  (c : LConstr IDMeta) : StateM inhabMap Bool :=
  c.args.foldlM (fun accA ty1 => do
    let b1 ← inhab ty1.2
    pure (accA && b1)) true

mutual

/--
Prove that type symbol `ts` is inhabited, assuming
that types `seen` are unknown. All other types are assumed inhabited.
The `List.Nodup` and `⊆` hypotheses are only used to prove termination.
-/
def typesym_inhab (adts: @TypeFactory IDMeta) (seen: List String)
  (hnodup: List.Nodup seen)
  (hsub: seen ⊆ (List.map (fun x => x.name) adts.allDatatypes))
  (ts: String) : StateM inhabMap Bool := do
  -- Check if type is already known to be inhabited
  let m ← get
  match m.find? ts with
  | some b => pure b
  | none =>
    -- If type in `seen`, it is unknown, so we return false
    if hin: List.elem ts seen then pure false
    else
      match ha: adts.getType ts with
      | none => pure true -- Assume all non-datatypes are inhabited
      | some l =>
        have hn: List.Nodup (l.name :: seen) := by
          rw[List.nodup_cons]; constructor
          . have := List.find?_some ha; grind
          . assumption
        have hsub' : (l.name :: seen) ⊆ (List.map (fun x => x.name) adts.allDatatypes) := by
          apply List.cons_subset.mpr
          constructor <;> try assumption
          rw[List.mem_map]; exists l; constructor <;> try grind
          have := List.mem_of_find?_eq_some ha; grind
        -- A datatype is inhabited if it has an inhabited constructor
        let res ← (l.constrs.foldlM (fun accC c => do
          let constrInhab ←
            constr_inhab (ty_inhab adts (l.name :: seen) hn hsub') c
          pure (accC || constrInhab)
          ) false)
        /-
        Type is known: we can add to map
        Only add false if not in a cycle, it may resolve later
        E.g. when checking the `cons` case for `List`, `List` itself is in
        the `seen` set and so will be temporarily marked as uninhabited.
        This should not be memoized.
        -/
        if res || seen.isEmpty then
          let m ← get
          set (m.insert ts res)
        pure res
  termination_by (adts.allDatatypes.length - seen.length, 0)
  decreasing_by
    apply Prod.Lex.left; simp only[List.length]
    have hlen := List.subset_nodup_length hn hsub'
    simp_all; omega

def ty_inhab (adts: @TypeFactory IDMeta) (seen: List String)
  (hnodup: List.Nodup seen) (hsub: seen ⊆  (List.map (fun x => x.name) adts.allDatatypes))
  (t: LMonoTy) : StateM inhabMap Bool :=
  match t with
  | .tcons name args => do
      -- name(args) is inhabited if name is inhabited as a typesym
      -- and all args are inhabited as types (note this is conservative)
      let checkTy ← typesym_inhab adts seen hnodup hsub name
      if checkTy then
        args.foldrM (fun ty acc => do
          let x ← ty_inhab adts seen hnodup hsub ty
          pure (x && acc)
        ) true
      else pure false
  | _ => pure true -- Type variables and bitvectors are inhabited
termination_by (adts.allDatatypes.length - seen.length, t.size)
decreasing_by
  all_goals (
    apply Prod.Lex.right;
    term_by_mem [LMonoTy, LMonoTy.size_lt_of_mem])
end

/--
Prove that ADT with name `a` is inhabited. All other types are assumed inhabited.
-/
def adt_inhab  (adts: @TypeFactory IDMeta) (a: String) : StateM inhabMap Bool
  := typesym_inhab adts [] (by grind) (by grind) a

/--
Check that all datatypes in a mutual block are inhabited, given the full
TypeFactory (which must already contain the block).
-/
def TypeFactory.checkMutualBlockInhab (adts: @TypeFactory IDMeta) (block : MutualDatatype IDMeta) : Except Message Unit :=
  let x := (block.foldlM (fun (x: Option String) (d: LDatatype IDMeta) => do
    match x with
    | some a => pure (some a)
    | none =>
      let b ← adt_inhab adts d.name
      pure (if b then none else some d.name)
  ) none)
  match (StateT.run x []).1 with
  | none => .ok ()
  | some a => .error <| Message.fromFormat f!"Error: datatype {a} not inhabited"

/-- Add a mutual block to the TypeFactory, checking for duplicates,
  inconsistent types, and positivity. -/
def TypeFactory.addMutualBlock (t : @TypeFactory IDMeta) (block : MutualDatatype IDMeta) (knownArities : Std.HashMap String Nat := ∅) : Except Message (@TypeFactory IDMeta) := do
  -- Check for name clashes within block
  validateMutualBlock block
  -- Check for positivity, uniformity, nesting
  checkConstructorArgsWF block
  checkConstructorArgVarsScoped block
  -- Check for duplicate names with existing types
  for d in block do
    match t.getType d.name with
    | some d' => throw <| Message.fromFormat f!"A datatype of name {d.name} already exists! \
                Redefinitions are not allowed.\n\
                Existing Type: {d'}\n\
                New Type:{d}"
    | none => pure ()
  -- Check for consistent type dependencies
  t.validateTypeReferences block knownArities
  let t' : TypeFactory := t.push block
  -- Check that all types in the new block are inhabited
  t'.checkMutualBlockInhab block
  .ok t'

/--
Constructs maps of generated functions for datatype `d`: map of
constructors, testers, destructors, and unsafe destructors in order.
Each maps names to the datatype and constructor AST.
-/
def LDatatype.genFunctionMaps {T: LExprParams} [Inhabited T.IDMeta] [Inhabited T.Metadata] [BEq T.Identifier] (d: LDatatype T.IDMeta) :
  Map String (LDatatype T.IDMeta × LConstr T.IDMeta) ×
  Map String (LDatatype T.IDMeta × LConstr T.IDMeta) ×
  Map String (LDatatype T.IDMeta × LConstr T.IDMeta) ×
  Map String (LDatatype T.IDMeta × LConstr T.IDMeta) :=
  (Map.ofList (d.constrs.map (fun c => (c.name.name, (d, c)))),
   Map.ofList (d.constrs.map (fun c => (c.testerName, (d, c)))),
   Map.ofList (d.constrs.map (fun c =>
      (destructorFuncs d c).map (fun f => (f.name.name, (d, c))))).flatten,
   Map.ofList (d.constrs.map (fun c =>
      (unsafeDestructorFuncs d c).map (fun f => (f.name.name, (d, c))))).flatten)

/--
Generates the Factory (containing eliminators, constructors, testers, and destructors)
for a mutual block of datatypes.
-/
def genBlockFactory {T: LExprParams} [inst: Inhabited T.Metadata] [Inhabited T.IDMeta] [ToFormat T.IDMeta] [BEq T.Identifier]
    (block : MutualDatatype T.IDMeta) : Except Message (@Lambda.Factory T) := do
  if block.isEmpty then return Factory.default
  let elims := elimFuncs block inst.default
  let constrs := block.flatMap (fun d => d.constrs.map (fun c => constrFunc c d))
  let testers := block.flatMap (fun d => d.constrs.map (fun c => testerFunc block d c inst.default))
  let destrs := block.flatMap (fun d => d.constrs.flatMap (fun c => destructorFuncs d c))
  let unsafeDestrs := block.flatMap (fun d => d.constrs.flatMap (fun c => unsafeDestructorFuncs d c))
  Factory.default.tryAddAll (elims ++ constrs ++ testers ++ destrs ++ unsafeDestrs).toArray

/-- The names `genBlockFactory` gives the functions it generates for a mutual
    block: its eliminators, constructors, testers, destructors and unsafe
    destructors. -/
@[expose] def MutualDatatype.generatedFuncNames
    (block : MutualDatatype IDMeta) : List String :=
  block.map (fun d => (elimFuncName d).name) ++
    block.flatMap (fun d => d.constrs.map (fun c => c.name.name)) ++
    block.flatMap (fun d => d.constrs.map (fun c => c.testerName)) ++
    block.flatMap (fun d => d.constrs.flatMap (fun c =>
      c.args.map (fun arg => destructorFuncName d arg.1))) ++
    block.flatMap (fun d => d.constrs.flatMap (fun c =>
      c.args.map (fun arg => unsafeDestructorFuncName d arg.1)))

/--
Generates the Factory (containing all constructor and eliminator functions) for the given `TypeFactory`.
-/
def TypeFactory.genFactory {T: LExprParams} [inst: Inhabited T.Metadata] [Inhabited T.IDMeta] [ToFormat T.IDMeta] [BEq T.Identifier] (t: @TypeFactory T.IDMeta) : Except Message (@Lambda.Factory T) :=
  t.foldlM (init := .default) fun f block => do
    let f' ← genBlockFactory block
    f.addFactory f'

---------------------------------------------------------------------

end -- public section
end Lambda
