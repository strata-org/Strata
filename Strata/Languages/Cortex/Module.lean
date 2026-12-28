/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.AST
public import Strata.Languages.Core.Program

namespace Cortex

public section

open Imperative Lambda

abbrev LBlock := BasicBlock Label IRCmd CortexExpression
abbrev LCFG := DetCFG CortexExpression IRCmd

structure Pass where
  name : String
  run : Program → Except String Program

def Pass.onUnordered (name : String) (run : UnorderedProgram → Except String UnorderedProgram) : Pass where
  name
  run
    | .unordered p => .unordered <$> run p
    | .ordered _ => .error s!"Internal error: pass '{name}' cannot run on an ordered Cortex program"

def mkFvar (n : String) : Expr := .read Core.coreLoc (.var ⟨n, ()⟩) none
def mkOp (n : String) : Expr := .op Core.coreLoc ⟨n, ()⟩ none
def mkApp (f : Expr) (args : List Expr) : Expr := args.foldl (fun acc a => .app Core.coreLoc acc a) f
def mkCall (n : String) (args : List Expr) : Expr := mkApp (mkOp n) args
/-- The type `bool → bool → bool` of a Boolean connective. -/
def boolOpTy : LMonoTy := .arrow .bool (.arrow .bool .bool)
/-- `a && b`, with Core's conjunction `Bool.And` at its type: an expression whose operators all
have a type annotation has a value in the relation, which evaluates by the annotations. -/
def mkAnd (a b : Expr) : Expr := mkApp (.op Core.coreLoc ⟨"Bool.And", ()⟩ (some boolOpTy)) [a, b]
/-- `a || b`, with Core's disjunction `Bool.Or` at its type, as `mkAnd`. -/
def mkOr (a b : Expr) : Expr := mkApp (.op Core.coreLoc ⟨"Bool.Or", ()⟩ (some boolOpTy)) [a, b]
/-- The operator `n` annotated with its type `ty`. -/
@[expose] def mkOpAt (n : String) (ty : LMonoTy) : Expr := .op Core.coreLoc ⟨n, ()⟩ (some ty)
/-- The operator `n`, annotated with its type `ty`, applied to `args`. -/
@[expose] def mkCallAt (n : String) (ty : LMonoTy) (args : List Expr) : Expr :=
  mkApp (mkOpAt n ty) args
/-- `!a`, with `Bool.Not` annotated with its type. -/
@[expose] def mkNot (a : Expr) : Expr := mkCallAt "Bool.Not" (.arrow .bool .bool) [a]
def tt : Expr := .const Core.valueLoc (.boolConst true)
def ff : Expr := .const Core.valueLoc (.boolConst false)
def intLit (i : Int) : Expr := .const Core.valueLoc (.intConst i)
def mono (t : LMonoTy) : LTy := .forAll [] t
def tcon (n : String) : LMonoTy := .tcons n []

namespace Sem

/-- The code of the name `s`: each of its characters after a `\`, then `.`. No code is a proper
prefix of another. -/
@[expose] def escName (s : String) : List Char := s.toList.flatMap (fun c => ['\\', c]) ++ ['.']

mutual
/-- A code of the type `t` from which `t` is read back (`tyCode_inj`): a letter for the
constructor, then the code of a type variable's name (`escName`), the size of a bit vector in
unary, or the code of a type constructor's name followed by the codes of its arguments and `)`. -/
@[expose] def tyCode : LMonoTy → List Char
  | .ftvar a => 'v' :: escName a
  | .bitvec n => 'b' :: List.replicate n '|' ++ ['.']
  | .tcons n args => 'c' :: escName n ++ tyCodes args ++ [')']

/-- The codes of the types `ts`, one after the other. -/
@[expose] def tyCodes : List LMonoTy → List Char
  | [] => []
  | t :: ts => tyCode t ++ tyCodes ts
end

end Sem

/-- A name that `mangle` keeps apart from every other in a plain type (`plainTy`): not empty,
without `$`, and not starting with `bv`, the start of the name of a bit-vector type. -/
@[expose] def mangleAtom (n : String) : Bool :=
  !n.isEmpty && !n.toList.contains '$' && !"bv".toList.isPrefixOf n.toList

/-- A type whose name `mangle` reads back: a bit-vector type, or a chain of type constructors of
one argument with plain names (`mangleAtom`) ending at one without arguments, such as `int`,
`java.lang.String?`, `Array<C>` or `NullableRef<C>` of a class `C` without `$`. -/
@[expose] def plainTy : LMonoTy → Bool
  | .tcons n [] => mangleAtom n
  | .tcons n [a] => mangleAtom n && plainTy a
  | .bitvec _ => true
  | _ => false

/-- The type constructor `n` at the arguments `args` is an array type whose element type is not
plain (`plainTy`): `mangle` names it by its code (`Sem.tyCode`), as `$`-separated names could
name two array types alike, such as `Array<A$B>` of a class `A$B` and `Array<A<B>>`. -/
@[expose] def codedArray (n : String) (args : List LMonoTy) : Bool :=
  n == "Array" && match args with
    | [a] => !plainTy a
    | _ => false

mutual
/-- The name of the type `t` in generated names: a type constructor's name, followed by the
names of its arguments, each after a `$`; an array type whose element type is not plain
(`codedArray`) is `Array$$` followed by its code, so that distinct array types have distinct
names (`mangledName_array_inj`). -/
@[expose] def mangle : LMonoTy → String
  | .tcons n [] => n
  | .tcons n args => if codedArray n args then "Array$$" ++ String.ofList (Sem.tyCode (.tcons n args))
      else n ++ "$" ++ String.intercalate "$" (mangleList args)
  | .bitvec n => s!"bv{n}"
  | .ftvar n => n

/-- `mangle` on each type of a list. -/
@[expose] def mangleList : List LMonoTy → List String
  | [] => []
  | t :: ts => mangle t :: mangleList ts
end

def freshLabel (base : String) (used : List String) : String :=
  if !used.contains base then base else
  let rec go (i : Nat) (fuel : Nat) : String :=
    match fuel with
    | 0 => s!"{base}{i}"
    | fuel + 1 => if used.contains s!"{base}{i}" then go (i + 1) fuel else s!"{base}{i}"
  go 1 (used.length + 1)

mutual
/-- The name that `mangle` gives the type `t`, by structural recursion, so that a proof evaluates
it: a type constructor without arguments is its name, one with arguments its name and the names
of its arguments separated by `$`, and an array type whose element type is not plain
(`codedArray`) `Array$$` followed by its code. -/
@[expose] def mangledName : LMonoTy → String
  | .ftvar n => n
  | .bitvec n => s!"bv{n}"
  | .tcons n [] => n
  | .tcons n (a :: as) => if codedArray n (a :: as)
      then "Array$$" ++ String.ofList (Sem.tyCode (.tcons n (a :: as)))
      else n ++ "$" ++ mangledName a ++ mangledNames as

/-- The names (`mangledName`) of the types `ts`, each after a `$`. -/
@[expose] def mangledNames : List LMonoTy → String
  | [] => ""
  | t :: ts => "$" ++ mangledName t ++ mangledNames ts
end

/-- The name of the constrained type that the type `t` may be: a type name, or, for an array type
`Array<T>`, the name `Array$…` (`mangledName`) of the constrained type over class values that
`LowerCompositesRef` declares for it, so that an array type is read through its constrained base
like a class. -/
def conTyName? (t : LTy) : Option String :=
  match t with
  | .forAll [] (.tcons n []) => some n
  | .forAll [] a@(.tcons "Array" [_]) => some (mangledName a)
  | _ => none

@[expose] def baseOf (cs : List ConstrainedDecl) (name : String) (fuel : Nat := 32) :
    Option LMonoTy :=
  match fuel, cs.find? (·.name == name) with
  | 0, _ => none
  | _, none => none
  | fuel + 1, some c =>
    match c.base with
    | .forAll _ (.tcons b []) => (baseOf cs b fuel).orElse fun _ => some (.tcons b [])
    | .forAll _ t => some t

/-- The temporary that holds the value a field or element write stores, so the value is
checked against the field's or element's type as an assignment before it reaches the heap. -/
def fieldValueVar (n : Nat) : String := s!"$fieldValue{n}"

/-- The declared type of field `f`, which Cortex fields have monomorphic. -/
def fieldMono (p : UnorderedProgram) (f : FieldRef) : Except String LMonoTy :=
  match p.findField? f with
  | some fd => match fd.ty with
    | .forAll [] t => .ok t
    | _ => .error s!"polymorphic field {f.owner}.{f.field}"
  | none => .error s!"unknown field {f.owner}.{f.field}"

/-- The element type that an array command states, which is monomorphic. -/
def elemMono (ty : Core.Expression.Ty) : Except String LMonoTy :=
  match (ty : LTy) with
  | .forAll [] t => .ok t
  | _ => .error "polymorphic array element type"

mutual
/-- `t` with every type constructor `n` without arguments replaced by `f n` when that is
defined. -/
@[expose] def mapMonoTy (f : String → Option LMonoTy) : LMonoTy → LMonoTy
  | .tcons n [] => (f n).getD (.tcons n [])
  | .tcons n args => .tcons n (mapMonoTyList f args)
  | t => t

/-- `mapMonoTy` on each type of a list. -/
@[expose] def mapMonoTyList (f : String → Option LMonoTy) : List LMonoTy → List LMonoTy
  | [] => []
  | t :: ts => mapMonoTy f t :: mapMonoTyList f ts
end

mutual
/-- The type of the values of type `t`: each constrained type of `cs` gives way to its base type,
except inside the element type of an array type. An array type is identified by its element
type, so `Array a` and `Array b` are different types even when `a` and `b` constrain the same
base type. -/
@[expose] def valueTy (cs : List ConstrainedDecl) (t : LMonoTy) : LMonoTy :=
  match t with
  | .tcons n [] => (baseOf cs n).getD t
  | .tcons n args => if (arrayElem? t).isSome then t else .tcons n (valueTyList cs args)
  | t => t

/-- `valueTy` on each type of a list. -/
@[expose] def valueTyList (cs : List ConstrainedDecl) : List LMonoTy → List LMonoTy
  | [] => []
  | t :: ts => valueTy cs t :: valueTyList cs ts
end

/-- The sort `s` with `m` applied to its type, when that type is again a sort; otherwise `s`. -/
@[expose] def mapSort (m : LMonoTy → LMonoTy) (s : LSort) : LSort :=
  (m s.toMonoTy).toSort?.getD s

mutual
/-- Applies `g` to every sort a constant states: the key and value sorts of a map literal, the
element sort of a sequence literal, and the argument sorts and sort of a datatype value, in the
constant and in the constants it is built from. -/
@[expose] def mapConstSorts (g : LSort → LSort) : LConst → LConst
  | .intConst i => .intConst i
  | .strConst c s => .strConst c s
  | .rationalConst r => .rationalConst r
  | .bitvecConst n b => .bitvecConst n b
  | .boolConst b => .boolConst b
  | .mapConst k v d ⟨es⟩ => .mapConst (g k) (g v) (mapConstSorts g d) ⟨mapConstSortsEntries g es⟩
  | .sequenceConst a ⟨es⟩ => .sequenceConst (g a) ⟨mapConstSortsElems g es⟩
  | .dataConst n as s ⟨es⟩ => .dataConst n (as.map g) (g s) ⟨mapConstSortsElems g es⟩

/-- `mapConstSorts` on the keys and values of map entries. -/
@[expose] def mapConstSortsEntries (g : LSort → LSort) :
    List (LConst × LConst) → List (LConst × LConst)
  | [] => []
  | (a, b) :: rest => (mapConstSorts g a, mapConstSorts g b) :: mapConstSortsEntries g rest

/-- `mapConstSorts` on each constant of a list. -/
@[expose] def mapConstSortsElems (g : LSort → LSort) : List LConst → List LConst
  | [] => []
  | a :: rest => mapConstSorts g a :: mapConstSortsElems g rest
end

mutual
/-- Applies `m` to every type annotation of an expression, in the receivers, arrays and indices of
the locations it reads too, and, through `mapSort`, to every sort its constants state. -/
@[expose] def mapExprMonoTys (m : LMonoTy → LMonoTy) : Expr → Expr
  | .const md c => .const md (mapConstSorts (mapSort m) c)
  | .op md o ty => .op md o (ty.map m)
  | .read md l ty => .read md (mapLocExprMonoTys m l) (ty.map m)
  | .abs md n ty e => .abs md n (ty.map m) (mapExprMonoTys m e)
  | .quant md k n ty tr e => .quant md k n (ty.map m) (mapExprMonoTys m tr) (mapExprMonoTys m e)
  | .app md a b => .app md (mapExprMonoTys m a) (mapExprMonoTys m b)
  | .ite md c t e => .ite md (mapExprMonoTys m c) (mapExprMonoTys m t) (mapExprMonoTys m e)
  | .eq md a b => .eq md (mapExprMonoTys m a) (mapExprMonoTys m b)
  | e => e
/-- `mapExprMonoTys` on the receiver, the array and the index of a location. -/
@[expose] def mapLocExprMonoTys (m : LMonoTy → LMonoTy) : Location → Location
  | .var x => .var x
  | .field r f => .field (mapExprMonoTys m r) f
  | .elem a i => .elem (mapExprMonoTys m a) (mapExprMonoTys m i)
  | .stateAt e l => .stateAt (mapExprMonoTys m e) l
end

/-- The Core expression `e` mapped by `f` as a Cortex expression, and `e` itself when the result
is not a Core expression. -/
@[expose] def viaLoc (f : Expr → Expr) (e : Core.CoreExpr) : Core.CoreExpr :=
  (LocExpr.toCore? (f (LocExpr.ofCore e))).getD e

/-- Applies `m` to every type annotation of the expressions of a location, and to its element
type. -/
@[expose] def mapLocMonoTys (m : LMonoTy → LMonoTy) (l : Location) : Location := Location.mapTys m l

mutual
/-- Applies `f` to every subexpression, top down, and keeps the subexpressions that `f` leaves. -/
@[expose] def mapExpr (f : Expr → Option Expr) (e : Expr) : Expr :=
  match f e with
  | some e' => e'
  | none =>
    match e with
    | .read m l ty => .read m (mapLocExprsIn f l) ty
    | .abs m n ty b => .abs m n ty (mapExpr f b)
    | .quant m k n ty tr b => .quant m k n ty (mapExpr f tr) (mapExpr f b)
    | .app m a b => .app m (mapExpr f a) (mapExpr f b)
    | .ite m c t e => .ite m (mapExpr f c) (mapExpr f t) (mapExpr f e)
    | .eq m a b => .eq m (mapExpr f a) (mapExpr f b)
    | e => e
/-- Applies `mapExpr f` to the receiver, the array and the index of a location; a time
binder, read in another state, is kept. -/
@[expose] def mapLocExprsIn (f : Expr → Option Expr) : Location → Location
  | .var x => .var x
  | .field r fl => .field (mapExpr f r) fl
  | .elem a i => .elem (mapExpr f a) (mapExpr f i)
  | .stateAt e l => .stateAt e l
end

/-- Applies `g` to the expressions of a location: the receiver, the array and the index, and the
expression of a location read at a stamp. -/
@[expose] def mapLocExprs (g : Expr → Expr) : Location → Location
  | .var x => .var x
  | .field r f => .field (g r) f
  | .elem a i => .elem (g a) (g i)
  | .stateAt e l => .stateAt (g e) l

/-- The expression `e` with the variables of `σ` replaced by their expressions. -/
@[expose] def substFvars (σ : List (String × Expr)) (e : Expr) : Expr :=
  mapExpr (fun
    | .read _ (.var n) _ => σ.lookup n.name
    | _ => none) e

def atomsFuel (cs : List ConstrainedDecl) (name : String) (e : Expr) :
    Nat → List (Bool × Expr)
  | 0 => []
  | fuel + 1 =>
    match cs.find? (·.name == name) with
    | none => []
    | some c =>
      let here := (c.free, substFvars [(c.binder.name, e)] c.constraint)
      ((conTyName? c.base).map fun b => atomsFuel cs b e fuel).getD [] ++ [here]

def conjoin : List Expr → Option Expr
  | [] => none
  | e :: es => some (es.foldl mkAnd e)

def pred (cs : List ConstrainedDecl) (name : String) (e : Expr)
    (checkedOnly : Bool := false) : Option Expr :=
  conjoin ((atomsFuel cs name e (cs.length + 1)).filter (fun a => !checkedOnly || !a.1) |>.map (·.2))

/-- The constrained type `name` of `cs` and the constrained types it is built on, to a depth of
`fuel`, the type itself first: the types whose constraints `pred cs name` conjoins. -/
def chainFuel (cs : List ConstrainedDecl) : String → Nat → List ConstrainedDecl
  | _, 0 => []
  | n, fuel + 1 =>
    match cs.find? (·.name == n) with
    | none => []
    | some c => c :: ((conTyName? c.base).map (chainFuel cs · fuel)).getD []

/-- The first constrained type of the chain `l` (`chainFuel`) whose constraint and those of the
types it is built on, the rest of the chain, all meet `ok`. -/
def firstOkTy (ok : ConstrainedDecl → Bool) : List ConstrainedDecl → Option String
  | [] => none
  | c :: rest => if (c :: rest).all ok then some c.name else firstOkTy ok rest

/-- The type whose constraint a read of a value of the constrained type `name` from a field or
an element assumes: the first of `name` and the constrained types it is built on whose constraint,
with those of the types it is built on, meets `ok` (`firstOkTy`), the constraints that read no
heap. For a type constrained over a class whose own constraint reads the heap, it is the class,
whose tag and allocation stay true of an object once it is allocated. -/
def readTyOf (cs : List ConstrainedDecl) (ok : ConstrainedDecl → Bool) (name : String) :
    Option String :=
  firstOkTy ok (chainFuel cs name (cs.length + 1))

/-- The expression `e` reads the heap, as a lowering sees it: it names a variable that holds the
heap, whose name starts with `$heap` (`$heap`, or the next reference `$heapNext` and the field maps
`$heap$C.f` of the per-field heap), or it reads a field or an element. -/
def readsHeapSyntax (e : Expr) : Bool :=
  ((LocExpr.fvs e).map (·.name)).any ("$heap".isPrefixOf ·) || e.hasRead

/-- A constraint a read assumes, as a lowering decides it on the syntax (`readsHeapSyntax`): one
that reads no heap, or the constraint of a class of `classes` or of an array type, which states
the tag and the allocation of an object, free. -/
def readOkSyntax (classes : List String) (c : ConstrainedDecl) : Bool :=
  !readsHeapSyntax c.constraint ||
    (c.free && (classes.contains c.name || c.name.startsWith "Array$"))

theorem hasRead_mkApp (f : Expr) (args : List Expr) (hf : f.hasRead = false)
    (ha : ∀ a ∈ args, a.hasRead = false) : (mkApp f args).hasRead = false := by
  unfold mkApp
  induction args generalizing f with
  | nil => exact hf
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (by simp [LocExpr.hasRead, hf, ha a (List.mem_cons_self ..)])
      (fun b hb => ha b (List.mem_cons_of_mem _ hb))

theorem hasRead_mkCall (n : String) (args : List Expr) (ha : ∀ a ∈ args, a.hasRead = false) :
    (mkCall n args).hasRead = false :=
  hasRead_mkApp _ _ rfl ha

theorem hasRead_mapExpr (f : Expr → Option Expr) (hf : ∀ e r, f e = some r → r.hasRead = false) :
    ∀ e : Expr, e.hasRead = false → (mapExpr f e).hasRead = false
  | e, h => by
    cases hfe : f e with
    | some r =>
      have h1 : mapExpr f e = r := by
        unfold mapExpr
        simp [hfe]
      rw [h1]
      exact hf e r hfe
    | none =>
      cases e with
      | read m l ty =>
        cases l with
        | var x => simp [mapExpr, hfe, mapLocExprsIn, LocExpr.hasRead, Location.hasRead]
        | field r fl => simp [LocExpr.hasRead, Location.hasRead] at h
        | elem a i => simp [LocExpr.hasRead, Location.hasRead] at h
        | stateAt e l => simpa [mapExpr, hfe, mapLocExprsIn] using h
      | abs m n ty b =>
        simp only [LocExpr.hasRead] at h
        simpa [mapExpr, hfe, LocExpr.hasRead] using hasRead_mapExpr f hf b h
      | quant m k n ty tr b =>
        simp only [LocExpr.hasRead, Bool.or_eq_false_iff, Cortex.noReads_apply, List.isEmpty_nil,
            Bool.not_true, Bool.or_false] at h
        simp [mapExpr, hfe, LocExpr.hasRead, hasRead_mapExpr f hf tr h.1,
          hasRead_mapExpr f hf b h.2]
      | app m a b =>
        simp only [LocExpr.hasRead, Bool.or_eq_false_iff] at h
        simp [mapExpr, hfe, LocExpr.hasRead, hasRead_mapExpr f hf a h.1,
          hasRead_mapExpr f hf b h.2]
      | ite m c t e =>
        simp only [LocExpr.hasRead, Bool.or_eq_false_iff] at h
        simp [mapExpr, hfe, LocExpr.hasRead, hasRead_mapExpr f hf c h.1.1,
          hasRead_mapExpr f hf t h.1.2, hasRead_mapExpr f hf e h.2]
      | eq m a b =>
        simp only [LocExpr.hasRead, Bool.or_eq_false_iff] at h
        simp [mapExpr, hfe, LocExpr.hasRead, hasRead_mapExpr f hf a h.1,
          hasRead_mapExpr f hf b h.2]
      | const _ _ => simpa [mapExpr, hfe] using h
      | op _ _ _ => simpa [mapExpr, hfe] using h
      | bvar _ _ => simpa [mapExpr, hfe] using h

theorem hasRead_substFvars (σ : List (String × Expr)) (hσ : ∀ p ∈ σ, p.2.hasRead = false)
    (e : Expr) (h : e.hasRead = false) : (substFvars σ e).hasRead = false := by
  refine hasRead_mapExpr _ ?_ e h
  intro e' r hr
  cases e' with
  | read m l ty =>
    cases l with
    | var n =>
      exact hσ _ (List.mem_of_lookup_eq_some (by simpa using hr))
    | field a b => simp at hr
    | elem a b => simp at hr
    | stateAt a b => simp at hr
  | _ => simp at hr

theorem hasRead_conjoin {es : List Expr} {r : Expr} (h : conjoin es = some r)
    (ha : ∀ a ∈ es, a.hasRead = false) : r.hasRead = false := by
  cases es with
  | nil => simp [conjoin] at h
  | cons e es =>
    simp only [conjoin, Option.some.injEq] at h
    subst h
    have key : ∀ (acc : Expr), acc.hasRead = false → ∀ (l : List Expr),
        (∀ a ∈ l, a.hasRead = false) →
        (l.foldl mkAnd acc).hasRead = false := by
      intro acc hacc l
      induction l generalizing acc with
      | nil => intro _; exact hacc
      | cons x rest ih =>
        intro hl
        exact ih _ (hasRead_mkApp _ _ rfl (by
          intro a ha'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
          rcases ha' with rfl | rfl
          · exact hacc
          · exact hl _ (List.mem_cons_self ..)))
          (fun a ha' => hl a (List.mem_cons_of_mem _ ha'))
    exact key e (ha e (List.mem_cons_self ..)) es (fun a h' => ha a (List.mem_cons_of_mem _ h'))

theorem hasRead_atomsFuel (cs : List ConstrainedDecl) (e : Expr)
    (hc : ∀ c ∈ cs, c.constraint.hasRead = false) (he : e.hasRead = false) :
    ∀ (fuel : Nat) (name : String) (a : Bool × Expr), a ∈ atomsFuel cs name e fuel →
      a.2.hasRead = false
  | 0, name, a, h => by simp [atomsFuel] at h
  | fuel + 1, name, a, h => by
    simp only [atomsFuel] at h
    split at h
    · simp at h
    · rename_i c hfind
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · cases hb : conTyName? c.base with
        | none => simp [hb] at h
        | some b =>
          simp only [hb, Option.map_some, Option.getD_some] at h
          exact hasRead_atomsFuel cs e hc he fuel b a h
      · subst h
        exact hasRead_substFvars _ (by simpa using he) _ (hc c (List.mem_of_find?_eq_some hfind))

theorem hasRead_pred (cs : List ConstrainedDecl) (name : String) (e : Expr) (co : Bool)
    (hc : ∀ c ∈ cs, c.constraint.hasRead = false) (he : e.hasRead = false) {r : Expr}
    (h : pred cs name e (checkedOnly := co) = some r) : r.hasRead = false := by
  refine hasRead_conjoin h ?_
  intro a ha
  simp only [List.mem_map, List.mem_filter] at ha
  obtain ⟨a', ⟨ha', -⟩, rfl⟩ := ha
  exact hasRead_atomsFuel cs e hc he _ name a' ha'

def mapExprOrNondet (g : Expr → Expr) : ExprOrNondet CortexExpression → ExprOrNondet CortexExpression
  | .det e => .det (g e)
  | .nondet => .nondet

def mapBaseCmd (g : Expr → Expr) (t : LTy → LTy) : Cmd CortexExpression → Cmd CortexExpression
  | .init x ty e md => .init x (t ty) (mapExprOrNondet g e) md
  | .set x e md => .set (mapLocExprs g x) (mapExprOrNondet g e) md
  | .assert l b md => .assert l (g b) md
  | .check l b md => .check l (g b) md
  | .assume l b md => .assume l (g b) md
  | .cover l b md => .cover l (g b) md

/-- Applies `g` to the expressions of a command, `t` to its types, `elem` to the element type
that an array command states and `test` to the type that a type test states. -/
def mapCmd (g : Expr → Expr) (t elem : LTy → LTy) (test : LTy → LTy := t) : IRCmd → IRCmd
  | .cmd c => .cmd (mapBaseCmd g t c)
  | .cast x ty e m md => .cast x ty (g e) m md
  | .new x ty is md => .new x ty (is.map fun (r, e) => (r, g e)) md
  | .instanceOf x o ty md => .instanceOf x (g o) (test ty) md
  | .newArray x ty len md => .newArray x (elem ty) (g len) md
  | .readElem x a i ty md => .readElem x (g a) (g i) (elem ty) md
  | .writeElem a i v ty md => .writeElem (g a) (g i) (g v) (elem ty) md
  | .arrayLength x a md => .arrayLength x (g a) md
  | .instanceOfComponent x o a md => .instanceOfComponent x (g o) (g a) md
  | .call lhs p args md => .call lhs p (args.map g) md
  | .virtualCall lhs o meth args md => .virtualCall lhs o meth (args.map g) md
  | .throw e md => .throw (g e) md
  | .snapshot l md => .snapshot l md

def mapCmdExprs (g : Expr → Expr) (t : LTy → LTy) : IRCmd → IRCmd := mapCmd g t t t

/-- Applies `g` to the condition of a transfer (`TransferCmd.mapGuard`). -/
abbrev mapTransfer (g : Expr → Expr) (t : TransferCmd Label CortexExpression) :
    TransferCmd Label CortexExpression :=
  t.mapGuard g

def mapBlock (h : IRCmd → List IRCmd) (g : Expr → Expr) (b : LBlock) : LBlock :=
  { b with cmds := b.cmds.flatMap h, transfer := b.transfer.mapGuard g,
           md := b.md.mapExprs g }

def mapBody (h : IRCmd → List IRCmd) (g : Expr → Expr) (b : Body) : Body :=
  { b with
    cfg := { b.cfg with blocks := b.cfg.blocks.map fun (l, blk) => (l, mapBlock h g blk) }
    invariants := b.invariants.map fun inv => { inv with invariants := inv.invariants.map fun (n, e) => (n, g e) } }

/-- `f` with `g` applied to each of its expressions: its body, axioms, preconditions and measure. -/
def mapFunctionExprs (g : Core.CoreExpr → Core.CoreExpr) (f : LFunc Core.CoreLParams) : LFunc Core.CoreLParams :=
  { f with body := f.body.map g, axioms := f.axioms.map g,
           preconditions := f.preconditions.map fun pre => { pre with expr := g pre.expr },
           measure := f.measure.map g }

/-- Applies `m` to every type of the program outside its datatypes, the conditions of the
preconditions and postconditions included, and to every type of its functions (inputs, output,
body, axioms, preconditions and measure); `elem` to the element type that an array command
states and `test` to the type that a type test states. -/
def mapProgramMonoTys (m : LMonoTy → LMonoTy) (elem : LMonoTy → LMonoTy)
    (test : LMonoTy → LMonoTy := m) (p : UnorderedProgram) : UnorderedProgram :=
  let t := mapLTyTys m
  let g := mapExprMonoTys m
  let params := fun (ps : List (Core.Expression.Ident × LTy)) => ps.map fun (x, ty) => (x, t ty)
  { p with
    composites := p.composites.map fun c =>
      { c with fields := c.fields.map fun fd => { fd with ty := t fd.ty } }
    constrained := p.constrained.map fun c => { c with base := t c.base, constraint := g c.constraint }
    globals := params p.globals
    globalInit := p.globalInit.map (mapBaseCmd g t)
    procedures := p.procedures.map fun pr =>
      { pr with
        inputs := params pr.inputs
        outputs := params pr.outputs
        requires := pr.requires.map fun pre => { pre with cond := g pre.cond }
        ensures := pr.ensures.map fun post => { post with cond := g post.cond }
        body := pr.body.map (mapBody (fun c => [mapCmd g t (mapLTyTys elem) (mapLTyTys test) c]) g) }
    functions := p.functions.map fun f =>
      { mapFunctionExprs (viaLoc g) f with
        inputs := f.inputs.map fun (x, ty) => (x, m ty), output := m f.output } }

/-- The conditions of the preconditions and postconditions of the procedures of `p`. -/
@[expose] def UnorderedProgram.contractExprs (p : UnorderedProgram) : List Expr :=
  p.procedures.flatMap fun pr => pr.requires.map (·.cond) ++ pr.ensures.map (·.cond)

/-- The expressions of the bodies of the functions of `p`. -/
@[expose] def UnorderedProgram.funcExprs (p : UnorderedProgram) : List Expr :=
  p.functions.flatMap fun f => f.body.toList.map LocExpr.ofCore

/-- Applies `g` to every expression of the procedures of the program, of its constrained types and
of its global initializers. -/
def UnorderedProgram.mapExprs (g : Expr → Expr) (p : UnorderedProgram) : UnorderedProgram :=
  { p with
    constrained := p.constrained.map fun c => { c with constraint := g c.constraint }
    globalInit := p.globalInit.map (mapBaseCmd g id)
    procedures := p.procedures.map fun pr =>
      { pr with
        requires := pr.requires.map fun pre => { pre with cond := g pre.cond }
        ensures := pr.ensures.map fun post => { post with cond := g post.cond }
        body := pr.body.map (mapBody (fun c => [mapCmdExprs g id c]) g) } }

def mapConstrTys (m : LMonoTy → LMonoTy) (c : LConstr Unit) : LConstr Unit :=
  { c with args := c.args.map fun (n, ty) => (n, m ty) }

def mapDatatypeTys (m : LMonoTy → LMonoTy) (dt : LDatatype Unit) : LDatatype Unit where
  name := dt.name
  typeArgs := dt.typeArgs
  constrs := dt.constrs.map (mapConstrTys m)
  constrs_ne := by have := dt.constrs_ne; simpa using this

/-- Applies `m` to every type of the program, `elem` to the element type that an array command
states and `test` to the type that a type test states. -/
def UnorderedProgram.mapMonoTys (m : LMonoTy → LMonoTy) (elem : LMonoTy → LMonoTy := m)
    (test : LMonoTy → LMonoTy := m) (p : UnorderedProgram) : UnorderedProgram :=
  { mapProgramMonoTys m elem test p with datatypes := p.datatypes.map (mapDatatypeTys m) }

def UnorderedProgram.mapTys (f : String → Option LMonoTy) (p : UnorderedProgram) : UnorderedProgram :=
  p.mapMonoTys (mapMonoTy f)

def UnorderedProgram.mapProcedures (f : Procedure → Procedure) (p : UnorderedProgram) : UnorderedProgram :=
  { p with procedures := p.procedures.map f }

/-- `e` with each read of a variable `x` outside `ent` that a binder `entry` binds (`atEntry`
for the outermost reads) read at `current` instead, `x@current`: in a procedure whose inputs and
globals are `ent`, `x` has no entry value (a local, or an output that is not an input). -/
partial def currentOutsideEntry (ent : List String) (atEntry : Bool) : Expr → Expr
  | e@(.read m (.var x) _) =>
    if atEntry && !ent.contains x.name then .read m (.stateAt e .current) none else e
  | .read m (.field o f) ty => .read m (.field (currentOutsideEntry ent atEntry o) f) ty
  | .read m (.elem a i) ty =>
    .read m (.elem (currentOutsideEntry ent atEntry a) (currentOutsideEntry ent atEntry i)) ty
  | .read m (.stateAt x t) ty =>
    .read m (.stateAt (currentOutsideEntry ent (t matches .entry) x) t) ty
  | .abs m n ty b => .abs m n ty (currentOutsideEntry ent atEntry b)
  | .quant m k n ty tr b =>
    .quant m k n ty (currentOutsideEntry ent atEntry tr) (currentOutsideEntry ent atEntry b)
  | .app m a b => .app m (currentOutsideEntry ent atEntry a) (currentOutsideEntry ent atEntry b)
  | .eq m a b => .eq m (currentOutsideEntry ent atEntry a) (currentOutsideEntry ent atEntry b)
  | .ite m c a b => .ite m (currentOutsideEntry ent atEntry c) (currentOutsideEntry ent atEntry a)
      (currentOutsideEntry ent atEntry b)
  | e => e

/-- `p` with each read under a binder `entry` of a variable without an entry value read at
`current` (`currentOutsideEntry`), as `old(e)` of an input language reads such a variable. -/
def UnorderedProgram.currentOutsideEntry (p : UnorderedProgram) : UnorderedProgram :=
  let gs := p.globals.map (·.1.name)
  p.mapProcedures fun q =>
    let g := Cortex.currentOutsideEntry (q.inputs.map (·.1.name) ++ gs) false
    { q with ensures := q.ensures.map fun post => { post with cond := g post.cond },
             body := q.body.map (mapBody (fun c => [mapCmdExprs g id c]) g) }

def UnorderedProgram.refuseVirtualCalls (p : UnorderedProgram) (pass : String) : Except String Unit :=
  if p.hasVirtualCall then .error s!"Cortex `virtualCall` must be lowered by LowerDispatch before {pass}"
  else .ok ()

def Body.refuseHandlers (b : Body) (stage : String) : Except String Unit :=
  if b.handlers.isEmpty then .ok ()
  else .error s!"exception handlers must be lowered before {stage}"

/-- The variables that a command declares or assigns. -/
def assignedNames : IRCmd → List String
  | .cmd (.init x ..) | .cast x .. => [x.name]
  | .cmd (.set x ..) => x.assigned.map (·.name)
  | .call lhs .. | .virtualCall lhs .. => lhs.map (·.name)
  | .new x .. | .instanceOf x .. => [x.name]
  | .newArray x .. | .readElem x .. | .arrayLength x .. | .instanceOfComponent x .. => [x.name]
  | _ => []

/-- The variables that the commands of `b` declare or assign. -/
def Body.assignedNames (b : Body) : List String :=
  b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.flatMap Cortex.assignedNames

def Body.maxFresh (b : Body) : Nat := b.cfg.blocks.length

/-- The procedure is abstract: it has no body, or an opaque one (`Body.isOpaque`). A call of an
abstract procedure takes its contract, as Core's `call_abstract_sem`. -/
@[expose] def Procedure.isAbstract (p : Procedure) : Bool :=
  match p.body with
  | none => true
  | some b => b.isOpaque

/-- The names among `gs` that the contract of `p` reads: those its preconditions and
postconditions mention, `old g` included, but for a name of a parameter of `p`, which shadows
the global. These are the globals a call of an abstract procedure with a `modifies` clause
needs besides those of the clause. -/
@[expose] def Procedure.contractReads (p : Procedure) (gs : List String) : List String :=
  let conds := p.requires.map (·.cond) ++ p.ensures.map (·.cond)
  let params := (p.inputs ++ p.outputs).map (·.1.name)
  gs.filter fun g => !params.contains g && conds.any fun e =>
    let vs := (HasFvars.getFvars (P := CortexExpression) e).map (·.name)
    vs.contains g || vs.contains (Core.CoreIdent.mkOld g).name

/-- The globals among `gs` that `p` may write by its `modifies` clause: all of them when it has
none. -/
@[expose] def Procedure.modifiesOf (p : Procedure) (gs : List String) : List String :=
  match p.modifies with
  | none => gs
  | some ms => gs.filter fun g => ms.any (·.name == g)

/-- `p` with the globals `gs` added to its `modifies` clause, if it has one. A pass that holds
the heap in globals adds them: a clause frames the program's globals only, and the heap stays
open. -/
@[expose] def Procedure.addModifies (p : Procedure) (gs : List Core.Expression.Ident) :
    Procedure :=
  { p with modifies := p.modifies.map (· ++ gs) }

end

end Cortex

/-! ## The names of a program

The names a program declares, and the operator and type names it uses, for the passes that
reserve names. -/

namespace Cortex.ProgramNames

open Imperative Lambda

public section

/-- The names a program declares: its types, datatype constructors and testers, functions,
procedures and globals. -/
def declared (p : UnorderedProgram) : List String :=
  p.composites.map (·.name) ++ p.constrained.map (·.name) ++ p.datatypes.map (·.name) ++
    p.datatypes.flatMap (fun d => d.constrs.flatMap fun c => [c.name.name, c.testerName]) ++
    p.opaqueTypes.map (·.name) ++ p.functions.map (·.name.name) ++
    p.procedures.map (·.name) ++ p.globals.map (·.1.name)

mutual
/-- The type names of a type. -/
@[expose] def ofMono : LMonoTy → List String
  | .tcons n args => n :: ofMonoList args
  | _ => []

/-- The type names of the types of a list. -/
@[expose] def ofMonoList : List LMonoTy → List String
  | [] => []
  | t :: ts => ofMono t ++ ofMonoList ts
end

/-- The type names of a type scheme. -/
def ofTy : LTy → List String
  | .forAll _ m => ofMono m

mutual
/-- The operator names of an expression and the type names of its annotations. -/
@[expose] def ofExpr : Expr → List String
  | .op _ o ty => o.name :: (ty.map ofMono).getD []
  | .read _ l ty => ofLocation l ((ty.map ofMono).getD [])
  | .abs _ _ ty b => (ty.map ofMono).getD [] ++ ofExpr b
  | .quant _ _ _ ty tr b => (ty.map ofMono).getD [] ++ ofExpr tr ++ ofExpr b
  | .app _ a b | .eq _ a b => ofExpr a ++ ofExpr b
  | .ite _ c t e => ofExpr c ++ ofExpr t ++ ofExpr e
  | _ => []
/-- The names of a read of the location `l`, after the type names `tys` of its annotation. -/
@[expose] def ofLocation : Location → List String → List String
  | .field o r, tys => r.owner :: (tys ++ ofExpr o)
  | .elem a i, tys => tys ++ ofExpr a ++ ofExpr i
  | .stateAt e _, tys => tys ++ ofExpr e
  | .var _, tys => tys
end

/-- The expressions of a command. -/
def cmdExprs : IRCmd → List Expr
  | .cmd (.init _ _ (.det e) _) => [e]
  | .cmd (.set l (.det e) _) => l.exprs ++ [e]
  | .cmd (.init _ _ .nondet _) => []
  | .cmd (.set l .nondet _) => l.exprs
  | .cmd (.event _ _ e _) => [e]
  | .cast _ _ e _ _ | .instanceOf _ e _ _ | .newArray _ _ e _
  | .arrayLength _ e _ | .throw e _ => [e]
  | .readElem _ a b _ _ | .instanceOfComponent _ a b _ => [a, b]
  | .writeElem a i v _ _ => [a, i, v]
  | .call _ _ args _ | .virtualCall _ _ _ args _ => args
  | .new _ _ is _ => is.map Prod.snd
  | .snapshot _ _ => []

/-- The operator and type names a command uses. -/
def ofCmd (c : IRCmd) : List String :=
  (cmdExprs c).flatMap ofExpr ++ match c with
    | .cmd (.init _ ty _ _) | .instanceOf _ _ ty _ | .newArray _ ty _ _ | .readElem _ _ _ ty _
    | .writeElem _ _ _ ty _ => ofTy ty
    | .cast _ t _ _ _ | .new _ t _ _ | .virtualCall _ t _ _ _ => [t]
    | .writeField _ r _ _ => [r.owner]
    | .cmd (.set _ _ _) | .cmd (.event _ _ _ _)
    | .arrayLength _ _ _ | .instanceOfComponent _ _ _ _ | .call _ _ _ _ | .throw _ _ => []
    | .snapshot _ _ => []

/-- The operator and type names a program uses: in its declarations, its contracts and its
bodies, the expressions of the blocks' metadata and the loop invariants included. -/
def used (p : UnorderedProgram) : List String :=
  p.composites.flatMap (fun c => c.extending ++ c.fields.flatMap (ofTy ·.ty)) ++
    p.constrained.flatMap (fun c => ofTy c.base ++ ofExpr c.constraint ++
      (c.witness.map ofExpr).getD []) ++
    p.globals.flatMap (ofTy ·.2) ++ p.globalInit.flatMap (ofCmd ∘ .cmd) ++
    p.datatypes.flatMap (fun d => d.constrs.flatMap fun k => k.args.flatMap (ofMono ·.2)) ++
    p.functions.flatMap (fun f => f.inputs.flatMap (ofMono ·.2) ++ ofMono f.output ++
      (f.toFunc.exprs.map LocExpr.ofCore).flatMap ofExpr) ++
    p.procedures.flatMap fun pr =>
      (pr.inputs ++ pr.outputs).flatMap (ofTy ·.2) ++ pr.throws.toList ++
        pr.requires.flatMap (ofExpr ·.cond) ++ pr.ensures.flatMap (ofExpr ·.cond) ++
        ((pr.body.map fun b => b.cfg.blocks.flatMap (fun (_, blk) => blk.cmds.flatMap ofCmd ++
          blk.md.exprs.flatMap ofExpr ++ match blk.transfer with
          | .condGoto c _ _ _ => ofExpr c
          | .finish _ | .nondetGoto .. => []) ++ b.handlers.flatMap (·.catchType.toList) ++
          b.invariants.flatMap (·.invariants.flatMap (ofExpr ·.2))).getD [])

/-- The operator names a program declares: its datatype constructors and testers and its
functions. -/
def declaredOps (p : UnorderedProgram) : List String :=
  p.datatypes.flatMap (fun d => d.constrs.flatMap fun c => [c.name.name, c.testerName]) ++
    p.functions.map (·.name.name)

mutual
/-- The operator names of an expression. -/
@[expose] def opsOfExpr : Expr → List String
  | .op _ o _ => [o.name]
  | .read _ l _ => opsOfLocation l
  | .abs _ _ _ b => opsOfExpr b
  | .quant _ _ _ _ tr b => opsOfExpr tr ++ opsOfExpr b
  | .app _ a b | .eq _ a b => opsOfExpr a ++ opsOfExpr b
  | .ite _ c t e => opsOfExpr c ++ opsOfExpr t ++ opsOfExpr e
  | _ => []
/-- The operator names of the receiver, the array and the index of a location. -/
@[expose] def opsOfLocation : Location → List String
  | .field o _ => opsOfExpr o
  | .elem a i => opsOfExpr a ++ opsOfExpr i
  | .stateAt e _ => opsOfExpr e
  | .var _ => []
end

/-- The operator names a program uses: those of the expressions `used` reads. -/
def usedOps (p : UnorderedProgram) : List String :=
  let ofCmd (c : IRCmd) := (cmdExprs c).flatMap opsOfExpr
  p.constrained.flatMap (fun c => opsOfExpr c.constraint ++ (c.witness.map opsOfExpr).getD []) ++
    p.globalInit.flatMap (ofCmd ∘ .cmd) ++
    p.functions.flatMap (fun f => (f.toFunc.exprs.map LocExpr.ofCore).flatMap opsOfExpr) ++
    p.procedures.flatMap fun pr =>
      pr.requires.flatMap (opsOfExpr ·.cond) ++ pr.ensures.flatMap (opsOfExpr ·.cond) ++
        ((pr.body.map fun b => b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.flatMap ofCmd ++
          blk.md.exprs.flatMap opsOfExpr ++ match blk.transfer with
          | .condGoto c _ _ _ => opsOfExpr c
          | .finish _ | .nondetGoto .. => []).getD [])

end

end Cortex.ProgramNames
