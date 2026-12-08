/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Util.Tactics
public import Strata.DL.Str.Carrier
public import Strata.DL.Lambda.NamePrefixes
public meta import Lean.Elab.Term.TermElabM
import Std.Data.DTreeMap -- shake: keep
import Std.Tactic.BVDecide -- shake: keep

/-! ## Formalization of Mono- and Poly- Types in Lambda

We implement a Hindley-Milner type system for expressions in Lambda, which means
that we can infer the types of unannotated `LExpr`s. Note that at this time, we
do not have `let`s in `LExpr`, so we do not tackle let-polymorphism yet.
-/

---------------------------------------------------------------------

namespace Lambda
open Std (ToFormat Format format)


public section

/-- Type identifiers. For now, these are just strings. -/
abbrev TyIdentifier := String

instance : Coe String TyIdentifier where
  coe := id

/-- Monomorphic types in Lambda. Note that all free type variables (`.ftvar`)
are implicitly universally quantified.  -/
inductive LMonoTy : Type where
  /-- A type variable. -/
  | ftvar (name : TyIdentifier)
  /-- A type constructor. -/
  | tcons (name : String) (args : List LMonoTy)
  /-- A bit vector type. This is a special case so that it can be parameterized
  by a size. -/
  | bitvec (size : Nat)
  deriving Inhabited, Repr, Hashable

abbrev LMonoTys := List LMonoTy

@[expose, match_pattern]
def LMonoTy.bool : LMonoTy :=
  .tcons "bool" []

@[expose, match_pattern]
def LMonoTy.int : LMonoTy :=
  .tcons "int" []

@[expose, match_pattern]
def LMonoTy.real : LMonoTy :=
  .tcons "real" []

@[expose, match_pattern]
def LMonoTy.bv1 : LMonoTy :=
  .bitvec 1

@[expose, match_pattern]
def LMonoTy.bv8 : LMonoTy :=
  .bitvec 8

@[expose, match_pattern]
def LMonoTy.bv16 : LMonoTy :=
  .bitvec 16

@[expose, match_pattern]
def LMonoTy.bv32 : LMonoTy :=
  .bitvec 32

@[expose, match_pattern]
def LMonoTy.bv64 : LMonoTy :=
  .bitvec 64

@[expose, match_pattern]
def LMonoTy.string : LMonoTy :=
  .tcons "string" []

/-- The type of the code-point strings (`Strata.Str.Carrier.codePoints`), Core's `cpString`. -/
@[expose, match_pattern]
def LMonoTy.cpString : LMonoTy :=
  .tcons "cpString" []

/-- The type of the UTF-16 unit strings (`Strata.Str.Carrier.units`), Core's `u16String`. -/
@[expose, match_pattern]
def LMonoTy.u16String : LMonoTy :=
  .tcons "u16String" []

/-- The type of the byte strings (`Strata.Str.Carrier.bytes`), Core's `u8String`. -/
@[expose, match_pattern]
def LMonoTy.u8String : LMonoTy :=
  .tcons "u8String" []

/-- The type of the 32-bit unit strings (`Strata.Str.Carrier.units32`), Core's `u32String`. -/
@[expose, match_pattern]
def LMonoTy.u32String : LMonoTy :=
  .tcons "u32String" []

/-- The name of the type of the strings of carrier `c`. SMT-LIB's strings keep the name
    `string` (Core writes the type `smtString`). -/
@[expose]
def strTyName : Strata.Str.Carrier → String
  | .smt => "string"
  | .codePoints => "cpString"
  | .units => "u16String"
  | .bytes => "u8String"
  | .units32 => "u32String"

/-- The name of the type of the strings of a carrier is one of the five string type names, and
    determines the carrier. Kept beside `strTyName`, as a `simp` lemma, so that every file that
    unfolds the string type names has it, not only those importing `LTyProps`. -/
@[simp] theorem strTyName_eq_iff (c : Strata.Str.Carrier) (n : String) :
    strTyName c = n ↔ (c = .smt ∧ n = "string") ∨ (c = .codePoints ∧ n = "cpString") ∨
      (c = .units ∧ n = "u16String") ∨ (c = .bytes ∧ n = "u8String") ∨
      (c = .units32 ∧ n = "u32String") := by
  cases c <;> simp [strTyName, eq_comm]

/-- A name equals the type name of the strings of carrier `c` exactly when it is the one of
    the five string type names that belongs to `c` (`strTyName_eq_iff` with the name on the left). -/
@[simp] theorem eq_strTyName_iff (c : Strata.Str.Carrier) (n : String) :
    n = strTyName c ↔ (c = .smt ∧ n = "string") ∨ (c = .codePoints ∧ n = "cpString") ∨
      (c = .units ∧ n = "u16String") ∨ (c = .bytes ∧ n = "u8String") ∨
      (c = .units32 ∧ n = "u32String") := by
  rw [eq_comm]; exact strTyName_eq_iff c n

/-- The type of the strings of carrier `c`. -/
@[expose]
def LMonoTy.strOf (c : Strata.Str.Carrier) : LMonoTy :=
  .tcons (strTyName c) []

/-- The carrier whose strings have the type named `n`, if there is one. -/
@[expose]
def strCarrierOfTyName? : String → Option Strata.Str.Carrier
  | "string" => some .smt
  | "cpString" => some .codePoints
  | "u16String" => some .units
  | "u8String" => some .bytes
  | "u32String" => some .units32
  | _ => none

@[expose, match_pattern]
def LMonoTy.arrow (t1 t2 : LMonoTy) : LMonoTy :=
  .tcons "arrow" [t1, t2]

def LMonoTy.mkArrow (mty : LMonoTy) (mtys : LMonoTys) : LMonoTy :=
  match mtys with
  | [] => mty
  | m :: mrest =>
    let mrest' := LMonoTy.mkArrow m mrest
    .arrow mty mrest'

/--
Create an iterated arrow type where `mty` is the return type
-/
def LMonoTy.mkArrow' (mty : LMonoTy) (mtys : LMonoTys) : LMonoTy :=
  match mtys with
  | [] => mty
  | m :: mrest => .arrow m (LMonoTy.mkArrow' mty mrest)

@[simp] theorem LMonoTy.mkArrow'_nil (τ : LMonoTy) : LMonoTy.mkArrow' τ [] = τ := by
  simp [LMonoTy.mkArrow']

@[simp] theorem LMonoTy.mkArrow'_cons (τ m : LMonoTy) (ms : LMonoTys) :
    LMonoTy.mkArrow' τ (m :: ms) = .arrow m (LMonoTy.mkArrow' τ ms) := by
  simp [LMonoTy.mkArrow']

/-- The result type of the type of a function of `n` arguments. -/
@[expose] def LMonoTy.arrowResult : Nat → LMonoTy → LMonoTy
  | n + 1, .tcons "arrow" [_, t] => LMonoTy.arrowResult n t
  | _, t => t

mutual
def LMonoTy.destructArrow (mty : LMonoTy) : LMonoTys :=
  match mty with
  | .tcons "arrow" (t1 :: trest) =>
    t1 :: LMonoTys.destructArrow trest
  | _ => [mty]

def LMonoTys.destructArrow (mtys : LMonoTys) : LMonoTys :=
  match mtys with
  | [] => []
  | mty :: mrest =>
    let mtys := LMonoTy.destructArrow mty
    let mrest_tys := LMonoTys.destructArrow mrest
    mtys ++ mrest_tys
end

def LMonoTy.getArrowArgs (t: LMonoTy) : List LMonoTy :=
  match t with
  | .arrow t1 t2 => t1 :: t2.getArrowArgs
  | _ => []

/-- Peel at most `n` argument types off a curried arrow type, returning them
    with what remains: `splitArrows 1 (a → b → c) = ([a], b → c)`. -/
def LMonoTy.splitArrows : Nat → LMonoTy → LMonoTys × LMonoTy
  | n + 1, .tcons "arrow" [dom, cod] =>
    let (doms, res) := LMonoTy.splitArrows n cod
    (dom :: doms, res)
  | _, ty => ([], ty)

/-- Return `some (dom, cod)` if the type is an arrow, `none` otherwise. -/
def LMonoTy.isArrow : LMonoTy → Option (LMonoTy × LMonoTy)
  | .tcons "arrow" [dom, cod] => some (dom, cod)
  | _ => none

/-- Checks if the type contains an arrow (function type) at any depth. -/
def LMonoTy.containsArrow : LMonoTy → Bool
  | .tcons "arrow" _ => true
  | .tcons _ args => args.attach.any (fun x => LMonoTy.containsArrow x.1)
  | .ftvar _ | .bitvec _ => false
  termination_by t => SizeOf.sizeOf t
  decreasing_by cases x; term_by_mem

@[simp] theorem LMonoTy.isArrow_arrow (t1 t2 : LMonoTy) :
    (LMonoTy.arrow t1 t2).isArrow = some (t1, t2) := by
  simp [LMonoTy.arrow, isArrow]

/--
Polymorphic type schemes in Lambda.
-/
inductive LTy : Type where
  /-- A type containing universally quantified type variables. -/
  | forAll (vars : List TyIdentifier) (ty : LMonoTy)
  deriving Inhabited, Repr

abbrev LTys := List LTy

/-- The placeholder that stands for an erased type. -/
@[expose] def LMonoTy.erased : LMonoTy := .ftvar ""

/-- The placeholder that stands for an erased type scheme. -/
@[expose] def LTy.erased : LTy := .forAll [] LMonoTy.erased

/-- Apply a function to the body of a type scheme. -/
@[expose] def mapLTyTys (f : LMonoTy → LMonoTy) : LTy → LTy
  | .forAll vs mty => .forAll vs (f mty)

/-- Does the body of a type scheme satisfy `p`? -/
def allLTyTys (p : LMonoTy → Bool) : LTy → Bool
  | .forAll _ mty => p mty

---------------------------------------------------------------------

/--
Induction rule for `LMonoTy`.

Lean's default `induction` tactic does not support nested or mutual inductive
types. So we define our own induction principle below.
-/
@[induction_eliminator]
theorem LMonoTy.induct {P : LMonoTy → Prop}
  (ftvar : ∀f, P (.ftvar f))
  (bitvec : ∀n, P (.bitvec n))
  (tcons : ∀name args, (∀ ty ∈ args, P ty) → P (.tcons name args)) :
  ∀ ty, P ty := by
  intro n
  apply LMonoTy.rec <;> try assumption
  case nil => simp
  case cons =>
    intro head tail h_head h_tail
    simp_all
  done

mutual
/--
Compute the size of `ty` as a tree.
-/
@[simp]
def LMonoTy.size (ty : LMonoTy) : Nat :=
  match ty with
  | .ftvar _ => 1
  | .tcons _ args => 1 + LMonoTys.size args
  | .bitvec _ => 1

@[simp]
def LMonoTys.size (args : LMonoTys) : Nat :=
    match args with
    | [] => 0
    | t :: rest => LMonoTy.size t + LMonoTys.size rest
end

/--
Boolean equality for `LMonoTy`.
-/
def LMonoTy.BEq (x y : LMonoTy) : Bool :=
  match x, y with
  | .ftvar i, .ftvar j => i == j
  | .bitvec i, .bitvec j => i == j
  | .tcons i1 j1, .tcons i2 j2 =>
    i1 == i2 && j1.length == j2.length && go j1 j2
  | _, _ => false
  where go j1 j2 :=
  match j1, j2 with
  | [], _ => true
  | _, [] => true
  | x :: xrest, y :: yrest =>
    LMonoTy.BEq x y && go xrest yrest

@[simp]
theorem LMonoTy.BEq_refl : LMonoTy.BEq ty ty := by
  induction ty with
  | ftvar i => simp only [LMonoTy.BEq, BEq.rfl]
  | bitvec n => simp only [LMonoTy.BEq, BEq.rfl]
  | tcons name args ih =>
    simp only [LMonoTy.BEq, BEq.rfl, Bool.true_and]
    induction args with
    | nil => simp only [LMonoTy.BEq.go]
    | cons head tail ih' =>
      simp only [List.mem_cons, forall_eq_or_imp] at ih
      simp only [LMonoTy.BEq.go, Bool.and_eq_true]
      exact ⟨ih.1, ih' ih.2⟩

/-- Soundness of the boolean equality test: if `LMonoTy.BEq x y` returns `true`,
then the monotypes `x` and `y` are structurally equal. -/
theorem LMonoTy.BEq_eq (x y : LMonoTy) (h : LMonoTy.BEq x y = true) : x = y := by
  induction x generalizing y with
  | ftvar i =>
    cases y <;> simp only [LMonoTy.BEq, Bool.false_eq_true, beq_iff_eq] at h
    rw [h]
  | bitvec n =>
    cases y <;> simp only [LMonoTy.BEq, Bool.false_eq_true, beq_iff_eq] at h
    rw [h]
  | tcons name args ih =>
    cases y <;> simp only [LMonoTy.BEq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rename_i name' args'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [h1]
    suffices args = args' by rw [this]
    induction args generalizing args' with
    | nil =>
      cases args' with
      | nil => rfl
      | cons _ _ => exact absurd h2 (by simp only [List.length_nil, List.length_cons]; omega)
    | cons x xrest ihl =>
      cases args' with
      | nil => exact absurd h2 (by simp only [List.length_nil, List.length_cons]; omega)
      | cons y yrest =>
        simp only [LMonoTy.BEq.go, Bool.and_eq_true] at h3
        simp only [List.mem_cons, forall_eq_or_imp] at ih
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h2
        rw [ih.1 y h3.1, ihl ih.2 yrest h3.2 h2]

instance : DecidableEq LMonoTy :=
  fun x y =>
    if h : LMonoTy.BEq x y then isTrue (LMonoTy.BEq_eq x y h)
    else isFalse (fun e => h (e ▸ LMonoTy.BEq_refl))

instance : Inhabited LMonoTy where
  default := .tcons "bool" []

instance : ToString LTy where
  toString x := toString (repr x)

mutual
/--
Get the free type variables in monotype `mty`, which are simply the `.ftvar`s in
it.
-/
def LMonoTy.freeVars (mty : LMonoTy) : List TyIdentifier :=
  match mty with
  | .ftvar x => [x]
  | .bitvec _ => []
  | .tcons _ ltys => LMonoTys.freeVars ltys

/--
Get the free type variables in monotypes `mtys`, which are simply the `.ftvar`s
in them.
-/
def LMonoTys.freeVars (mtys : LMonoTys) : List TyIdentifier :=
    match mtys with
    | [] => [] | ty :: rest => LMonoTy.freeVars ty ++ LMonoTys.freeVars rest
end

@[simp]
theorem LMonoTys.freeVars_of_cons :
  LMonoTys.freeVars (x :: xs) = LMonoTy.freeVars x ++ LMonoTys.freeVars xs := by
  simp_all [LMonoTys.freeVars]

mutual
/-- Whether a free type variable of `mty` satisfies `p`: `(LMonoTy.freeVars mty).any p`, without
    building the list. Specialised at each call, so `p` is not a closure there. -/
@[specialize] def LMonoTy.anyFreeVar (p : TyIdentifier → Bool) (mty : @& LMonoTy) : Bool :=
  match mty with
  | .ftvar x => p x
  | .bitvec _ => false
  | .tcons _ ltys => LMonoTys.anyFreeVar p ltys

/-- Whether a free type variable of `mtys` satisfies `p`. -/
@[specialize] def LMonoTys.anyFreeVar (p : TyIdentifier → Bool) (mtys : @& LMonoTys) : Bool :=
  match mtys with
  | [] => false
  | ty :: rest => LMonoTy.anyFreeVar p ty || LMonoTys.anyFreeVar p rest
end


/--
Check if two monotypes are alpha-equivalent (equal up to consistent renaming of
free type variables). Returns the backward mapping (ty2 vars → ty1 vars) on
success, used to rename body annotations back to the declared type parameter names.
-/
def LMonoTy.alphaEquivMap (ty1 ty2 : LMonoTy) :
    Option (Std.HashMap TyIdentifier TyIdentifier) :=
  (go ty1 ty2 {} {}).map (·.2)
where
  go (t1 t2 : LMonoTy) (fwd : Std.HashMap TyIdentifier TyIdentifier)
     (bwd : Std.HashMap TyIdentifier TyIdentifier) :
     Option (Std.HashMap TyIdentifier TyIdentifier × Std.HashMap TyIdentifier TyIdentifier) :=
    match t1, t2 with
    | .ftvar x, .ftvar y =>
      match fwd[x]? with
      | some y' => if y' == y then some (fwd, bwd) else none
      | none =>
        match bwd[y]? with
        | some x' => if x' == x then some (fwd, bwd) else none
        | none => some (fwd.insert x y, bwd.insert y x)
    | .bitvec n, .bitvec m => if n == m then some (fwd, bwd) else none
    | .tcons n1 args1, .tcons n2 args2 =>
      if n1 != n2 then none
      else goList args1 args2 fwd bwd
    | _, _ => none
  goList (ts1 ts2 : List LMonoTy) (fwd : Std.HashMap TyIdentifier TyIdentifier)
     (bwd : Std.HashMap TyIdentifier TyIdentifier) :
     Option (Std.HashMap TyIdentifier TyIdentifier × Std.HashMap TyIdentifier TyIdentifier) :=
    match ts1, ts2 with
    | [], [] => some (fwd, bwd)
    | t1 :: rest1, t2 :: rest2 =>
      match go t1 t2 fwd bwd with
      | some (fwd', bwd') => goList rest1 rest2 fwd' bwd'
      | none => none
    | _, _ => none

/--
Get all type constructors in monotype `mty`.
-/
def LMonoTy.getTyConstructors (mty : LMonoTy) : List LMonoTy :=
  match mty with
  | .ftvar _ => []
  | .bitvec _ => []
  | .tcons name mtys =>
    let typeargs :=  List.replicate mtys.length "_dummy"
    let args := typeargs.mapIdx (fun i elem => LMonoTy.ftvar (elem ++ toString i))
    let mty := .tcons name args
    let ans := mty :: go mtys
    ans.eraseDups
  where go mtys :=
  match mtys with
  | [] => [] | m :: mrest => LMonoTy.getTyConstructors m ++ go mrest

/-- Whether `mty` mentions any of the type constructors named in `names`, at any depth. -/
def LMonoTy.mentionsTyCon (names : List String) (mty : LMonoTy) : Bool :=
  (LMonoTy.getTyConstructors mty).any fun c =>
    match c with
    | .tcons n _ => names.contains n
    | _ => false

---------------------------------------------------------------------

/--
Boolean equality for `LTy`.
-/
def LTy.BEq (x y : LTy) : Bool :=
  match x, y with
  | .forAll xs xlty, .forAll ys ylty =>
    xs == ys && xlty == ylty

instance : DecidableEq LTy :=
  fun x y =>
    if h: LTy.BEq x y then
      isTrue (by
                unfold LTy.BEq at h
                split at h ; simp_all)
    else
      isFalse (by
                unfold LTy.BEq at h
                split at h ; simp_all)

/--
Get the free type variables in type scheme `ty`, which are all the unbound
`.ftvar`s in it.
-/
def LTy.freeVars (ty : LTy) : List TyIdentifier :=
  match ty with
  | .forAll xs lty => let lfv := LMonoTy.freeVars lty
                      lfv.removeAll xs

/-- Whether `x` is a free type variable of the scheme `ty`, without building `LTy.freeVars`. -/
def LTy.hasFreeVar (x : TyIdentifier) (ty : @& LTy) : Bool :=
  match ty with
  | .forAll xs lty => lty.anyFreeVar (· == x) && !xs.contains x

/--
Get the bound type variables in a type scheme.
-/
def LTy.boundVars (sch : LTy) : List TyIdentifier :=
  match sch with
  | .forAll xs _ => xs

/--
A type scheme `ty` is a mono-type if there are no bound variables.
-/
def LTy.isMonoType (ty : LTy) : Bool :=
  ty.boundVars.isEmpty

/--
Obtain a mono-type from a type scheme `ty`.
-/
def LTy.toMonoType (ty : LTy) (h : LTy.isMonoType ty) : LMonoTy :=
  match ty with
  | .forAll _ lty => lty

/--
Optionally obtain a mono-type from a type scheme `ty`.
-/
def LTy.toMonoType? (ty : LTy) : Option LMonoTy :=
  match ty with
  | .forAll [] lty => .some lty
  | _ => .none

/-- Whether some type in `tys` mentions a type variable of the type checker's (`genTyPrefix`) or
    is not a monotype. -/
@[expose] def LTys.undetermined (tys : LTys) : Bool :=
  tys.any fun t => match t.toMonoType? with
    | some m => m.freeVars.any (·.startsWith genTyPrefix)
    | none => Bool.true

/--
Unsafe coerce from a type scheme to a mono-type.
-/
def LTy.toMonoTypeUnsafe (ty : LTy) : LMonoTy :=
  match ty with
  | .forAll _ lty => lty

---------------------------------------------------------------------

/- Formatting and Parsing -/

instance : ToString LMonoTy where
  toString x := toString (repr x)

private def formatLMonoTy (lmonoty : LMonoTy) : Format :=
  match lmonoty with
  | .ftvar x => toString x
  | .bitvec n => f!"bv{n}"
  | .tcons name tys =>
    if tys.isEmpty then
      f!"{name}"
    else
      let args := (Std.Format.joinSep (tys.map formatLMonoTy) (" "))
      Std.Format.paren (name ++ " " ++ args)

instance : ToFormat LMonoTy where
  format := private formatLMonoTy

instance : ToFormat LTy where
  format ty := match ty with
  | .forAll names lmonoty =>
    if names.isEmpty then f!"{lmonoty}"
    else f!"∀{names}. {lmonoty}"


namespace LTy

/- Syntax for conveniently building `LMonoTy` and `LTy` terms, scoped under the
namespace `LMonoTy.Syntax`. -/
namespace Syntax

/-
NOTE: %<ident> is elaborated to type variables. <ident> is elaborated to a
`tcons` constructor's name.
-/

declare_syntax_cat lmonoty

declare_syntax_cat ftvar
scoped syntax "%" noWs ident : ftvar
scoped syntax ftvar : lmonoty

declare_syntax_cat tcons
declare_syntax_cat tident
scoped syntax ident : tident
scoped syntax tident (lmonoty)* : tcons
scoped syntax tcons : lmonoty
-- Special handling for function types.
scoped syntax:65 lmonoty:66 "→" lmonoty:65 : lmonoty
-- Special handling for bool and int types.
declare_syntax_cat tprim
scoped syntax "int" : tprim
scoped syntax "bool" : tprim
scoped syntax tprim : tcons

scoped syntax "(" lmonoty ")" : lmonoty

open Lean Elab Meta in
meta partial def elabLMonoTy : Lean.Syntax → MetaM Expr
  | `(lmonoty| %$f:ident) => do
     mkAppM ``LMonoTy.ftvar #[mkStrLit (toString f.getId)]
  | `(lmonoty| $ty1:lmonoty → $ty2:lmonoty) => do
     let ty1' ← elabLMonoTy ty1
     let ty2' ← elabLMonoTy ty2
     let tys ← mkListLit (mkConst ``LMonoTy) [ty1', ty2']
     mkAppM ``LMonoTy.tcons #[(mkStrLit "arrow"), tys]
  | `(lmonoty| int) => do
    let argslist ← mkListLit (mkConst ``LMonoTy) []
    mkAppM ``LMonoTy.tcons #[(mkStrLit "int"), argslist]
  | `(lmonoty| bool) => do
    let argslist ← mkListLit (mkConst ``LMonoTy) []
    mkAppM ``LMonoTy.tcons #[(mkStrLit "bool"), argslist]
  | `(lmonoty| bv1) =>  mkAppM ``LMonoTy.bv1 #[]
  | `(lmonoty| bv8) =>  mkAppM ``LMonoTy.bv8 #[]
  | `(lmonoty| bv16) => mkAppM ``LMonoTy.bv16 #[]
  | `(lmonoty| bv32) => mkAppM ``LMonoTy.bv32 #[]
  | `(lmonoty| bv64) => mkAppM ``LMonoTy.bv64 #[]
  | `(lmonoty| $i:ident $args:lmonoty*) => do
    let args' ← go args
    let argslist ← mkListLit (mkConst ``LMonoTy) args'.toList
    mkAppM ``LMonoTy.tcons #[(mkStrLit (toString i.getId)), argslist]
  | `(lmonoty| ($ty:lmonoty)) => elabLMonoTy ty
  | _ => throwUnsupportedSyntax
  where go (args : TSyntaxArray `lmonoty) : MetaM (Array Expr) := do
    let mut arr := #[]
    for a in args do
      let a' ← elabLMonoTy a
      arr := arr.push a'
    return arr

elab "mty[" ty:lmonoty "]" : term => elabLMonoTy ty

declare_syntax_cat lty
scoped syntax (lmonoty)* : lty
scoped syntax "∀" (ident)* "." (lmonoty)* : lty
scoped syntax "(" lty ")" : lty

open Lean Elab Meta in
meta partial def elabLTy : Lean.Syntax → MetaM Expr
  | `(lty| ∀ $vars:ident* . $ty:lmonoty) => do
      let vars' := List.map (fun f => mkStrLit (toString f.getId)) vars.toList
      let varslist ← mkListLit (mkConst ``String) vars'
      let ty' ← elabLMonoTy ty
      mkAppM ``LTy.forAll #[varslist, ty']
  | `(lty| $ty:lmonoty) => do
      let emptylist ← mkListLit (mkConst ``String) []
      let ty' ← elabLMonoTy ty
      mkAppM ``LTy.forAll #[emptylist, ty']
  | `(lty| ($ty:lty)) => elabLTy ty
  | _ => throwUnsupportedSyntax

elab "t[" lsch:lty "]" : term => elabLTy lsch

end Syntax
end LTy

---------------------------------------------------------------------

open LTy.Syntax

def LMonoTy.inputArity (ty : LMonoTy) : Nat :=
  match ty with
  | .tcons "arrow" (_a :: rest) => 1 + go rest
  | _ => 0
  where go args :=
  match args with
  | [] => 0
  | a :: arest => inputArity a + go arest

def LTy.inputArity (ty : LTy) : Nat :=
  match ty with
  | .forAll _ mty => mty.inputArity

def LMonoTy.inputTypes (ty : LMonoTy) : List LMonoTy :=
  match ty with
  | .tcons "arrow" (a :: rest) => a :: go rest
  | _ => []
  where go args :=
  match args with
  | [] => []
  | a :: arest => inputTypes a ++ go arest

---------------------------------------------------------------------

/--
Close `ty` by `x`, i.e., add `x` as a bound type variable.
-/
def LTy.close (x : TyIdentifier) (ty : LTy) : LTy :=
  match ty with
  | .forAll vars lty => .forAll (x :: vars) lty

/-! ### Type names -/

/-- Every type constructor name the type mentions satisfies `p`. -/
@[expose] def LMonoTy.allTyNames (p : String → Bool) : LMonoTy → Bool
  | .ftvar _ => true
  | .bitvec _ => true
  | .tcons name args => p name && map args
where
  map : List LMonoTy → Bool
  | [] => true
  | t :: ts => allTyNames p t && map ts

end -- public section
end Lambda
