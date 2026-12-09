/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Util.BitVec
public import Strata.Languages.SMT.Op
public import StrataDDM.Util.Decimal
public import Strata.DL.Util.SmtStr
import StrataDDM.Util.DecimalRat

open StrataDDM (Decimal)

public section
/-!
Based on Cedar's Term language.
(https://github.com/cedar-policy/cedar-spec/blob/main/cedar-lean/Cedar/SymCC/Term.lean)
This file defines the Term language, a strongly and simply typed IR. The Term language
has a straightforward translation to SMTLib. It is designed to reduce the
semantic gap between Strata and SMTLib, and to faciliate proofs of soundness and
completeness of the symbolic evaluator. Additionally, it allows us to generate
different SMT encodings for different solvers (e.g., CVC5's theory of finite sets
vs Z3's theory of Arrays).

Terms should _not_ be created directly using `Term` constructors. Instead, they
should be created using the factory functions defined in `Factory.lean`.
The factory functions check the types of their arguments, perform optimizations,
and ensure that applying them to well-formed terms results in well-formed terms.

See `TermType.lean` and `Op.lean` for definition of Term types and
operators.
-/

namespace Strata.SMT

inductive TermPrim : Type where
  | bool   : Bool → TermPrim
  | int    : Int → TermPrim
  | real   : Decimal → TermPrim
  | bitvec : ∀ {n}, BitVec n → TermPrim
  /-- An SMT-LIB string: a sequence of code points below `0x30000` (`Strata.SmtStr`). -/
  | string : SmtStr → TermPrim
deriving instance Repr, Inhabited, DecidableEq, Hashable for TermPrim

def TermPrim.mkName : TermPrim → String
  | .bool _   => "bool"
  | .int _    => "int"
  | .real _   => "real"
  | .bitvec _ => "bitvec"
  | .string _ => "string"

def TermPrim.lt : TermPrim → TermPrim → Bool
  | .bool b₁, .bool b₂         => b₁ < b₂
  | .int  i₁, .int i₂          => i₁ < i₂
  | .real r₁, .real r₂         => r₁.toRat < r₂.toRat
  | @TermPrim.bitvec n₁ bv₁,
    @TermPrim.bitvec n₂ bv₂    => n₁ < n₂ || (n₁ = n₂ && bv₁.toNat < bv₂.toNat)
  | .string s₁, .string s₂     => decide (s₁ < s₂)
  | p₁, p₂                     => p₁.mkName < p₂.mkName

instance : LT TermPrim where
  lt := fun x y => TermPrim.lt x y

instance TermPrim.decLt (x y : TermPrim) : Decidable (x < y) :=
  if h : TermPrim.lt x y then isTrue h else isFalse h

inductive QuantifierKind
  | all
  | exist
deriving Repr, DecidableEq, Hashable

inductive Term : Type where
  | prim    : TermPrim → Term
  | var     : TermVar → Term
  | none    : TermType → Term
  | some    : Term → Term
  | app     : Op → (args: List Term) → (retTy: TermType) → Term
  | quant   : QuantifierKind → (args: List TermVar) → (tr: List (List Term)) → (body: Term) → Term
deriving Repr, Inhabited

def Term.isVar (t : Term) : Bool :=
  match t with
  | .var _ => true
  | _ => false

mutual
def Term.hasDecEq (t t' : Term) : Decidable (t = t') := by
  cases t <;> cases t' <;>
  try { apply isFalse ; intro h ; injection h }
  case prim.prim v₁ v₂ | none.none v₁ v₂ | var.var v₁ v₂ =>
    exact match decEq v₁ v₂ with
    | isTrue h => isTrue (by rw [h])
    | isFalse _ => isFalse (by intro h; injection h; contradiction)
  case some.some t t' =>
    exact match Term.hasDecEq t t' with
    | isTrue h => isTrue (by rw [h])
    | isFalse _ => isFalse (by intro h; injection h; contradiction)
  case app.app op ts ty op' ts' ty' =>
    exact match decEq op op', Term.hasListDec ts ts', decEq ty ty' with
    | isTrue h₁, isTrue h₂, isTrue h₃ => isTrue (by rw [h₁, h₂, h₃])
    | isFalse h₁, _, _ | _, isFalse h₁, _ | _, _, isFalse h₁ =>
      isFalse (by intro h₂; simp [h₁] at h₂)
  case quant.quant qk args tr t qk' args' tr' t' =>
    exact match decEq qk qk', decEq args args', Term.hasListListDec tr tr', Term.hasDecEq t t' with
    | isTrue h₁, isTrue h₂, isTrue h₃, isTrue h₄ => isTrue (by rw [h₁, h₂, h₃, h₄])
    | isFalse h₁, _, _, _ | _, isFalse h₁, _, _ | _, _, isFalse h₁, _ | _, _, _, isFalse h₁ =>
      isFalse (by intro h₂; simp [h₁] at h₂)

def Term.hasListDec (ts₁ ts₂ : List Term) : Decidable (ts₁ = ts₂) :=
  match ts₁, ts₂ with
  | [], [] => isTrue rfl
  | _::_, [] | [], _::_ => isFalse (by intro; contradiction)
  | t₁ :: tl₁, t₂ :: tl₂ =>
    match Term.hasDecEq t₁ t₂ with
    | isTrue h₁ =>
        match Term.hasListDec tl₁ tl₂ with
        | isTrue h₂ => isTrue (by subst h₁ h₂; rfl)
        | isFalse _ => isFalse (by simp only [List.cons.injEq, not_and]; intros; assumption)
    | isFalse _ => isFalse (by simp only [List.cons.injEq, not_and]; intros; contradiction)

def Term.hasListListDec (ts₁ ts₂ : List (List Term)) : Decidable (ts₁ = ts₂) :=
  match ts₁, ts₂ with
  | [], [] => isTrue rfl
  | _::_, [] | [], _::_ => isFalse (by intro; contradiction)
  | t₁ :: tl₁, t₂ :: tl₂ =>
    match Term.hasListDec t₁ t₂ with
    | isTrue h₁ =>
        match Term.hasListListDec tl₁ tl₂ with
        | isTrue h₂ => isTrue (by subst h₁ h₂; rfl)
        | isFalse _ => isFalse (by simp only [List.cons.injEq, not_and]; intros; assumption)
    | isFalse _ => isFalse (by simp only [List.cons.injEq, not_and]; intros; contradiction)
end

instance : DecidableEq Term := Term.hasDecEq

mutual
/-- Structural hash of a `Term`, recursing into `app` args and `quant` trigger/body. -/
def hashTerm (t: Term): UInt64 :=
  match t with
    | .prim p => mixHash 2 (hash p)
    | .var v => mixHash 3 (hash v)
    | .none ty => mixHash 5 (hash ty)
    | .some t => mixHash 7 (hashTerm t)
    | .app op args retTy =>
        mixHash (mixHash 11 (mixHash (hash op) (hash retTy))) (hashTermList args)
    | .quant qk args tr body =>
        mixHash (mixHash 13 (mixHash (hash qk) (hash args)))
                (mixHash (hashTermListList tr) (hashTerm body))

def hashTermList (ts : List Term) : UInt64 :=
  match ts with
  | [] => 17
  | t :: rest => mixHash (hashTerm t) (hashTermList rest)

def hashTermListList (tss : List (List Term)) : UInt64 :=
  match tss with
  | [] => 19
  | ts :: rest => mixHash (hashTermList ts) (hashTermListList rest)
end

instance : Hashable Term where
  hash := hashTerm

def Term.mkName : Term → String
  | .prim _     => "prim"
  | .var _      => "var"
  | .none _     => "none"
  | .some _     => "some"
  | .app _ _ _  => "app"
  | .quant .all _ _ _ => "all"
  | .quant .exist _ _ _ => "exists"

mutual
def Term.lt : Term → Term → Bool
  | .prim p₁, .prim p₂                     => p₁ < p₂
  | .var v₁, .var v₂                       => v₁ < v₂
  | .none ty₁, .none ty₂                   => ty₁ < ty₂
  | .some t₁, .some t₂                     => Term.lt t₁ t₂
  | .app o ts ty, .app o' ts' ty'          =>
    o < o' ||
    (o = o' && Term.ltList ts ts') ||
    (o = o' && ts = ts' && ty < ty')
  | t₁, t₂                                 => t₁.mkName < t₂.mkName
termination_by t _ => sizeOf t

def Term.ltList : List Term → List Term → Bool
  | [], []    => false
  | [], _::_  => true
  | _::_, []  => false
  | t₁ :: ts₁, t₂ :: ts₂ => Term.lt t₁ t₂ || (t₁ = t₂ && Term.ltList ts₁ ts₂)
termination_by ts _ => sizeOf ts
end

instance : LT Term where
  lt := fun x y => Term.lt x y

instance Term.decLt (x y : Term) : Decidable (x < y) :=
  if h : Term.lt x y then isTrue h else isFalse h

abbrev Term.bool (b : Bool) : Term := .prim (.bool b)
abbrev Term.int  (i : Int) : Term := .prim (.int i)
abbrev Term.real  (r : Decimal) : Term := .prim (.real r)
abbrev Term.bitvec {n : Nat} (bv : BitVec n) : Term := .prim (.bitvec bv)
abbrev Term.string (s : SmtStr) : Term := .prim (.string s)
/-- The SMT string of a Lean string known to be in SMT-LIB's alphabet (`SmtStr.ofString!`). -/
abbrev Term.string! (s : String) : Term := .prim (.string (SmtStr.ofString! s))

@[expose] def TermPrim.typeOf : TermPrim → TermType
  | .bool _              => .bool
  | .int _               => .int
  | .real _              => .real
  | @TermPrim.bitvec n _ => .bitvec n
  | .string _            => .string

def Term.typeOf : Term → TermType
  | .prim l       => l.typeOf
  | .var v        => v.ty
  | .none ty      => .option ty
  | .some t       => .option t.typeOf
  | .app _ _ ty   => ty
  | .quant _ _ _ _ => .bool


@[expose] def Term.isLiteral : Term → Bool
  | .prim _
  | .none _               => true
  | .some t               => t.isLiteral
  | _                     => false

instance : Coe Bool Term where
  coe b := .prim (.bool b)

instance : Coe Int Term where
  coe i := .prim (.int i)

instance : Coe Int64 Term where
  coe i := .prim (.bitvec i.toBitVec)

instance : CoeOut (BitVec n) Term where
  coe b := .prim (.bitvec b)

instance : Coe SmtStr Term where
  coe s := .prim (.string s)

instance : Coe TermVar Term where
  coe v := .var v

/-- Add the names of the constructed sorts in the type of `v`. -/
def TermVar.addSortNames (acc : Std.HashSet String) (v : TermVar) :
    Std.HashSet String :=
  v.ty.addSortNames acc

mutual
/-- Add the names of the constructed sorts of every subterm of a term. -/
def Term.addSortNames (acc : Std.HashSet String) : Term → Std.HashSet String
  | .prim _ => acc
  | .var v => v.addSortNames acc
  | .none ty => ty.addSortNames acc
  | .some t => Term.addSortNames acc t
  | .app _ args ty => Term.addSortNamesList (ty.addSortNames acc) args
  | .quant _ vs trs body =>
    let acc := vs.foldl TermVar.addSortNames acc
    Term.addSortNames (Term.addSortNamesListList acc trs) body

private def Term.addSortNamesList (acc : Std.HashSet String) :
    List Term → Std.HashSet String
  | [] => acc
  | t :: ts => Term.addSortNamesList (Term.addSortNames acc t) ts

private def Term.addSortNamesListList (acc : Std.HashSet String) :
    List (List Term) → Std.HashSet String
  | [] => acc
  | ts :: tss => Term.addSortNamesListList (Term.addSortNamesList acc ts) tss
end

mutual
/-- Does the type of some subterm or bound variable of the term, or a type among its
    arguments, satisfy `p` (`TermType.any`)? Triggers count. -/
def Term.anyType (p : TermType → Bool) : Term → Bool
  | .prim x => (Term.prim x).typeOf.any p
  | .var v => v.ty.any p
  | .none ty => (TermType.option ty).any p
  | .some t => p (.option t.typeOf) || t.anyType p
  | .app _ args ty => ty.any p || Term.anyTypeList p args
  | .quant _ vs trs body =>
    vs.any (·.ty.any p) || body.anyType p || Term.anyTypeListList p trs

/-- `Term.anyType` on some term of a list. -/
def Term.anyTypeList (p : TermType → Bool) : List Term → Bool
  | [] => false
  | t :: ts => t.anyType p || Term.anyTypeList p ts

/-- `Term.anyTypeList` on some list of a list. -/
def Term.anyTypeListList (p : TermType → Bool) : List (List Term) → Bool
  | [] => false
  | ts :: tss => Term.anyTypeList p ts || Term.anyTypeListList p tss
end

mutual
/-- Does some operator applied in the term satisfy `p`? Triggers count. -/
@[expose] def Term.anyOp (p : Op → Bool) : Term → Bool
  | .some t => t.anyOp p
  | .app op args _ => p op || Term.anyOpList p args
  | .quant _ _ trs body => body.anyOp p || Term.anyOpListList p trs
  | _ => false

@[expose] def Term.anyOpList (p : Op → Bool) : List Term → Bool
  | [] => false
  | t :: ts => t.anyOp p || Term.anyOpList p ts

@[expose] def Term.anyOpListList (p : Op → Bool) : List (List Term) → Bool
  | [] => false
  | ts :: tss => Term.anyOpList p ts || Term.anyOpListList p tss
end

/-- Does the term apply integer `div` or `mod`? -/
@[expose] def Term.hasIntDivMod (t : Term) : Bool :=
  t.anyOp (· matches .num .div | .num .mod)

structure IF where
  id : String
  args : List TermVar
  out : TermType
  body : Term
  /-- The body refers to the function itself: emit as `define-fun-rec`. -/
  isRec : Bool := false
deriving Repr, DecidableEq, Inhabited, Hashable

@[expose] def IF.toUF (f : IF) : UF := { id := f.id, args := f.args.map (·.ty), out := f.out }

/--
Does a query, with interpreted functions `ifs` and closed term `t` (the axioms
and assumptions implying the conclusion), use integer `div` or `mod`? Its
denotation always quantifies over their values at a zero divisor; its Lean goal
(`Translate.translateQuery`) does only when this says so. That is only an
optimization: `gen_smt_vcs` checks with the kernel that the goal implies the
denotation, so a wrong answer here makes it fail, never prove too much.
-/
@[expose] def usesIntDivMod (ifs : List IF) (t : Term) : Bool :=
  ifs.any (·.body.hasIntDivMod) || t.hasIntDivMod

end Strata.SMT
end
