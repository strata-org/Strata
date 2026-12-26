/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.NameSets
import Strata.Languages.Core.NameSetsProps
import Strata.DL.Imperative.StmtProps
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.Statement
import all Strata.Languages.Core.NameSets
import all Strata.Util.PtrCache

/-! # The internal names of a program, declaration by declaration

Every traversal of `Program.InternalNames` adds to the set it is given the names it adds to the
empty set (`UnionLike`): it only inserts names. So a program's internal names are the internal
names of its declarations, each collected from the empty set (`Program.mem_internalNames`), and
a program whose declarations collect only names of another program's has only internal names of
that program. With the record of claimed prefixes kept, such a program's record covers its
internal names when the other's does (`Program.identPrefixesCovered_of_sub`).

## Key definitions

- `Program.InternalNames.UnionLike`: a traversal adds to every set what it adds to the empty one.

## Key theorems

- `Program.InternalNames.decl_unionLike`, `Program.mem_internalNames`.
- `Program.identPrefixesCovered_of_sub`.

These properties of `Program.internalNames` and `Program.identPrefixesCovered` are proved here
rather than in `NameSetsProps.lean` because they rest on the traversal lemmas of this file
(`UnionLike` and its instances for every traversal), which only the soundness proofs use.
-/

public section

namespace Core

namespace Program.InternalNames

open Imperative Lambda

/-- **A traversal adds to every set what it adds to the empty one**: `f acc` holds the names of
    `acc` and those of `f {}`. -/
@[expose] def UnionLike (f : Acc → Acc) : Prop :=
  ∀ (acc : Acc) (x : String), x ∈ f acc ↔ x ∈ acc ∨ x ∈ f {}

/-- The traversal that adds nothing is union-like. -/
theorem UnionLike.id : UnionLike fun acc => acc := fun acc x => by
  simp

/-- A traversal equal at every set to a union-like one is union-like. -/
theorem UnionLike.congr {f g : Acc → Acc} (h : ∀ acc, f acc = g acc) (hg : UnionLike g) :
    UnionLike f := fun acc x => by
  rw [h, h]
  exact hg acc x

/-- Running one union-like traversal after another is union-like. -/
theorem UnionLike.comp {f g : Acc → Acc} (hf : UnionLike f) (hg : UnionLike g) :
    UnionLike fun acc => f (g acc) := fun acc x => by
  rw [hf (g acc) x, hg acc x, hf (g {}) x, or_assoc]

/-- A fold whose every step is union-like is union-like. -/
theorem UnionLike.foldl {β : Type _} {f : Acc → β → Acc} (hf : ∀ b, UnionLike fun acc => f acc b) :
    ∀ l : List β, UnionLike fun acc => l.foldl f acc
  | [] => UnionLike.id
  | b :: l => (UnionLike.foldl hf l).comp (hf b)

/-- A name is in the union of two sets exactly when it is in one of them. -/
theorem mem_union' {a b : Acc} {x : String} : x ∈ a ∪ b ↔ x ∈ a ∨ x ∈ b := by
  simp only [Std.HashSet.mem_iff_contains, Std.HashSet.mem_union_iff]

/-- Adding a name (when it is internal) is union-like. -/
theorem add_unionLike (n : String) : UnionLike fun acc => add acc n := fun acc x => by
  unfold add
  split <;> simp [Std.HashSet.mem_insert, or_comm]

/-- Adding a list of names is union-like. -/
theorem addAll_unionLike (ns : List String) : UnionLike fun acc => addAll acc ns :=
  UnionLike.foldl add_unionLike ns

mutual
/-- Collecting the names of a monotype is union-like. -/
theorem monoTy_unionLike : ∀ t : LMonoTy, UnionLike fun acc => monoTy acc t
  | .ftvar n => .congr (fun _ => by rw [monoTy]) (add_unionLike n)
  | .tcons n args => .congr (fun _ => by rw [monoTy]) ((monoTys_unionLike args).comp (add_unionLike n))
  | .bitvec _ => .congr (fun _ => by rw [monoTy]) UnionLike.id

/-- Collecting the names of a list of monotypes is union-like. -/
theorem monoTys_unionLike : ∀ ts : List LMonoTy, UnionLike fun acc => monoTys acc ts
  | [] => .congr (fun _ => by rw [monoTys]) UnionLike.id
  | t :: ts => .congr (fun _ => by rw [monoTys]) ((monoTys_unionLike ts).comp (monoTy_unionLike t))
end

/-- Collecting the names of a type scheme is union-like. -/
theorem ty_unionLike : ∀ t : LTy, UnionLike fun acc => ty acc t
  | .forAll vs t => .congr (fun _ => rfl) ((monoTy_unionLike t).comp (addAll_unionLike vs))

/-- Collecting the names of an optional monotype is union-like. -/
theorem optTy_unionLike : ∀ t : Option LMonoTy, UnionLike fun acc => optTy acc t
  | some t => .congr (fun _ => rfl) (monoTy_unionLike t)
  | none => .congr (fun _ => rfl) UnionLike.id

/-- Collecting the names of a sort is union-like. -/
theorem sort_unionLike (s : LSort) : UnionLike fun acc => sort acc s :=
  monoTy_unionLike s.toMonoTy

/-- Collecting the names of a list of sorts is union-like. -/
theorem sorts_unionLike (ss : List LSort) : UnionLike fun acc => sorts acc ss :=
  UnionLike.foldl sort_unionLike ss

mutual
/-- Collecting the names of a constant is union-like. -/
theorem const_unionLike : ∀ c : LConst, UnionLike fun acc => const acc c
  | .intConst _ | .strConst _ _ | .rationalConst _ | .bitvecConst _ _ | .boolConst _ =>
    .congr (fun _ => by rw [const]) UnionLike.id
  | .mapConst k v d ⟨es⟩ => .congr (fun _ => by rw [const])
      ((constEntries_unionLike es).comp
        ((const_unionLike d).comp ((sort_unionLike v).comp (sort_unionLike k))))
  | .sequenceConst s ⟨es⟩ => .congr (fun _ => by rw [const])
      ((constElems_unionLike es).comp (sort_unionLike s))
  | .dataConst n as s ⟨es⟩ => .congr (fun _ => by rw [const])
      ((constElems_unionLike es).comp
        ((sorts_unionLike as).comp ((sort_unionLike s).comp (add_unionLike n))))

/-- Collecting the names of the entries of a map constant is union-like. -/
theorem constEntries_unionLike : ∀ es : List (LConst × LConst),
    UnionLike fun acc => constEntries acc es
  | [] => .congr (fun _ => by rw [constEntries]) UnionLike.id
  | (a, b) :: rest => .congr (fun _ => by rw [constEntries])
      ((constEntries_unionLike rest).comp ((const_unionLike b).comp (const_unionLike a)))

/-- Collecting the names of a list of constants is union-like. -/
theorem constElems_unionLike : ∀ es : List LConst, UnionLike fun acc => constElems acc es
  | [] => .congr (fun _ => by rw [constElems]) UnionLike.id
  | a :: rest => .congr (fun _ => by rw [constElems])
      ((constElems_unionLike rest).comp (const_unionLike a))
end

/-- **A tree walk of an expression adds its names** (`exprNames`), when it has the fuel. -/
private theorem exprTree_mem : ∀ (e : Expression.Expr) (acc : Acc) (fuel : Nat) {acc' : Acc}
    {fuel' : Nat}, exprTree acc fuel e = some (acc', fuel') →
      ∀ x, x ∈ acc' ↔ x ∈ acc ∨ x ∈ exprNames e
  | .const _ c, acc, fuel, acc', fuel', h, x => by
    cases fuel <;> simp only [exprTree, exprTree.step, reduceCtorEq, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [exprNames]
    exact const_unionLike c acc x
  | .bvar _ _, acc, fuel, acc', fuel', h, x => by
    cases fuel <;> simp only [exprTree, exprTree.step, reduceCtorEq, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp [exprNames]
  | .op _ o t, acc, fuel, acc', fuel', h, x => by
    cases fuel <;> simp only [exprTree, exprTree.step, reduceCtorEq, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [exprNames]
    exact ((optTy_unionLike t).comp (add_unionLike o.name)) acc x
  | .read _ v t, acc, fuel, acc', fuel', h, x => by
    cases fuel <;> simp only [exprTree, exprTree.step, reduceCtorEq, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [exprNames]
    exact ((optTy_unionLike t).comp (add_unionLike v.name)) acc x
  | .abs _ _ t e, acc, fuel, acc', fuel', h, x => by
    cases fuel
    · simp [exprTree, exprTree.step] at h
    · simp only [exprTree, exprTree.step, Option.bind_eq_bind, Option.bind_some] at h
      rw [exprTree_mem e _ _ h x, optTy_unionLike t acc x, exprNames]
      simp only [mem_union', or_assoc]
  | .quant _ _ _ t tr e, acc, fuel, acc', fuel', h, x => by
    cases fuel
    · simp [exprTree, exprTree.step] at h
    · simp only [exprTree, exprTree.step, Option.bind_eq_bind, Option.bind_some] at h
      match h1 : exprTree (optTy acc t) _ tr, h with
      | some (a1, f1), h =>
        simp only [Option.bind_some] at h
        rw [exprTree_mem e _ _ h x, exprTree_mem tr _ _ h1 x, optTy_unionLike t acc x, exprNames]
        simp only [mem_union', or_assoc]
      | none, h => simp at h
  | .app _ f a, acc, fuel, acc', fuel', h, x => by
    cases fuel
    · simp [exprTree, exprTree.step] at h
    · simp only [exprTree, exprTree.step, Option.bind_eq_bind, Option.bind_some] at h
      match h1 : exprTree acc _ f, h with
      | some (a1, f1), h =>
        simp only [Option.bind_some] at h
        rw [exprTree_mem a _ _ h x, exprTree_mem f _ _ h1 x, exprNames]
        simp only [mem_union', or_assoc]
      | none, h => simp at h
  | .ite _ c t e, acc, fuel, acc', fuel', h, x => by
    cases fuel
    · simp [exprTree, exprTree.step] at h
    · simp only [exprTree, exprTree.step, Option.bind_eq_bind, Option.bind_some] at h
      match h1 : exprTree acc _ c, h with
      | some (a1, f1), h =>
        simp only [Option.bind_some] at h
        match h2 : exprTree a1 f1 t, h with
        | some (a2, f2), h =>
          simp only [Option.bind_some] at h
          rw [exprTree_mem e _ _ h x, exprTree_mem t _ _ h2 x, exprTree_mem c _ _ h1 x, exprNames]
          simp only [mem_union', or_assoc]
        | none, h => simp at h
      | none, h => simp at h
  | .eq _ a b, acc, fuel, acc', fuel', h, x => by
    cases fuel
    · simp [exprTree, exprTree.step] at h
    · simp only [exprTree, exprTree.step, Option.bind_eq_bind, Option.bind_some] at h
      match h1 : exprTree acc _ a, h with
      | some (a1, f1), h =>
        simp only [Option.bind_some] at h
        rw [exprTree_mem b _ _ h x, exprTree_mem a _ _ h1 x, exprNames]
        simp only [mem_union', or_assoc]
      | none, h => simp at h

/-- **`expr` adds the names of the expression** (`exprNames`), by either walk. -/
theorem mem_expr (acc : Acc) (e : Expression.Expr) (x : String) :
    x ∈ expr acc e ↔ x ∈ acc ∨ x ∈ exprNames e := by
  unfold expr
  split
  · rename_i acc' fuel' h
    exact exprTree_mem e acc _ h x
  · rw [mem_union', ((exprNamesPtrCache e).run' Strata.PtrCache.PtrCache.empty).h]

/-- Collecting the names of an expression is union-like. -/
theorem expr_unionLike (e : Expression.Expr) : UnionLike fun acc => expr acc e := fun acc x => by
  rw [mem_expr, mem_expr]
  simp

/-- Collecting the names of a list of expressions is union-like. -/
theorem exprs_unionLike (es : List Expression.Expr) : UnionLike fun acc => exprs acc es :=
  UnionLike.foldl expr_unionLike es

/-- Collecting the names of an expression or nondeterministic choice is union-like. -/
theorem exprOrNondet_unionLike : ∀ e : ExprOrNondet Expression,
    UnionLike fun acc => exprOrNondet acc e
  | .det e => .congr (fun _ => rfl) (expr_unionLike e)
  | .nondet => .congr (fun _ => rfl) UnionLike.id

/-- Collecting the names of a signature (names and their types) is union-like. -/
theorem signature_unionLike (sig : List (CoreIdent × LMonoTy)) :
    UnionLike fun acc => signature acc sig :=
  UnionLike.foldl (fun (x, t) => (monoTy_unionLike t).comp (add_unionLike x.name)) sig

/-- Collecting the names of a command is union-like. -/
theorem command_unionLike : ∀ c : Command, UnionLike fun acc => command acc c
  | .cmd (.init x t e _) => .congr (fun _ => rfl)
      ((exprOrNondet_unionLike e).comp ((ty_unionLike t).comp (add_unionLike x.name)))
  | .cmd (.set x e _) => .congr (fun _ => rfl)
      ((exprOrNondet_unionLike e).comp (add_unionLike x.name))
  | .cmd (.assert l b _) => .congr (fun _ => rfl) ((expr_unionLike b).comp (add_unionLike l))
  | .cmd (.check l b _) => .congr (fun _ => rfl) ((expr_unionLike b).comp (add_unionLike l))
  | .cmd (.assume l b _) => .congr (fun _ => rfl) ((expr_unionLike b).comp (add_unionLike l))
  | .cmd (.cover l b _) => .congr (fun _ => rfl) ((expr_unionLike b).comp (add_unionLike l))
  | .call p tyArgs args _ => .congr (fun _ => rfl)
      ((UnionLike.foldl (fun a => match a with
          | .inArg e => expr_unionLike e
          | .inoutArg x => add_unionLike x.name
          | .outArg x => add_unionLike x.name) args).comp
        ((UnionLike.foldl ty_unionLike (tyArgs.getD [])).comp (add_unionLike p)))

/-- Collecting the names of a type constructor is union-like. -/
private theorem typeConstructor_unionLike (tc : TypeConstructor) :
    UnionLike fun acc => typeConstructor acc tc :=
  (addAll_unionLike tc.params).comp (add_unionLike tc.name)

/-- Collecting the names of an optional expression is union-like. -/
theorem optExpr_unionLike : ∀ m : Option Expression.Expr,
    UnionLike fun acc => match m with | some e => expr acc e | none => acc
  | some e => expr_unionLike e
  | none => UnionLike.id

/-- Collecting the names of a list of labelled loop invariants is union-like. -/
theorem invs_unionLike (invs : List (String × Expression.Expr)) :
    UnionLike fun acc => invs.foldl (fun acc (l, e) => expr (add acc l) e) acc :=
  UnionLike.foldl (fun (l, e) => (expr_unionLike e).comp (add_unionLike l)) invs

mutual
/-- Collecting the names of a statement is union-like. -/
private theorem stmt_unionLike : ∀ s : Statement, UnionLike fun acc => stmt acc s
  | .cmd c => .congr (fun _ => by rw [stmt]) (command_unionLike c)
  | .block l ss _ => .congr (fun _ => by rw [stmt]) ((block_unionLike ss).comp (add_unionLike l))
  | .ite c ts es _ => .congr (fun _ => by rw [stmt])
      ((block_unionLike es).comp ((block_unionLike ts).comp (exprOrNondet_unionLike c)))
  | .loop g m invs body _ => .congr (fun _ => by rw [stmt.eq_def]; rfl)
      ((block_unionLike body).comp ((invs_unionLike invs).comp
        ((optExpr_unionLike m).comp (exprOrNondet_unionLike g))))
  | .exit l _ => .congr (fun _ => by rw [stmt]) (add_unionLike l)

/-- Collecting the names of a list of statements is union-like. -/
theorem block_unionLike : ∀ ss : List Statement, UnionLike fun acc => block acc ss
  | [] => .congr (fun _ => by rw [block]) UnionLike.id
  | s :: ss => .congr (fun _ => by rw [block]) ((block_unionLike ss).comp (stmt_unionLike s))
end

/-- Collecting the names of a procedure body, structured, CFG or abstract, is union-like. -/
theorem body_unionLike : ∀ b : Procedure.Body, UnionLike fun acc => body acc b
  | .structured ss _ => .congr (fun _ => rfl) (block_unionLike ss)
  | .cfg g _ => .congr (fun _ => rfl)
      ((UnionLike.foldl (fun (l, b) =>
          (match b.transfer with
            | .condGoto p lt lf _ => .congr (fun _ => rfl)
                ((add_unionLike lf).comp ((add_unionLike lt).comp (expr_unionLike p)))
            | .finish _ => .congr (fun _ => rfl) UnionLike.id
            | .nondetGoto lt lf _ => .congr (fun _ => rfl)
                ((add_unionLike lf).comp (add_unionLike lt)) :
              UnionLike fun acc => match b.transfer with
                | .condGoto p lt lf _ => add (add (expr acc p) lt) lf
                | .finish _ => acc
                | .nondetGoto lt lf _ => add (add acc lt) lf).comp
            ((UnionLike.foldl command_unionLike b.cmds).comp (add_unionLike l))) g.blocks).comp
        (add_unionLike g.entry))
  | .abstract => .congr (fun _ => rfl) UnionLike.id

/-- Collecting the names of a list of labelled pre- or postconditions is union-like. -/
theorem checks_unionLike (cs : List (String × Procedure.Check)) :
    UnionLike fun acc => checks acc cs :=
  UnionLike.foldl (fun (l, c) => (expr_unionLike c.expr).comp (add_unionLike l)) cs

/-- Collecting the names of a procedure is union-like. -/
theorem procedure_unionLike (p : Procedure) : UnionLike fun acc => procedure acc p :=
  (body_unionLike p.body).comp ((checks_unionLike p.spec.postconditions).comp
    ((checks_unionLike p.spec.preconditions).comp ((addAll_unionLike p.header.lemmas).comp
      ((signature_unionLike p.header.outputs).comp ((signature_unionLike p.header.inputs).comp
        ((addAll_unionLike p.header.typeArgs).comp (add_unionLike p.header.name.name)))))))

/-- Collecting the names of a function is union-like. -/
theorem function_unionLike (f : Function) : UnionLike fun acc => function acc f :=
  (exprs_unionLike f.exprs).comp ((addAll_unionLike f.lemmas).comp ((monoTy_unionLike f.output).comp
    ((signature_unionLike f.inputs).comp ((addAll_unionLike f.typeArgs).comp
      (add_unionLike f.name.name)))))

/-- Collecting the names of a datatype's constructors is union-like. -/
theorem constrs_unionLike (d : LDatatype Unit) : UnionLike fun acc =>
    d.constrs.foldl (fun acc c => signature (add (add acc c.name.name) c.testerName) c.args) acc :=
  UnionLike.foldl (fun c => (signature_unionLike c.args).comp
    ((add_unionLike c.testerName).comp (add_unionLike c.name.name))) d.constrs

/-- Collecting the names of a datatype is union-like. -/
theorem datatype_unionLike (d : LDatatype Unit) : UnionLike fun acc => datatype acc d :=
  .congr (fun _ => rfl)
    ((constrs_unionLike d).comp ((addAll_unionLike d.typeArgs).comp (add_unionLike d.name)))

/-- Collecting the names of a type declaration is union-like. -/
theorem typeDecl_unionLike : ∀ t : TypeDecl, UnionLike fun acc => typeDecl acc t
  | .con tc => .congr (fun _ => rfl) (typeConstructor_unionLike tc)
  | .syn ts => .congr (fun _ => rfl)
      ((monoTy_unionLike ts.type).comp ((addAll_unionLike ts.typeArgs).comp (add_unionLike ts.name)))
  | .data ds => .congr (fun _ => rfl) (UnionLike.foldl datatype_unionLike ds)

/-- **A declaration adds to every set the internal names it adds to the empty one.** -/
theorem decl_unionLike : ∀ d : Decl, UnionLike fun acc => decl acc d
  | .type t _ => .congr (fun _ => rfl) ((typeDecl_unionLike t).comp (addAll_unionLike _))
  | .ax a _ => .congr (fun _ => rfl)
      (((expr_unionLike a.e).comp (add_unionLike a.name)).comp (addAll_unionLike _))
  | .lemma l _ => .congr (fun _ => rfl) (((expr_unionLike l.e).comp
      ((addAll_unionLike l.typeArgs).comp (add_unionLike l.name))).comp (addAll_unionLike _))
  | .distinct n es _ => .congr (fun _ => rfl)
      (((exprs_unionLike es).comp (add_unionLike n.name)).comp (addAll_unionLike _))
  | .proc p _ => .congr (fun _ => rfl) ((procedure_unionLike p).comp (addAll_unionLike _))
  | .func f _ => .congr (fun _ => rfl) ((function_unionLike f).comp (addAll_unionLike _))
  | .recFuncBlock fs _ => .congr (fun _ => rfl)
      ((UnionLike.foldl function_unionLike fs).comp (addAll_unionLike _))

/-- The names a fold of `decl` over declarations adds are those each declaration adds. -/
private theorem mem_foldl_decl : ∀ (ds : List Decl) (acc : Acc) (x : String),
    x ∈ ds.foldl decl acc ↔ x ∈ acc ∨ ∃ d ∈ ds, x ∈ decl {} d
  | [], acc, x => by simp
  | d :: ds, acc, x => by
    rw [List.foldl_cons, mem_foldl_decl ds, decl_unionLike d acc x]
    simp [or_assoc]

/-! ## Rewriting expressions without adding names -/

/-- A name is in the set after adding `n` exactly when it was in the set, or it is `n` and `n` is
    an internal name. -/
theorem mem_add {acc : Acc} {n x : String} :
    x ∈ add acc n ↔ x ∈ acc ∨ (n = x ∧ Strata.Name.isInternal n = true) := by
  unfold add
  split <;> rename_i h <;> simp [Std.HashSet.mem_insert, h, or_comm]

/-- **`g` collects every name `f` collects from the empty set.** -/
@[expose] def Le (f g : Acc → Acc) : Prop := ∀ x, x ∈ f {} → x ∈ g {}

/-- Every traversal collects every name it collects. -/
theorem Le.refl (f : Acc → Acc) : Le f f := fun _ h => h

/-- `Le` carries over to traversals equal at every set. -/
theorem Le.congr {f f' g g' : Acc → Acc} (hf : ∀ acc, f acc = f' acc) (hg : ∀ acc, g acc = g' acc)
    (h : Le f' g') : Le f g := fun x hx => by
  rw [hg]
  exact h x (hf {} ▸ hx)

/-- Running `f₂` after `f₁` collects only names that running `g₂` after `g₁` collects, when
    `f₁` and `f₂` collect only names `g₁` and `g₂` do and the second traversals are union-like. -/
theorem Le.comp {f₁ f₂ g₁ g₂ : Acc → Acc} (hf : UnionLike f₂) (hg : UnionLike g₂) (h₁ : Le f₁ g₁)
    (h₂ : Le f₂ g₂) : Le (fun acc => f₂ (f₁ acc)) (fun acc => g₂ (g₁ acc)) := fun x hx => by
  rw [hf (f₁ {}) x] at hx
  rw [hg (g₁ {}) x]
  exact hx.imp (h₁ x) (h₂ x)

/-- A union-like fold over a mapped list collects only names the fold over the list collects,
    when each step on a mapped element collects only names the step on the element does. -/
theorem Le.foldl_map {β : Type _} {F : Acc → β → Acc} (hF : ∀ b, UnionLike fun acc => F acc b)
    {h : β → β} : ∀ l : List β, (∀ b ∈ l, Le (F · (h b)) (F · b)) →
      Le (fun acc => (l.map h).foldl F acc) (fun acc => l.foldl F acc)
  | [], _ => Le.refl _
  | b :: l, hl => Le.comp (UnionLike.foldl hF (l.map h)) (UnionLike.foldl hF l) (hl b (.head _))
      (Le.foldl_map hF l fun b hb => hl b (.tail _ hb))

section MapExprs

variable {fe : Expression.Expr → Expression.Expr}
  (hfe : ∀ e x, x ∈ exprNames (fe e) → x ∈ exprNames e)
include hfe

/-- Rewriting an expression by `fe`, which adds no name, adds no internal name. -/
theorem expr_le (e : Expression.Expr) : Le (expr · (fe e)) (expr · e) := fun x hx => by
  rw [mem_expr] at hx ⊢
  exact hx.imp_right (hfe e x)

/-- Rewriting a list of expressions by `fe` adds no internal name. -/
theorem exprs_le (es : List Expression.Expr) : Le (exprs · (es.map fe)) (exprs · es) :=
  Le.foldl_map expr_unionLike es fun e _ => expr_le hfe e

/-- Rewriting the expressions of a command by `fe` adds no internal name. -/
theorem command_le : ∀ c : Command, Le (command · (Command.mapExpr fe c)) (command · c)
  | .cmd (.init _ _ (.det e) _) => Le.comp (expr_unionLike _) (expr_unionLike _) (Le.refl _)
      (expr_le hfe e)
  | .cmd (.init _ _ .nondet _) => Le.refl _
  | .cmd (.set _ (.det e) _) => Le.comp (expr_unionLike _) (expr_unionLike _) (Le.refl _)
      (expr_le hfe e)
  | .cmd (.set _ .nondet _) => Le.refl _
  | .cmd (.assert _ b _) | .cmd (.check _ b _) | .cmd (.assume _ b _) | .cmd (.cover _ b _) =>
    Le.comp (expr_unionLike _) (expr_unionLike _) (Le.refl _) (expr_le hfe b)
  | .call _ _ args _ =>
    have hA : ∀ a : CallArg Expression, UnionLike fun acc => match a with
        | .inArg e => expr acc e
        | .inoutArg x | .outArg x => add acc x.name := fun
      | .inArg e => expr_unionLike e
      | .inoutArg x => add_unionLike x.name
      | .outArg x => add_unionLike x.name
    Le.comp (UnionLike.foldl hA _) (UnionLike.foldl hA _) (Le.refl _)
      (Le.foldl_map (h := CallArg.mapInput fe) hA args fun a _ => match a with
        | .inArg e => expr_le hfe e
        | .inoutArg _ => Le.refl _
        | .outArg _ => Le.refl _)

/-- Rewriting an optional expression by `fe` adds no internal name. -/
private theorem optExpr_le : ∀ m : Option Expression.Expr,
    Le (fun acc => match m.map fe with | some e => expr acc e | none => acc)
      (fun acc => match m with | some e => expr acc e | none => acc)
  | some e => expr_le hfe e
  | none => Le.refl _

omit hfe in
mutual
/-- Rewriting the expressions of a statement by `fe` adds no internal name. -/
private theorem stmt_le (hfe : ∀ e x, x ∈ exprNames (fe e) → x ∈ exprNames e) : ∀ s : Statement,
    Le (stmt · (Stmt.mapExpr fe (Command.mapExpr fe) s)) (stmt · s)
  | .cmd c => .congr (fun _ => by rw [Stmt.mapExpr, stmt]) (fun _ => by rw [stmt])
      (command_le hfe c)
  | .block _ ss _ => .congr (fun _ => by rw [Stmt.mapExpr, stmt]) (fun _ => by rw [stmt])
      (Le.comp (block_unionLike _) (block_unionLike _) (Le.refl _) (block_le hfe ss))
  | .ite (.det c) ts es _ =>
    .congr (fun _ => by rw [Stmt.mapExpr, stmt]; rfl) (fun _ => by rw [stmt]; rfl)
      (Le.comp (block_unionLike _) (block_unionLike _)
        (Le.comp (block_unionLike _) (block_unionLike _) (expr_le hfe c) (block_le hfe ts))
        (block_le hfe es))
  | .ite .nondet ts es _ => .congr (fun _ => by rw [Stmt.mapExpr, stmt]) (fun _ => by rw [stmt])
      (Le.comp (block_unionLike _) (block_unionLike _)
        (Le.comp (block_unionLike _) (block_unionLike _) (Le.refl _) (block_le hfe ts))
        (block_le hfe es))
  | .loop (.det g) m invs body _ =>
    .congr (fun _ => by rw [Stmt.mapExpr, stmt.eq_def]; rfl) (fun _ => by rw [stmt.eq_def]; rfl)
      (Le.comp (block_unionLike _) (block_unionLike _)
        (Le.comp (invs_unionLike _) (invs_unionLike _)
          (Le.comp (optExpr_unionLike _) (optExpr_unionLike _)
            (expr_le hfe g : Le (exprOrNondet · (.det (fe g))) (exprOrNondet · (.det g)))
            (optExpr_le hfe m))
          (Le.foldl_map (h := fun (l, e) => (l, fe e))
            (fun (l, e) => (expr_unionLike e).comp (add_unionLike l)) invs
            fun (l, e) _ => Le.comp (expr_unionLike _) (expr_unionLike _) (Le.refl _)
              (expr_le hfe e)))
        (block_le hfe body))
  | .loop .nondet m invs body _ =>
    .congr (fun _ => by rw [Stmt.mapExpr, stmt.eq_def]; rfl) (fun _ => by rw [stmt.eq_def]; rfl)
      (Le.comp (block_unionLike _) (block_unionLike _)
        (Le.comp (invs_unionLike _) (invs_unionLike _)
          (Le.comp (optExpr_unionLike _) (optExpr_unionLike _) (Le.refl _) (optExpr_le hfe m))
          (Le.foldl_map (h := fun (l, e) => (l, fe e))
            (fun (l, e) => (expr_unionLike e).comp (add_unionLike l)) invs
            fun (l, e) _ => Le.comp (expr_unionLike _) (expr_unionLike _) (Le.refl _)
              (expr_le hfe e)))
        (block_le hfe body))
  | .exit _ _ => .congr (fun _ => by rw [Stmt.mapExpr]) (fun _ => rfl) (Le.refl _)

/-- Rewriting the expressions of a list of statements by `fe` adds no internal name. -/
theorem block_le (hfe : ∀ e x, x ∈ exprNames (fe e) → x ∈ exprNames e) : ∀ ss : List Statement,
    Le (block · (Block.mapExpr fe (Command.mapExpr fe) ss)) (block · ss)
  | [] => .congr (fun _ => by rw [Block.mapExpr]) (fun _ => rfl) (Le.refl _)
  | s :: ss => .congr (fun _ => by rw [Block.mapExpr, block]) (fun _ => by rw [block])
      (Le.comp (block_unionLike _) (block_unionLike _) (stmt_le hfe s) (block_le hfe ss))
end

/-- Rewriting the expressions of a list of labelled pre- or postconditions by `fe` adds no
    internal name. -/
theorem checks_le (cs : List (String × Procedure.Check)) :
    Le (checks · (cs.map fun (l, c) => (l, { c with expr := fe c.expr }))) (checks · cs) :=
  Le.foldl_map (fun (l, c) => (expr_unionLike c.expr).comp (add_unionLike l)) cs
    fun (_, c) _ => Le.comp (expr_unionLike _) (expr_unionLike _) (Le.refl _) (expr_le hfe c.expr)

/-- **Rewriting the expressions of a procedure adds no internal name** when rewriting an
    expression adds none. -/
theorem procedure_le (q : Procedure) : Le (procedure · (q.mapExprs fe)) (procedure · q) := by
  refine Le.comp (body_unionLike _) (body_unionLike _)
    (Le.comp (checks_unionLike _) (checks_unionLike _)
      (Le.comp (checks_unionLike _) (checks_unionLike _) (Le.refl _) (checks_le hfe _))
      (checks_le hfe _)) ?_
  rcases q with ⟨h, sp, (⟨ss, o⟩ | ⟨g, o⟩ | _)⟩
  · refine Le.congr (fun _ => rfl) (fun _ => rfl) ?_
    show Le (block · (Statements.mapExprs fe ss)) (block · ss)
    unfold Statements.mapExprs Statement.mapExprs
    rw [← Imperative.Block.mapExpr_eq_map]
    exact block_le hfe ss
  · exact Le.refl _
  · exact Le.refl _

end MapExprs

end Program.InternalNames

/-- **The internal names of a program are those of its declarations**, each collected from the
    empty set. -/
theorem Program.mem_internalNames (p : Program) (x : String) :
    x ∈ p.internalNames ↔
      Strata.Name.isInternal x = true ∧ ∃ d ∈ p.decls, x ∈ Program.InternalNames.decl {} d := by
  unfold Program.internalNames
  rw [List.mem_filter, Std.HashSet.mem_toList, Program.InternalNames.mem_foldl_decl]
  simp [and_comm]

/-- **A program with the record of claimed prefixes of `p` and only internal names of `p` is
    covered when `p` is**: either both record the same prefixes, which cover every internal name
    of `p`, or `q` records none and is covered by the prefixes collected from it. -/
theorem Program.identPrefixesCovered_of_sub {p q : Program}
    (hu : q.usedIdentPrefixes = p.usedIdentPrefixes)
    (hsub : ∀ x, x ∈ q.internalNames → x ∈ p.internalNames)
    (hp : p.identPrefixesCovered = true) : q.identPrefixesCovered = true := by
  cases hq : q.usedIdentPrefixes with
  | none => exact Program.identPrefixesCovered_of_none hq
  | some l =>
    unfold Program.identPrefixesCovered Program.knownIdentPrefixes at hp ⊢
    rw [hq, Option.getD_some] at ⊢
    rw [← hu, hq, Option.getD_some] at hp
    rw [List.all_eq_true] at hp ⊢
    exact fun n hn => hp n (hsub n hn)

end Core

end
