/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.TerminationCheck
public import Strata.Transform.CoreTransformProps
public import Strata.Languages.Core.AbstractCalls
import all Strata.Transform.TerminationCheck
import all Strata.DL.Lambda.AdtRankAxioms
import all Strata.DL.Lambda.LExpr
import Strata.Util.ListUtilsProps
import Strata.Util.ExceptProps
import Strata.Languages.Core.ProgramProps

/-! # Properties of `termCheck`

Key results:

* `termCheck_post` — `termCheck` keeps the procedures of its input in order, and keeps
  `noPrecondsFromFuncs`.
* `termCheckDecls_post` (private) — the declaration loop keeps the procedures of its input in
  order, and every function it outputs is one of the input's, or a rank function without
  preconditions, or a member of one of the input's recursive blocks with its lemma list
  extended.
* `TermCheck.termCheck_intLemmas` — `termCheck` emits a termination lemma for every
  obligation of every call site of every recursive block of int-valued measures of its input
  (`TermCheck.IntBlockLemmasIn`).
* `TermCheck.termCheckDecls_intLemmas` (private) — the same for the declaration loop. It is a
  separate induction over the loop from `termCheckDecls_post`: its invariant follows the lemma
  lists of each block, which `termCheckDecls_post` does not need.

Key definitions:

* `TermCheck.TermCallSite.At` — the recursive call sites of an expression, as the termination
  check walks it; `TermCheck.TermCallSite.close` — the formula asserting an obligation at a call
  site.
* `TermCheck.intMeasureOf?`, `TermCheck.intCallMeasure`, `TermCheck.intObligations`,
  `TermCheck.blockSiteObligations` — the int-valued measure of a function, at a call, and the
  obligations of a call site.
* `TermCheck.termLemmaBody`, `TermCheck.termLemmaFormula` — the formula of a termination lemma.
* `TermCheck.SiteMeasureClosed`, `TermCheck.IntBlockLemmasIn` — what `termCheck_intLemmas`
  states of a block. -/

namespace Core

public section

open Transform

/-- What the declaration loop of `termCheck` may put in its output, given its input `decls`. -/
private def TermCheck.FromInput (decls : List Decl) : Decl → Prop
  | .func f _ => (∃ md, Decl.func f md ∈ decls) ∨ f.preconditions = []
  | .recFuncBlock fs _ => ∀ f ∈ fs, ∃ gs md, Decl.recFuncBlock gs md ∈ decls ∧
      ∃ g ∈ gs, f = { g with lemmas := f.lemmas }
  | _ => True

/-- A rank declaration `mkAdtRankDecls` makes is a function without preconditions. -/
private theorem mkAdtRankDecls_func (a : String) (tf : @Lambda.TypeFactory Unit)
    (md : Imperative.MetaData Expression) (rankName : String → String) :
    ∀ x ∈ (TermCheck.mkAdtRankDecls a tf md rankName).namedDecls,
      ∃ f, x.2 = Decl.func f md ∧ f.preconditions = [] := by
  unfold TermCheck.mkAdtRankDecls
  split
  · simp
  · simp only [List.mem_map]
    rintro _ ⟨dt, -, rfl⟩
    exact ⟨_, rfl, rfl⟩

/-- When `termCheck`'s declaration loop replaces a recursive block by rank functions `R`,
    lemmas `L` and the block with members `fs'`, the output so far followed by the remaining
    declarations still has the input's procedures in order, every declaration of the output so
    far is one `TermCheck.FromInput` admits, and every remaining declaration is the input's:
    provided each of `R` is a function without preconditions and each of `fs'` is a member of the
    block with its lemma list changed. -/
private theorem rankStep_inv {decls : List Decl} {acc : Array Decl} {rest : List Decl}
    {funcs : List Function} {md : Imperative.MetaData Expression}
    (R : List Decl) (L : List (Lemma × Imperative.MetaData Expression)) (fs' : List Function)
    (hR : ∀ x ∈ R, ∃ f, x = Decl.func f md ∧ f.preconditions = [])
    (hfs : ∀ f ∈ fs', ∃ g ∈ funcs, f = { g with lemmas := f.lemmas })
    (hd : Decl.recFuncBlock funcs md ∈ decls)
    (hprocs : (acc.toList ++ Decl.recFuncBlock funcs md :: rest).filter Decl.isProc =
      decls.filter Decl.isProc)
    (hacc : ∀ d ∈ acc.toList, TermCheck.FromInput decls d) (hrest : ∀ e ∈ rest, e ∈ decls) :
    (((acc ++ R.toArray ++ (L.map fun p => Decl.lemma p.1 p.2).toArray).push
        (Decl.recFuncBlock fs' md)).toList ++ rest).filter Decl.isProc = decls.filter Decl.isProc ∧
    (∀ e ∈ ((acc ++ R.toArray ++ (L.map fun p => Decl.lemma p.1 p.2).toArray).push
        (Decl.recFuncBlock fs' md)).toList, TermCheck.FromInput decls e) ∧
    ∀ e ∈ rest, e ∈ decls := by
  have hRp : R.filter Decl.isProc = [] := Decl.filter_isProc_eq_nil fun x hx => by
    obtain ⟨f, rfl, -⟩ := hR x hx; simp [Decl.isProc, Decl.kind]
  refine ⟨?_, ?_, hrest⟩
  · rw [← hprocs]
    simp [List.filter_append, hRp, Decl.isProc, Decl.kind, List.filter_map,
      Function.comp_def]
  · intro e he
    simp only [Array.toList_push, Array.toList_append, List.mem_append,
      List.mem_map, List.mem_singleton] at he
    rcases he with ((he | he) | ⟨l, -, rfl⟩) | rfl
    · exact hacc e he
    · obtain ⟨f, rfl, hf⟩ := hR e he; exact .inr hf
    · trivial
    · intro f hf
      obtain ⟨g, hg, hfg⟩ := hfs f hf
      exact ⟨funcs, md, hd, g, hg, hfg⟩

/-- **The declaration loop of `termCheck` keeps the procedures of its input in order**, and
    every declaration it outputs is one `TermCheck.FromInput` admits: a function of the input or
    one without preconditions, or a recursive block whose members are the input's with their
    lemma lists extended. -/
private theorem termCheckDecls_post (taken : Std.HashSet String) (decls : List Decl)
    (tf : @Lambda.TypeFactory Unit) (emitted : Std.HashSet String) (tyTaken : Std.HashSet String) :
    Post (TermCheck.termCheckDecls taken decls tf emitted tyTaken) fun (_, out) =>
      out.filter Decl.isProc = decls.filter Decl.isProc ∧
      ∀ d ∈ out, TermCheck.FromInput decls d := by
  unfold TermCheck.termCheckDecls
  refine Post.bind (Post.true _) fun _ _ => ?_
  refine Post.bind (Q₁ := fun (b : Array Decl × Bool × List Decl × @Lambda.TypeFactory Unit ×
      Std.HashSet String × Std.HashSet String) =>
      b.1.toList.filter Decl.isProc = decls.filter Decl.isProc ∧
      ∀ d ∈ b.1.toList, TermCheck.FromInput decls d)
    (Post.loop (fun b => b.2.2.1.length) (I := fun b =>
      (b.1.toList ++ b.2.2.1).filter Decl.isProc = decls.filter Decl.isProc ∧
      (∀ d ∈ b.1.toList, TermCheck.FromInput decls d) ∧ (∀ d ∈ b.2.2.1, d ∈ decls)) ?_ _
      ⟨by simp, by simp, fun _ h => h⟩) ?_
  · rintro ⟨acc, changed, remaining, tf', em, tk⟩ ⟨hprocs, hacc, hrem⟩
    dsimp only at hprocs hacc hrem ⊢
    cases remaining with
    | nil =>
      simp only [ne_eq, not_true_eq_false, dite_false]
      exact Post.pure ⟨by simpa using hprocs, hacc⟩
    | cons d rest =>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, dite_true, List.head_cons,
        List.tail_cons]
      have hd : d ∈ decls := hrem d List.mem_cons_self
      have hrest : ∀ e ∈ rest, e ∈ decls := fun e he => hrem e (List.mem_cons_of_mem _ he)
      -- Pushing `d` itself keeps the invariant, for any `d` of the input but a recursive block.
      have hpush : TermCheck.FromInput decls d →
          ((acc.push d).toList ++ rest).filter Decl.isProc = decls.filter Decl.isProc ∧
          (∀ e ∈ (acc.push d).toList, TermCheck.FromInput decls e) ∧ ∀ e ∈ rest, e ∈ decls :=
        fun hf => ⟨by simpa using hprocs, fun e he => by
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · exact hacc e he
          · exact hf, hrest⟩
      cases d with
      | recFuncBlock funcs md =>
        repeat' first
          | exact Post.bind Post.throw fun _ h => (h : False).elim
          | (refine Post.bind (Post.true _) fun _ _ => ?_)
          | split
        · -- The block is kept as it is.
          refine Post.pure ⟨⟨?_, ?_, hrest⟩, by simp⟩
          · rw [← hprocs]; simp [List.filter_append, Decl.isProc, Decl.kind]
          · intro e he
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · exact hacc e he
            · intro f hf
              exact ⟨funcs, md, hd, f, hf, by cases f; rfl⟩
        · -- Rank functions and lemmas are spliced before the block.
          refine Post.pure ⟨rankStep_inv _ _ _ ?_ ?_ hd hprocs hacc hrest, by simp⟩
          · intro x hx
            simp only [List.mem_filterMap, List.mem_flatMap] at hx
            obtain ⟨y, ⟨r, hr, hy⟩, hx⟩ := hx
            split at hx
            · cases hx
            · cases hx
              obtain ⟨a, rn, rfl⟩ := List.foldl_snd_forall
                (P := fun r => ∃ a rn, r = TermCheck.mkAdtRankDecls a tf' md rn) _
                (fun x n hx r hr => by
                  split at hr
                  · exact hx r hr
                  · rcases List.mem_cons.mp hr with rfl | hr
                    · exact ⟨n, _, rfl⟩
                    · exact hx r hr)
                _ _ (by simp) r (List.mem_reverse.mp hr)
              exact mkAdtRankDecls_func a tf' md rn y hy
          · intro f hf
            simp only [List.mem_map] at hf
            obtain ⟨⟨g, l⟩, hmem, rfl⟩ := hf
            exact ⟨g, (List.of_mem_zip hmem).1, rfl⟩
      | func f md =>
        exact Post.pure ⟨hpush (.inl ⟨md, hd⟩), by simp⟩
      | type t md =>
        cases t <;> exact Post.pure ⟨hpush trivial, by simp⟩
      | _ => exact Post.pure ⟨hpush trivial, by simp⟩
  · rintro ⟨acc, changed, remaining, tf', em, tk⟩ ⟨hprocs, hacc⟩
    exact Post.pure ⟨hprocs, hacc⟩


/-- Every function `termCheck`'s declaration loop outputs is a function of its input, a
    function without preconditions, or a member of one of its input's recursive blocks with its
    lemma list changed. -/
private theorem FromInput.funcs {decls : List Decl} {d : Decl}
    (h : TermCheck.FromInput decls d) {c : Function → Bool}
    (hc : ∀ f ls, c { f with lemmas := ls } = c f) :
    ∀ f ∈ d.funcs, f.preconditions = [] ∨ ∃ e ∈ decls, ∃ g ∈ e.funcs, c f = c g := by
  intro f hf
  cases d with
  | func f' md =>
    simp only [Decl.funcs, List.mem_singleton] at hf
    subst hf
    rcases h with ⟨md', hm⟩ | h
    · exact .inr ⟨_, hm, f, by simp [Decl.funcs], rfl⟩
    · exact .inl h
  | recFuncBlock fs md =>
    obtain ⟨gs, md', hgs, g, hg, hfg⟩ := h f hf
    exact .inr ⟨_, hgs, g, hg, by rw [hfg, hc]⟩
  | _ => simp [Decl.funcs] at hf

/-- `termCheck` keeps the procedures of its input in order, and keeps `noPrecondsFromFuncs`. -/
theorem termCheck_post (p : Program) (tyTaken : Std.HashSet String := {}) :
    Post (TermCheck.termCheck p tyTaken) fun (_, p') =>
      p'.decls.filter Decl.isProc = p.decls.filter Decl.isProc ∧
      (p.noFuncPreconditions = true → p'.noFuncPreconditions = true) := by
  unfold TermCheck.termCheck
  refine Post.bind (termCheckDecls_post _ _ _ _ _) ?_
  rintro ⟨changed, D⟩ ⟨hprocs, hfrom⟩
  refine Post.pure ⟨hprocs, fun hpre => ?_⟩
  rw [Program.noFuncPreconditions_eq_funcsAll] at hpre ⊢
  exact Program.funcsAll_of_funcs (fun d hd f hf =>
    (FromInput.funcs (hfrom d hd) (c := (·.preconditions.isEmpty)) (fun _ _ => rfl) f hf).imp
      (by simp) id) hpre

end -- public section

end Core

/-! ## The termination lemmas of blocks of int-valued measures -/

public section

namespace Core
namespace TermCheck

open Lambda
open Core.Transform

/-- A recursive call site of an expression: the callee's name, its operator annotation, the
    actual arguments, the path conditions under which the call is reached (innermost first,
    each with the metadata it is wrapped with), and the binders of the expression the call is
    under (innermost first, each its name and type annotation). The path conditions are stated
    where the call is, so they may mention the bound variables of these binders. -/
structure TermCallSite where
  callee : String
  ty : Option LMonoTy
  args : List Expression.Expr
  conds : List (ExpressionMetadata × Expression.Expr)
  binders : List (String × Option LMonoTy)

/-- The negation of a path condition, as the termination check builds it. -/
@[expose] def negCond (c : Expression.Expr) : Expression.Expr :=
  LExpr.mkApp coreLoc (@boolNotFunc CoreLParams).opExpr [c]

/-- The path conditions `conds` seen from under one more binder: their bound variables shifted
    past it. -/
@[expose] def liftConds (conds : List (ExpressionMetadata × Expression.Expr)) :
    List (ExpressionMetadata × Expression.Expr) :=
  conds.map fun p => (p.1, LExpr.liftBVars 1 p.2)

/-- The path conditions of the operand at position `i` of the call of `op` to the operands
    `args`, reached from the path conditions `conds` at the call: the second operand of `&&`
    and `==>` is evaluated only when the first holds, and that of `||` only when the first
    does not (`Lambda.shortCircuitGuard`); every other operand under `conds`. -/
@[expose] def operandConds (op : Expression.Expr) (args : List Expression.Expr) (i : Nat)
    (conds : List (ExpressionMetadata × Expression.Expr)) :
    List (ExpressionMetadata × Expression.Expr) :=
  match op, args, i with
  | .op _ n _, [lhs, _], 1 =>
    match shortCircuitGuard coreLoc n lhs with
    | some g => (coreLoc, g) :: conds
    | none => conds
  | _, _, _ => conds

/-- The call site `s` seen from outside one more binder, named `n` and annotated `ty`. -/
@[expose] def TermCallSite.under (n : String) (ty : Option LMonoTy) (s : TermCallSite) :
    TermCallSite :=
  { s with binders := s.binders ++ [(n, ty)] }

/-- The formula that asserts the obligation `ob` at the call site `s`: `ob` under the path
    conditions of `s`, quantified universally over the binders `s` is under. -/
@[expose] def TermCallSite.close (s : TermCallSite) (ob : Expression.Expr) : Expression.Expr :=
  s.binders.foldl (fun acc b => LExpr.all coreLoc b.1 b.2 acc)
    (wrapImplications (T := CoreLParams) s.conds ob)

/-- `TermCallSite.At names e conds s`: `s` is a call to one of `names` in `e`, reached from the
    path conditions `conds` at `e`, as the termination check walks `e`: through both sides
    of an equation, the body of an abstraction or a quantifier (its trigger is not
    evaluated), the condition and the branches of a conditional (a branch under its condition
    or its negation), the arguments of an application (the second operand of a short-circuit
    connective under the condition that it is evaluated, `operandConds`), and the function and
    argument of an application whose head is not an operator. These are by definition the sites
    `extractTermObligations.go` visits (`go_spec`): a call site is an occurrence of a member of
    `names`, with the arguments it is applied to, none for an occurrence that is not the head of
    an application. -/
inductive TermCallSite.At (names : List String) :
    Expression.Expr → List (ExpressionMetadata × Expression.Expr) → TermCallSite → Prop
  | iteC {m c t f conds s} : At names c conds s → At names (.ite m c t f) conds s
  | iteT {m c t f conds s} : At names t ((coreLoc, c) :: conds) s → At names (.ite m c t f) conds s
  | iteF {m c t f conds s} :
      At names f ((coreLoc, negCond c) :: conds) s → At names (.ite m c t f) conds s
  | arg {m fn arg op args i a conds s} : getLFuncCall (.app m fn arg) = (op, args) →
      args[i]? = some a → At names a (operandConds op args i conds) s →
      At names (.app m fn arg) conds s
  | call {m fn arg m' g ty args conds} : getLFuncCall (.app m fn arg) = (.op m' g ty, args) →
      g.name ∈ names → At names (.app m fn arg) conds ⟨g.name, ty, args, conds, []⟩
  | op {m g ty conds} : g.name ∈ names → At names (.op m g ty) conds ⟨g.name, ty, [], conds, []⟩
  | fn {m fn arg op args conds s} : getLFuncCall (.app m fn arg) = (op, args) →
      op.isOp = false → At names fn conds s → At names (.app m fn arg) conds s
  | appArg {m fn arg op args conds s} : getLFuncCall (.app m fn arg) = (op, args) →
      op.isOp = false → At names arg conds s → At names (.app m fn arg) conds s
  | eqL {m a b conds s} : At names a conds s → At names (.eq m a b) conds s
  | eqR {m a b conds s} : At names b conds s → At names (.eq m a b) conds s
  | abs {m n ty b conds s} :
      At names b (liftConds conds) s → At names (.abs m n ty b) conds (s.under n ty)
  | quant {m k n ty tr b conds s} :
      At names b (liftConds conds) s → At names (.quant m k n ty tr b) conds (s.under n ty)

/-- The obligation-builder type of `extractTermObligations`. -/
private abbrev ObligationsFn :=
  String → Option LMonoTy → List Expression.Expr → Except String (List Expression.Expr)

/-- The obligations of the call sites `P` under the builder `mk` are `obs`: every call site's
    obligations are built, and `obs` holds exactly the obligations of the call sites, each
    under the call site's path conditions and binders (`TermCallSite.close`). -/
private def SitesObligations (mk : ObligationsFn) (P : TermCallSite → Prop)
    (obs : List Expression.Expr) : Prop :=
  (∀ s, P s → ∃ obs', mk s.callee s.ty s.args = .ok obs') ∧
  ∀ ob, ob ∈ obs ↔ ∃ s, P s ∧ ∃ obs', mk s.callee s.ty s.args = .ok obs' ∧ ob ∈ obs'.map s.close

/-- The obligations of call sites are those of any equivalent description of the call sites. -/
private theorem SitesObligations.congr {mk : ObligationsFn} {P Q : TermCallSite → Prop}
    {obs : List Expression.Expr} (hPQ : ∀ s, P s ↔ Q s) (h : SitesObligations mk P obs) :
    SitesObligations mk Q obs :=
  ⟨fun s hs => h.1 s ((hPQ s).2 hs), fun ob => by simp only [h.2, hPQ]⟩

/-- No call site has no obligation. -/
private theorem SitesObligations.nil {mk : ObligationsFn} {P : TermCallSite → Prop}
    (hP : ∀ s, ¬ P s) : SitesObligations mk P [] :=
  ⟨fun s hs => (hP s hs).elim, fun ob => by simp [hP]⟩

/-- The obligations of two sets of call sites, appended, are those of their union. -/
private theorem SitesObligations.append {mk : ObligationsFn} {P Q : TermCallSite → Prop}
    {o₁ o₂ : List Expression.Expr} (h₁ : SitesObligations mk P o₁)
    (h₂ : SitesObligations mk Q o₂) : SitesObligations mk (fun s => P s ∨ Q s) (o₁ ++ o₂) :=
  ⟨fun s hs => hs.elim (h₁.1 s) (h₂.1 s), fun ob => by
    simp only [List.mem_append, h₁.2, h₂.2, or_and_right, exists_or]⟩

/-- The obligations of a single call site under no binder are those the builder makes for it,
    wrapped in its path conditions. -/
private theorem SitesObligations.single {mk : ObligationsFn} {g : String}
    {ty : Option LMonoTy} {args : List Expression.Expr}
    {conds : List (ExpressionMetadata × Expression.Expr)} {obs' : List Expression.Expr}
    (h : mk g ty args = .ok obs') :
    SitesObligations mk (· = ⟨g, ty, args, conds, []⟩)
      (obs'.map (wrapImplications (T := CoreLParams) conds)) :=
  ⟨fun s hs => hs ▸ ⟨_, h⟩, fun ob => ⟨fun hob => ⟨_, rfl, _, h, hob⟩, by
    rintro ⟨s, rfl, obs'', h', hob⟩
    rw [h] at h'; cases h'; exact hob⟩⟩

/-- The obligations of the call sites under one more binder are theirs quantified over it. -/
private theorem SitesObligations.under {mk : ObligationsFn} {P : TermCallSite → Prop}
    {obs : List Expression.Expr} (n : String) (ty : Option LMonoTy)
    (h : SitesObligations mk P obs) :
    SitesObligations mk (fun s' => ∃ s, P s ∧ s' = s.under n ty)
      (obs.map (LExpr.all coreLoc n ty ·)) := by
  have hc : ∀ (s : TermCallSite) ob,
      (s.under n ty).close ob = LExpr.all coreLoc n ty (s.close ob) := fun s ob => List.foldl_append ..
  refine ⟨fun _ ⟨s, hs, he⟩ => he ▸ h.1 s hs, fun ob => ?_⟩
  simp only [List.mem_map, h.2]
  constructor
  · rintro ⟨x, ⟨s, hs, obs', hmk, y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨s, hs, rfl⟩, obs', hmk, y, hy, hc s y⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, obs', hmk, y, hy, rfl⟩
    exact ⟨_, ⟨s, hs, obs', hmk, y, hy, rfl⟩, (hc s y).symm⟩

/-- When the builder's results are those of a function `F` of the call site, the obligations
    are those `F` gives at the call sites. -/
private theorem SitesObligations.of_fun {mk : ObligationsFn} {P : TermCallSite → Prop}
    {obs : List Expression.Expr} (h : SitesObligations mk P obs)
    {F : TermCallSite → List Expression.Expr}
    (hF : ∀ s, P s → ∀ obs', mk s.callee s.ty s.args = .ok obs' → obs' = F s) (ob) :
    ob ∈ obs ↔ ∃ s, P s ∧ ob ∈ (F s).map s.close := by
  rw [h.2]
  constructor
  · rintro ⟨s, hs, obs', hmk, hob⟩
    exact ⟨s, hs, hF s hs obs' hmk ▸ hob⟩
  · rintro ⟨s, hs, hob⟩
    obtain ⟨obs', hmk⟩ := h.1 s hs
    exact ⟨s, hs, obs', hmk, (hF s hs obs' hmk).symm ▸ hob⟩

/-- The concatenated obligations of the elements of a list, each those of its own call sites,
    are those of all their call sites. -/
private theorem SitesObligations.flatten {α : Type} {mk : ObligationsFn} {xs : List α}
    {P : α → TermCallSite → Prop} {f : α → Except String (List Expression.Expr)}
    {r : List Expression.Expr}
    (hr : ∀ y, y ∈ r ↔ ∃ x ∈ xs, ∃ rx, f x = .ok rx ∧ y ∈ rx)
    (hok : ∀ x ∈ xs, ∃ rx, f x = .ok rx)
    (hP : ∀ x ∈ xs, ∀ rx, f x = .ok rx → SitesObligations mk (P x) rx) :
    SitesObligations mk (fun s => ∃ x ∈ xs, P x s) r := by
  refine ⟨fun s ⟨x, hx, hs⟩ => ?_, fun ob => ?_⟩
  · obtain ⟨rx, hrx⟩ := hok x hx
    exact (hP x hx rx hrx).1 s hs
  · rw [hr]
    constructor
    · rintro ⟨x, hx, rx, hrx, hob⟩
      obtain ⟨s, hs, h⟩ := ((hP x hx rx hrx).2 ob).1 hob
      exact ⟨s, ⟨x, hx, hs⟩, h⟩
    · rintro ⟨s, ⟨x, hx, hs⟩, h⟩
      obtain ⟨rx, hrx⟩ := hok x hx
      exact ⟨x, hx, rx, hrx, ((hP x hx rx hrx).2 ob).2 ⟨s, hs, h⟩⟩

/-- The call sites of a conditional: those of its condition, of its then branch under the
    condition, and of its else branch under the condition's negation. -/
private theorem At_ite {names : List String} {m : ExpressionMetadata}
    {c t f : Expression.Expr} {conds : List (ExpressionMetadata × Expression.Expr)}
    {s : TermCallSite} :
    TermCallSite.At names (.ite m c t f) conds s ↔
      (TermCallSite.At names c conds s ∨ TermCallSite.At names t ((coreLoc, c) :: conds) s) ∨
        TermCallSite.At names f ((coreLoc, negCond c) :: conds) s :=
  ⟨fun h => by cases h <;> simp_all, fun h => by
    rcases h with (h | h) | h
    · exact .iteC h
    · exact .iteT h
    · exact .iteF h⟩

/-- The call sites of an equation: those of its two sides. -/
private theorem At_eq {names : List String} {m : ExpressionMetadata} {a b : Expression.Expr}
    {conds : List (ExpressionMetadata × Expression.Expr)} {s : TermCallSite} :
    TermCallSite.At names (.eq m a b) conds s ↔
      TermCallSite.At names a conds s ∨ TermCallSite.At names b conds s :=
  ⟨fun h => by cases h <;> simp_all, fun h => h.elim .eqL .eqR⟩

/-- The call sites of a quantifier: those of its body, under its binder. -/
private theorem At_quant {names : List String} {m : ExpressionMetadata} {k : QuantifierKind}
    {n : String} {ty : Option LMonoTy} {tr b : Expression.Expr}
    {conds : List (ExpressionMetadata × Expression.Expr)} {s : TermCallSite} :
    TermCallSite.At names (.quant m k n ty tr b) conds s ↔
      ∃ s', TermCallSite.At names b (liftConds conds) s' ∧ s = s'.under n ty :=
  ⟨fun h => by cases h; exact ⟨_, ‹_›, rfl⟩, fun ⟨_, h, he⟩ => he ▸ .quant h⟩

/-- The call sites of an abstraction: those of its body, under its binder. -/
private theorem At_abs {names : List String} {m : ExpressionMetadata} {n : String}
    {ty : Option LMonoTy} {b : Expression.Expr}
    {conds : List (ExpressionMetadata × Expression.Expr)} {s : TermCallSite} :
    TermCallSite.At names (.abs m n ty b) conds s ↔
      ∃ s', TermCallSite.At names b (liftConds conds) s' ∧ s = s'.under n ty :=
  ⟨fun h => by cases h; exact ⟨_, ‹_›, rfl⟩, fun ⟨_, h, he⟩ => he ▸ .abs h⟩

/-- The call sites of an operator: itself, applied to no argument, when it is one of `names`. -/
private theorem At_op {names : List String} {m : ExpressionMetadata} {g : CoreIdent}
    {ty : Option LMonoTy} {conds : List (ExpressionMetadata × Expression.Expr)}
    {s : TermCallSite} :
    TermCallSite.At names (.op m g ty) conds s ↔ g.name ∈ names ∧ s = ⟨g.name, ty, [], conds, []⟩ :=
  ⟨fun h => by cases h; exact ⟨‹_›, rfl⟩, fun ⟨hg, he⟩ => he ▸ .op hg⟩

/-- An element of a list paired with its position, as `List.attach` and `List.zipIdx` give it,
    is an element at that position. -/
private theorem exists_mem_attach_zipIdx {α : Type} {l : List α} {P : α → Nat → Prop} :
    (∃ x ∈ l.attach.zipIdx, P x.1.1 x.2) ↔ ∃ i a, l[i]? = some a ∧ P a i := by
  constructor
  · rintro ⟨⟨⟨a, ha⟩, i⟩, hx, hp⟩
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_attach] at hx
    exact ⟨i, a, (by simpa using hx : l[i]? = some a ∧ a ∈ l).1, hp⟩
  · rintro ⟨i, a, hi, hp⟩
    refine ⟨(⟨a, List.mem_of_getElem? hi⟩, i), ?_, hp⟩
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_attach]
    simp [hi]

/-- The call sites of an application whose head `op` is an operator call to one of `names`:
    those of its arguments and the call itself. -/
private theorem At_app_call {names : List String} {m : ExpressionMetadata}
    {fn arg : Expression.Expr} {m' : ExpressionMetadata} {g : CoreIdent} {ty : Option LMonoTy}
    {args : List Expression.Expr} {conds : List (ExpressionMetadata × Expression.Expr)}
    (hcall : getLFuncCall (.app m fn arg) = (.op m' g ty, args)) (hg : g.name ∈ names)
    {s : TermCallSite} :
    TermCallSite.At names (.app m fn arg) conds s ↔
      (∃ i a, args[i]? = some a ∧
        TermCallSite.At names a (operandConds (.op m' g ty) args i conds) s) ∨
        s = ⟨g.name, ty, args, conds, []⟩ := by
  constructor
  · intro h
    cases h with
    | arg h ha hs => rw [hcall] at h; cases h; exact .inl ⟨_, _, ha, hs⟩
    | call h _ => rw [hcall] at h; cases h; exact .inr rfl
    | fn h hop _ | appArg h hop _ => rw [hcall] at h; cases h; cases hop
  · rintro (⟨i, a, ha, hs⟩ | rfl)
    · exact .arg hcall ha hs
    · exact .call hcall hg

/-- The call sites of an application whose head `op` is an operator not among `names`: those
    of its arguments. -/
private theorem At_app_op {names : List String} {m : ExpressionMetadata}
    {fn arg : Expression.Expr} {m' : ExpressionMetadata} {g : CoreIdent} {ty : Option LMonoTy}
    {args : List Expression.Expr} {conds : List (ExpressionMetadata × Expression.Expr)}
    (hcall : getLFuncCall (.app m fn arg) = (.op m' g ty, args)) (hg : g.name ∉ names)
    {s : TermCallSite} :
    TermCallSite.At names (.app m fn arg) conds s ↔
      ∃ i a, args[i]? = some a ∧
        TermCallSite.At names a (operandConds (.op m' g ty) args i conds) s := by
  constructor
  · intro h
    cases h with
    | arg h ha hs => rw [hcall] at h; cases h; exact ⟨_, _, ha, hs⟩
    | call h hg' => rw [hcall] at h; cases h; exact (hg hg').elim
    | fn h hop _ | appArg h hop _ => rw [hcall] at h; cases h; cases hop
  · rintro ⟨i, a, ha, hs⟩
    exact .arg hcall ha hs

/-- The call sites of an application whose head `op` is not an operator: those of its
    arguments, of its function and of its argument. -/
private theorem At_app_nonOp {names : List String} {m : ExpressionMetadata}
    {fn arg op : Expression.Expr} {args : List Expression.Expr}
    {conds : List (ExpressionMetadata × Expression.Expr)}
    (hcall : getLFuncCall (.app m fn arg) = (op, args)) (hop : op.isOp = false)
    {s : TermCallSite} :
    TermCallSite.At names (.app m fn arg) conds s ↔
      (∃ i a, args[i]? = some a ∧ TermCallSite.At names a (operandConds op args i conds) s) ∨
        (TermCallSite.At names fn conds s ∨ TermCallSite.At names arg conds s) := by
  constructor
  · intro h
    cases h with
    | arg h ha hs => rw [hcall] at h; cases h; exact .inl ⟨_, _, ha, hs⟩
    | call h _ => rw [hcall] at h; cases h; cases hop
    | fn h _ hs => exact .inr (.inl hs)
    | appArg h _ hs => exact .inr (.inr hs)
  · rintro (⟨i, a, ha, hs⟩ | hs | hs)
    · exact .arg hcall ha hs
    · exact .fn hcall hop hs
    · exact .appArg hcall hop hs

/-- The path conditions of an operand are those `extractTermObligations.go` walks it under. -/
private theorem operandConds_eq (op : Expression.Expr) (args : List Expression.Expr) (i : Nat)
    (conds : List (ExpressionMetadata × Expression.Expr)) :
    operandConds op args i conds = match operandGuard op args i with
      | some g => (coreLoc, g) :: conds
      | none => conds := by
  cases op <;> try rfl
  rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try rfl
  rcases i with _ | _ | _ <;> rfl

/-- **The obligations of `extractTermObligations.go` are those of the call sites it walks.** -/
private theorem go_spec (names : List String) (mk : ObligationsFn) :
    ∀ e conds obs, extractTermObligations.go names mk e conds = .ok obs →
      SitesObligations mk (TermCallSite.At names e conds) obs := by
  intro e conds
  induction e, conds using extractTermObligations.go.induct with
  | case1 conds m c t f ihc iht ihf =>
    intro obs h
    rw [extractTermObligations.go.eq_def] at h
    simp only [Except.bind_is_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, hc, _, ht, _, hf, rfl⟩ := h
    exact ((ihc _ hc).append (iht _ ht)).append (ihf _ hf) |>.congr fun _ => At_ite.symm
  | case2 conds m g ty =>
    intro obs h
    rw [extractTermObligations.go.eq_def] at h
    unfold extractTermObligations.call at h
    by_cases hg : g.name ∈ names
    · simp only [hg, ite_true, Except.bind_is_ok, Except.ok.injEq] at h
      obtain ⟨obs', hmk, rfl⟩ := h
      exact (SitesObligations.single hmk).congr fun _ =>
        ⟨fun h => At_op.2 ⟨hg, h⟩, fun h => (At_op.1 h).2⟩
    · simp only [hg, ite_false, Except.ok.injEq] at h
      subst h
      exact SitesObligations.nil fun s hs => hg (At_op.1 hs).1
  | case3 conds m fn arg op args hcall iha ihfn iharg =>
    intro obs h
    rw [extractTermObligations.go.eq_def] at h
    dsimp only at h
    rw [hcall] at h
    simp only [Except.bind_is_ok] at h
    obtain ⟨argObs, hargs, h⟩ := h
    obtain ⟨hok, hr⟩ := flatMapM_except_mem hargs
    have hA := (SitesObligations.flatten
      (P := fun x => TermCallSite.At names x.1.1 (operandConds op args x.2 conds)) hr hok
      (by rintro ⟨⟨a, ha⟩, i⟩ - rx hrx; rw [operandConds_eq]; exact iha a ha i rx hrx)).congr
      fun s => exists_mem_attach_zipIdx (P := fun a i =>
        TermCallSite.At names a (operandConds op args i conds) s)
    cases op with
    | op m' g ty =>
      unfold extractTermObligations.call at h
      by_cases hg : g.name ∈ names
      · simp only [hg, ite_true, Except.bind_is_ok, pure, Except.pure, Except.ok.injEq] at h
        obtain ⟨_, ⟨obs', hmk, rfl⟩, rfl⟩ := h
        exact (hA.append (SitesObligations.single hmk)).congr fun _ => (At_app_call hcall hg).symm
      · simp only [hg, ite_false, Except.bind_is_ok, pure, Except.pure, Except.ok.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h
        exact (hA.append (SitesObligations.nil (P := fun _ => False) fun _ h => h)).congr
          fun _ => (Iff.of_eq (or_false _)).trans (At_app_op hcall hg).symm
    | _ =>
      simp only [Except.bind_is_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨_, hfn, _, harg, _, rfl, rfl⟩ := h
      exact (hA.append ((ihfn _ hfn).append (iharg _ harg))).congr
        fun _ => (At_app_nonOp hcall rfl).symm
  | case4 conds m a b iha ihb =>
    intro obs h
    rw [extractTermObligations.go.eq_def] at h
    simp only [Except.bind_is_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, ha, _, hb, rfl⟩ := h
    exact ((iha _ ha).append (ihb _ hb)).congr fun _ => At_eq.symm
  | case5 conds m n ty b ihb =>
    intro obs h
    rw [extractTermObligations.go.eq_def] at h
    simp only [Except.bind_is_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, hb, rfl⟩ := h
    simp only [List.map_attach_eq_pmap, List.pmap_eq_map] at ihb
    exact ((ihb _ hb).under n ty).congr fun _ => At_abs.symm
  | case6 conds m k n ty tr b ihb =>
    intro obs h
    rw [extractTermObligations.go.eq_def] at h
    simp only [Except.bind_is_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, hb, rfl⟩ := h
    simp only [List.map_attach_eq_pmap, List.pmap_eq_map] at ihb
    exact ((ihb _ hb).under n ty).congr fun _ => At_quant.symm
  | case7 e conds hite hop happ heq habs hquant =>
    intro obs h
    cases e with
    | ite => exact (hite _ _ _ _ rfl).elim
    | op => exact (hop _ _ _ rfl).elim
    | app => exact (happ _ _ _ rfl).elim
    | eq => exact (heq _ _ _ rfl).elim
    | abs => exact (habs _ _ _ _ rfl).elim
    | quant => exact (hquant _ _ _ _ _ _ rfl).elim
    | _ =>
      rw [extractTermObligations.go.eq_def] at h
      cases h
      exact SitesObligations.nil fun s hs => nomatch hs

/-! ## Int-valued measures -/

/-- The measure of the callee `callee`, of int-valued measure `μ`, at a call with operator
    annotation `ty` and arguments `args`: `μ` at the call's type instance (the type
    parameters a call does not determine named `termTyVarPrefix` followed by their position,
    apart from `tyTaken`), with the callee's formals replaced by the arguments. -/
@[expose] def intCallMeasure (callee : Function) (μ : Expression.Expr) (ty : Option LMonoTy)
    (args : List Expression.Expr) (tyTaken : Std.HashSet String) : Expression.Expr :=
  let μ := match (LFuncDefined.opInstance? callee ty).map
      (SubstOne.completeParams callee.typeArgs termTyVarPrefix · tyTaken) with
    | some σ => μ.applyTypeSubst [σ]
    | none => μ
  LExpr.substFvarsLifting μ (callee.inputs.keys.zip args)

/-- The obligations of a call site `s` of the callee `callee`, of int-valued measure `μ`, in a
    function of int-valued measure `callerμ`: the callee's measure `m` at the call is
    non-negative (`0 ≤ m`) and below the caller's (`m < callerμ`). A call applying the callee to
    more arguments than its inputs calls it with the first ones. -/
@[expose] def intObligations (callee : Function) (μ callerμ : Expression.Expr)
    (tyTaken : Std.HashSet String) (s : TermCallSite) : List Expression.Expr :=
  let m := intCallMeasure callee μ s.ty (s.args.take callee.inputs.length) tyTaken
  [LExpr.mkApp coreLoc (@intLeFunc CoreLParams).opExpr [LExpr.intConst coreLoc 0, m],
    LExpr.mkApp coreLoc (@intLtFunc CoreLParams).opExpr [m, callerμ]]

/-- The obligations of a call site `s` in a function of int-valued measure `callerμ`, whose
    block's measures are `kinds`: `intObligations` when the callee has an int-valued measure;
    none for a callee outside the block. -/
private def intSiteObligations (kinds : List (String × DecreasesKind × Function))
    (callerμ : Expression.Expr) (tyTaken : Std.HashSet String) (s : TermCallSite) :
    List Expression.Expr :=
  match kinds.find? (fun (n, _, _) => n == s.callee) with
  | some (_, .intValued μ, callee) => intObligations callee μ callerμ tyTaken s
  | _ => []

/-- The int-valued termination measure of `func`, as the termination check reads it: its
    `decreases` clause, a parameter of type `int` read as that parameter; none for a function
    without one, or whose clause names a parameter of another type or no parameter. -/
@[expose] def intMeasureOf? (func : Function) : Option Expression.Expr :=
  match func.measure with
  | some (.read _ id _) =>
    match func.inputs.findWithIdx? id with
    | some (_, .int) => some (.read coreLoc id (.some .int))
    | _ => none
  | some measure => some measure
  | none => none

/-- The obligations of a call site `s` in a function of int-valued measure `callerμ` of the
    block `block`: `intObligations` when the callee is a member of `block` (the first of its
    name) with an int-valued measure; none for a callee outside the block. -/
@[expose] def blockSiteObligations (block : List Function) (callerμ : Expression.Expr)
    (tyTaken : Std.HashSet String) (s : TermCallSite) : List Expression.Expr :=
  match block.find? (·.name.name == s.callee) with
  | some callee =>
    match intMeasureOf? callee with
    | some μ => intObligations callee μ callerμ tyTaken s
    | none => []
  | none => []

/-- At the call site `s`, the measure of the callee, when it is a member of `block` (the first of
    its name) with an int-valued measure, at the first arguments of the call, has no bound
    variable and calls no member of `block`, and the call passes at least as many arguments as
    the callee has inputs, as the termination check requires of it. -/
@[expose] def SiteMeasureClosed (block : List Function) (tyTaken : Std.HashSet String)
    (s : TermCallSite) : Prop :=
  ∀ callee μ, block.find? (·.name.name == s.callee) = some callee → intMeasureOf? callee = some μ →
    let m := intCallMeasure callee μ s.ty (s.args.take callee.inputs.length) tyTaken
    m.hasBVar = false ∧ (∀ o ∈ m.getOps, o.name ∉ block.map (·.name.name)) ∧
      callee.inputs.length ≤ s.args.length

/-- `SiteMeasureClosed` for the measure kinds `kinds`. -/
private def SiteMeasureClosedK (kinds : List (String × DecreasesKind × Function))
    (names : List String) (tyTaken : Std.HashSet String) (s : TermCallSite) : Prop :=
  ∀ n callee μ, kinds.find? (fun (n, _, _) => n == s.callee) = some (n, .intValued μ, callee) →
    let m := intCallMeasure callee μ s.ty (s.args.take callee.inputs.length) tyTaken
    m.hasBVar = false ∧ (∀ o ∈ m.getOps, o.name ∉ names) ∧ callee.inputs.length ≤ s.args.length

/-- An expression that `containsOpCall` finds no call of `names` in has no operator among
    `names`. -/
private theorem getOps_of_containsOpCall {names : List String} :
    ∀ e : Expression.Expr, containsOpCall e names = false → ∀ o ∈ e.getOps, o.name ∉ names := by
  intro e
  induction e <;> simp only [containsOpCall, LExpr.getOps, Bool.or_eq_false_iff,
    List.mem_append, LocShape.children_identifier, List.attach_nil, List.flatMap_nil,
    List.mem_singleton, List.not_mem_nil, decide_eq_false_iff_not] <;> grind

/-- The measure kind list `termCheck` builds for a block of int-valued measures. -/
private def intKinds (block : List Function) : List (String × DecreasesKind × Function) :=
  block.map fun g => (g.name.name, .intValued ((intMeasureOf? g).getD default), g)

/-- The measure kind list of a block of int-valued measures names no datatype. -/
private theorem intKinds_noAdt (block : List Function) :
    (intKinds block).filterMap (fun (_, kind, _) => match kind with
      | .structural _ dtName => some dtName | .intValued _ => none) = [] := by
  simp [intKinds]

/-- `getDecreasesKind` reads an int-valued measure as `intMeasureOf?` does. -/
private theorem getDecreasesKind_of_int {g : Function} {μ : Expression.Expr}
    (tf : @TypeFactory Unit) (h : intMeasureOf? g = some μ) :
    getDecreasesKind g tf = .ok (.intValued μ) := by
  unfold intMeasureOf? at h
  unfold getDecreasesKind
  cases hm : g.measure with
  | none => simp [hm] at h
  | some e =>
    rw [hm] at h
    cases e with
    | read m id ty =>
      simp only at h ⊢
      split at h
      · rename_i hf; cases h; simp [hf]
      · cases h
    | _ => cases h; rfl

/-- On a block of int-valued measures, `intSiteObligations` of the kind list `termCheck` builds
    is `blockSiteObligations`. -/
private theorem intSiteObligations_intKinds {block : List Function}
    (hint : ∀ g ∈ block, (intMeasureOf? g).isSome) (callerμ : Expression.Expr)
    (tyTaken : Std.HashSet String) (s : TermCallSite) :
    intSiteObligations (intKinds block) callerμ tyTaken s =
      blockSiteObligations block callerμ tyTaken s := by
  unfold intSiteObligations blockSiteObligations intKinds
  rw [List.find?_map]
  simp only [Function.comp_def]
  cases hf : block.find? (·.name.name == s.callee) with
  | none => simp
  | some callee =>
    obtain ⟨μ, hμ⟩ := Option.isSome_iff_exists.mp (hint _ (List.mem_of_find?_eq_some hf))
    simp [hμ]

/-- The body of the termination lemma of `func` for the obligation `ob`: `ob` under `func`'s
    preconditions. -/
@[expose] def termLemmaBody (func : Function) (ob : Expression.Expr) : Expression.Expr :=
  (func.preconditions.map (·.expr)).foldr (init := ob) fun p body =>
    LExpr.mkApp coreLoc boolImpliesOp [p, body]

/-- The formula of the termination lemma of `func`, of block `block`, for the obligation `ob`:
    its body (`termLemmaBody`) quantified over `func`'s inputs, with the calls to the functions of
    `block` abstracted. -/
@[expose] def termLemmaFormula (func : Function) (block : List Function) (ob : Expression.Expr) :
    Expression.Expr :=
  Lemma.forallAbstractingCalls block func.typeArgs func.inputs.toList (termLemmaBody func ob)

/-- A call site `s` passes at least as many arguments as its callee has inputs, when the
    callee has an entry in the measure kinds `kinds`. -/
private def SiteFullK (kinds : List (String × DecreasesKind × Function)) (s : TermCallSite) :
    Prop :=
  ∀ n k callee, kinds.find? (fun (n, _, _) => n == s.callee) = some (n, k, callee) →
    callee.inputs.length ≤ s.args.length

/-- **The lemmas `mkTermCheckLemmas` makes for a function of int-valued measure**, in a block of
    int-valued measures, when every call site of its beta-reduced body passes all the callee's
    inputs: one per obligation of the call sites of that body, followed by lemmas `false`. -/
private theorem mkTermCheckLemmas_intValued {func : Function} {block : List Function}
    {callerμ : Expression.Expr} {kinds : List (String × DecreasesKind × Function)}
    {axs : List (String × Expression.Expr)} {tf : @TypeFactory Unit}
    {tyTaken : Std.HashSet String} {rankName : String → String}
    {ls : List (Lemma × Option ExpressionMetadata)} {body : Expression.Expr}
    (hk : ∀ x ∈ kinds, ∃ μ, x.2.1 = .intValued μ) (hb : func.body = some body)
    (hfull : ∀ s, TermCallSite.At (block.map (·.name.name))
      (LExpr.betaReduceRedexesPreservingArgs body) [] s → SiteFullK kinds s)
    (h : mkTermCheckLemmas func block (.intValued callerμ) kinds axs tf tyTaken rankName =
      .ok ls) :
    ∃ obs : List Expression.Expr,
      (∀ ob, ob ∈ obs ↔ ∃ s, TermCallSite.At (block.map (·.name.name))
          (LExpr.betaReduceRedexesPreservingArgs body) [] s ∧
        ob ∈ (intSiteObligations kinds callerμ tyTaken s).map s.close) ∧
      ∃ pre extra, ls = pre ++ extra ∧ (∀ l ∈ pre, l.1.typeArgs = func.typeArgs) ∧
        pre.map (·.1.e) = obs.map (termLemmaFormula func block) ∧
        ∀ l ∈ extra, l.1.e = LExpr.false coreLoc := by
  unfold mkTermCheckLemmas at h
  simp only [hb, computeCallerMeasure, Except.bind_is_ok] at h
  obtain ⟨_, hμ, obs, hobs, hls⟩ := h
  cases hμ
  simp only [pure, Except.pure, Except.ok.injEq] at hls
  subst hls
  refine ⟨obs, (go_spec _ _ _ _ _ hobs).of_fun fun s hs obs' h => ?_, _, _, rfl,
    fun l hl => ?_, ?_, fun l hl => ?_⟩
  · simp only at h
    unfold intSiteObligations
    split at h
    · rename_i _ _ _ callee heq
      obtain ⟨μ, hμ⟩ := hk _ (List.mem_of_find?_eq_some heq)
      simp only at hμ
      subst hμ
      simp only [heq]
      by_cases hlt : s.args.length < callee.inputs.length
      · exact absurd (hfull s hs _ _ _ heq) (by omega)
      have hlen : (callee.inputs.keys.length != (s.args.take callee.inputs.length).length) =
          false := by
        rw [List.length_take, ListMap.keys.length, Nat.min_eq_left (by omega)]
        exact bne_self_eq_false _
      simp only [hlt, ite_false] at h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      simp only [computeCallMeasure, hlen, ite_false, Bool.false_eq_true] at h
      clear hobs hlt hlen
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (exfalso; simp_all; done)
        | (simp at h; done)
        | skip
      all_goals (rename_i hσ _ _ _; cases h; simp only [intObligations, intCallMeasure, hσ])
    · rename_i heq
      simp only [heq]
      cases h; rfl
  · obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hl
    rfl
  · apply List.ext_getElem <;> simp [termLemmaFormula, termLemmaBody]
  · obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hl
    rfl

/-- **At every call site of a function whose lemmas `mkTermCheckLemmas` makes that passes all
    the callee's inputs (`SiteFullK`), the callee's measure has no bound variable and calls no
    member of the block.** -/
private theorem mkTermCheckLemmas_closed {func : Function} {block : List Function}
    {callerμ : Expression.Expr} {kinds : List (String × DecreasesKind × Function)}
    {axs : List (String × Expression.Expr)} {tf : @TypeFactory Unit}
    {tyTaken : Std.HashSet String} {rankName : String → String}
    {ls : List (Lemma × Option ExpressionMetadata)} {body : Expression.Expr}
    (hb : func.body = some body)
    (h : mkTermCheckLemmas func block (.intValued callerμ) kinds axs tf tyTaken rankName =
      .ok ls) :
    ∀ s, TermCallSite.At (block.map (·.name.name)) (LExpr.betaReduceRedexesPreservingArgs body)
      [] s → SiteFullK kinds s → SiteMeasureClosedK kinds (block.map (·.name.name)) tyTaken s := by
  unfold mkTermCheckLemmas at h
  simp only [hb, computeCallerMeasure, Except.bind_is_ok] at h
  obtain ⟨_, hμ, obs, hobs, -⟩ := h
  cases hμ
  intro s hs hfull n callee μ heq
  obtain ⟨obs', h⟩ := (go_spec _ _ _ _ _ hobs).1 s hs
  simp only [heq] at h
  by_cases hlt : s.args.length < callee.inputs.length
  · exact absurd (hfull _ _ _ heq) (by omega)
  have hlen : (callee.inputs.keys.length != (s.args.take callee.inputs.length).length) = false := by
    rw [List.length_take, ListMap.keys.length, Nat.min_eq_left (by omega)]
    exact bne_self_eq_false _
  simp only [hlt, ite_false] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [computeCallMeasure, hlen, ite_false, Bool.false_eq_true] at h
  clear hobs hlen
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (exfalso; simp_all; done)
    | (simp at h; done)
    | skip
  all_goals
    rename_i hσ hbv hco _
    simp only [intCallMeasure, hσ]
    exact ⟨by simpa using hbv, getOps_of_containsOpCall _ (by simpa using hco), by omega⟩

/-! ## The lemmas `termCheck` emits for a block of int-valued measures -/

/-- A recursive block whose members' names differ and one of whose members has an int-valued
    measure (`intMeasureOf?`). -/
private def IntBlock (block : List Function) : Prop :=
  (block.map (·.name.name)).Nodup ∧ (∃ g ∈ block, (intMeasureOf? g).isSome) ∧
    ∀ g ∈ block, Strata.DL.Util.FuncAttr.hasUnverified g.attr = false

/-- `validateStructuralParam` never gives an int-valued measure. -/
private theorem validateStructuralParam_ne_int (g : Function) (tf : @TypeFactory Unit) (idx : Nat)
    (μ : Expression.Expr) : validateStructuralParam g tf idx ≠ .ok (.intValued μ) := by
  intro h
  unfold validateStructuralParam at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals simp_all

/-- An int-valued measure `getDecreasesKind` reads is the one `intMeasureOf?` reads. -/
private theorem intMeasureOf?_of_getDecreasesKind {g : Function} {tf : @TypeFactory Unit}
    {μ : Expression.Expr} (h : getDecreasesKind g tf = .ok (.intValued μ)) :
    intMeasureOf? g = some μ := by
  unfold getDecreasesKind at h
  unfold intMeasureOf?
  cases hm : g.measure with
  | none =>
    simp only [hm] at h
    split at h
    · exact absurd h (validateStructuralParam_ne_int _ _ _ _)
    · cases h
  | some e =>
    simp only [hm] at h
    cases e with
    | read m id ty =>
      simp only at h ⊢
      split at h
      · rename_i hf; cases h; simp [hf]
      · exact absurd h (validateStructuralParam_ne_int _ _ _ _)
      · cases h
    | _ => cases h; rfl

/-- The measure kind list `termCheck` builds for a block, read one member at a time. -/
private def KindOf (tf : @TypeFactory Unit) (g : Function)
    (x : String × DecreasesKind × Function) : Prop :=
  x = (g.name.name, x.2.1, g) ∧ getDecreasesKind g tf = .ok x.2.1

/-- A measure kind list of a block whose kinds are all int-valued is the one of a block of
    int-valued measures. -/
private theorem eq_intKinds_of_rel {tf : @TypeFactory Unit} :
    ∀ {l : List Function} {ks : List (String × DecreasesKind × Function)},
      List.Rel₂ (KindOf tf) l ks → (∀ x ∈ ks, ∃ μ, x.2.1 = .intValued μ) →
      ks = intKinds l ∧ ∀ g ∈ l, (intMeasureOf? g).isSome
  | _, _, .nil, _ => ⟨rfl, by simp⟩
  | g :: _, x :: _, .cons hx hrest, hk => by
    obtain ⟨μ, hμ⟩ := hk x List.mem_cons_self
    obtain ⟨hks, hint⟩ := eq_intKinds_of_rel hrest fun y hy => hk y (List.mem_cons_of_mem _ hy)
    have hg := intMeasureOf?_of_getDecreasesKind (hμ ▸ hx.2)
    refine ⟨?_, fun g' hg' => ?_⟩
    · rw [hx.1, hμ, hks]
      simp [intKinds, hg]
    · rcases List.mem_cons.mp hg' with rfl | hg'
      · simp [hg]
      · exact hint g' hg'

/-- The declarations `out` hold a termination lemma for every obligation of every call site of
    every member of the block `block` of int-valued measures: for a member `f` of measure `μ` and
    body `body`, and each call site `s` of the beta-reduced `body`, each obligation of
    `blockSiteObligations block μ tyTaken s` under the path conditions of `s` and quantified over
    the binders `s` is under (`TermCallSite.close`) is, under `f`'s preconditions and quantified
    over `f`'s inputs with the calls to `block` abstracted (`termLemmaFormula`), the formula of a
    lemma of `out` with `f`'s type parameters; and the callee's measure at `s` has no bound
    variable and calls no member of the block, and `s` passes at least as many arguments as the
    callee has inputs (`SiteMeasureClosed`). -/
@[expose] def IntBlockLemmasIn (block : List Function) (tyTaken : Std.HashSet String)
    (out : List Decl) : Prop :=
  ∀ f ∈ block, ∀ μ, intMeasureOf? f = some μ → ∀ body, f.body = some body →
    ∀ s, TermCallSite.At (block.map (·.name.name)) (LExpr.betaReduceRedexesPreservingArgs body)
      [] s → SiteMeasureClosed block tyTaken s ∧
    ∀ ob ∈ (blockSiteObligations block μ tyTaken s).map s.close,
      ∃ l md, Decl.lemma l md ∈ out ∧ l.typeArgs = f.typeArgs ∧
        l.e = termLemmaFormula f block ob

/-- Declarations holding the lemmas of a block still hold them when extended. -/
private theorem IntBlockLemmasIn.mono {block : List Function} {tyTaken : Std.HashSet String}
    {out out' : List Decl} (h : IntBlockLemmasIn block tyTaken out)
    (hsub : ∀ d ∈ out, d ∈ out') : IntBlockLemmasIn block tyTaken out' :=
  fun f hf μ hμ body hb s hs => ⟨(h f hf μ hμ body hb s hs).1, fun ob hob =>
    have ⟨l, md, hl, h1, h2⟩ := (h f hf μ hμ body hb s hs).2 ob hob
    ⟨l, md, hsub _ hl, h1, h2⟩⟩

/-- The lemmas `ls`, with their locations, are those of the member `g` of the block `block` of
    int-valued measures, up to their names, when every call site of `g`'s beta-reduced body passes
    all the callee's inputs: one per obligation of the call sites of that body, followed by
    others; and they include a lemma `false` when a call site of that body passes fewer. -/
private def LemmasFor (block : List Function) (tyTaken : Std.HashSet String) (g : Function)
    (ls : List (Lemma × Option ExpressionMetadata)) : Prop :=
  ∀ μ, intMeasureOf? g = some μ → ∀ body, g.body = some body →
    ((∀ s, TermCallSite.At (block.map (·.name.name)) (LExpr.betaReduceRedexesPreservingArgs body)
      [] s → SiteFullK (intKinds block) s) →
    (∀ s, TermCallSite.At (block.map (·.name.name)) (LExpr.betaReduceRedexesPreservingArgs body)
      [] s → SiteMeasureClosed block tyTaken s) ∧ ∃ obs : List Expression.Expr,
      (∀ ob, ob ∈ obs ↔ ∃ s, TermCallSite.At (block.map (·.name.name))
          (LExpr.betaReduceRedexesPreservingArgs body) [] s ∧
        ob ∈ (blockSiteObligations block μ tyTaken s).map s.close) ∧
      ∃ pre extra, ls = pre ++ extra ∧ (∀ l ∈ pre, l.1.typeArgs = g.typeArgs) ∧
        pre.map (·.1.e) = obs.map (termLemmaFormula g block)) ∧
    ∀ s, TermCallSite.At (block.map (·.name.name)) (LExpr.betaReduceRedexesPreservingArgs body)
      [] s → ¬ SiteFullK (intKinds block) s → ∃ l ∈ ls, l.1.e = LExpr.false coreLoc

/-- On a block of int-valued measures, `SiteMeasureClosedK` of the kind list `termCheck` builds
    is `SiteMeasureClosed`. -/
private theorem siteMeasureClosed_intKinds {block : List Function} {tyTaken : Std.HashSet String}
    {s : TermCallSite}
    (h : SiteMeasureClosedK (intKinds block) (block.map (·.name.name)) tyTaken s) :
    SiteMeasureClosed block tyTaken s := by
  intro callee μ hf hμ
  refine h callee.name.name callee μ ?_
  unfold intKinds
  rw [List.find?_map]
  simp only [Function.comp_def, hf, hμ, Option.map_some, Option.getD_some]

/-- The innermost head of an application, the expression itself when it is not one. -/
private def appHead : Expression.Expr → Expression.Expr
  | .app _ f _ => appHead f
  | e => e

/-- The head `getLFuncCall` finds is an operator exactly when the innermost head is. -/
private theorem getLFuncCall_go_isOp (e : Expression.Expr) :
    (∀ acc, (getLFuncCall.go e acc).1.isOp = (appHead e).isOp) ∧
    ∀ m x acc, (getLFuncCall.go (.app m e x) acc).1.isOp = (appHead e).isOp := by
  induction e with
  | app m f a ihf _ => exact ⟨ihf.2 m a, fun _ _ _ => ihf.1 _⟩
  | op => exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  | _ => exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩

/-- `unappliedUses` walks an application whose innermost head is not an operator through its
    function and its argument. -/
private theorem unappliedUses_go_app {arity : List (String × Nat)} {m : ExpressionMetadata}
    {fn arg : Expression.Expr} (h : (appHead fn).isOp = false) :
    unappliedUses.go arity (.app m fn arg) = unappliedUses.go arity fn ++
      unappliedUses.go arity arg := by
  rw [unappliedUses.go]
  split
  rename_i op args hget
  have hop : op.isOp = false := by
    have hcall := (getLFuncCall_go_isOp fn).2 m arg []
    rw [show getLFuncCall.go (.app m fn arg) [] = (op, args) from hget] at hcall
    exact hcall.trans h
  dsimp only
  split
  · simp [LExpr.isOp] at hop
  · rfl

/-- An argument that `getLFuncCall` collects under a head that is not an operator, other than
    one of the accumulator `acc`, has its uses among those of the whole application. -/
private theorem unappliedUses_go_of_arg {arity : List (String × Nat)} (e : Expression.Expr) :
    (∀ acc, (getLFuncCall.go e acc).1.isOp = false → ∀ a ∈ (getLFuncCall.go e acc).2,
      a ∈ acc ∨ (unappliedUses.go arity a ≠ [] → unappliedUses.go arity e ≠ [])) ∧
    ∀ m x acc, (getLFuncCall.go (.app m e x) acc).1.isOp = false →
      ∀ a ∈ (getLFuncCall.go (.app m e x) acc).2,
      a ∈ acc ∨ (unappliedUses.go arity a ≠ [] → unappliedUses.go arity (.app m e x) ≠ []) := by
  induction e with
  | app m f a ihf _ =>
    refine ⟨ihf.2 m a, fun m' x acc hop b hb => ?_⟩
    have hf : (appHead f).isOp = false := ((getLFuncCall_go_isOp f).1 _).symm.trans hop
    rw [unappliedUses_go_app (fn := .app m f a) hf, unappliedUses_go_app hf]
    rcases ihf.1 _ hop b hb with hb | hb
    · simp only [List.cons_append, List.nil_append, List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      · exact .inr fun h => by simp [h]
      · exact .inr fun h => by simp [h]
      · exact .inl hb
    · exact .inr fun h => by simp [hb h]
  | op => exact ⟨fun _ _ _ hb => .inl hb, fun _ _ _ h => nomatch h⟩
  | _ => exact ⟨fun _ _ _ hb => .inl hb, fun _ _ _ _ _ hb => .inl hb⟩

/-- At a call site of a function of the block passing fewer arguments than the callee has
    inputs, `unappliedUses` lists a use. -/
private theorem unappliedUses_go_ne_nil_of_at {arity : List (String × Nat)} {names : List String}
    {e : Expression.Expr} {conds : List (ExpressionMetadata × Expression.Expr)}
    {s : TermCallSite} (h : TermCallSite.At names e conds s) {k : Nat}
    (hk : arity.lookup s.callee = some k) (hlt : s.args.length < k) :
    unappliedUses.go arity e ≠ [] := by
  induction h with
  | iteC _ ih | iteT _ ih | iteF _ ih =>
    rw [unappliedUses.go]; simp [ih hk hlt]
  | eqL _ ih | eqR _ ih =>
    rw [unappliedUses.go]; simp [ih hk hlt]
  | abs _ ih | quant _ ih =>
    rw [unappliedUses.go]; exact ih hk hlt
  | op _ =>
    rw [unappliedUses.go]
    simp only at hk hlt
    simp [hk]; omega
  | @arg m fn arg op args i a conds s hget hi _ ih =>
    cases hop : op.isOp
    · have hgo := (unappliedUses_go_of_arg (arity := arity) (.app m fn arg)).1 []
      rw [show getLFuncCall.go (.app m fn arg) [] = (op, args) from hget] at hgo
      exact ((hgo hop a (List.mem_of_getElem? hi)).resolve_left (by simp)) (ih hk hlt)
    obtain ⟨m', g, ty, rfl⟩ : ∃ m' g ty, op = .op m' g ty := by
      cases op <;> first | exact ⟨_, _, _, rfl⟩ | simp [LExpr.isOp] at hop
    have hne : (args.attach.flatMap fun ⟨a, _⟩ => unappliedUses.go arity a) ≠ [] := by
      simp only [ne_eq, List.flatMap_eq_nil_iff, List.mem_attach, true_implies, Subtype.forall]
      exact fun hall => ih hk hlt (hall a (List.mem_of_getElem? hi))
    rw [unappliedUses.go]
    split
    rename_i op' args' hget'
    rw [hget] at hget'
    cases hget'
    dsimp only
    split <;> (try split) <;> first
      | exact hne
      | exact List.append_ne_nil_of_left_ne_nil hne _
  | @call m fn arg m' g ty args conds hget _ =>
    rw [unappliedUses.go]
    split
    rename_i op' args' hget'
    rw [hget] at hget'
    cases hget'
    simp only at hk hlt
    simp only [hk]
    split <;> first | omega | simp_all
  | @fn m fn arg op args conds s hget hop _ ih | @appArg m fn arg op args conds s hget hop _ ih =>
    have hf : (appHead fn).isOp = false := by
      have := (getLFuncCall_go_isOp fn).2 m arg []
      rw [show getLFuncCall.go (.app m fn arg) [] = (op, args) from hget] at this
      exact this.symm.trans hop
    rw [unappliedUses_go_app hf]
    simp [ih hk hlt]

/-- The input count list `mkTermCheckLemmas` builds gives a function's input count wherever the
    kind list `termCheck` builds for a block of int-valued measures finds it. -/
private theorem lookup_of_find?_intKinds {block : List Function} {c n : String}
    {k : DecreasesKind} {callee : Function}
    (h : (intKinds block).find? (fun (n, _, _) => n == c) = some (n, k, callee)) :
    (block.map fun g => (g.name.name, g.inputs.length)).lookup c = some callee.inputs.length := by
  induction block with
  | nil => simp [intKinds] at h
  | cons g t ih =>
    simp only [intKinds, List.map_cons, List.find?_cons] at h ih
    simp only [List.map_cons, List.lookup_cons]
    by_cases hc : g.name.name = c
    · subst hc
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
      rw [h.2.2]
    · have hc' : (c == g.name.name) = false := beq_eq_false_iff_ne.mpr (Ne.symm hc)
      simp only [beq_eq_false_iff_ne.mpr hc, hc'] at h ⊢
      exact ih h

/-- **The lemmas `mkTermCheckLemmas` makes for a function, in a block of int-valued measures,
    whose beta-reduced body has a call site passing fewer arguments than the callee has inputs,
    include a lemma `false`.** -/
private theorem mkTermCheckLemmas_false_of_short {func : Function} {block : List Function}
    {callerμ : Expression.Expr} {axs : List (String × Expression.Expr)}
    {tf : @TypeFactory Unit} {tyTaken : Std.HashSet String} {rankName : String → String}
    {ls : List (Lemma × Option ExpressionMetadata)} {body : Expression.Expr} {s : TermCallSite}
    (hb : func.body = some body)
    (hs : TermCallSite.At (block.map (·.name.name)) (LExpr.betaReduceRedexesPreservingArgs body)
      [] s)
    (hshort : ¬ SiteFullK (intKinds block) s)
    (h : mkTermCheckLemmas func block (.intValued callerμ) (intKinds block) axs tf tyTaken
      rankName = .ok ls) :
    ∃ l ∈ ls, l.1.e = LExpr.false coreLoc := by
  simp only [SiteFullK, Classical.not_forall, Nat.not_le] at hshort
  obtain ⟨_, _, _, heq, hlt⟩ := hshort
  have hne : unappliedUses (block.map fun g => (g.name.name, g.inputs.length)) body ≠ [] :=
    unappliedUses_go_ne_nil_of_at hs (lookup_of_find?_intKinds heq) hlt
  unfold mkTermCheckLemmas at h
  simp only [hb, computeCallerMeasure, Except.bind_is_ok] at h
  obtain ⟨_, hμ, obs, -, hls⟩ := h
  cases hμ
  simp only [pure, Except.pure, Except.ok.injEq] at hls
  subst hls
  have hpos := List.length_pos_iff.mpr hne
  exact ⟨_, List.mem_append_right _ (List.mem_mapIdx.mpr ⟨0, by simp; omega, rfl⟩), rfl⟩
/-- The lemmas `mkTermCheckLemmas` makes for a member of a block of int-valued measures, renamed,
    are `LemmasFor` the member. -/
private theorem lemmasFor_of_mk {block : List Function}
    (hint : ∀ g ∈ block, (intMeasureOf? g).isSome) {g : Function}
    {axs : List (String × Expression.Expr)} {tf : @TypeFactory Unit}
    {tyTaken : Std.HashSet String} {rankName : String → String}
    {r ls : List (Lemma × Option ExpressionMetadata)}
    (hr : mkTermCheckLemmas g block (.intValued ((intMeasureOf? g).getD default))
      (intKinds block) axs tf tyTaken rankName = .ok r)
    (hls : ls.map (fun l => (l.1.e, l.1.typeArgs)) = r.map (fun l => (l.1.e, l.1.typeArgs))) :
    LemmasFor block tyTaken g ls := by
  intro μ hμ body hb
  rw [hμ, Option.getD_some] at hr
  refine ⟨fun hfull => ?_, fun s hs hshort => ?_⟩
  rotate_left
  · obtain ⟨l, hl, hle⟩ := mkTermCheckLemmas_false_of_short hb hs hshort hr
    have hmem : (l.1.e, l.1.typeArgs) ∈ ls.map (fun l => (l.1.e, l.1.typeArgs)) :=
      hls ▸ List.mem_map_of_mem hl
    obtain ⟨l', hl', he'⟩ := List.mem_map.mp hmem
    exact ⟨l', hl', (Prod.mk.inj he').1.trans hle⟩
  obtain ⟨obs, hobs, pre, extra, rfl, hty, hmap, -⟩ := mkTermCheckLemmas_intValued
    (fun x hx => by
      simp only [intKinds, List.mem_map] at hx
      obtain ⟨_, _, rfl⟩ := hx
      exact ⟨_, rfl⟩)
    hb hfull hr
  rw [List.map_append, List.map_eq_append_iff] at hls
  obtain ⟨pre', extra', rfl, hpre, -⟩ := hls
  refine ⟨fun s hs => siteMeasureClosed_intKinds (mkTermCheckLemmas_closed hb hr s hs (hfull s hs)),
    obs, fun ob => by simp only [hobs, intSiteObligations_intKinds hint], pre', extra', rfl,
    fun l hl => ?_, ?_⟩
  · have hmem : (l.1.e, l.1.typeArgs) ∈ pre.map (fun l => (l.1.e, l.1.typeArgs)) :=
      hpre ▸ List.mem_map_of_mem hl
    obtain ⟨l', hl', he'⟩ := List.mem_map.mp hmem
    exact (Prod.mk.inj he').2 ▸ hty l' hl'
  · rw [← hmap]
    simpa [Function.comp_def] using congrArg (List.map Prod.fst) hpre

/-- In a block whose members' names differ, the kind list `termCheck` builds finds a member's
    own entry. -/
private theorem find?_intKinds {block : List Function} (hnd : (block.map (·.name.name)).Nodup)
    {g : Function} (hg : g ∈ block) :
    (intKinds block).find? (fun x => x.1 == g.name.name) =
      some (g.name.name, .intValued ((intMeasureOf? g).getD default), g) := by
  induction block with
  | nil => cases hg
  | cons h t ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [intKinds, List.map_cons, List.find?_cons] at ih ⊢
    rcases List.mem_cons.mp hg with rfl | hg
    · simp
    · have hne : (h.name.name == g.name.name) = false := by
        simp only [beq_eq_false_iff_ne]
        rintro heq
        exact hnd.1 ⟨g, hg, heq.symm⟩
      simp only [hne]
      exact ih hnd.2 hg

/-- The lemma at position `j` of the lemmas of the member at position `i` of a block is among the
    lemmas `termCheck` records for the block, with their metadata. -/
private theorem lemma_mem_marked {block : List Function}
    {T : List (List (Lemma × Option ExpressionMetadata))}
    (mdOf : Function → Option ExpressionMetadata → Nat → Nat → Imperative.MetaData Expression)
    {i j : Nat} (hi : i < block.length) (hi' : i < T.length) (hj : j < T[i].length) :
    Decl.lemma T[i][j].1 (mdOf block[i] T[i][j].2 j T[i].length) ∈ (((block.zip T).flatMap
      fun x => x.2.mapIdx fun i (l, loc) => (l, mdOf x.1 loc i x.2.length)).map
        fun p => Decl.lemma p.1 p.2) := by
  simp only [List.mem_map, List.mem_flatMap]
  refine ⟨(T[i][j].1, mdOf block[i] T[i][j].2 j T[i].length), ⟨(block[i], T[i]), ?_, ?_⟩, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨i, by simp only [List.length_zip]; omega, by simp⟩
  · exact List.mem_mapIdx.mpr ⟨j, hj, rfl⟩

/-- The lemmas `termCheck` records for each member of a block of int-valued measures, with their
    metadata, include one for every obligation of every call site of the member, when every call
    site of every member passes all the callee's inputs. -/
private theorem lemmas_of_rel {block : List Function} {tyTaken : Std.HashSet String}
    {T : List (List (Lemma × Option ExpressionMetadata))}
    (h : List.Rel₂ (LemmasFor block tyTaken) block T)
    (hfull : ∀ f ∈ block, ∀ body, f.body = some body → ∀ s, TermCallSite.At
      (block.map (·.name.name)) (LExpr.betaReduceRedexesPreservingArgs body) [] s →
      SiteFullK (intKinds block) s)
    (mdOf : Function → Option ExpressionMetadata → Nat → Nat → Imperative.MetaData Expression) :
    IntBlockLemmasIn block tyTaken (((block.zip T).flatMap fun x =>
      x.2.mapIdx fun i (l, loc) => (l, mdOf x.1 loc i x.2.length)).map
        fun p => Decl.lemma p.1 p.2) := by
  intro f hf μ hμ body hb s hs
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  have hlen := h.length_eq
  have hi' : i < T.length := hlen ▸ hi
  have hR : LemmasFor block tyTaken block[i] T[i] :=
    h.get? i (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')
  obtain ⟨hcl, obs, hobs, pre, extra, hT, hty, hmap⟩ := (hR μ hμ body hb).1 (hfull _ hf body hb)
  refine ⟨hcl s hs, fun ob hob => ?_⟩
  have hmem : termLemmaFormula block[i] block ob ∈ pre.map (·.1.e) := by
    rw [hmap]; exact List.mem_map_of_mem ((hobs ob).2 ⟨s, hs, hob⟩)
  obtain ⟨l, hl, hle⟩ := List.mem_map.mp hmem
  have hl' : l ∈ T[i] := hT ▸ List.mem_append_left _ hl
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl'
  exact ⟨_, _, lemma_mem_marked mdOf hi hi' hj, hty _ hl, hle⟩

/-- The declarations `out` hold a lemma `false` of a member of the block `block` with metadata
    `md`: `out` holds the block with each member's lemma list extended by a list of names, one
    of which is the lemma's. -/
private def BlockFalseLemmaIn (block : List Function) (md : Imperative.MetaData Expression)
    (out : List Decl) : Prop :=
  ∃ l lmd, Decl.lemma l lmd ∈ out ∧ l.e = LExpr.false coreLoc ∧
    ∃ ns : List (List String), ns.length = block.length ∧
      Decl.recFuncBlock ((block.zip ns).map fun x => { x.1 with lemmas := x.1.lemmas ++ x.2 }) md
        ∈ out ∧ ∃ n ∈ ns, l.name ∈ n

/-- The declarations `out` hold the lemmas of the block `block` of int-valued measures
    (`IntBlockLemmasIn`), or a lemma `false` of a member of the block (`BlockFalseLemmaIn`). -/
private def IntBlockLemmasOrFalse (block : List Function) (md : Imperative.MetaData Expression)
    (tyTaken : Std.HashSet String) (out : List Decl) : Prop :=
  IntBlockLemmasIn block tyTaken out ∨ BlockFalseLemmaIn block md out

/-- Declarations holding the lemmas of a block, or a lemma `false` of a member, still do when
    extended. -/
private theorem IntBlockLemmasOrFalse.mono {block : List Function}
    {md : Imperative.MetaData Expression} {tyTaken : Std.HashSet String} {out out' : List Decl}
    (h : IntBlockLemmasOrFalse block md tyTaken out) (hsub : ∀ d ∈ out, d ∈ out') :
    IntBlockLemmasOrFalse block md tyTaken out' :=
  h.imp (·.mono hsub) fun ⟨l, lmd, hl, he, ns, hlen, hb, hn⟩ =>
    ⟨l, lmd, hsub _ hl, he, ns, hlen, hsub _ hb, hn⟩

/-- The lemmas `termCheck` makes for a block of int-valued measures include a lemma `false` of
    a member when a call site of a member passes fewer arguments than the callee has inputs. -/
private theorem false_of_rel {block : List Function} {tyTaken : Std.HashSet String}
    {T : List (List (Lemma × Option ExpressionMetadata))}
    (h : List.Rel₂ (LemmasFor block tyTaken) block T)
    (hint : ∀ g ∈ block, (intMeasureOf? g).isSome)
    (hshort : ¬ ∀ f ∈ block, ∀ body, f.body = some body → ∀ s, TermCallSite.At
      (block.map (·.name.name)) (LExpr.betaReduceRedexesPreservingArgs body) [] s →
      SiteFullK (intKinds block) s) :
    ∃ i, ∃ _ : i < block.length, ∃ hi' : i < T.length, ∃ j, ∃ _ : j < T[i].length,
      T[i][j].1.e = LExpr.false coreLoc := by
  simp only [Classical.not_forall] at hshort
  obtain ⟨f, hf, body, hb, s, hs, hns⟩ := hshort
  obtain ⟨μ, hμ⟩ := Option.isSome_iff_exists.mp (hint f hf)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  have hi' : i < T.length := h.length_eq ▸ hi
  have hR : LemmasFor block tyTaken block[i] T[i] :=
    h.get? i (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')
  obtain ⟨l, hl, hle⟩ := (hR μ hμ body hb).2 s hs hns
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
  exact ⟨i, hi, hi', j, hj, hle⟩

/-- **`termCheck`'s declaration loop emits, for every block of int-valued measures, a
    termination lemma for every obligation of every call site of the block
    (`IntBlockLemmasIn`), or a lemma `false` for a member of the block, as it does for a member
    used without all its arguments** (`IntBlockLemmasOrFalse`). -/
private theorem termCheckDecls_intLemmas (taken : Std.HashSet String) (decls : List Decl)
    (tf : @TypeFactory Unit) (emitted : Std.HashSet String) (tyTaken : Std.HashSet String) :
    Post (termCheckDecls taken decls tf emitted tyTaken) fun (_, out) =>
      ∀ fs md, Decl.recFuncBlock fs md ∈ decls → IntBlock fs → IntBlockLemmasOrFalse fs md tyTaken out := by
  unfold termCheckDecls
  refine Post.bind (Post.true _) fun _ _ => ?_
  refine Post.bind (Q₁ := fun (b : Array Decl × Bool × List Decl × @TypeFactory Unit ×
      Std.HashSet String × Std.HashSet String) =>
      ∀ fs md, Decl.recFuncBlock fs md ∈ decls → IntBlock fs →
        IntBlockLemmasOrFalse fs md tyTaken b.1.toList)
    (Post.loop (fun b => b.2.2.1.length) (I := fun b =>
      (∀ d ∈ b.2.2.1, d ∈ decls) ∧
      ∀ fs md, Decl.recFuncBlock fs md ∈ decls → IntBlock fs →
        Decl.recFuncBlock fs md ∈ b.2.2.1 ∨ IntBlockLemmasOrFalse fs md tyTaken b.1.toList) ?_ _
      ⟨fun _ h => h, fun _ _ h _ => .inl h⟩) ?_
  · rintro ⟨acc, changed, remaining, tf', em, tk⟩ ⟨hrem, hacc⟩
    dsimp only at hrem hacc ⊢
    cases remaining with
    | nil =>
      simp only [ne_eq, not_true_eq_false, dite_false]
      exact Post.pure fun fs md hd hint => (hacc fs md hd hint).resolve_left (by simp)
    | cons d rest =>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, dite_true, List.head_cons,
        List.tail_cons]
      -- The invariant after the step, from an output `acc'` extending `acc` that holds the
      -- lemmas of `d` when `d` is a block of int-valued measures.
      have fin : ∀ acc' : Array Decl, (∀ x ∈ acc.toList, x ∈ acc'.toList) →
          (∀ fs md, d = .recFuncBlock fs md → IntBlock fs →
            IntBlockLemmasOrFalse fs md tyTaken acc'.toList) →
          ((∀ e ∈ rest, e ∈ decls) ∧ ∀ fs md, Decl.recFuncBlock fs md ∈ decls → IntBlock fs →
            Decl.recFuncBlock fs md ∈ rest ∨ IntBlockLemmasOrFalse fs md tyTaken acc'.toList) ∧
          rest.length < (d :: rest).length := by
        intro acc' hsub hd
        refine ⟨⟨fun e he => hrem e (.tail _ he), fun fs md' hm hint => ?_⟩, by simp⟩
        rcases hacc fs md' hm hint with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact .inr (hd fs md' h.symm hint)
          · exact .inl h
        · exact .inr (h.mono hsub)
      cases d with
      | recFuncBlock funcs md =>
        dsimp only
        by_cases hint : IntBlock funcs
        · obtain ⟨hnd, ⟨g₀, hg₀, hμ₀⟩, hver⟩ := hint
          refine Post.bind (Post.forIn
              (I := fun rest b => ∃ pre, funcs = pre ++ rest ∧ List.Rel₂ (KindOf tf') pre b.reverse)
              (Q := fun ks : List (String × DecreasesKind × Function) =>
                List.Rel₂ (KindOf tf') funcs ks.reverse) ?_ ?_ funcs [] ⟨[], rfl, .nil⟩)
              fun ks hks => ?_
          · rintro b ⟨pre, hpre, hb⟩
            simp only [List.append_nil] at hpre
            exact hpre ▸ hb
          · rintro x rest' b ⟨pre, rfl, hb⟩
            simp only [hver x (by simp), Bool.false_eq_true, ite_false]
            cases hk : getDecreasesKind x tf' with
            | error msg => exact Post.bind Post.throw fun _ h => (h : False).elim
            | ok kind =>
              exact Post.pure ⟨pre ++ [x], by simp, by simpa using hb.append (.cons ⟨rfl, hk⟩ .nil)⟩
          split
          · exact Post.bind Post.throw fun _ h => (h : False).elim
          rename_i hmix
          obtain ⟨⟨a₀, k₀, g₁⟩, hx₀, hR₀⟩ := hks.exists_of_mem_left hg₀
          obtain ⟨μ₀, hμ₀'⟩ := Option.isSome_iff_exists.mp hμ₀
          have hk₀ : k₀ = .intValued μ₀ :=
            Except.ok.inj (hR₀.2.symm.trans (getDecreasesKind_of_int tf' hμ₀'))
          subst hk₀
          have hall : ∀ x ∈ ks.reverse, ∃ μ, x.2.1 = .intValued μ := by
            rintro ⟨a, k, g⟩ hx
            cases k with
            | intValued μ => exact ⟨μ, rfl⟩
            | structural i n =>
              refine (hmix ?_).elim
              simp only [Bool.and_eq_true, List.any_eq_true]
              exact ⟨⟨_, hx, rfl⟩, ⟨_, hx₀, rfl⟩⟩
          obtain ⟨hks', hint1⟩ := eq_intKinds_of_rel hks hall
          simp only [hks']
          have hadt := intKinds_noAdt funcs
          simp only [intKinds, List.filterMap_map, Function.comp_def] at hadt ⊢
          rw [hadt]
          simp only [List.eraseDups_nil, List.foldl_nil, List.reverse_nil, List.flatMap_nil,
            List.filterMap_nil]
          rw [show List.map (fun g : Function =>
            (g.name.name, DecreasesKind.intValued ((intMeasureOf? g).getD default), g)) funcs =
              intKinds funcs from rfl]
          refine Post.bind (Post.true _) fun _ _ => ?_
          refine Post.bind (Post.forIn
              (I := fun rest b => ∃ pre, funcs = pre ++ rest ∧
                List.Rel₂ (LemmasFor funcs tyTaken) pre b.2.reverse)
              (Q := fun b : Std.HashSet String × List (List (Lemma × Option ExpressionMetadata)) =>
                List.Rel₂ (LemmasFor funcs tyTaken) funcs b.2.reverse) ?_ ?_ funcs (tk, [])
              ⟨[], rfl, .nil⟩) fun T hT => ?_
          · rintro b ⟨pre, hpre, hb⟩
            simp only [List.append_nil] at hpre
            exact hpre ▸ hb
          · rintro x rest' b ⟨pre, rfl, hb⟩
            rw [find?_intKinds hnd (by simp)]
            dsimp only
            split
            · exact Post.bind Post.throw fun _ h => (h : False).elim
            · rename_i r hr
              refine Post.bind (Post.pure (Q := fun lemmas => lemmas = r) rfl) fun y hl => ?_
              subst y
              refine Post.bind (Post.forIn
                  (I := fun rest b => ∃ pre', r = pre' ++ rest ∧
                    b.2.reverse.map (fun l => (l.1.e, l.1.typeArgs)) =
                      pre'.map (fun l => (l.1.e, l.1.typeArgs)))
                  (Q := fun b : Std.HashSet String × List (Lemma × Option ExpressionMetadata) =>
                    b.2.reverse.map (fun l => (l.1.e, l.1.typeArgs)) =
                      r.map (fun l => (l.1.e, l.1.typeArgs))) ?_ ?_ r (b.1, []) ⟨[], rfl, rfl⟩)
                fun b' hb' => ?_
              · rintro b ⟨pre', hpre', hb⟩
                simp only [List.append_nil] at hpre'
                exact hpre' ▸ hb
              · rintro l rest'' b ⟨pre', rfl, hb⟩
                exact Post.pure ⟨pre' ++ [l], by simp, by simp [hb]⟩
              · exact Post.pure ⟨pre ++ [x], by simp,
                  by simpa using hb.append (.cons (lemmasFor_of_mk hint1 hr hb') .nil)⟩
          refine Post.bind (Post.true _) fun _ _ => ?_
          by_cases hfa : ¬ ∀ f ∈ funcs, ∀ body, f.body = some body → ∀ s, TermCallSite.At
              (funcs.map (·.name.name)) (LExpr.betaReduceRedexesPreservingArgs body) [] s →
              SiteFullK (intKinds funcs) s
          · obtain ⟨i, hi, hi', j, hj, hle⟩ := false_of_rel hT hint1 hfa
            have hl := lemma_mem_marked (fun f loc i n =>
              let lmd := ((atLoc md loc).markGenerated generatedMark).push
                (terminationMark f.name.name i n)
              if loc.isSome then lmd.push terminationRefusalMark else lmd) hi hi' hj
            split
            · rename_i hE
              simp only [List.isEmpty_nil, Bool.true_and, List.isEmpty_iff] at hE
              rw [hE] at hl
              cases hl
            · refine Post.pure (fin _ (fun x hx => by simp [hx]) fun fs md' h _ => ?_)
              cases h
              refine .inr ⟨_, _, by
                  simp only [Array.toList_push, List.mem_append, Array.toList_append,
                    List.mem_cons]
                  exact .inl (.inr hl), hle, T.2.reverse.map (·.map (·.1.name)), ?_, ?_,
                T.2.reverse[i].map (·.1.name), List.mem_map_of_mem (List.getElem_mem _),
                List.mem_map_of_mem (List.getElem_mem hj)⟩
              · simp [hT.length_eq]
              · simp only [Array.toList_push, List.mem_append, List.mem_singleton]
                right
                rw [List.zip_map_right, List.map_map]
                rfl
          rw [Classical.not_not] at hfa
          have hL := lemmas_of_rel hT hfa fun f loc i n =>
              let lmd := ((atLoc md loc).markGenerated generatedMark).push
                (terminationMark f.name.name i n)
              if loc.isSome then lmd.push terminationRefusalMark else lmd
          split
          · rename_i hE
            refine Post.pure (fin _ (fun x hx => by simp [hx]) fun fs md' h _ => ?_)
            cases h
            left
            intro f hf μ hμ body hb s hs
            refine ⟨(hL f hf μ hμ body hb s hs).1, fun ob hob => ?_⟩
            obtain ⟨l, md'', hl, -⟩ := (hL f hf μ hμ body hb s hs).2 ob hob
            simp only [List.isEmpty_nil, Bool.true_and, List.isEmpty_iff] at hE
            rw [hE] at hl
            cases hl
          · refine Post.pure (fin _ (fun x hx => by simp [hx]) fun fs md' h _ => ?_)
            cases h
            exact .inl (hL.mono fun x hx => by simp [hx])
        · repeat' first
            | exact Post.bind Post.throw fun _ h => (h : False).elim
            | (refine Post.bind (Post.true _) fun _ _ => ?_)
            | split
          all_goals refine Post.pure (fin _ (fun x hx => by simp [hx]) fun fs md' h h' => ?_)
          all_goals (cases h; exact absurd h' hint)
      | type t =>
        cases t <;> exact Post.pure (fin _ (fun x hx => by simp [hx]) fun _ _ h => nomatch h)
      | _ =>
        exact Post.pure (fin _ (fun x hx => by simp [hx]) fun _ _ h => nomatch h)
  · rintro ⟨acc, changed, remaining, tf', em, tk⟩ h
    exact Post.pure h

/-- **`termCheck` emits a termination lemma for every obligation of every call site of every
    recursive block of its input with an int-valued measure** (`IntBlockLemmasIn`), or a lemma
    `false`, when the names of the block's members differ and none is `unverified`, whose
    termination is trusted: such a block passes the check only when every member's measure is
    int-valued, and a block function used other than as the head of a call passing all its inputs
    gets a lemma `false`. -/
theorem termCheck_intLemmas (p : Program) (tyTaken : Std.HashSet String := {}) :
    Post (termCheck p tyTaken) fun (_, p') =>
      ∀ fs md, Decl.recFuncBlock fs md ∈ p.decls → (fs.map (·.name.name)).Nodup →
        (∃ g ∈ fs, (intMeasureOf? g).isSome) →
        (∀ g ∈ fs, Strata.DL.Util.FuncAttr.hasUnverified g.attr = false) →
        IntBlockLemmasIn fs tyTaken p'.decls ∨
          ∃ l lmd, Decl.lemma l lmd ∈ p'.decls ∧ l.e = LExpr.false coreLoc ∧
            ∃ ns : List (List String), ns.length = fs.length ∧
              Decl.recFuncBlock ((fs.zip ns).map fun x =>
                { x.1 with lemmas := x.1.lemmas ++ x.2 }) md ∈ p'.decls ∧ ∃ n ∈ ns, l.name ∈ n := by
  unfold termCheck
  exact Post.bind (termCheckDecls_intLemmas _ _ _ _ _) fun _ h =>
    Post.pure fun fs md hd hnd hex hver => h fs md hd ⟨hnd, hex, hver⟩

end TermCheck
end Core

end -- public section
