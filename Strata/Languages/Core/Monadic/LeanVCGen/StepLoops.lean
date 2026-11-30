/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Monadic.Padding
public import Strata.Languages.Core.Monadic.LeanVCGen.CheckLemmas
public import Strata.Languages.Core.Monadic.LeanVCGen.EntryFacts
public import Strata.Languages.Core.Monadic.Denote

/-! # Cut points at the structured loops of a procedure body, for the machine

The annotation of the machine's iteration for a structured entry body of `lean-step`:

- a *site* is a loop of the body with its syntactic context, the frames of the configuration
  between the body's outer block and the loop, outermost first (`LFrame`, `sitesBodyD`);
- a configuration is a cut (`loopCut`) when it has no call frames, belongs to the entry procedure,
  and, once its loop wrappers are erased (`erase`), is one of the sites for some entry stores of
  its blocks and some environment of the loop (`matchB`);
- the invariant at a cut (`loopJ`) is the loop's `invariant` clauses at the loop's environment
  (`invOf`), read at the configuration's place (`MConfig.leaf?`);
- the cut configurations are covered by one family per site, with any numbers of wrappers between
  the frames (`loopShapes`, `loopCut_cover`).

Neither the cut test nor the invariant sees the wrappers, so `wpUntil_loop_unpadD` closes a cut
obligation with wrappers from the one without them (`wpUntil_unpad`).

The invariant also carries the variables that the stores at a loop head define (`domJ`), read
from the body's syntax (`sitesBodyD`), so that loops nested in blocks, branches and loop bodies
are cut too (`loopAnnD`, `wpUntil_loop_unpadD`). Each site, one per loop occurrence, has its own
facts, a disjunct of the invariant (`domJs`): two occurrences with the same context and loop have
the same cut configurations, while the variables defined at their heads may differ. The facts of a
site also give the variables of the loop's environment with a declared type `int` or `bool` that
type (`TyEqs`), so that a variable the loop's invariant does not mention keeps its type at the
loop head.

`wp_stepUntil_loop_unpadD` is the same for the cut obligations of the run up to the next cut,
read with divergence allowed, which `lean_wp_step_calls` reads the loops of an entry procedure
with.

Key definitions: `LFrame`, `sitesBodyD`, `matchB`, `loopCut`, `loopJ`, `domJs`,
`TyEqs`, `domJ`, `loopJD`, `loopShapes`, `loopAnnD`.
Key theorems: `loopCut_cover`, `loopCut_frames`, `wpUntil_loop_unpadD`,
`wp_stepUntil_loop_unpadD`.
-/

namespace Core.Monadic.LeanVCGen

open Imperative hiding CallMode
open Imperative.Monadic Strata.Semantics.Monadic

public section

/-- A frame of the syntactic context of a loop: a sequence with the (nonempty) statements after
    it, or a block with its label. -/
inductive LFrame where
  | seq (ss : List Statement)
  | block (l : Option String)

mutual
/-- Equality of statements by structural recursion, so that evaluation decides it (the
    `DecidableEq` instance of statements is by well-founded recursion). -/
@[expose] def stmtEqB : Statement → Statement → Bool
  | .cmd c, .cmd c' => decide (c = c')
  | .block l ss md, .block l' ss' md' => decide (l = l') && stmtsEqB ss ss' && decide (md = md')
  | .ite g tss ess md, .ite g' tss' ess' md' =>
    decide (g = g') && stmtsEqB tss tss' && stmtsEqB ess ess' && decide (md = md')
  | .loop g m inv body md, .loop g' m' inv' body' md' =>
    decide (g = g') && decide (m = m') && decide (inv = inv') && stmtsEqB body body' &&
      decide (md = md')
  | .exit l md, .exit l' md' => decide (l = l') && decide (md = md')
  | .typeDecl tc md, .typeDecl tc' md' => decide (tc = tc') && decide (md = md')
  | _, _ => false
  termination_by structural s => s

/-- Equality of statement lists by structural recursion. -/
@[expose] def stmtsEqB : List Statement → List Statement → Bool
  | [], [] => true
  | s :: ss, s' :: ss' => stmtEqB s s' && stmtsEqB ss ss'
  | _, _ => false
  termination_by structural ss => ss
end

mutual
/-- `stmtEqB` is sound: when it returns `true` on two statements, they are equal. -/
private theorem eq_of_stmtEqB : (s t : Statement) → stmtEqB s t = true → s = t
  | .cmd _, t, h | .exit _ _, t, h | .typeDecl _ _, t, h => by cases t <;> simp_all [stmtEqB]
  | .block _ ss _, t, h => by
    cases t <;> simp only [stmtEqB, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    obtain ⟨⟨rfl, h⟩, rfl⟩ := h
    rw [eq_of_stmtsEqB ss _ h]
  | .ite _ tss ess _, t, h => by
    cases t <;> simp only [stmtEqB, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    obtain ⟨⟨⟨rfl, h₁⟩, h₂⟩, rfl⟩ := h
    rw [eq_of_stmtsEqB tss _ h₁, eq_of_stmtsEqB ess _ h₂]
  | .loop _ _ _ body _, t, h => by
    cases t <;> simp only [stmtEqB, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩, rfl⟩ := h
    rw [eq_of_stmtsEqB body _ h]
  termination_by structural s => s

/-- `stmtsEqB` is sound: when it returns `true` on two statement lists, they are equal. -/
private theorem eq_of_stmtsEqB : (ss ts : List Statement) → stmtsEqB ss ts = true → ss = ts
  | [], ts, h => by cases ts <;> simp_all [stmtsEqB]
  | s :: ss, ts, h => by
    cases ts <;> simp only [stmtsEqB, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [eq_of_stmtEqB s _ h.1, eq_of_stmtsEqB ss _ h.2]
  termination_by structural ss => ss
end

/-- The configuration `c` is the loop `L` in the context `K`, frame by frame. -/
@[expose] def matchB : List LFrame → Statement → MConfig Expression Ref Command → Bool
  | [], L, .stmt L' _ => stmtEqB L' L
  | .seq ss :: K, L, .seq c ss' => stmtsEqB ss' ss && matchB K L c
  | .block l :: K, L, .block l' _ c => decide (l' = l) && matchB K L c
  | _, _, _ => false

/-- The machine of Core's runs. -/
abbrev LMachine := Machine Expression Ref Core.Procedure.Header

/-- The cut test: no call frames, the procedure `q`, and one of the sites once the wrappers are
    erased. -/
@[expose] noncomputable def loopCut (q : String) (sites : List (List LFrame × Statement)) :
    LMachine → Bool
  | ⟨[], q', .stmt c⟩ => q' == q && sites.any fun kl => matchB kl.1 kl.2 (erase c)
  | _ => false

/-- The entry store of the outermost block of a configuration, through its wrappers. -/
@[expose] def outerStore? : MConfig Expression Ref Command → Option (RStore Expression Ref)
  | .seq c [] => outerStore? c
  | .block _ σ _ => some σ
  | _ => none

/-- The invariant at a cut: the outermost block was entered with the store `σ₀`, and the
    `invariant` clauses of the loop at the configuration's place hold at the loop's environment,
    over the factory `F`. -/
@[expose] def loopJ (F : Lambda.Factory Core.CoreLParams) (σ₀ : RStore Expression Ref) :
    LMachine → MState Expression Ref → Prop
  | ⟨[], _, .stmt c⟩, _ => match c.leaf? with
    | some (L, ρ) => outerStore? c = some σ₀ ∧ invOf F L ρ []
    | none => True
  | _, _ => True

/-- The frames of a site's context with wrappers between them, the block entry stores `σs` and
    the wrapper counts `ks`. -/
@[expose] noncomputable def toCfg : List LFrame → List (RStore Expression Ref) → List Nat →
    List (CfgFrame Expression Ref)
  | [], _, ks => [.pad (ks.headD 0)]
  | .seq ss :: K, σs, ks => .pad (ks.headD 0) :: .seq ss :: toCfg K σs.tail ks.tail
  | .block l :: K, σs, ks =>
    .pad (ks.headD 0) :: .block l (σs.headD fun _ => none) :: toCfg K σs.tail ks.tail

/-- The cut configurations of the sites of `q`: one family per site, with the entry store of its
    outermost block, the entry stores of its other blocks, its wrapper counts and its loop
    environment open. -/
@[expose] noncomputable def loopShapes (q : String) (sites : List (List LFrame × Statement)) :
    List (RStore Expression Ref × List (RStore Expression Ref) × List Nat × REnv Expression Ref →
      LMachine) :=
  sites.map fun kl θ =>
    ⟨[], q, .stmt (plugCtx (toCfg kl.1 (θ.1 :: θ.2.1) θ.2.2.1) (.stmt kl.2 θ.2.2.2))⟩

/-- `toCfg` reads its stores through `List.headD` and `List.tail` only. -/
private theorem toCfg_headD_tail (K : List LFrame) (σs : List (RStore Expression Ref)) (ks : List Nat) :
    toCfg K (σs.headD (fun _ => none) :: σs.tail) ks = toCfg K σs ks := by
  rcases K with _ | ⟨_ | _, _⟩ <;> cases σs <;> rfl

/-- Wrappers do not hide the outermost block. -/
theorem outerStore?_padN (n : Nat) (c : MConfig Expression Ref Command) :
    outerStore? (padN n c) = outerStore? c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih (.seq c [])

/-- Erasing the wrappers keeps the outermost block. -/
private theorem outerStore?_erase (c : MConfig Expression Ref Command) :
    outerStore? (erase c) = outerStore? c := by
  induction c with
  | seq c ss ih => cases ss with | nil => exact ih | cons => rfl
  | _ => rfl

/-- A configuration is a configuration that is not a wrapper, under wrappers. -/
private theorem exists_padN (c : MConfig Expression Ref Command) :
    ∃ k c₀, c = padN k c₀ ∧ ∀ x, c₀ ≠ .seq x [] := by
  induction c with
  | seq x ss ih =>
    cases ss with
    | nil =>
      obtain ⟨k, c₀, rfl, h⟩ := ih
      exact ⟨k + 1, c₀, (padN_succ' k c₀).symm, h⟩
    | cons s ss => exact ⟨0, _, rfl, fun _ h => by cases h⟩
  | _ => exact ⟨0, _, rfl, fun _ h => by cases h⟩

/-- A configuration that matches a site once erased is a member of the site's family. -/
private theorem matchB_erase (K : List LFrame) (L : Statement) :
    ∀ c : MConfig Expression Ref Command, matchB K L (erase c) = true →
      ∃ σs ks ρ, c = plugCtx (toCfg K σs ks) (.stmt L ρ) := by
  induction K with
  | nil =>
    intro c h
    obtain ⟨k, c₀, rfl, hc₀⟩ := exists_padN c
    rw [erase_padN] at h
    rcases c₀ with ⟨L', ρ⟩ | _ | _ | _ | _ | ⟨x, _ | ⟨s, ss⟩⟩ <;>
      simp only [erase, matchB, Bool.false_eq_true] at h
    · obtain rfl := eq_of_stmtEqB _ _ h; exact ⟨[], [k], ρ, rfl⟩
    · exact absurd rfl (hc₀ x)
  | cons f K ih =>
    intro c h
    obtain ⟨k, c₀, rfl, hc₀⟩ := exists_padN c
    rw [erase_padN] at h
    rcases f with ss | l
    · rcases c₀ with _ | _ | _ | _ | _ | ⟨x, _ | ⟨s, ss'⟩⟩ <;>
        simp only [erase, matchB, Bool.false_eq_true, Bool.and_eq_true] at h
      · exact absurd rfl (hc₀ x)
      · obtain ⟨hss, hm⟩ := h
        obtain rfl := eq_of_stmtsEqB _ _ hss
        obtain ⟨σs, ks, ρ, rfl⟩ := ih x hm
        exact ⟨(fun _ => none) :: σs, k :: ks, ρ, rfl⟩
    · rcases c₀ with _ | _ | _ | _ | ⟨l', σ, x⟩ | ⟨x, _ | ⟨s, ss'⟩⟩ <;>
        simp only [erase, matchB, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      · obtain ⟨rfl, hm⟩ := h
        obtain ⟨σs, ks, ρ, rfl⟩ := ih x hm
        exact ⟨σ :: σs, k :: ks, ρ, rfl⟩
      · exact absurd rfl (hc₀ x)

/-- Every configuration the cut test accepts is a member of `loopShapes`. -/
theorem loopCut_cover (q : String) (sites : List (List LFrame × Statement)) (m : LMachine)
    (h : loopCut q sites m = true) : ∃ sh ∈ loopShapes q sites, ∃ θ, m = sh θ := by
  match m, h with
  | ⟨[], q', .stmt c⟩, h =>
    simp only [loopCut, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
    obtain ⟨rfl, kl, hkl, hm⟩ := h
    obtain ⟨σs, ks, ρ, rfl⟩ := matchB_erase kl.1 kl.2 c hm
    exact ⟨_, List.mem_map.2 ⟨kl, hkl, rfl⟩, (σs.headD fun _ => none, σs.tail, ks, ρ), by
      simp only [toCfg_headD_tail]⟩
  | ⟨[], _, .cfg _⟩, h | ⟨_ :: _, _, _⟩, h => simp [loopCut] at h

/-- A configuration that matches a site has a statement at its place. -/
private theorem matchB_leaf (K : List LFrame) (L : Statement) :
    ∀ c : MConfig Expression Ref Command, matchB K L c = true → c.leaf?.isSome := by
  induction K with
  | nil => intro c h; rcases c <;> simp_all [matchB, MConfig.leaf?]
  | cons f K ih =>
    intro c h
    rcases f with ss | l <;> rcases c <;>
      simp_all [matchB, MConfig.leaf?]

/-! ## The variables the stores at a loop head define, and their types

At a loop head, the store of the loop's environment and the entry store of every enclosing block
define the variables of the body's entry store `σ₀` and the variables that the statements run
before them, in their enclosing statement lists, bind by `init` (`DomEq`). These sets are read
from the syntax of the body (`sitesBodyD`); the invariant of the cut configurations carries them
(`domJ`), so that the stores the enclosing blocks project through are known when they close.

The invariant also carries the stored types of the variables of the loop's environment whose
declared type is `int` or `bool` (`baseTyped`): the procedure's parameters and the variables bound
by an `init` with a value before the loop (`TyEqs`). A variable the loop's invariant does not mention keeps its
type across the cut, which the stored-type checks of the assignments and calls of the loop body
read. -/

/-- A loop site with the variables the stores at its head define beyond those of `σ₀`: one list
    per enclosing block, outermost first, and one for the loop's environment; and the variables
    of the loop's environment with a declared type `int` or `bool`, with that type. -/
abbrev DSite := List LFrame × Statement × List (List Expression.Ident) × List Expression.Ident ×
  List (Expression.Ident × Lambda.LMonoTy)

/-- Whether a declared type is `int` or `bool`, the types whose stored-type facts the loop-head
    invariant carries. -/
@[expose] def isBaseTy : Lambda.LMonoTy → Bool
  | .tcons "int" [] => true
  | .tcons "bool" [] => true
  | _ => false

/-- The variables of `xs` whose declared type is `int` or `bool`. -/
@[expose] def baseTyped (xs : List (Expression.Ident × Lambda.LMonoTy)) :
    List (Expression.Ident × Lambda.LMonoTy) :=
  xs.filter (isBaseTy ·.2)

/-- The variable a statement binds in its statement list: the target of an `init`. -/
@[expose] def initsStmt : Statement → List Expression.Ident
  | .cmd (.cmd (.init x _ _ _)) => [x]
  | _ => []

/-- The variable a statement binds in its statement list with its declared type, when the
    statement gives it a value (an `init` without a value binds an arbitrary one) and the type is
    monomorphic and `int` or `bool`. -/
@[expose] def typedInitsStmt : Statement → List (Expression.Ident × Lambda.LMonoTy)
  | .cmd (.cmd (.init x (.forAll [] ty) (.det _) _)) => baseTyped [(x, ty)]
  | _ => []

mutual
/-- The loops of a statement with their contexts, the variables the stores at
    their heads define beyond those of `σ₀`, where `acc` are those the statement starts with, and
    the typed variables of their loops' environments, where `tacc` are those the statement starts
    with. -/
@[expose] def sitesStmtD (acc : List Expression.Ident)
    (tacc : List (Expression.Ident × Lambda.LMonoTy)) : Statement → List DSite
  | s@(.loop _ _ _ body _) => ([], s, [], acc, tacc) ::
      (sitesStmtsD acc tacc body).map fun d =>
        (.seq [s] :: .block none :: d.1, d.2.1, acc :: d.2.2.1, d.2.2.2)
  | .ite _ tss ess _ => (sitesStmtsD acc tacc tss ++ sitesStmtsD acc tacc ess).map fun d =>
      (.block none :: d.1, d.2.1, acc :: d.2.2.1, d.2.2.2)
  | .block l ss _ => (sitesStmtsD acc tacc ss).map fun d =>
      (.block (some l) :: d.1, d.2.1, acc :: d.2.2.1, d.2.2.2)
  | .cmd _ => []
  | .exit _ _ => []
  | .typeDecl _ _ => []

/-- The loops of a statement list with their contexts, defined variables and typed variables: a
    statement runs in the sequence of the statements after it, when there are some. -/
@[expose] def sitesStmtsD (acc : List Expression.Ident)
    (tacc : List (Expression.Ident × Lambda.LMonoTy)) : List Statement → List DSite
  | [] => []
  | s :: ss => (sitesStmtD acc tacc s).map (fun d =>
      ((match ss with | [] => [] | _ :: _ => [LFrame.seq ss]) ++ d.1, d.2)) ++
      sitesStmtsD (acc ++ initsStmt s) (tacc ++ typedInitsStmt s) ss
end

/-- The loop sites of a procedure body `ss`, inside its outer block, with their defined
    variables and their typed variables, starting with the parameters `params` of the procedure
    whose declared type is `int` or `bool`. -/
@[expose] def sitesBodyD (params : List (Expression.Ident × Lambda.LMonoTy))
    (ss : List Statement) : List DSite :=
  (sitesStmtsD [] (baseTyped params) ss).map fun d =>
    (.block (some "") :: d.1, d.2.1, [] :: d.2.2.1, d.2.2.2)

/-- The entry stores of the blocks of a configuration, outermost first, along its active path. -/
@[expose] def blockStores : MConfig Expression Ref Command → List (RStore Expression Ref)
  | .seq c _ => blockStores c
  | .block _ σ c => σ :: blockStores c
  | _ => []

/-- The store `σ` defines the variables of `σ₀` and those of `xs`. -/
@[expose] def DomEq (σ₀ σ : RStore Expression Ref) (xs : List Expression.Ident) : Prop :=
  ∀ x, (σ x).isSome = ((σ₀ x).isSome || xs.contains x)

/-- Each store of `σs` defines the variables of `σ₀` and those of the matching list of `ds`. -/
@[expose] def DomEqs (σ₀ : RStore Expression Ref) :
    List (RStore Expression Ref) → List (List Expression.Ident) → Prop
  | σ :: σs, d :: ds => DomEq σ₀ σ d ∧ DomEqs σ₀ σs ds
  | _, _ => True

/-- Each variable of `ts` holds, in the environment `ρ`, what `EntryVal` says for its type. -/
@[expose] def TyEqs (ρ : REnv Expression Ref) (ts : List (Expression.Ident × Lambda.LMonoTy)) :
    Prop :=
  ∀ xt ∈ ts, EntryVal ρ.factory ρ.store xt.1 xt.2

/-- The defined-variable and stored-type facts of the sites `ds` at a configuration whose erased
    form is `e` and whose place holds `lf`: one disjunct per site, which says that `e` is the site,
    that the stores of its blocks and of its loop's environment define what the site says, and
    that the loop's environment holds the site's typed variables at their types. -/
@[expose] def domJs (σ₀ : RStore Expression Ref) (e : MConfig Expression Ref Command)
    (lf : Option (Statement × REnv Expression Ref)) : List DSite → Prop
  | [] => False
  | d :: ds => (matchB d.1 d.2.1 e = true ∧ DomEqs σ₀ (blockStores e) d.2.2.1 ∧
      match lf with
      | some (_, ρ) => DomEq σ₀ ρ.store d.2.2.2.1 ∧ TyEqs ρ d.2.2.2.2
      | none => True) ∨ domJs σ₀ e lf ds

/-- The defined-variable part of the invariant at a cut: the facts of one of the sites the
    configuration is once erased (`domJs`). Two sites with the same context and loop have the same
    configurations, and the facts of each are a disjunct of their own. -/
@[expose] def domJ (σ₀ : RStore Expression Ref) (ds : List DSite) : LMachine → Prop
  | ⟨[], _, .stmt c⟩ => domJs σ₀ (erase c) c.leaf? ds
  | _ => True

/-- The invariant at a cut of a structured body with the sites `ds`: `loopJ` and `domJ`. -/
@[expose] def loopJD (F : Lambda.Factory Core.CoreLParams) (σ₀ : RStore Expression Ref)
    (ds : List DSite) (m : LMachine) (s : MState Expression Ref) : Prop :=
  loopJ F σ₀ m s ∧ domJ σ₀ ds m

/-- The sites of `ds`, without their defined variables. -/
@[expose] def DSite.sites (ds : List DSite) : List (List LFrame × Statement) :=
  ds.map fun d => (d.1, d.2.1)

/-- The annotation of the machine's iteration for the structured entry body of `q` with the loop
    sites `ds`: the cut test `loopCut`, the families `loopShapes`, and the invariant `loopJD`. -/
@[expose, instance_reducible] noncomputable def loopAnnD (F : Lambda.Factory Core.CoreLParams)
    (σ₀ : RStore Expression Ref) (q : String) (ds : List DSite)
    (π : String → Option Core.Procedure) (mode : CallMode)
    (chk : Imperative.Event Core.Expression → Bool) : IterAnn (Machine.step Ref π mode chk) :=
  ⟨.cuts (loopCut q (DSite.sites ds)) (loopJD F σ₀ ds) _ (loopShapes q (DSite.sites ds))
    (loopCut_cover q (DSite.sites ds))⟩

/-- The wrappers `padN n` at the place `K` do not change the cut test `loopCut`. -/
private theorem loopCut_padRel (q : String) (sites : List (List LFrame × Statement))
    (K : List (CfgFrame Expression Ref)) (n : Nat) (m' m : LMachine)
    (hr : PadRel Ref K n m' m) : loopCut q sites m' = loopCut q sites m := by
  rcases hr with ⟨sc, Y⟩ | ⟨frs, fr, Y, sc, cur, _⟩
  · simp only [loopCut, erase_plugCtx_congr K (erase_padN n Y)]
  · cases frs <;> rfl

/-- The wrappers `padN n` at the place `K` do not change the invariant `loopJD`. -/
private theorem loopJD_padRel (F : Lambda.Factory Core.CoreLParams) (σ₀ : RStore Expression Ref)
    (ds : List DSite) (K : List (CfgFrame Expression Ref)) (n : Nat) (m' m : LMachine)
    (s : MState Expression Ref) (hr : PadRel Ref K n m' m) (hJ : loopJD F σ₀ ds m s) :
    loopJD F σ₀ ds m' s := by
  rcases hr with ⟨sc, Y⟩ | ⟨frs, fr, Y, sc, cur, _⟩
  · have he := erase_plugCtx_congr K (erase_padN n Y)
    have ho : outerStore? (plugCtx K (padN n Y)) = outerStore? (plugCtx K Y) := by
      rw [← outerStore?_erase, he, outerStore?_erase]
    refine ⟨?_, ?_⟩
    · simpa only [loopJ, leaf?_plugCtx, leaf?_padN, ho] using hJ.1
    · simpa only [domJ, he, leaf?_plugCtx, leaf?_padN] using hJ.2
  · cases frs <;> exact ⟨trivial, trivial⟩

/-- No finished configuration under wrappers at the place `K` of the top level is a cut of
    `loopCut`. -/
private theorem loopCut_padN_finished (q : String) (sites : List (List LFrame × Statement))
    (K : List (CfgFrame Expression Ref)) (sc : String) (k : Nat) (ρ : REnv Expression Ref) :
    loopCut q sites ⟨[], sc, .stmt (plugCtx K (padN k (.stmts [] ρ)))⟩ = false ∧
      loopCut q sites ⟨[], sc, .stmt (plugCtx K (padN k (.terminal ρ)))⟩ = false ∧
      ∀ l, loopCut q sites ⟨[], sc, .stmt (plugCtx K (padN k (.exiting l ρ)))⟩ = false := by
  have hno : ∀ Z : MConfig Expression Ref Command, Z.leaf? = none →
      loopCut q sites ⟨[], sc, .stmt (plugCtx K (padN k Z))⟩ = false := by
    intro Z hZ
    refine Bool.eq_false_iff.2 fun hc => ?_
    simp only [loopCut, Bool.and_eq_true, List.any_eq_true] at hc
    obtain ⟨_, kl, _, hm⟩ := hc
    have hleaf := matchB_leaf kl.1 kl.2 _ hm
    rw [leaf?_erase, leaf?_plugCtx, leaf?_padN, hZ] at hleaf
    exact absurd hleaf (by simp)
  exact ⟨hno _ rfl, hno _ rfl, fun l => hno _ rfl⟩

/-- **Cut obligations without wrappers suffice**, for `loopAnnD`. -/
theorem wpUntil_loop_unpadD (F : Lambda.Factory Core.CoreLParams) (σ₀ : RStore Expression Ref)
    (q : String) (ds : List DSite) (π : String → Option Core.Procedure)
    (mode : CallMode) (chk : Imperative.Event Core.Expression → Bool)
    {post : Outcome Expression Ref → MState Expression Ref → Prop}
    {E : EPost (MState Expression Ref) PEmpty Ref.Event} (K : List (CfgFrame Expression Ref))
    (sc : String) (c : MConfig Expression Ref Command) (s : MState Expression Ref)
    (h : wpUntil (Machine.step Ref π mode chk) (loopCut q (DSite.sites ds) · = true)
      (loopJD F σ₀ ds) post E ⟨[], sc, .stmt (plugCtx (strip K) c)⟩ s) :
    wpUntil (Machine.step Ref π mode chk) (loopCut q (DSite.sites ds) · = true)
      (loopJD F σ₀ ds) post E ⟨[], sc, .stmt (plugCtx K c)⟩ s := by
  refine wpUntil_unpad Ref π mode chk
    (fun K n m' m hr => by rw [loopCut_padRel q _ K n m' m hr]) (loopJD_padRel F σ₀ ds)
    (fun K sc k ρ => ?_) K [] sc c s h
  obtain ⟨h1, h2, h3⟩ := loopCut_padN_finished q (DSite.sites ds) K sc k ρ
  exact ⟨by simp [h1], by simp [h2], fun l => by simp [h3 l]⟩

/-- No machine state with call frames is a cut of `loopCut`. -/
theorem loopCut_frames (q : String) (sites : List (List LFrame × Statement)) (m : LMachine)
    (h : m.frames ≠ []) : loopCut q sites m = false := by
  obtain ⟨_ | _, _, _⟩ := m
  · exact absurd rfl h
  · rfl

/-- **Cut obligations without wrappers suffice, up to the next cut**, for `loopAnnD`'s cut test
    and invariant: a cut obligation at a configuration in the context `K` follows from the
    obligation in `K` without its wrappers. -/
theorem wp_stepUntil_loop_unpadD (F : Lambda.Factory Core.CoreLParams)
    (σ₀ : RStore Expression Ref) (q : String) (ds : List DSite) (π : String → Option Core.Procedure)
    (mode : CallMode) (chk : Imperative.Event Core.Expression → Bool)
    {post : Outcome Expression Ref → MState Expression Ref → Prop}
    {E : EPost (MState Expression Ref) PEmpty Ref.Event} (hdv : E.2 ⟨⟩)
    (K : List (CfgFrame Expression Ref)) (sc : String) (c : MConfig Expression Ref Command)
    (hc : c.NonFinal) (s : MState Expression Ref)
    (h : wp (stepUntil (Machine.step Ref π mode chk) (loopCut q (DSite.sites ds))
      ⟨[], sc, .stmt (plugCtx (strip K) c)⟩)
      (untilPost (Machine.step Ref π mode chk) (loopJD F σ₀ ds) post) E s) :
    wp (stepUntil (Machine.step Ref π mode chk) (loopCut q (DSite.sites ds))
      ⟨[], sc, .stmt (plugCtx K c)⟩)
      (untilPost (Machine.step Ref π mode chk) (loopJD F σ₀ ds) post) E s :=
  wp_stepUntil_unpad Ref π mode chk _ (loopCut_padRel q _) (loopJD_padRel F σ₀ ds)
    (loopCut_padN_finished q _) hdv K [] sc c s hc h

/-- The variables `σ.update y w` defines. -/
theorem isSome_update (σ : RStore Expression Ref) (y : Expression.Ident) (w : Ref.Val)
    (x : Expression.Ident) : ((σ.update y w) x).isSome = (decide (x = y) || (σ x).isSome) := by
  by_cases h : x = y <;> simp [Monadic.RStore.update, h]

/-- The variables `σp.project σ` defines. -/
theorem isSome_project (σp σ : RStore Expression Ref) (x : Expression.Ident) :
    ((σp.project σ) x).isSome = ((σp x).isSome && (σ x).isSome) := by
  cases h : (σp x).isSome <;> simp [Monadic.RStore.project, h]

end -- public section

end Core.Monadic.LeanVCGen
