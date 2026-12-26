/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LExpr
public import Strata.Util.ListUtilsProps
public import Strata.Util.ListMapProps
public import Strata.Util.HMap

/-! ## Well-formedness of Lambda Expressions

See the definition `Lambda.LExpr.WF`. Also see theorem `HasType.regularity` in
`Strata.DL.Lambda.LExprTypeSpec`.

Key theorems:

- `LExpr.freeVars_eq_freeVarsFast` (`@[csimp]`) — `freeVars` and its
  linear-time implementation `freeVarsFast` agree; the compiler emits
  `freeVarsFast` wherever compiled code calls `freeVars`.
- `LExpr.getVars_eq_getVarsFast` (`@[csimp]`) — the same for `LExpr.getVars`.
- `LExpr.liftBVars_eq_liftBVarsFast` (`@[csimp]`) — compiled `liftBVars` returns its
  argument itself when lifting by `0`.

These theorems live here rather than in `LExprWFProps.lean` because `@[csimp]`
substitution only applies in modules that import the file containing the
theorem.
-/

---------------------------------------------------------------------

namespace Lambda
open Std (ToFormat Format format)
open Strata.Util (HMap)

public section

namespace LExpr

variable {T : LExprParams} [DecidableEq T.IDMeta]

/--
Compute the free variables in an `LExpr`, which are simply all the `LExpr.read`s
in it.
-/
@[expose] def freeVars {L I : Type} [LocShape ⟨T, GenericTy⟩ L I] [LawfulLocShape ⟨T, GenericTy⟩ L I]
    (e : LExpr ⟨T, GenericTy⟩ L) : IdentTs GenericTy I :=
  match e with
  | .const _ _ => []
  | .op _ _ _ => []
  | .bvar _ _ => []
  | .read m l ty => ((LocShape.toVar? (T := ⟨T, GenericTy⟩) l).toList.map (fun x => (x, ty))) ++
      (LocShape.children (T := ⟨T, GenericTy⟩) (I := I) l).attach.flatMap
        (fun p => have := LExpr.rank_lt_read m l ty p; freeVars (I := I) p.1)
  | .abs _ _ _ e1 => freeVars (I := I) e1
  | .quant _ _ _ _ tr e1 => freeVars (I := I) tr ++ freeVars (I := I) e1
  | .app _ e1 e2 => freeVars (I := I) e1 ++ freeVars (I := I) e2
  | .ite _ c t e => freeVars (I := I) c ++ freeVars (I := I) t ++ freeVars (I := I) e
  | .eq _ e1 e2 => freeVars (I := I) e1 ++ freeVars (I := I) e2
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

/--
Accumulator-passing form of `freeVars`: prepends the free variables
of `e` onto `acc`.
-/
private def freeVarsAcc {L I : Type} [LocShape ⟨T, GenericTy⟩ L I] [LawfulLocShape ⟨T, GenericTy⟩ L I]
    (e : LExpr ⟨T, GenericTy⟩ L) (acc : IdentTs GenericTy I) : IdentTs GenericTy I :=
  match e with
  | .const _ _ => acc
  | .op _ _ _ => acc
  | .bvar _ _ => acc
  | .read m l ty => ((LocShape.toVar? (T := ⟨T, GenericTy⟩) l).toList.map (fun x => (x, ty))) ++
      (LocShape.children (T := ⟨T, GenericTy⟩) (I := I) l).attach.foldr
        (fun p a => have := LExpr.rank_lt_read m l ty p; freeVarsAcc (I := I) p.1 a) acc
  | .abs _ _ _ e1 => freeVarsAcc (I := I) e1 acc
  | .quant _ _ _ _ tr e1 => freeVarsAcc (I := I) tr (freeVarsAcc (I := I) e1 acc)
  | .app _ e1 e2 => freeVarsAcc (I := I) e1 (freeVarsAcc (I := I) e2 acc)
  | .ite _ c t e => freeVarsAcc (I := I) c (freeVarsAcc (I := I) t (freeVarsAcc (I := I) e acc))
  | .eq _ e1 e2 => freeVarsAcc (I := I) e1 (freeVarsAcc (I := I) e2 acc)
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

omit [DecidableEq T.IDMeta] in
private theorem freeVarsAcc_eq {L I : Type} [LocShape ⟨T, GenericTy⟩ L I] [LawfulLocShape ⟨T, GenericTy⟩ L I]
    (e : LExpr ⟨T, GenericTy⟩ L) (acc : IdentTs GenericTy I) :
    freeVarsAcc (I := I) e acc = freeVars (I := I) e ++ acc := by
  match e with
  | .const _ _ | .op _ _ _ | .bvar _ _ => simp [freeVarsAcc, freeVars]
  | .read m l ty =>
    rw [freeVarsAcc, freeVars, List.append_assoc]
    congr 1
    have key : ∀ (xs : List {c : LExpr ⟨T, GenericTy⟩ L // c ∈ LocShape.children (T := ⟨T, GenericTy⟩) (I := I) l})
        (a : IdentTs GenericTy I), (∀ p ∈ xs, ∀ a', freeVarsAcc (I := I) p.1 a' = freeVars (I := I) p.1 ++ a') →
        xs.foldr (fun p a => freeVarsAcc (I := I) p.1 a) a = xs.flatMap (fun p => freeVars (I := I) p.1) ++ a := by
      intro xs a h
      induction xs with
      | nil => simp
      | cons p ps ih =>
        simp only [List.foldr_cons, List.flatMap_cons, List.append_assoc]
        rw [h p (by simp), ih (fun q hq => h q (by simp [hq]))]
    exact key _ acc (fun p _ a' => by
      have := LExpr.rank_lt_read m l ty p
      exact freeVarsAcc_eq p.1 a')
  | .abs m n ty e1 =>
    have : LExpr.rank (I := I) e1 < LExpr.rank (I := I) (.abs m n ty e1 : LExpr ⟨T, GenericTy⟩ L) := by
      simp only [LExpr.rank]; omega
    simp [freeVarsAcc, freeVars, freeVarsAcc_eq e1]
  | .quant m k n ty tr e1 =>
    have h1 : LExpr.rank (I := I) tr < LExpr.rank (I := I) (.quant m k n ty tr e1 : LExpr ⟨T, GenericTy⟩ L) := by
      simp only [LExpr.rank]; omega
    have h2 : LExpr.rank (I := I) e1 < LExpr.rank (I := I) (.quant m k n ty tr e1 : LExpr ⟨T, GenericTy⟩ L) := by
      simp only [LExpr.rank]; omega
    simp [freeVarsAcc, freeVars, freeVarsAcc_eq tr, freeVarsAcc_eq e1]
  | .app m e1 e2 =>
    have h1 : LExpr.rank (I := I) e1 < LExpr.rank (I := I) (.app m e1 e2 : LExpr ⟨T, GenericTy⟩ L) := by
      simp only [LExpr.rank]; omega
    have h2 : LExpr.rank (I := I) e2 < LExpr.rank (I := I) (.app m e1 e2 : LExpr ⟨T, GenericTy⟩ L) := by
      simp only [LExpr.rank]; omega
    simp [freeVarsAcc, freeVars, freeVarsAcc_eq e1, freeVarsAcc_eq e2]
  | .ite m c t e3 =>
    have h1 : LExpr.rank (I := I) c < LExpr.rank (I := I) (.ite m c t e3 : LExpr ⟨T, GenericTy⟩ L) := by
      simp only [LExpr.rank]; omega
    have h2 : LExpr.rank (I := I) t < LExpr.rank (I := I) (.ite m c t e3 : LExpr ⟨T, GenericTy⟩ L) := by
      simp only [LExpr.rank]; omega
    have h3 : LExpr.rank (I := I) e3 < LExpr.rank (I := I) (.ite m c t e3 : LExpr ⟨T, GenericTy⟩ L) := by
      simp only [LExpr.rank]; omega
    simp [freeVarsAcc, freeVars, freeVarsAcc_eq c, freeVarsAcc_eq t, freeVarsAcc_eq e3]
  | .eq m e1 e2 =>
    have h1 : LExpr.rank (I := I) e1 < LExpr.rank (I := I) (.eq m e1 e2 : LExpr ⟨T, GenericTy⟩ L) := by
      simp only [LExpr.rank]; omega
    have h2 : LExpr.rank (I := I) e2 < LExpr.rank (I := I) (.eq m e1 e2 : LExpr ⟨T, GenericTy⟩ L) := by
      simp only [LExpr.rank]; omega
    simp [freeVarsAcc, freeVars, freeVarsAcc_eq e1, freeVarsAcc_eq e2]
termination_by LExpr.rank (I := I) e

/-- Linear-time implementation of `freeVars`. -/
def freeVarsFast {L I : Type} [LocShape ⟨T, GenericTy⟩ L I] [LawfulLocShape ⟨T, GenericTy⟩ L I]
    (e : LExpr ⟨T, GenericTy⟩ L) : IdentTs GenericTy I :=
  freeVarsAcc (I := I) e []

/-- `freeVars` and `freeVarsFast` agree so the compiler emits
    `freeVarsFast` whenever `freeVars` is called. -/
@[csimp]
theorem freeVars_eq_freeVarsFast : @freeVars = @freeVarsFast := by
  funext T GenericTy L I _ _ e
  unfold freeVarsFast
  rw [freeVarsAcc_eq, List.append_nil]

/-- `LExpr.getVars` of `e` prepended onto `acc`, in one walk of `e`. -/
private def getVarsAcc {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (e : LExpr T L) (acc : List (Identifier I)) : List (Identifier I) :=
  match e with
  | .const _ _ | .op _ _ _ | .bvar _ _ => acc
  | .read m l ty => LocShape.vars (T := T) l ++
      (LocShape.children (T := T) (I := I) l).attach.foldr
        (fun p a => have := LExpr.rank_lt_read m l ty p; getVarsAcc p.1 a) acc
  | .abs _ _ _ e1 => getVarsAcc e1 acc
  | .quant _ _ _ _ tr e1 => getVarsAcc tr (getVarsAcc e1 acc)
  | .app _ e1 e2 => getVarsAcc e1 (getVarsAcc e2 acc)
  | .ite _ c t e => getVarsAcc c (getVarsAcc t (getVarsAcc e acc))
  | .eq _ e1 e2 => getVarsAcc e1 (getVarsAcc e2 acc)
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

/-- The accumulator walk prepends `LExpr.getVars e`. -/
private theorem getVarsAcc_eq {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (e : LExpr T L) (acc : List (Identifier I)) :
    getVarsAcc e acc = LExpr.getVars e ++ acc := by
  match e with
  | .const _ _ | .op _ _ _ | .bvar _ _ => simp [getVarsAcc]
  | .read m l ty =>
    rw [getVarsAcc, LExpr.getVars, List.append_assoc]
    congr 1
    have key : ∀ (xs : List {c : LExpr T L // c ∈ LocShape.children (T := T) (I := I) l})
        (a : List (Identifier I)), (∀ p ∈ xs, ∀ a', getVarsAcc p.1 a' = LExpr.getVars p.1 ++ a') →
        xs.foldr (fun p a => getVarsAcc p.1 a) a = xs.flatMap (fun p => LExpr.getVars p.1) ++ a := by
      intro xs a h
      induction xs with
      | nil => simp
      | cons p ps ih =>
        simp only [List.foldr_cons, List.flatMap_cons, List.append_assoc]
        rw [h p (by simp), ih (fun q hq => h q (by simp [hq]))]
    exact key _ acc (fun p _ a' => by
      have := LExpr.rank_lt_read m l ty p
      exact getVarsAcc_eq p.1 a')
  | .abs m n ty e1 =>
    have : LExpr.rank (I := I) e1 < LExpr.rank (I := I) (.abs m n ty e1 : LExpr T L) := by
      simp only [LExpr.rank]; omega
    simp [getVarsAcc, getVarsAcc_eq e1]
  | .quant m k n ty tr e1 =>
    have h1 : LExpr.rank (I := I) tr < LExpr.rank (I := I) (.quant m k n ty tr e1 : LExpr T L) := by
      simp only [LExpr.rank]; omega
    have h2 : LExpr.rank (I := I) e1 < LExpr.rank (I := I) (.quant m k n ty tr e1 : LExpr T L) := by
      simp only [LExpr.rank]; omega
    simp [getVarsAcc, getVarsAcc_eq tr, getVarsAcc_eq e1]
  | .app m e1 e2 =>
    have h1 : LExpr.rank (I := I) e1 < LExpr.rank (I := I) (.app m e1 e2 : LExpr T L) := by
      simp only [LExpr.rank]; omega
    have h2 : LExpr.rank (I := I) e2 < LExpr.rank (I := I) (.app m e1 e2 : LExpr T L) := by
      simp only [LExpr.rank]; omega
    simp [getVarsAcc, getVarsAcc_eq e1, getVarsAcc_eq e2]
  | .ite m c t e3 =>
    have h1 : LExpr.rank (I := I) c < LExpr.rank (I := I) (.ite m c t e3 : LExpr T L) := by
      simp only [LExpr.rank]; omega
    have h2 : LExpr.rank (I := I) t < LExpr.rank (I := I) (.ite m c t e3 : LExpr T L) := by
      simp only [LExpr.rank]; omega
    have h3 : LExpr.rank (I := I) e3 < LExpr.rank (I := I) (.ite m c t e3 : LExpr T L) := by
      simp only [LExpr.rank]; omega
    simp [getVarsAcc, getVarsAcc_eq c, getVarsAcc_eq t, getVarsAcc_eq e3]
  | .eq m e1 e2 =>
    have h1 : LExpr.rank (I := I) e1 < LExpr.rank (I := I) (.eq m e1 e2 : LExpr T L) := by
      simp only [LExpr.rank]; omega
    have h2 : LExpr.rank (I := I) e2 < LExpr.rank (I := I) (.eq m e1 e2 : LExpr T L) := by
      simp only [LExpr.rank]; omega
    simp [getVarsAcc, getVarsAcc_eq e1, getVarsAcc_eq e2]
termination_by LExpr.rank (I := I) e

/-- Linear-time implementation of `LExpr.getVars`. -/
def getVarsFast {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (e : LExpr T L) : List (Identifier I) :=
  getVarsAcc e []

/-- `LExpr.getVars` and `getVarsFast` agree, so the compiler emits `getVarsFast` wherever
    compiled code calls `LExpr.getVars`. -/
@[csimp]
theorem getVars_eq_getVarsFast : @LExpr.getVars = @getVarsFast := by
  funext T L I _ _ e
  unfold getVarsFast
  rw [getVarsAcc_eq, List.append_nil]

/--
Is `x` a fresh variable w.r.t. `e`?
-/
def fresh {L I : Type} [LocShape ⟨T, GenericTy⟩ L I] [LawfulLocShape ⟨T, GenericTy⟩ L I]
    (x : IdentT GenericTy I) (e : LExpr ⟨T, GenericTy⟩ L) : Prop :=
  x ∉ (freeVars (I := I) e)

/-- An expression `e` is closed if has no free variables. -/
@[expose] def closed {L I : Type} [LocShape ⟨T, GenericTy⟩ L I] [LawfulLocShape ⟨T, GenericTy⟩ L I]
    (e : LExpr ⟨T, GenericTy⟩ L) : Bool :=
  freeVars (I := I) e |>.isEmpty

omit [DecidableEq T.IDMeta] in
@[simp]
theorem fresh_abs {x : IdentT GenericTy T.IDMeta} {m : T.Metadata} {name : String} {ty : Option GenericTy} {e : LExprG T GenericTy} :
  fresh x (.abs m name ty e) = fresh x e := by
  simp [fresh, freeVars]

omit [DecidableEq T.IDMeta] in
@[simp]
theorem freeVars_abs {m : T.Metadata} {name : String} {ty : Option GenericTy} {e : LExprG T GenericTy} :
  freeVars (.abs m name ty e) = freeVars e := by
  simp [freeVars]

omit [DecidableEq T.IDMeta] in
@[simp]
theorem closed_abs {m : T.Metadata} {name : String} {ty : Option GenericTy} {e : LExprG T GenericTy} :
  closed (.abs m name ty e) = closed e := by
  simp only [closed]; rw [freeVars_abs]

---------------------------------------------------------------------

/-! ### Substitutions in `LExpr`s -/

/--
This function replaces some bound variables in `e` by an arbitrary expression
`s` (and `s` may contain some free variables).

`substK k s e` keeps track of the number `k` of abstractions that have passed
by; it replaces all leaves of the form `(.bvar k)` with `s`.
-/
@[expose] def substK {T:LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (k : Nat) (s : T.base.Metadata → LExpr T L) (e : LExpr T L) : LExpr T L :=
  match e with
  | .const m c => .const m c
  | .op m o ty => .op m o ty
  | .bvar m i => if i == k then s m else .bvar m i
  | .read m y ty => .read m (LocShape.mapChildren (T := T) (I := I) y
      (fun c hc => have := LExpr.rank_lt_read m y ty ⟨c, hc⟩; substK (I := I) k s c)) ty
  | .abs m name ty e' => .abs m name ty (substK (I := I) (k + 1) s e')
  | .quant m qk name ty tr' e' => .quant m qk name ty (substK (I := I) (k + 1) s tr') (substK (I := I) (k + 1) s e')
  | .app m e1 e2 => .app m (substK (I := I) k s e1) (substK (I := I) k s e2)
  | .ite m c t e => .ite m (substK (I := I) k s c) (substK (I := I) k s t) (substK (I := I) k s e)
  | .eq m e1 e2 => .eq m (substK (I := I) k s e1) (substK (I := I) k s e2)
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

/--
Substitute the outermost bound variable in `e` by an arbitrary expression `s`.

This function is useful for β-reduction -- the reduction of
`app (abs e) s` can be implemented by `subst s e`. Having a locally nameless
representation allows us to avoid the pitfalls of variable shadowing and
capture. E.g., consider the following, written in the "raw" style of lambda
calculus.

`(λxλy x y) (λa b) --β--> λy (λa b) y`

If we'd used vanilla de Bruijn representation, we'd have the following instead,
where we'd need to shift the index of the free variable `b` to avoid capture:

`(λλ 1 0) (λ 5) --β--> λ (λ 6) 0`

We distinguish between free and bound variables in our notation, which allows us
to avoid such issues:

`(λλ 1 0) (λ b) --β--> (λ (λ b) 0)`
-/
@[expose] def subst {T:LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (s : T.base.Metadata → LExpr T L) (e : LExpr T L) : LExpr T L :=
  substK (I := I) 0 s e

/--
Increment bound variable indices in `e` by `n`. Only bvars at or above `cutoff`
are shifted; bvars below `cutoff` (bound within `e`) are left alone. The cutoff
increases when going under binders.
-/
def liftBVars {L I : Type} [LocShape ⟨T, GenericTy⟩ L I] [LawfulLocShape ⟨T, GenericTy⟩ L I]
    (n : Nat) (e : LExpr ⟨T, GenericTy⟩ L) (cutoff : Nat := 0) : LExpr ⟨T, GenericTy⟩ L :=
  match e with
  | .const _ _ => e | .op _ _ _ => e
  | .read m y ty => .read m (LocShape.mapChildren (T := ⟨T, GenericTy⟩) (I := I) y
      (fun c hc => have := LExpr.rank_lt_read m y ty ⟨c, hc⟩; liftBVars (I := I) n c cutoff)) ty
  | .bvar m i => if i >= cutoff then .bvar m (i + n) else e
  | .abs m name ty e' => .abs m name ty (liftBVars (I := I) n e' (cutoff + 1))
  | .quant m qk name ty tr' e' => .quant m qk name ty (liftBVars (I := I) n tr' (cutoff + 1)) (liftBVars (I := I) n e' (cutoff + 1))
  | .app m fn e' => .app m (liftBVars (I := I) n fn cutoff) (liftBVars (I := I) n e' cutoff)
  | .ite m c t e' => .ite m (liftBVars (I := I) n c cutoff) (liftBVars (I := I) n t cutoff) (liftBVars (I := I) n e' cutoff)
  | .eq m e1 e2 => .eq m (liftBVars (I := I) n e1 cutoff) (liftBVars (I := I) n e2 cutoff)
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

omit [DecidableEq T.IDMeta] in
/-- Lifting by `0` changes nothing. -/
private theorem liftBVars_zero {L I : Type} [LocShape ⟨T, GenericTy⟩ L I] [LawfulLocShape ⟨T, GenericTy⟩ L I]
    (e : LExpr ⟨T, GenericTy⟩ L) (cutoff : Nat) : liftBVars (I := I) 0 e cutoff = e := by
  fun_induction liftBVars (I := I) 0 e cutoff with
  | case3 c m y ty ih =>
    simp only [read.injEq, and_true, true_and]
    conv => rhs; rw [← LawfulLocShape.mapChildren_id (T := ⟨T, GenericTy⟩) (I := I) y]
    congr 1
    funext x hx
    exact ih x hx
  | _ => simp_all

/-- `liftBVars n e cutoff`, returning `e` itself when `n` is `0`. -/
def liftBVarsFast {L I : Type} [LocShape ⟨T, GenericTy⟩ L I] [LawfulLocShape ⟨T, GenericTy⟩ L I]
    (n : Nat) (e : LExpr ⟨T, GenericTy⟩ L) (cutoff : Nat := 0) : LExpr ⟨T, GenericTy⟩ L :=
  if n = 0 then e else liftBVars (I := I) n e cutoff

/-- The compiled code of `liftBVars` is `liftBVarsFast`. -/
@[csimp] theorem liftBVars_eq_liftBVarsFast : @liftBVars = @liftBVarsFast := by
  funext
  simp only [liftBVarsFast]
  split
  · next h => subst h; exact liftBVars_zero _ _
  · rfl

/--
Worker for `betaReduceWith`/`betaReduce` at binder depth `k` (mirrors `substK`):
replace bound variable `k` with `liftBVars k (s m) 0`, decrement bound variables
above `k`, and leave those below `k` (local binders) untouched.
-/
def betaReduceK {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (k : Nat) (s : T.base.Metadata → LExpr T L) (e : LExpr T L) : LExpr T L :=
  match e with
  | .bvar m i => if i == k then liftBVars (I := I) k (s m) 0 else if i > k then .bvar m (i - 1) else .bvar m i
  | .abs m n ty b => .abs m n ty (betaReduceK (I := I) (k + 1) s b)
  | .quant m qk n ty tr b => .quant m qk n ty (betaReduceK (I := I) (k + 1) s tr) (betaReduceK (I := I) (k + 1) s b)
  | .app m a b => .app m (betaReduceK (I := I) k s a) (betaReduceK (I := I) k s b)
  | .ite m c t f => .ite m (betaReduceK (I := I) k s c) (betaReduceK (I := I) k s t) (betaReduceK (I := I) k s f)
  | .eq m a b => .eq m (betaReduceK (I := I) k s a) (betaReduceK (I := I) k s b)
  | .const m c => .const m c
  | .op m o ty => .op m o ty
  | .read m x ty => .read m (LocShape.mapChildren (T := T) (I := I) x
      (fun c hc => have := LExpr.rank_lt_read m x ty ⟨c, hc⟩; betaReduceK (I := I) k s c)) ty
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

/--
Capture-avoiding β-substitution with a metadata-aware replacement: replace the
outermost bound variable (index 0) of `body` with `s m` (where `m` is that
occurrence's metadata), decrement every remaining bound variable by one, and
lift the replacement's free bound variables by the binder depth. Metadata-
preserving generalization of `betaReduce`; coincides with `subst s` on
locally-closed input — see `betaReduceWith_eq_subst_of_lc`.
-/
def betaReduceWith {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (s : T.base.Metadata → LExpr T L) (body : LExpr T L) : LExpr T L :=
  betaReduceK (I := I) 0 s body

/--
Capture-avoiding β-substitution for a single redex: replace the outermost bound
variable (index 0) of `body` with `arg`, decrement every remaining bound
variable (those referred to *enclosing* binders) by one, and lift `arg`'s own
free bound variables by the binder depth at each substitution site. Unlike
`subst`, this performs both the index shift β-reducing a *nested* redex requires
and the argument lift needed when `arg` itself mentions enclosing binders (e.g.
a `let`-alias `var t := field(c)` whose argument refers to an outer pattern
binding `c`). On a locally-closed redex (`body` closed at 1, `arg` closed at 0)
it coincides with `subst (fun _ => arg)` — see `betaReduce_eq_subst_of_lc`.
-/
def betaReduce {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (arg : LExpr T L) (body : LExpr T L) : LExpr T L :=
  betaReduceWith (I := I) (fun _ => arg) body

/-- Does the bound variable with index `k` occur in `e` (counting binders as we
descend)? Used to tell a genuine alias redex `(λ x. … x …) a` (bvar 0 used)
apart from a constant-lambda redex `(λ _. e0) a` (bvar 0 unused), whose argument
`a` a `betaReduce` would erase. -/
def bvarUsed {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (k : Nat) (e : LExpr T L) : Bool :=
  match e with
  | .bvar _ i => i == k
  | .abs _ _ _ b => bvarUsed (I := I) (k + 1) b
  | .quant _ _ _ _ tr b => bvarUsed (I := I) (k + 1) tr || bvarUsed (I := I) (k + 1) b
  | .app _ a b => bvarUsed (I := I) k a || bvarUsed (I := I) k b
  | .ite _ c t f => bvarUsed (I := I) k c || bvarUsed (I := I) k t || bvarUsed (I := I) k f
  | .eq _ a b => bvarUsed (I := I) k a || bvarUsed (I := I) k b
  | .read m l ty => (LocShape.children (T := T) (I := I) l).attach.any
      (fun p => have := LExpr.rank_lt_read m l ty p; bvarUsed (I := I) k p.1)
  | .const .. | .op .. => false
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

/-- The metadata merge used by the erasing/argument-preserving β-reducers, which
keep the argument's metadata. -/
@[expose] def keepArgMetadata {T : LExprParamsT} (_mAbs mArg _mVar : T.base.Metadata) :
    T.base.Metadata :=
  mArg

/-- Worker for `betaReduceRedexesFuel`: reduces `e`, answering `none` when
nothing was reduced. When a redex `(λ. body) arg` is contracted, each
substituted copy of `arg` gets the metadata `merge mAbs arg.metadata mVar`,
where `mAbs` is the abstraction's metadata and `mVar` the replaced bound
variable's. -/
def betaReduceRedexesFuel? {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (merge : T.base.Metadata → T.base.Metadata → T.base.Metadata → T.base.Metadata)
    (keepConstantRedexes : Bool) (fuel : Nat) (e : LExpr T L) : Option (LExpr T L) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match e with
    | .app m fn arg =>
      let ra := betaReduceRedexesFuel? (I := I) merge keepConstantRedexes fuel arg
      let rf := betaReduceRedexesFuel? (I := I) merge keepConstantRedexes fuel fn
      match rf.getD fn with
      | .abs mAbs _ _ body =>
        if keepConstantRedexes && !bvarUsed (I := I) 0 body then
          -- Constant lambda: reducing would erase `arg`. Keep the redex so `arg`
          -- (and any recursive call inside it) remains syntactically present.
          -- Reuses rather than rebuilding the `.abs`, so an
          -- unchanged `fn` stays pointer-identical in the result.
          if ra.isNone && rf.isNone then none
          else some (.app m (rf.getD fn) (ra.getD arg))
        else
          -- A redex is contracted here, so this subterm does change.
          let arg' := ra.getD arg
          let contracted := betaReduceWith (I := I)
            (fun mVar => replaceMetadata1 (merge mAbs arg'.metadata mVar) arg') body
          some ((betaReduceRedexesFuel? (I := I) merge keepConstantRedexes fuel contracted).getD contracted)
      | fn' =>
        if ra.isNone && rf.isNone then none else some (.app m fn' (ra.getD arg))
    | .abs m n t body =>
      (betaReduceRedexesFuel? (I := I) merge keepConstantRedexes fuel body).map (.abs m n t ·)
    | .ite m c t f =>
      let rc := betaReduceRedexesFuel? (I := I) merge keepConstantRedexes fuel c
      let rt := betaReduceRedexesFuel? (I := I) merge keepConstantRedexes fuel t
      let rf := betaReduceRedexesFuel? (I := I) merge keepConstantRedexes fuel f
      if rc.isNone && rt.isNone && rf.isNone then none
      else some (.ite m (rc.getD c) (rt.getD t) (rf.getD f))
    | .eq m a b =>
      let ra := betaReduceRedexesFuel? (I := I) merge keepConstantRedexes fuel a
      let rb := betaReduceRedexesFuel? (I := I) merge keepConstantRedexes fuel b
      if ra.isNone && rb.isNone then none
      else some (.eq m (ra.getD a) (rb.getD b))
    | .quant m qk n t tr body =>
      let rtr := betaReduceRedexesFuel? (I := I) merge keepConstantRedexes fuel tr
      let rb := betaReduceRedexesFuel? (I := I) merge keepConstantRedexes fuel body
      if rtr.isNone && rb.isNone then none
      else some (.quant m qk n t (rtr.getD tr) (rb.getD body))
    | .read m l ty =>
      let rs := (LocShape.children (T := T) (I := I) l).map
        (fun c => betaReduceRedexesFuel? (I := I) merge keepConstantRedexes fuel c)
      if rs.all Option.isNone then none
      else some (.read m (LocShape.mapChildren (T := T) (I := I) l
        (fun c _ => (betaReduceRedexesFuel? (I := I) merge keepConstantRedexes fuel c).getD c)) ty)
    | _ => none

/-- Shared worker for `betaReduceRedexes` (erasing) and
`betaReduceRedexesPreservingArgs` (non-erasing), fuel-bounded so it is a *total*
definition we can reason about (see `getOps_subset_betaReduceRedexesFuel`).

`fuel` bounds the reduction depth: structural descent and each redex contraction
consume one unit. On exhaustion the (possibly still-reducible) term is returned
unchanged, so the reduction is best-effort by construction: no fuel budget can
guarantee a normal form (an ill-typed self-applying term such as Ω never
terminates at any budget). Exhaustion is safe for callers: consumers that
require abstraction-free results must check for residual abstractions
themselves, and analyses relying on call preservation stay sound because
`getOps` is preserved at *every* fuel (`getOps_subset_betaReduceRedexesFuel`
in `LExprWFProps` holds for all fuel,
even `0`).

When `keepConstantRedexes` is `true`, a redex `(λ _. e0) arg` whose body does
*not* use its bound variable is left un-reduced, so `arg` survives in the term;
otherwise the redex is β-reduced and `arg` is erased (`betaReduce` drops the
argument of a constant lambda). -/
def betaReduceRedexesFuel {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (merge : T.base.Metadata → T.base.Metadata → T.base.Metadata → T.base.Metadata)
    (keepConstantRedexes : Bool) (fuel : Nat) (e : LExpr T L) : LExpr T L :=
  (betaReduceRedexesFuel? (I := I) merge keepConstantRedexes fuel e).getD e

/-- Count occurrences of the bound variable introduced `d` binders out (i.e. the
`.bvar` leaves with index `d` at this depth). Helper for `maxBvarMultiplicity`. -/
private def countVarAtDepth {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (d : Nat) : LExpr T L → Nat
  | .bvar _ i => if i == d then 1 else 0
  | .abs _ _ _ b => countVarAtDepth (I := I) (d + 1) b
  | .quant _ _ _ _ tr b => countVarAtDepth (I := I) (d + 1) tr + countVarAtDepth (I := I) (d + 1) b
  | .app _ a b => countVarAtDepth (I := I) d a + countVarAtDepth (I := I) d b
  | .ite _ c t f => countVarAtDepth (I := I) d c + countVarAtDepth (I := I) d t + countVarAtDepth (I := I) d f
  | .eq _ a b => countVarAtDepth (I := I) d a + countVarAtDepth (I := I) d b
  | .read m l ty => ((LocShape.children (T := T) (I := I) l).attach.map
      (fun p => have := LExpr.rank_lt_read m l ty p; countVarAtDepth (I := I) d p.1)).sum
  | .const .. | .op .. => 0
termination_by e => LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

/-- The maximum number of times any binder's own bound variable is referenced in
its body. β-reducing a redex `(λ x. body) arg` duplicates `arg` once per
occurrence of `x` in `body`, so this bounds the size blow-up of a single
reduction step. The `betaReduceRedexes*` wrappers scale their fuel budget by
`(this + 1)` so that a duplicating redex (e.g. `(fun x => x + x + x)(arg)`)
gets enough budget in the common single-level case. This is a heuristic: full
reduction is not guaranteed in general (nested duplicating redexes compound
multiplicatively), and on exhaustion the partially-reduced term is returned
unchanged, which every caller must (and does) tolerate. -/
def maxBvarMultiplicity {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I] :
    LExpr T L → Nat
  | .abs _ _ _ b => Nat.max (countVarAtDepth (I := I) 0 b) (maxBvarMultiplicity (I := I) b)
  | .quant _ _ _ _ tr b => Nat.max (maxBvarMultiplicity (I := I) tr) (maxBvarMultiplicity (I := I) b)
  | .app _ a b => Nat.max (maxBvarMultiplicity (I := I) a) (maxBvarMultiplicity (I := I) b)
  | .ite _ c t f => Nat.max (maxBvarMultiplicity (I := I) c) (Nat.max (maxBvarMultiplicity (I := I) t) (maxBvarMultiplicity (I := I) f))
  | .eq _ a b => Nat.max (maxBvarMultiplicity (I := I) a) (maxBvarMultiplicity (I := I) b)
  | .read m l ty => ((LocShape.children (T := T) (I := I) l).attach.map
      (fun p => have := LExpr.rank_lt_read m l ty p; maxBvarMultiplicity (I := I) p.1)).foldl Nat.max 0
  | .const .. | .op .. | .bvar .. => 0
termination_by e => LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

/-- Is no subterm of `e` an `.app` of an `.abs`? The shape the SMT encoder
    rejects, and what `betaReduceRedexes` contracts. Checked syntactically
    rather than by running the reduction, whose fuel bound would let a
    residual redex pass. -/
@[expose] def noBetaRedex {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I] :
    LExpr T L → Bool
  | .app _ (.abs ..) _ => false
  | .app _ fn arg => noBetaRedex (I := I) fn && noBetaRedex (I := I) arg
  | .abs _ _ _ body => noBetaRedex (I := I) body
  | .quant _ _ _ _ trigger body => noBetaRedex (I := I) trigger && noBetaRedex (I := I) body
  | .ite _ c t e => noBetaRedex (I := I) c && noBetaRedex (I := I) t && noBetaRedex (I := I) e
  | .eq _ e₁ e₂ => noBetaRedex (I := I) e₁ && noBetaRedex (I := I) e₂
  | .read m l ty => (LocShape.children (T := T) (I := I) l).attach.all
      (fun p => have := LExpr.rank_lt_read m l ty p; noBetaRedex (I := I) p.1)
  | .const .. | .op .. | .bvar .. => true
termination_by e => LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

/--
Every type annotation the SMT encoder reads is present: no `.op`, `.read` or
`.quant` carries a `none` type. This is a necessary condition for encoding, not
full well-typedness: it says the annotations are there, not that they are right.
An `.abs` carries an optional type of its own that this ignores, since the
encoder rejects a lambda whether or not it is annotated; keeping lambdas away
from the encoder is `noBetaRedexes`' business, not this predicate's.
Mirrors `noBetaRedex`'s recursion so the equation compiler accepts it. -/
@[expose] def fullyAnnotated {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I] :
    LExpr T L → Bool
  | .op _ _ ty => ty.isSome
  | .read m l ty => ty.isSome && (LocShape.children (T := T) (I := I) l).attach.all
      (fun p => have := LExpr.rank_lt_read m l ty p; fullyAnnotated (I := I) p.1)
  | .quant _ _ _ ty trigger body => ty.isSome && fullyAnnotated (I := I) trigger && fullyAnnotated (I := I) body
  | .abs _ _ _ body => fullyAnnotated (I := I) body
  | .app _ fn arg => fullyAnnotated (I := I) fn && fullyAnnotated (I := I) arg
  | .ite _ c t e => fullyAnnotated (I := I) c && fullyAnnotated (I := I) t && fullyAnnotated (I := I) e
  | .eq _ e₁ e₂ => fullyAnnotated (I := I) e₁ && fullyAnnotated (I := I) e₂
  | .const .. | .bvar .. => true
termination_by e => LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

/--
β-reduce directly-applied lambda redexes `(.app (.abs body) arg)` everywhere in
`e`, substituting the argument for the bound variable (via `betaReduce`, which
shifts indices correctly for nested redexes). This eliminates `let`-alias
redexes `(λ x. body) v` — the shape a binding that names an intermediate value
lowers to — so the residual term is free of such spurious abstractions.

NOTE: this reduction is *value-preserving but not call-preserving*: a constant
lambda `(λ _. e0) arg` reduces to `e0`, erasing `arg`. That is fine for
value-level consumers (the argument is dead code) but unsound for any syntactic
analysis that must see every subterm, such as extracting the calls a term
makes — use `betaReduceRedexesPreservingArgs` there.
-/
def betaReduceRedexes {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (e : LExpr T L) : LExpr T L :=
  betaReduceRedexesFuel (I := I) keepArgMetadata false (sizeOf e * (maxBvarMultiplicity (I := I) e + 1)) e

/-- Like `betaReduceRedexes`, but each substituted copy of a redex argument gets
the metadata `merge mAbs mArg mVar` (abstraction, argument, replaced bound
variable). Passing the evaluator's `LExpr.mergeMetadataForSubst` gives beta
reduction the same provenance tracking as substitution during evaluation. -/
def betaReduceRedexesWith {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (merge : T.base.Metadata → T.base.Metadata → T.base.Metadata → T.base.Metadata)
    (e : LExpr T L) : LExpr T L :=
  betaReduceRedexesFuel (I := I) merge false (sizeOf e * (maxBvarMultiplicity (I := I) e + 1)) e

/--
Like `betaReduceRedexes`, but never erases a redex's argument: a constant-lambda
redex `(λ _. e0) arg` (bound variable unused) is left un-reduced so that `arg` —
and any recursive call hidden inside it — stays syntactically present.

For syntactic analyses whose soundness depends on every call remaining in the
term (e.g. recursive-call extraction): plain `betaReduceRedexes` would drop
`arg`, so a call wrapped in `(λ _. 0) (f x)` would vanish from the term before
the analysis sees it. Alias redexes (bound variable used, e.g.
`(λ c. … tl(c) …) xs`) are still reduced. Call preservation is
`getOps_subset_betaReduceRedexesPreservingArgs`.
-/
def betaReduceRedexesPreservingArgs {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (e : LExpr T L) : LExpr T L :=
  betaReduceRedexesFuel (I := I) keepArgMetadata true (sizeOf e * (maxBvarMultiplicity (I := I) e + 1)) e

/--
This function turns some bound variables to free variables to investigate the
body of an abstraction. `varOpen k x e` keeps track of the number `k` of
abstractions that have passed by; it replaces all leaves of the form `(.bvar k)`
with `(.read x)`.

Note that `x` is expected to be a fresh variable w.r.t. `e`.
-/
def varOpen {L : Type} [LocShape ⟨T, GenericTy⟩ L T.IDMeta] [LawfulLocShape ⟨T, GenericTy⟩ L T.IDMeta]
    (k : Nat) (x : IdentT GenericTy T.IDMeta) (e : LExpr ⟨T, GenericTy⟩ L) : LExpr ⟨T, GenericTy⟩ L :=
  substK (I := T.IDMeta) k (fun m => .read m (LocShape.ofVar (T := ⟨T, GenericTy⟩) x.fst) x.snd) e

/--
This function turns some free variables into bound variables to build an
abstraction, given its body. `varClose k x e` keeps track of the number `k`
of abstractions that have passed by; it replaces all `(.read x)` with
`(.bvar k)`.
-/
def varClose {T} {GenericTy} {L : Type} [BEq (Identifier T.IDMeta)] [BEq GenericTy]
    [LocShape ⟨T, GenericTy⟩ L T.IDMeta] [LawfulLocShape ⟨T, GenericTy⟩ L T.IDMeta]
    (k : Nat) (x : IdentT GenericTy T.IDMeta) (e : LExpr ⟨T, GenericTy⟩ L) : LExpr ⟨T, GenericTy⟩ L :=
  match e with
  | .const m c => .const m c
  | .op m o ty => .op m o ty
  | .bvar m i => .bvar m i
  | .read m y (yty: Option GenericTy) =>
      match LocShape.toVar? (T := ⟨T, GenericTy⟩) y with
      | some y' => if x.fst == y' && (yty == x.snd) then (.bvar m k) else (.read m y yty)
      | none => .read m (LocShape.mapChildren (T := ⟨T, GenericTy⟩) (I := T.IDMeta) y
          (fun c hc => have := LExpr.rank_lt_read m y yty ⟨c, hc⟩; varClose k x c)) yty
  | .abs m name ty e' => .abs m name ty (varClose (k + 1) x e')
  | .quant m qk name ty tr' e' => .quant m qk name ty (varClose (k + 1) x tr') (varClose (k + 1) x e')
  | .app m e1 e2 => .app m (varClose k x e1) (varClose k x e2)
  | .ite m c t e => .ite m (varClose k x c) (varClose k x t) (varClose k x e)
  | .eq m e1 e2 => .eq m (varClose k x e1) (varClose k x e2)
termination_by LExpr.rank (I := T.IDMeta) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)


/-! ### Well-formedness of `LExpr`s -/

/--
Characterizing terms that are locally closed, i.e., have no dangling bound
variables.

Example of a term that is not locally closed: `(.abs "x" (.bvar 1))`.
-/
def lcAt {L I : Type} [LocShape ⟨T, GenericTy⟩ L I] [LawfulLocShape ⟨T, GenericTy⟩ L I]
    (k : Nat) (e : LExpr ⟨T, GenericTy⟩ L) : Bool :=
  match e with
  | .const _ _ => true
  | .op _ _ _ => true
  | .bvar _ i => i < k
  | .read m l ty => (LocShape.children (T := ⟨T, GenericTy⟩) (I := I) l).attach.all
      (fun p => have := LExpr.rank_lt_read m l ty p; lcAt (I := I) k p.1)
  | .abs _ _ _ e1 => lcAt (I := I) (k + 1) e1
  | .quant _ _ _ _ tr e1 => lcAt (I := I) (k + 1) tr && lcAt (I := I) (k + 1) e1
  | .app _ e1 e2 => lcAt (I := I) k e1 && lcAt (I := I) k e2
  | .ite _ c t e' => lcAt (I := I) k c && lcAt (I := I) k t && lcAt (I := I) k e'
  | .eq _ e1 e2 => lcAt (I := I) k e1 && lcAt (I := I) k e2
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

/--
An `LExpr e` is well-formed if it has no dangling bound variables.

We expect the type system to guarantee the well-formedness of an `LExpr`, i.e.,
we will prove a _regularity_ lemma; see lemma `HasType.regularity`.
-/
def WF {T} {GenericTy} {L I : Type} [LocShape ⟨T, GenericTy⟩ L I] [LawfulLocShape ⟨T, GenericTy⟩ L I]
    (e : LExpr ⟨T, GenericTy⟩ L) : Bool :=
  lcAt (I := I) 0 e

/-! ### Substitution on `LExpr`s -/


/--
Substitute `(.read x _)` in `e` with `to`. Does NOT lift de Bruijn indices in `to`
when going under binders - safe when `to` contains no bvars (e.g., substituting
fvar→fvar). Use `substFvarLifting` when `to` contains bvars.
-/
def substFvar {L I : Type} [LocShape ⟨T, GenericTy⟩ L I] [LawfulLocShape ⟨T, GenericTy⟩ L I] [DecidableEq I]
    (e : LExpr ⟨T, GenericTy⟩ L) (fr : Identifier I) (to : LExpr ⟨T, GenericTy⟩ L)
  : (LExpr ⟨T, GenericTy⟩ L) :=
  match e with
  | .const _ _ => e | .bvar _ _ => e | .op _ _ _ => e
  | .read m l ty =>
    match LocShape.toVar? (T := ⟨T, GenericTy⟩) l with
    | some name => if name == fr then replaceMetadata1 m to else e
    | none => .read m (LocShape.mapChildren (T := ⟨T, GenericTy⟩) (I := I) l
        (fun c hc => have := LExpr.rank_lt_read m l ty ⟨c, hc⟩; substFvar (I := I) c fr to)) ty
  | .abs m name ty e' => .abs m name ty (substFvar (I := I) e' fr to)
  | .quant m qk name ty tr' e' => .quant m qk name ty (substFvar (I := I) tr' fr to) (substFvar (I := I) e' fr to)
  | .app m fn e' => .app m (substFvar (I := I) fn fr to) (substFvar (I := I) e' fr to)
  | .ite m c t e' => .ite m (substFvar (I := I) c fr to) (substFvar (I := I) t fr to) (substFvar (I := I) e' fr to)
  | .eq m e1 e2 => .eq m (substFvar (I := I) e1 fr to) (substFvar (I := I) e2 fr to)
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

/--
Like `substFvar`, but properly lifts de Bruijn indices in `to` when going under
binders. Use this when `to` contains bound variables that should be preserved.

**Important:** `to` is interpreted in the *outer* scope (before entering `e`).
Any bvars in `to` must refer to binders *outside* `e`, not to binders within `e`.
When the traversal descends under a binder in `e`, `liftBVars` shifts `to`'s
indices so they continue to point to the same outer binders.
-/
def substFvarLifting {L I : Type} [LocShape ⟨T, GenericTy⟩ L I] [LawfulLocShape ⟨T, GenericTy⟩ L I] [DecidableEq I]
    (e : LExpr ⟨T, GenericTy⟩ L) (fr : Identifier I) (to : LExpr ⟨T, GenericTy⟩ L)
  : (LExpr ⟨T, GenericTy⟩ L) :=
  go e 0
where
  go (e : LExpr ⟨T, GenericTy⟩ L) (depth : Nat) : LExpr ⟨T, GenericTy⟩ L :=
    match e with
    | .const _ _ => e | .bvar _ _ => e | .op _ _ _ => e
    | .read m l ty =>
      match LocShape.toVar? (T := ⟨T, GenericTy⟩) l with
      | some name => if name == fr then liftBVars (I := I) depth to else e
      | none => .read m (LocShape.mapChildren (T := ⟨T, GenericTy⟩) (I := I) l
          (fun c hc => have := LExpr.rank_lt_read m l ty ⟨c, hc⟩; go c depth)) ty
    | .abs m name ty e' => .abs m name ty (go e' (depth + 1))
    | .quant m qk name ty tr' e' => .quant m qk name ty (go tr' (depth + 1)) (go e' (depth + 1))
    | .app m fn e' => .app m (go fn depth) (go e' depth)
    | .ite m c t f => .ite m (go c depth) (go t depth) (go f depth)
    | .eq m e1 e2 => .eq m (go e1 depth) (go e2 depth)
  termination_by LExpr.rank (I := I) e
  decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

/--
Simultaneous substitution of multiple free variables. Replaces all variables
in a single pass, avoiding variable capture between substitutions.

Does NOT lift de Bruijn indices when going under binders. Safe only when all
replacement expressions contain no bvars.
-/
def substFvars.substFvarsAux {L I : Type} [LocShape ⟨T, GenericTy⟩ L I] [LawfulLocShape ⟨T, GenericTy⟩ L I]
    [DecidableEq I] (e : LExpr ⟨T, GenericTy⟩ L) (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ L))
    : LExpr ⟨T, GenericTy⟩ L :=
  match e with
  | .const _ _ => e | .bvar _ _ => e | .op _ _ _ => e
  | .read m l ty =>
    match LocShape.toVar? (T := ⟨T, GenericTy⟩) l with
    | some name => match sm.find? name with | some to => replaceMetadata1 m to | none => e
    | none => .read m (LocShape.mapChildren (T := ⟨T, GenericTy⟩) (I := I) l
        (fun c hc => have := LExpr.rank_lt_read m l ty ⟨c, hc⟩; substFvars.substFvarsAux (I := I) c sm)) ty
  | .abs m name ty e' => .abs m name ty (substFvars.substFvarsAux (I := I) e' sm)
  | .quant m qk name ty tr' e' => .quant m qk name ty (substFvars.substFvarsAux (I := I) tr' sm) (substFvars.substFvarsAux (I := I) e' sm)
  | .app m fn e' => .app m (substFvars.substFvarsAux (I := I) fn sm) (substFvars.substFvarsAux (I := I) e' sm)
  | .ite m c t e' => .ite m (substFvars.substFvarsAux (I := I) c sm) (substFvars.substFvarsAux (I := I) t sm) (substFvars.substFvarsAux (I := I) e' sm)
  | .eq m e1 e2 => .eq m (substFvars.substFvarsAux (I := I) e1 sm) (substFvars.substFvarsAux (I := I) e2 sm)
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

def substFvars {L I : Type} [LocShape ⟨T, GenericTy⟩ L I] [LawfulLocShape ⟨T, GenericTy⟩ L I] [DecidableEq I]
    (e : LExpr ⟨T, GenericTy⟩ L) (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ L))
  : LExpr ⟨T, GenericTy⟩ L :=
  if sm.isEmpty then e else substFvars.substFvarsAux (I := I) e sm

section substFvarsAuxEquations
variable {T : LExprParams} {GenericTy : Type} {L I : Type} [LocShape ⟨T, GenericTy⟩ L I]
  [LawfulLocShape ⟨T, GenericTy⟩ L I] [DecidableEq I]

@[simp] theorem substFvarsAux_const (m : T.Metadata) (c : LConst) (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ L)) :
    substFvars.substFvarsAux (I := I) (.const m c : LExpr ⟨T, GenericTy⟩ L) sm = .const m c := by
  rw [substFvars.substFvarsAux]
@[simp] theorem substFvarsAux_op (m : T.Metadata) (o : Identifier T.IDMeta) (ty : Option GenericTy) (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ L)) :
    substFvars.substFvarsAux (I := I) (.op m o ty : LExpr ⟨T, GenericTy⟩ L) sm = .op m o ty := by
  rw [substFvars.substFvarsAux]
@[simp] theorem substFvarsAux_bvar (m : T.Metadata) (i : Nat) (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ L)) :
    substFvars.substFvarsAux (I := I) (.bvar m i : LExpr ⟨T, GenericTy⟩ L) sm = .bvar m i := by
  rw [substFvars.substFvarsAux]
@[simp] theorem substFvarsAux_abs (m : T.Metadata) (n : String) (ty : Option GenericTy) (e : LExpr ⟨T, GenericTy⟩ L) (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ L)) :
    substFvars.substFvarsAux (I := I) (.abs m n ty e : LExpr ⟨T, GenericTy⟩ L) sm = .abs m n ty (substFvars.substFvarsAux (I := I) e sm) := by
  rw [substFvars.substFvarsAux]
@[simp] theorem substFvarsAux_quant (m : T.Metadata) (qk : QuantifierKind) (n : String) (ty : Option GenericTy) (tr e : LExpr ⟨T, GenericTy⟩ L) (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ L)) :
    substFvars.substFvarsAux (I := I) (.quant m qk n ty tr e : LExpr ⟨T, GenericTy⟩ L) sm = .quant m qk n ty (substFvars.substFvarsAux (I := I) tr sm) (substFvars.substFvarsAux (I := I) e sm) := by
  rw [substFvars.substFvarsAux]
@[simp] theorem substFvarsAux_app (m : T.Metadata) (a b : LExpr ⟨T, GenericTy⟩ L) (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ L)) :
    substFvars.substFvarsAux (I := I) (.app m a b : LExpr ⟨T, GenericTy⟩ L) sm = .app m (substFvars.substFvarsAux (I := I) a sm) (substFvars.substFvarsAux (I := I) b sm) := by
  rw [substFvars.substFvarsAux]
@[simp] theorem substFvarsAux_ite (m : T.Metadata) (c t f : LExpr ⟨T, GenericTy⟩ L) (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ L)) :
    substFvars.substFvarsAux (I := I) (.ite m c t f : LExpr ⟨T, GenericTy⟩ L) sm = .ite m (substFvars.substFvarsAux (I := I) c sm) (substFvars.substFvarsAux (I := I) t sm) (substFvars.substFvarsAux (I := I) f sm) := by
  rw [substFvars.substFvarsAux]
@[simp] theorem substFvarsAux_eq (m : T.Metadata) (a b : LExpr ⟨T, GenericTy⟩ L) (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ L)) :
    substFvars.substFvarsAux (I := I) (.eq m a b : LExpr ⟨T, GenericTy⟩ L) sm = .eq m (substFvars.substFvarsAux (I := I) a sm) (substFvars.substFvarsAux (I := I) b sm) := by
  rw [substFvars.substFvarsAux]

@[simp] theorem substFvarsAux_read_identifier (m : T.Metadata) (x : Identifier I) (ty : Option GenericTy)
    (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ (Identifier I))) :
    substFvars.substFvarsAux (I := I) (.read m x ty : LExpr ⟨T, GenericTy⟩ (Identifier I)) sm =
      match sm.find? x with | some to => replaceMetadata1 m to | none => .read m x ty := by
  rw [substFvars.substFvarsAux]
  cases h : sm.find? x <;> simp [h]

end substFvarsAuxEquations

/--
Simultaneous substitution of free variables by a lookup function: each free variable `x` with
`look x = some v` is replaced by `v`, in one traversal. `substFvars e sm` is
`substFvarsBy e sm.find?` (`substFvars_eq_substFvarsBy`), which looks every variable up in the
list `sm`. Like `substFvars`, it does not lift de Bruijn indices under binders.
-/
@[expose] def substFvarsBy {L I : Type} [LocShape ⟨T, GenericTy⟩ L I] [LawfulLocShape ⟨T, GenericTy⟩ L I]
    (e : LExpr ⟨T, GenericTy⟩ L)
    (look : Identifier I → Option (LExpr ⟨T, GenericTy⟩ L)) : LExpr ⟨T, GenericTy⟩ L :=
  match e with
  | .const _ _ => e | .bvar _ _ => e | .op _ _ _ => e
  | .read m l ty =>
    match LocShape.toVar? (T := ⟨T, GenericTy⟩) l with
    | some name => match look name with | some to => replaceMetadata1 m to | none => e
    | none => .read m (LocShape.mapChildren (T := ⟨T, GenericTy⟩) (I := I) l
        (fun c hc => have := LExpr.rank_lt_read m l ty ⟨c, hc⟩; substFvarsBy (I := I) c look)) ty
  | .abs m name ty e' => .abs m name ty (substFvarsBy (I := I) e' look)
  | .quant m qk name ty tr' e' => .quant m qk name ty (substFvarsBy (I := I) tr' look) (substFvarsBy (I := I) e' look)
  | .app m fn e' => .app m (substFvarsBy (I := I) fn look) (substFvarsBy (I := I) e' look)
  | .ite m c t e' => .ite m (substFvarsBy (I := I) c look) (substFvarsBy (I := I) t look) (substFvarsBy (I := I) e' look)
  | .eq m e1 e2 => .eq m (substFvarsBy (I := I) e1 look) (substFvarsBy (I := I) e2 look)
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

/--
Simultaneous substitution of operator references (`.op`).  Replaces every
`.op name ty` whose `name` is a key of `sm` with `(sm name) ty` — i.e. the
mapped *builder* is applied to that occurrence's own type annotation `ty`, so
the replacement can be annotated in terms of the original one.  A single
structural pass, keyed on operator names (mirrors `substFvars`, which is keyed
on free variables).

Like `substFvars`, this does NOT lift de Bruijn indices when going under
binders, so it is safe only when the replacement expressions contain no bvars.
-/
def substOps.substOpsAux [Hashable T.IDMeta] {L I : Type} [LocShape ⟨T, GenericTy⟩ L I] [LawfulLocShape ⟨T, GenericTy⟩ L I]
    (e : LExpr ⟨T, GenericTy⟩ L)
    (sm : HMap T.Identifier (Option GenericTy → LExpr ⟨T, GenericTy⟩ L))
  : LExpr ⟨T, GenericTy⟩ L :=
  match e with
  | .const _ _ => e | .bvar _ _ => e
  | .read m l ty => .read m (LocShape.mapChildren (T := ⟨T, GenericTy⟩) (I := I) l
        (fun c hc => have := LExpr.rank_lt_read m l ty ⟨c, hc⟩; substOps.substOpsAux (I := I) c sm)) ty
  | .op _ name ty => match sm.find? name with | some mk => mk ty | none => e
  | .abs m name ty e' => .abs m name ty (substOps.substOpsAux (I := I) e' sm)
  | .quant m qk name ty tr' e' => .quant m qk name ty (substOps.substOpsAux (I := I) tr' sm) (substOps.substOpsAux (I := I) e' sm)
  | .app m fn e' => .app m (substOps.substOpsAux (I := I) fn sm) (substOps.substOpsAux (I := I) e' sm)
  | .ite m c t e' => .ite m (substOps.substOpsAux (I := I) c sm) (substOps.substOpsAux (I := I) t sm) (substOps.substOpsAux (I := I) e' sm)
  | .eq m e1 e2 => .eq m (substOps.substOpsAux (I := I) e1 sm) (substOps.substOpsAux (I := I) e2 sm)
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

def substOps [Hashable T.IDMeta] {L I : Type} [LocShape ⟨T, GenericTy⟩ L I] [LawfulLocShape ⟨T, GenericTy⟩ L I]
    (e : LExpr ⟨T, GenericTy⟩ L)
    (sm : HMap T.Identifier (Option GenericTy → LExpr ⟨T, GenericTy⟩ L))
  : LExpr ⟨T, GenericTy⟩ L :=
  if sm.isEmpty then e else substOps.substOpsAux (I := I) e sm

/--
Simultaneous substitution of multiple free variables with bvar-safe lifting.
Replaces all variables in a single pass, avoiding variable capture between
substitutions.

Properly lifts de Bruijn indices in replacement expressions when going under
binders. Use this when replacement expressions may contain bvars.
-/
def substFvarsLifting.go {L I : Type} [LocShape ⟨T, GenericTy⟩ L I] [LawfulLocShape ⟨T, GenericTy⟩ L I] [DecidableEq I]
    (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ L)) (e : LExpr ⟨T, GenericTy⟩ L) (depth : Nat) : LExpr ⟨T, GenericTy⟩ L :=
  match e with
  | .const _ _ => e | .bvar _ _ => e | .op _ _ _ => e
  | .read m l ty =>
    match LocShape.toVar? (T := ⟨T, GenericTy⟩) l with
    | some name => match sm.find? name with | some to => replaceMetadata1 m (liftBVars (I := I) depth to) | none => e
    | none => .read m (LocShape.mapChildren (T := ⟨T, GenericTy⟩) (I := I) l
        (fun c hc => have := LExpr.rank_lt_read m l ty ⟨c, hc⟩; substFvarsLifting.go (I := I) sm c depth)) ty
  | .abs m name ty e' => .abs m name ty (substFvarsLifting.go (I := I) sm e' (depth + 1))
  | .quant m qk name ty tr' e' => .quant m qk name ty (substFvarsLifting.go (I := I) sm tr' (depth + 1)) (substFvarsLifting.go (I := I) sm e' (depth + 1))
  | .app m fn e' => .app m (substFvarsLifting.go (I := I) sm fn depth) (substFvarsLifting.go (I := I) sm e' depth)
  | .ite m c t f => .ite m (substFvarsLifting.go (I := I) sm c depth) (substFvarsLifting.go (I := I) sm t depth) (substFvarsLifting.go (I := I) sm f depth)
  | .eq m e1 e2 => .eq m (substFvarsLifting.go (I := I) sm e1 depth) (substFvarsLifting.go (I := I) sm e2 depth)
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

def substFvarsLifting {L I : Type} [LocShape ⟨T, GenericTy⟩ L I] [LawfulLocShape ⟨T, GenericTy⟩ L I] [DecidableEq I]
    (e : LExpr ⟨T, GenericTy⟩ L) (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ L))
  : LExpr ⟨T, GenericTy⟩ L :=
  if sm.isEmpty then e else substFvarsLifting.go (I := I) sm e 0


/--
Replace all user-provided type annotations in an `LExpr` using `f`. The annotation of an
operator `o` is replaced by `opAnnot o` instead, which by default maps `f`, so that a caller can
keep the annotations of chosen operators.
-/
@[expose] def replaceUserProvidedType {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (e : LExpr T L) (f : T.TypeType → T.TypeType)
    (opAnnot : Identifier T.base.IDMeta → Option T.TypeType → Option T.TypeType :=
      fun _ => Option.map f) : LExpr T L :=
  match e with
  | .const m c => .const m c
  | .op m o uty => .op m o (opAnnot o uty)
  | .bvar m b => .bvar m b
  | .read m x uty => .read m (LocShape.mapChildren (T := T) (I := I) x
      (fun c hc => have := LExpr.rank_lt_read m x uty ⟨c, hc⟩; replaceUserProvidedType (I := I) c f opAnnot)) (uty.map f)
  | .app m e1 e2 =>
    .app m (replaceUserProvidedType (I := I) e1 f opAnnot) (replaceUserProvidedType (I := I) e2 f opAnnot)
  | .abs m name uty e => .abs m name (uty.map f) (replaceUserProvidedType (I := I) e f opAnnot)
  | .quant m qk name argTy tr e =>
    .quant m qk name (argTy.map f) (replaceUserProvidedType (I := I) tr f opAnnot)
      (replaceUserProvidedType (I := I) e f opAnnot)
  | .ite m c t f_expr =>
    .ite m (replaceUserProvidedType (I := I) c f opAnnot) (replaceUserProvidedType (I := I) t f opAnnot)
      (replaceUserProvidedType (I := I) f_expr f opAnnot)
  | .eq m e1 e2 =>
    .eq m (replaceUserProvidedType (I := I) e1 f opAnnot) (replaceUserProvidedType (I := I) e2 f opAnnot)
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

/-- Whether every user-provided type annotation in `e` satisfies `p`. -/
@[expose] def allUserProvidedTypes {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (e : LExpr T L) (p : T.TypeType → Bool) : Bool :=
  match e with
  | .const _ _ => true
  | .op _ _ uty => uty.all p
  | .bvar _ _ => true
  | .read m l uty => uty.all p && (LocShape.children (T := T) (I := I) l).attach.all
      (fun q => have := LExpr.rank_lt_read m l uty q; allUserProvidedTypes (I := I) q.1 p)
  | .app _ e1 e2 => allUserProvidedTypes (I := I) e1 p && allUserProvidedTypes (I := I) e2 p
  | .abs _ _ uty e => uty.all p && allUserProvidedTypes (I := I) e p
  | .quant _ _ _ argTy tr e =>
    argTy.all p && allUserProvidedTypes (I := I) tr p && allUserProvidedTypes (I := I) e p
  | .ite _ c t f_expr =>
    allUserProvidedTypes (I := I) c p && allUserProvidedTypes (I := I) t p && allUserProvidedTypes (I := I) f_expr p
  | .eq _ e1 e2 => allUserProvidedTypes (I := I) e1 p && allUserProvidedTypes (I := I) e2 p
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

/-- The abstraction and quantifier binder annotations of an `LExpr`, in syntax order. -/
@[expose] def binderAnnotations {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I] :
    LExpr T L → List T.TypeType
  | .const _ _ | .op _ _ _ | .bvar _ _ => []
  | .read m l ty => (LocShape.children (T := T) (I := I) l).attach.flatMap
      (fun q => have := LExpr.rank_lt_read m l ty q; binderAnnotations (I := I) q.1)
  | .app _ e1 e2 => binderAnnotations (I := I) e1 ++ binderAnnotations (I := I) e2
  | .abs _ _ uty e => uty.toList ++ binderAnnotations (I := I) e
  | .quant _ _ _ argTy tr e => argTy.toList ++ binderAnnotations (I := I) tr ++ binderAnnotations (I := I) e
  | .ite _ c t f_expr => binderAnnotations (I := I) c ++ binderAnnotations (I := I) t ++ binderAnnotations (I := I) f_expr
  | .eq _ e1 e2 => binderAnnotations (I := I) e1 ++ binderAnnotations (I := I) e2
termination_by e => LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

/-- The free-variable annotations of an `LExpr`, in syntax order. -/
@[expose] def fvarAnnotations {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I] :
    LExpr T L → List T.TypeType
  | .const _ _ | .op _ _ _ | .bvar _ _ => []
  | .read m l ty => ty.toList ++ (LocShape.children (T := T) (I := I) l).attach.flatMap
      (fun q => have := LExpr.rank_lt_read m l ty q; fvarAnnotations (I := I) q.1)
  | .app _ e1 e2 => fvarAnnotations (I := I) e1 ++ fvarAnnotations (I := I) e2
  | .abs _ _ _ e => fvarAnnotations (I := I) e
  | .quant _ _ _ _ tr e => fvarAnnotations (I := I) tr ++ fvarAnnotations (I := I) e
  | .ite _ c t f_expr => fvarAnnotations (I := I) c ++ fvarAnnotations (I := I) t ++ fvarAnnotations (I := I) f_expr
  | .eq _ e1 e2 => fvarAnnotations (I := I) e1 ++ fvarAnnotations (I := I) e2
termination_by e => LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

/-- Overwrite the annotation of every free variable `x` with `ann x`, when it is
defined. -/
@[expose] def annotateFvars {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I]
    (ann : Identifier I → Option LMonoTy) :
    LExpr T.mono L → LExpr T.mono L
  | .const m c => .const m c
  | .op m o ty => .op m o ty
  | .bvar m i => .bvar m i
  | .read m x ty => .read m (LocShape.mapChildren (T := T.mono) (I := I) x
      (fun c hc => have := LExpr.rank_lt_read m x ty ⟨c, hc⟩; annotateFvars (I := I) ann c))
      (match LocShape.toVar? (T := T.mono) x with
        | some v => (match ann v with | some t => some t | none => ty)
        | none => ty)
  | .abs m n ty e => .abs m n ty (annotateFvars (I := I) ann e)
  | .quant m k n ty tr e => .quant m k n ty (annotateFvars (I := I) ann tr) (annotateFvars (I := I) ann e)
  | .app m f a => .app m (annotateFvars (I := I) ann f) (annotateFvars (I := I) ann a)
  | .ite m c t e => .ite m (annotateFvars (I := I) ann c) (annotateFvars (I := I) ann t) (annotateFvars (I := I) ann e)
  | .eq m a b => .eq m (annotateFvars (I := I) ann a) (annotateFvars (I := I) ann b)
termination_by e => LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

/-- Rename every free variable `x` to `g x`, keeping metadata and annotations. -/
@[expose] def mapFvarNames {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I]
    (g : Identifier I → Identifier I) :
    LExpr T.mono L → LExpr T.mono L
  | .const m c => .const m c
  | .op m o ty => .op m o ty
  | .bvar m i => .bvar m i
  | .read m x ty =>
    match LocShape.toVar? (T := T.mono) x with
    | some v => .read m (LocShape.ofVar (T := T.mono) (g v)) ty
    | none => .read m (LocShape.mapChildren (T := T.mono) (I := I) x
        (fun c hc => have := LExpr.rank_lt_read m x ty ⟨c, hc⟩; mapFvarNames (I := I) g c)) ty
  | .abs m n ty e => .abs m n ty (mapFvarNames (I := I) g e)
  | .quant m k n ty tr e => .quant m k n ty (mapFvarNames (I := I) g tr) (mapFvarNames (I := I) g e)
  | .app m f a => .app m (mapFvarNames (I := I) g f) (mapFvarNames (I := I) g a)
  | .ite m c t e => .ite m (mapFvarNames (I := I) g c) (mapFvarNames (I := I) g t) (mapFvarNames (I := I) g e)
  | .eq m a b => .eq m (mapFvarNames (I := I) g a) (mapFvarNames (I := I) g b)
termination_by e => LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

/-- The annotated operator nodes `.op o (some ty)` of an `LExpr`, as pairs `(o, ty)` in syntax
    order. -/
@[expose] def opAnnots {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I] :
    LExpr T L → List (Identifier T.base.IDMeta × T.TypeType)
  | .const _ _ | .bvar _ _ => []
  | .read m l ty => (LocShape.children (T := T) (I := I) l).attach.flatMap
      (fun q => have := LExpr.rank_lt_read m l ty q; opAnnots (I := I) q.1)
  | .op _ o ty => ty.toList.map (o, ·)
  | .app _ e1 e2 => opAnnots (I := I) e1 ++ opAnnots (I := I) e2
  | .abs _ _ _ e => opAnnots (I := I) e
  | .quant _ _ _ _ tr e => opAnnots (I := I) tr ++ opAnnots (I := I) e
  | .ite _ c t f_expr => opAnnots (I := I) c ++ opAnnots (I := I) t ++ opAnnots (I := I) f_expr
  | .eq _ e1 e2 => opAnnots (I := I) e1 ++ opAnnots (I := I) e2
termination_by e => LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

section groupTwoEquations

section generic
variable {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]

@[simp] theorem substK_const (k : Nat) (s : T.base.Metadata → LExpr T L) (m : T.base.Metadata) (c : LConst) :
    substK (I := I) k s (.const m c : LExpr T L) = .const m c := by
  rw [substK]

@[simp] theorem substK_op (k : Nat) (s : T.base.Metadata → LExpr T L) (m : T.base.Metadata)
    (o : Identifier T.base.IDMeta) (ty : Option T.TypeType) :
    substK (I := I) k s (.op m o ty : LExpr T L) = .op m o ty := by
  rw [substK]

@[simp] theorem substK_bvar (k : Nat) (s : T.base.Metadata → LExpr T L) (m : T.base.Metadata) (i : Nat) :
    substK (I := I) k s (.bvar m i : LExpr T L) = if i == k then s m else .bvar m i := by
  rw [substK]

@[simp] theorem substK_read (k : Nat) (s : T.base.Metadata → LExpr T L) (m : T.base.Metadata)
    (l : L) (ty : Option T.TypeType) :
    substK (I := I) k s (.read m l ty : LExpr T L) =
      .read m (LocShape.mapChildren (T := T) (I := I) l (fun c _ => substK (I := I) k s c)) ty := by
  rw [substK]

@[simp] theorem substK_abs (k : Nat) (s : T.base.Metadata → LExpr T L) (m : T.base.Metadata)
    (n : String) (ty : Option T.TypeType) (e : LExpr T L) :
    substK (I := I) k s (.abs m n ty e : LExpr T L) = .abs m n ty (substK (I := I) (k + 1) s e) := by
  rw [substK]

@[simp] theorem substK_quant (k : Nat) (s : T.base.Metadata → LExpr T L) (m : T.base.Metadata)
    (qk : QuantifierKind) (n : String) (ty : Option T.TypeType) (tr e : LExpr T L) :
    substK (I := I) k s (.quant m qk n ty tr e : LExpr T L) =
      .quant m qk n ty (substK (I := I) (k + 1) s tr) (substK (I := I) (k + 1) s e) := by
  rw [substK]

@[simp] theorem substK_app (k : Nat) (s : T.base.Metadata → LExpr T L) (m : T.base.Metadata) (a b : LExpr T L) :
    substK (I := I) k s (.app m a b : LExpr T L) = .app m (substK (I := I) k s a) (substK (I := I) k s b) := by
  rw [substK]

@[simp] theorem substK_ite (k : Nat) (s : T.base.Metadata → LExpr T L) (m : T.base.Metadata) (c t e : LExpr T L) :
    substK (I := I) k s (.ite m c t e : LExpr T L) =
      .ite m (substK (I := I) k s c) (substK (I := I) k s t) (substK (I := I) k s e) := by
  rw [substK]

@[simp] theorem substK_eq (k : Nat) (s : T.base.Metadata → LExpr T L) (m : T.base.Metadata) (a b : LExpr T L) :
    substK (I := I) k s (.eq m a b : LExpr T L) = .eq m (substK (I := I) k s a) (substK (I := I) k s b) := by
  rw [substK]

@[simp] theorem replaceUserProvidedType_const (f : T.TypeType → T.TypeType)
    (opAnnot : Identifier T.base.IDMeta → Option T.TypeType → Option T.TypeType)
    (m : T.base.Metadata) (c : LConst) :
    replaceUserProvidedType (I := I) (.const m c : LExpr T L) f opAnnot = .const m c := by
  rw [replaceUserProvidedType]

@[simp] theorem replaceUserProvidedType_op (f : T.TypeType → T.TypeType)
    (opAnnot : Identifier T.base.IDMeta → Option T.TypeType → Option T.TypeType)
    (m : T.base.Metadata) (o : Identifier T.base.IDMeta) (ty : Option T.TypeType) :
    replaceUserProvidedType (I := I) (.op m o ty : LExpr T L) f opAnnot = .op m o (opAnnot o ty) := by
  rw [replaceUserProvidedType]

@[simp] theorem replaceUserProvidedType_bvar (f : T.TypeType → T.TypeType)
    (opAnnot : Identifier T.base.IDMeta → Option T.TypeType → Option T.TypeType)
    (m : T.base.Metadata) (i : Nat) :
    replaceUserProvidedType (I := I) (.bvar m i : LExpr T L) f opAnnot = .bvar m i := by
  rw [replaceUserProvidedType]

@[simp] theorem replaceUserProvidedType_read (f : T.TypeType → T.TypeType)
    (opAnnot : Identifier T.base.IDMeta → Option T.TypeType → Option T.TypeType)
    (m : T.base.Metadata) (l : L) (ty : Option T.TypeType) :
    replaceUserProvidedType (I := I) (.read m l ty : LExpr T L) f opAnnot =
      .read m (LocShape.mapChildren (T := T) (I := I) l
        (fun c _ => replaceUserProvidedType (I := I) c f opAnnot)) (ty.map f) := by
  rw [replaceUserProvidedType]

@[simp] theorem replaceUserProvidedType_abs (f : T.TypeType → T.TypeType)
    (opAnnot : Identifier T.base.IDMeta → Option T.TypeType → Option T.TypeType)
    (m : T.base.Metadata) (n : String) (ty : Option T.TypeType) (e : LExpr T L) :
    replaceUserProvidedType (I := I) (.abs m n ty e : LExpr T L) f opAnnot =
      .abs m n (ty.map f) (replaceUserProvidedType (I := I) e f opAnnot) := by
  rw [replaceUserProvidedType]

@[simp] theorem replaceUserProvidedType_quant (f : T.TypeType → T.TypeType)
    (opAnnot : Identifier T.base.IDMeta → Option T.TypeType → Option T.TypeType)
    (m : T.base.Metadata) (qk : QuantifierKind) (n : String) (ty : Option T.TypeType) (tr e : LExpr T L) :
    replaceUserProvidedType (I := I) (.quant m qk n ty tr e : LExpr T L) f opAnnot =
      .quant m qk n (ty.map f) (replaceUserProvidedType (I := I) tr f opAnnot)
        (replaceUserProvidedType (I := I) e f opAnnot) := by
  rw [replaceUserProvidedType]

@[simp] theorem replaceUserProvidedType_app (f : T.TypeType → T.TypeType)
    (opAnnot : Identifier T.base.IDMeta → Option T.TypeType → Option T.TypeType)
    (m : T.base.Metadata) (a b : LExpr T L) :
    replaceUserProvidedType (I := I) (.app m a b : LExpr T L) f opAnnot =
      .app m (replaceUserProvidedType (I := I) a f opAnnot) (replaceUserProvidedType (I := I) b f opAnnot) := by
  rw [replaceUserProvidedType]

@[simp] theorem replaceUserProvidedType_ite (f : T.TypeType → T.TypeType)
    (opAnnot : Identifier T.base.IDMeta → Option T.TypeType → Option T.TypeType)
    (m : T.base.Metadata) (c t e : LExpr T L) :
    replaceUserProvidedType (I := I) (.ite m c t e : LExpr T L) f opAnnot =
      .ite m (replaceUserProvidedType (I := I) c f opAnnot) (replaceUserProvidedType (I := I) t f opAnnot)
        (replaceUserProvidedType (I := I) e f opAnnot) := by
  rw [replaceUserProvidedType]

@[simp] theorem replaceUserProvidedType_eq (f : T.TypeType → T.TypeType)
    (opAnnot : Identifier T.base.IDMeta → Option T.TypeType → Option T.TypeType)
    (m : T.base.Metadata) (a b : LExpr T L) :
    replaceUserProvidedType (I := I) (.eq m a b : LExpr T L) f opAnnot =
      .eq m (replaceUserProvidedType (I := I) a f opAnnot) (replaceUserProvidedType (I := I) b f opAnnot) := by
  rw [replaceUserProvidedType]

@[simp] theorem binderAnnotations_const (m : T.base.Metadata) (c : LConst) :
    binderAnnotations (I := I) (.const m c : LExpr T L) = [] := by rw [binderAnnotations]

@[simp] theorem binderAnnotations_op (m : T.base.Metadata) (o : Identifier T.base.IDMeta) (ty : Option T.TypeType) :
    binderAnnotations (I := I) (.op m o ty : LExpr T L) = [] := by rw [binderAnnotations]

@[simp] theorem binderAnnotations_bvar (m : T.base.Metadata) (i : Nat) :
    binderAnnotations (I := I) (.bvar m i : LExpr T L) = [] := by rw [binderAnnotations]

@[simp] theorem binderAnnotations_read (m : T.base.Metadata) (l : L) (ty : Option T.TypeType) :
    binderAnnotations (I := I) (.read m l ty : LExpr T L) =
      (LocShape.children (T := T) (I := I) l).flatMap (fun c => binderAnnotations (I := I) c) := by
  rw [binderAnnotations, List.flatMap_attach_val']

@[simp] theorem binderAnnotations_abs (m : T.base.Metadata) (n : String) (ty : Option T.TypeType) (e : LExpr T L) :
    binderAnnotations (I := I) (.abs m n ty e : LExpr T L) = ty.toList ++ binderAnnotations (I := I) e := by
  rw [binderAnnotations]

@[simp] theorem binderAnnotations_quant (m : T.base.Metadata) (k : QuantifierKind) (n : String)
    (ty : Option T.TypeType) (tr e : LExpr T L) :
    binderAnnotations (I := I) (.quant m k n ty tr e : LExpr T L) =
      ty.toList ++ binderAnnotations (I := I) tr ++ binderAnnotations (I := I) e := by
  rw [binderAnnotations]

@[simp] theorem binderAnnotations_app (m : T.base.Metadata) (a b : LExpr T L) :
    binderAnnotations (I := I) (.app m a b : LExpr T L) = binderAnnotations (I := I) a ++ binderAnnotations (I := I) b := by
  rw [binderAnnotations]

@[simp] theorem binderAnnotations_ite (m : T.base.Metadata) (c t e : LExpr T L) :
    binderAnnotations (I := I) (.ite m c t e : LExpr T L) =
      binderAnnotations (I := I) c ++ binderAnnotations (I := I) t ++ binderAnnotations (I := I) e := by
  rw [binderAnnotations]

@[simp] theorem binderAnnotations_eq (m : T.base.Metadata) (a b : LExpr T L) :
    binderAnnotations (I := I) (.eq m a b : LExpr T L) = binderAnnotations (I := I) a ++ binderAnnotations (I := I) b := by
  rw [binderAnnotations]

@[simp] theorem fvarAnnotations_const (m : T.base.Metadata) (c : LConst) :
    fvarAnnotations (I := I) (.const m c : LExpr T L) = [] := by rw [fvarAnnotations]

@[simp] theorem fvarAnnotations_op (m : T.base.Metadata) (o : Identifier T.base.IDMeta) (ty : Option T.TypeType) :
    fvarAnnotations (I := I) (.op m o ty : LExpr T L) = [] := by rw [fvarAnnotations]

@[simp] theorem fvarAnnotations_bvar (m : T.base.Metadata) (i : Nat) :
    fvarAnnotations (I := I) (.bvar m i : LExpr T L) = [] := by rw [fvarAnnotations]

@[simp] theorem fvarAnnotations_read (m : T.base.Metadata) (l : L) (ty : Option T.TypeType) :
    fvarAnnotations (I := I) (.read m l ty : LExpr T L) =
      ty.toList ++ (LocShape.children (T := T) (I := I) l).flatMap (fun c => fvarAnnotations (I := I) c) := by
  rw [fvarAnnotations, List.flatMap_attach_val']

@[simp] theorem fvarAnnotations_abs (m : T.base.Metadata) (n : String) (ty : Option T.TypeType) (e : LExpr T L) :
    fvarAnnotations (I := I) (.abs m n ty e : LExpr T L) = fvarAnnotations (I := I) e := by
  rw [fvarAnnotations]

@[simp] theorem fvarAnnotations_quant (m : T.base.Metadata) (k : QuantifierKind) (n : String)
    (ty : Option T.TypeType) (tr e : LExpr T L) :
    fvarAnnotations (I := I) (.quant m k n ty tr e : LExpr T L) =
      fvarAnnotations (I := I) tr ++ fvarAnnotations (I := I) e := by
  rw [fvarAnnotations]

@[simp] theorem fvarAnnotations_app (m : T.base.Metadata) (a b : LExpr T L) :
    fvarAnnotations (I := I) (.app m a b : LExpr T L) = fvarAnnotations (I := I) a ++ fvarAnnotations (I := I) b := by
  rw [fvarAnnotations]

@[simp] theorem fvarAnnotations_ite (m : T.base.Metadata) (c t e : LExpr T L) :
    fvarAnnotations (I := I) (.ite m c t e : LExpr T L) =
      fvarAnnotations (I := I) c ++ fvarAnnotations (I := I) t ++ fvarAnnotations (I := I) e := by
  rw [fvarAnnotations]

@[simp] theorem fvarAnnotations_eq (m : T.base.Metadata) (a b : LExpr T L) :
    fvarAnnotations (I := I) (.eq m a b : LExpr T L) = fvarAnnotations (I := I) a ++ fvarAnnotations (I := I) b := by
  rw [fvarAnnotations]

end generic

section mono
variable {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I]

@[simp] theorem annotateFvars_const (ann : Identifier I → Option LMonoTy) (m : T.mono.base.Metadata) (c : LConst) :
    annotateFvars (T := T) (I := I) ann (.const m c : LExpr T.mono L) = .const m c := by rw [annotateFvars]

@[simp] theorem annotateFvars_op (ann : Identifier I → Option LMonoTy) (m : T.mono.base.Metadata)
    (o : Identifier T.mono.base.IDMeta) (ty : Option LMonoTy) :
    annotateFvars (T := T) (I := I) ann (.op m o ty : LExpr T.mono L) = .op m o ty := by rw [annotateFvars]

@[simp] theorem annotateFvars_bvar (ann : Identifier I → Option LMonoTy) (m : T.mono.base.Metadata) (i : Nat) :
    annotateFvars (T := T) (I := I) ann (.bvar m i : LExpr T.mono L) = .bvar m i := by rw [annotateFvars]

@[simp] theorem annotateFvars_read (ann : Identifier I → Option LMonoTy) (m : T.mono.base.Metadata)
    (x : L) (ty : Option LMonoTy) :
    annotateFvars (T := T) (I := I) ann (.read m x ty : LExpr T.mono L) =
      .read m (LocShape.mapChildren (T := T.mono) (I := I) x (fun c _ => annotateFvars (T := T) (I := I) ann c))
        (match LocShape.toVar? (T := T.mono) x with
          | some v => (match ann v with | some t => some t | none => ty)
          | none => ty) := by
  rw [annotateFvars]

@[simp] theorem annotateFvars_abs (ann : Identifier I → Option LMonoTy) (m : T.mono.base.Metadata)
    (n : String) (ty : Option LMonoTy) (e : LExpr T.mono L) :
    annotateFvars (T := T) (I := I) ann (.abs m n ty e) = .abs m n ty (annotateFvars (T := T) (I := I) ann e) := by
  rw [annotateFvars]

@[simp] theorem annotateFvars_quant (ann : Identifier I → Option LMonoTy) (m : T.mono.base.Metadata)
    (k : QuantifierKind) (n : String) (ty : Option LMonoTy) (tr e : LExpr T.mono L) :
    annotateFvars (T := T) (I := I) ann (.quant m k n ty tr e) =
      .quant m k n ty (annotateFvars (T := T) (I := I) ann tr) (annotateFvars (T := T) (I := I) ann e) := by
  rw [annotateFvars]

@[simp] theorem annotateFvars_app (ann : Identifier I → Option LMonoTy) (m : T.mono.base.Metadata)
    (a b : LExpr T.mono L) :
    annotateFvars (T := T) (I := I) ann (.app m a b) =
      .app m (annotateFvars (T := T) (I := I) ann a) (annotateFvars (T := T) (I := I) ann b) := by
  rw [annotateFvars]

@[simp] theorem annotateFvars_ite (ann : Identifier I → Option LMonoTy) (m : T.mono.base.Metadata)
    (c t e : LExpr T.mono L) :
    annotateFvars (T := T) (I := I) ann (.ite m c t e) =
      .ite m (annotateFvars (T := T) (I := I) ann c) (annotateFvars (T := T) (I := I) ann t)
        (annotateFvars (T := T) (I := I) ann e) := by
  rw [annotateFvars]

@[simp] theorem annotateFvars_eq (ann : Identifier I → Option LMonoTy) (m : T.mono.base.Metadata)
    (a b : LExpr T.mono L) :
    annotateFvars (T := T) (I := I) ann (.eq m a b) =
      .eq m (annotateFvars (T := T) (I := I) ann a) (annotateFvars (T := T) (I := I) ann b) := by
  rw [annotateFvars]

@[simp] theorem mapFvarNames_const (g : Identifier I → Identifier I) (m : T.mono.base.Metadata) (c : LConst) :
    mapFvarNames (T := T) (I := I) g (.const m c : LExpr T.mono L) = .const m c := by rw [mapFvarNames]

@[simp] theorem mapFvarNames_op (g : Identifier I → Identifier I) (m : T.mono.base.Metadata)
    (o : Identifier T.mono.base.IDMeta) (ty : Option LMonoTy) :
    mapFvarNames (T := T) (I := I) g (.op m o ty : LExpr T.mono L) = .op m o ty := by rw [mapFvarNames]

@[simp] theorem mapFvarNames_bvar (g : Identifier I → Identifier I) (m : T.mono.base.Metadata) (i : Nat) :
    mapFvarNames (T := T) (I := I) g (.bvar m i : LExpr T.mono L) = .bvar m i := by rw [mapFvarNames]

@[simp] theorem mapFvarNames_read (g : Identifier I → Identifier I) (m : T.mono.base.Metadata)
    (x : L) (ty : Option LMonoTy) :
    mapFvarNames (T := T) (I := I) g (.read m x ty : LExpr T.mono L) =
      match LocShape.toVar? (T := T.mono) x with
      | some v => .read m (LocShape.ofVar (T := T.mono) (g v)) ty
      | none => .read m (LocShape.mapChildren (T := T.mono) (I := I) x
          (fun c _ => mapFvarNames (T := T) (I := I) g c)) ty := by
  rw [mapFvarNames]

@[simp] theorem mapFvarNames_abs (g : Identifier I → Identifier I) (m : T.mono.base.Metadata)
    (n : String) (ty : Option LMonoTy) (e : LExpr T.mono L) :
    mapFvarNames (T := T) (I := I) g (.abs m n ty e) = .abs m n ty (mapFvarNames (T := T) (I := I) g e) := by
  rw [mapFvarNames]

@[simp] theorem mapFvarNames_quant (g : Identifier I → Identifier I) (m : T.mono.base.Metadata)
    (k : QuantifierKind) (n : String) (ty : Option LMonoTy) (tr e : LExpr T.mono L) :
    mapFvarNames (T := T) (I := I) g (.quant m k n ty tr e) =
      .quant m k n ty (mapFvarNames (T := T) (I := I) g tr) (mapFvarNames (T := T) (I := I) g e) := by
  rw [mapFvarNames]

@[simp] theorem mapFvarNames_app (g : Identifier I → Identifier I) (m : T.mono.base.Metadata)
    (a b : LExpr T.mono L) :
    mapFvarNames (T := T) (I := I) g (.app m a b) =
      .app m (mapFvarNames (T := T) (I := I) g a) (mapFvarNames (T := T) (I := I) g b) := by
  rw [mapFvarNames]

@[simp] theorem mapFvarNames_ite (g : Identifier I → Identifier I) (m : T.mono.base.Metadata)
    (c t e : LExpr T.mono L) :
    mapFvarNames (T := T) (I := I) g (.ite m c t e) =
      .ite m (mapFvarNames (T := T) (I := I) g c) (mapFvarNames (T := T) (I := I) g t)
        (mapFvarNames (T := T) (I := I) g e) := by
  rw [mapFvarNames]

@[simp] theorem mapFvarNames_eq (g : Identifier I → Identifier I) (m : T.mono.base.Metadata)
    (a b : LExpr T.mono L) :
    mapFvarNames (T := T) (I := I) g (.eq m a b) =
      .eq m (mapFvarNames (T := T) (I := I) g a) (mapFvarNames (T := T) (I := I) g b) := by
  rw [mapFvarNames]

end mono

end groupTwoEquations

section groupTwoEquationsB

section freeVarsEqs
variable {T : LExprParams} {GenericTy : Type} {L I : Type} [LocShape ⟨T, GenericTy⟩ L I]
  [LawfulLocShape ⟨T, GenericTy⟩ L I]

@[simp] theorem freeVars_const (m : T.Metadata) (c : LConst) :
    freeVars (I := I) (.const m c : LExpr ⟨T, GenericTy⟩ L) = [] := by rw [freeVars]

@[simp] theorem freeVars_op (m : T.Metadata) (o : Identifier T.IDMeta) (ty : Option GenericTy) :
    freeVars (I := I) (.op m o ty : LExpr ⟨T, GenericTy⟩ L) = [] := by rw [freeVars]

@[simp] theorem freeVars_bvar (m : T.Metadata) (i : Nat) :
    freeVars (I := I) (.bvar m i : LExpr ⟨T, GenericTy⟩ L) = [] := by rw [freeVars]

@[simp] theorem freeVars_read (m : T.Metadata) (l : L) (ty : Option GenericTy) :
    freeVars (I := I) (.read m l ty : LExpr ⟨T, GenericTy⟩ L) =
      ((LocShape.toVar? (T := ⟨T, GenericTy⟩) l).toList.map (fun x => (x, ty))) ++
        (LocShape.children (T := ⟨T, GenericTy⟩) (I := I) l).flatMap (fun c => freeVars (I := I) c) := by
  rw [freeVars, List.flatMap_attach_val']

@[simp] theorem freeVars_abs_gen (m : T.Metadata) (n : String) (ty : Option GenericTy)
    (e : LExpr ⟨T, GenericTy⟩ L) :
    freeVars (I := I) (.abs m n ty e : LExpr ⟨T, GenericTy⟩ L) = freeVars (I := I) e := by
  rw [freeVars]

@[simp] theorem freeVars_quant (m : T.Metadata) (k : QuantifierKind) (n : String) (ty : Option GenericTy)
    (tr e : LExpr ⟨T, GenericTy⟩ L) :
    freeVars (I := I) (.quant m k n ty tr e : LExpr ⟨T, GenericTy⟩ L) =
      freeVars (I := I) tr ++ freeVars (I := I) e := by rw [freeVars]

@[simp] theorem freeVars_app (m : T.Metadata) (a b : LExpr ⟨T, GenericTy⟩ L) :
    freeVars (I := I) (.app m a b : LExpr ⟨T, GenericTy⟩ L) =
      freeVars (I := I) a ++ freeVars (I := I) b := by rw [freeVars]

@[simp] theorem freeVars_ite (m : T.Metadata) (c t e : LExpr ⟨T, GenericTy⟩ L) :
    freeVars (I := I) (.ite m c t e : LExpr ⟨T, GenericTy⟩ L) =
      freeVars (I := I) c ++ freeVars (I := I) t ++ freeVars (I := I) e := by rw [freeVars]

@[simp] theorem freeVars_eq (m : T.Metadata) (a b : LExpr ⟨T, GenericTy⟩ L) :
    freeVars (I := I) (.eq m a b : LExpr ⟨T, GenericTy⟩ L) =
      freeVars (I := I) a ++ freeVars (I := I) b := by rw [freeVars]

end freeVarsEqs

section betaEqs
variable {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]

@[simp] theorem betaReduceK_const (k : Nat) (s : T.base.Metadata → LExpr T L) (m : T.base.Metadata) (c : LConst) :
    betaReduceK (I := I) k s (.const m c : LExpr T L) = .const m c := by rw [betaReduceK]

@[simp] theorem betaReduceK_op (k : Nat) (s : T.base.Metadata → LExpr T L) (m : T.base.Metadata)
    (o : Identifier T.base.IDMeta) (ty : Option T.TypeType) :
    betaReduceK (I := I) k s (.op m o ty : LExpr T L) = .op m o ty := by rw [betaReduceK]

@[simp] theorem betaReduceK_bvar (k : Nat) (s : T.base.Metadata → LExpr T L) (m : T.base.Metadata) (i : Nat) :
    betaReduceK (I := I) k s (.bvar m i : LExpr T L) =
      if i == k then liftBVars (I := I) k (s m) 0 else if i > k then .bvar m (i - 1) else .bvar m i := by
  rw [betaReduceK]

@[simp] theorem betaReduceK_read (k : Nat) (s : T.base.Metadata → LExpr T L) (m : T.base.Metadata)
    (l : L) (ty : Option T.TypeType) :
    betaReduceK (I := I) k s (.read m l ty : LExpr T L) =
      .read m (LocShape.mapChildren (T := T) (I := I) l (fun c _ => betaReduceK (I := I) k s c)) ty := by
  rw [betaReduceK]

@[simp] theorem betaReduceK_abs (k : Nat) (s : T.base.Metadata → LExpr T L) (m : T.base.Metadata)
    (n : String) (ty : Option T.TypeType) (b : LExpr T L) :
    betaReduceK (I := I) k s (.abs m n ty b : LExpr T L) = .abs m n ty (betaReduceK (I := I) (k + 1) s b) := by
  rw [betaReduceK]

@[simp] theorem betaReduceK_quant (k : Nat) (s : T.base.Metadata → LExpr T L) (m : T.base.Metadata)
    (qk : QuantifierKind) (n : String) (ty : Option T.TypeType) (tr b : LExpr T L) :
    betaReduceK (I := I) k s (.quant m qk n ty tr b : LExpr T L) =
      .quant m qk n ty (betaReduceK (I := I) (k + 1) s tr) (betaReduceK (I := I) (k + 1) s b) := by
  rw [betaReduceK]

@[simp] theorem betaReduceK_app (k : Nat) (s : T.base.Metadata → LExpr T L) (m : T.base.Metadata) (a b : LExpr T L) :
    betaReduceK (I := I) k s (.app m a b : LExpr T L) =
      .app m (betaReduceK (I := I) k s a) (betaReduceK (I := I) k s b) := by
  rw [betaReduceK]

@[simp] theorem betaReduceK_ite (k : Nat) (s : T.base.Metadata → LExpr T L) (m : T.base.Metadata) (c t f : LExpr T L) :
    betaReduceK (I := I) k s (.ite m c t f : LExpr T L) =
      .ite m (betaReduceK (I := I) k s c) (betaReduceK (I := I) k s t) (betaReduceK (I := I) k s f) := by
  rw [betaReduceK]

@[simp] theorem betaReduceK_eq (k : Nat) (s : T.base.Metadata → LExpr T L) (m : T.base.Metadata) (a b : LExpr T L) :
    betaReduceK (I := I) k s (.eq m a b : LExpr T L) =
      .eq m (betaReduceK (I := I) k s a) (betaReduceK (I := I) k s b) := by
  rw [betaReduceK]

end betaEqs

section substFvarsByEqs
variable {T : LExprParams} {GenericTy : Type} {L I : Type} [LocShape ⟨T, GenericTy⟩ L I]
  [LawfulLocShape ⟨T, GenericTy⟩ L I]

@[simp] theorem substFvarsBy_const (m : T.Metadata) (c : LConst)
    (look : Identifier I → Option (LExpr ⟨T, GenericTy⟩ L)) :
    substFvarsBy (I := I) (.const m c : LExpr ⟨T, GenericTy⟩ L) look = .const m c := by
  rw [substFvarsBy]

@[simp] theorem substFvarsBy_op (m : T.Metadata) (o : Identifier T.IDMeta) (ty : Option GenericTy)
    (look : Identifier I → Option (LExpr ⟨T, GenericTy⟩ L)) :
    substFvarsBy (I := I) (.op m o ty : LExpr ⟨T, GenericTy⟩ L) look = .op m o ty := by
  rw [substFvarsBy]

@[simp] theorem substFvarsBy_bvar (m : T.Metadata) (i : Nat)
    (look : Identifier I → Option (LExpr ⟨T, GenericTy⟩ L)) :
    substFvarsBy (I := I) (.bvar m i : LExpr ⟨T, GenericTy⟩ L) look = .bvar m i := by
  rw [substFvarsBy]

@[simp] theorem substFvarsBy_read (m : T.Metadata) (l : L) (ty : Option GenericTy)
    (look : Identifier I → Option (LExpr ⟨T, GenericTy⟩ L)) :
    substFvarsBy (I := I) (.read m l ty : LExpr ⟨T, GenericTy⟩ L) look =
      match LocShape.toVar? (T := ⟨T, GenericTy⟩) l with
      | some name => match look name with | some to => replaceMetadata1 m to | none => .read m l ty
      | none => .read m (LocShape.mapChildren (T := ⟨T, GenericTy⟩) (I := I) l
          (fun c _ => substFvarsBy (I := I) c look)) ty := by
  rw [substFvarsBy]

@[simp] theorem substFvarsBy_abs (m : T.Metadata) (n : String) (ty : Option GenericTy)
    (e : LExpr ⟨T, GenericTy⟩ L) (look : Identifier I → Option (LExpr ⟨T, GenericTy⟩ L)) :
    substFvarsBy (I := I) (.abs m n ty e : LExpr ⟨T, GenericTy⟩ L) look =
      .abs m n ty (substFvarsBy (I := I) e look) := by
  rw [substFvarsBy]

@[simp] theorem substFvarsBy_quant (m : T.Metadata) (k : QuantifierKind) (n : String)
    (ty : Option GenericTy) (tr e : LExpr ⟨T, GenericTy⟩ L)
    (look : Identifier I → Option (LExpr ⟨T, GenericTy⟩ L)) :
    substFvarsBy (I := I) (.quant m k n ty tr e : LExpr ⟨T, GenericTy⟩ L) look =
      .quant m k n ty (substFvarsBy (I := I) tr look) (substFvarsBy (I := I) e look) := by
  rw [substFvarsBy]

@[simp] theorem substFvarsBy_app (m : T.Metadata) (a b : LExpr ⟨T, GenericTy⟩ L)
    (look : Identifier I → Option (LExpr ⟨T, GenericTy⟩ L)) :
    substFvarsBy (I := I) (.app m a b : LExpr ⟨T, GenericTy⟩ L) look =
      .app m (substFvarsBy (I := I) a look) (substFvarsBy (I := I) b look) := by
  rw [substFvarsBy]

@[simp] theorem substFvarsBy_ite (m : T.Metadata) (c t e : LExpr ⟨T, GenericTy⟩ L)
    (look : Identifier I → Option (LExpr ⟨T, GenericTy⟩ L)) :
    substFvarsBy (I := I) (.ite m c t e : LExpr ⟨T, GenericTy⟩ L) look =
      .ite m (substFvarsBy (I := I) c look) (substFvarsBy (I := I) t look)
        (substFvarsBy (I := I) e look) := by
  rw [substFvarsBy]

@[simp] theorem substFvarsBy_eq (m : T.Metadata) (a b : LExpr ⟨T, GenericTy⟩ L)
    (look : Identifier I → Option (LExpr ⟨T, GenericTy⟩ L)) :
    substFvarsBy (I := I) (.eq m a b : LExpr ⟨T, GenericTy⟩ L) look =
      .eq m (substFvarsBy (I := I) a look) (substFvarsBy (I := I) b look) := by
  rw [substFvarsBy]

end substFvarsByEqs

section substFvarEqs
variable {T : LExprParams} {GenericTy : Type} {L I : Type} [LocShape ⟨T, GenericTy⟩ L I]
  [LawfulLocShape ⟨T, GenericTy⟩ L I] [DecidableEq I]

@[simp] theorem substFvar_const (m : T.Metadata) (c : LConst) (fr : Identifier I)
    (to : LExpr ⟨T, GenericTy⟩ L) :
    substFvar (I := I) (.const m c : LExpr ⟨T, GenericTy⟩ L) fr to = .const m c := by
  rw [substFvar]

@[simp] theorem substFvar_op (m : T.Metadata) (o : Identifier T.IDMeta) (ty : Option GenericTy)
    (fr : Identifier I) (to : LExpr ⟨T, GenericTy⟩ L) :
    substFvar (I := I) (.op m o ty : LExpr ⟨T, GenericTy⟩ L) fr to = .op m o ty := by
  rw [substFvar]

@[simp] theorem substFvar_bvar (m : T.Metadata) (i : Nat) (fr : Identifier I)
    (to : LExpr ⟨T, GenericTy⟩ L) :
    substFvar (I := I) (.bvar m i : LExpr ⟨T, GenericTy⟩ L) fr to = .bvar m i := by
  rw [substFvar]

@[simp] theorem substFvar_abs (m : T.Metadata) (n : String) (ty : Option GenericTy)
    (e : LExpr ⟨T, GenericTy⟩ L) (fr : Identifier I) (to : LExpr ⟨T, GenericTy⟩ L) :
    substFvar (I := I) (.abs m n ty e : LExpr ⟨T, GenericTy⟩ L) fr to =
      .abs m n ty (substFvar (I := I) e fr to) := by
  rw [substFvar]

@[simp] theorem substFvar_quant (m : T.Metadata) (k : QuantifierKind) (n : String)
    (ty : Option GenericTy) (tr e : LExpr ⟨T, GenericTy⟩ L) (fr : Identifier I)
    (to : LExpr ⟨T, GenericTy⟩ L) :
    substFvar (I := I) (.quant m k n ty tr e : LExpr ⟨T, GenericTy⟩ L) fr to =
      .quant m k n ty (substFvar (I := I) tr fr to) (substFvar (I := I) e fr to) := by
  rw [substFvar]

@[simp] theorem substFvar_app (m : T.Metadata) (a b : LExpr ⟨T, GenericTy⟩ L) (fr : Identifier I)
    (to : LExpr ⟨T, GenericTy⟩ L) :
    substFvar (I := I) (.app m a b : LExpr ⟨T, GenericTy⟩ L) fr to =
      .app m (substFvar (I := I) a fr to) (substFvar (I := I) b fr to) := by
  rw [substFvar]

@[simp] theorem substFvar_ite (m : T.Metadata) (c t e : LExpr ⟨T, GenericTy⟩ L) (fr : Identifier I)
    (to : LExpr ⟨T, GenericTy⟩ L) :
    substFvar (I := I) (.ite m c t e : LExpr ⟨T, GenericTy⟩ L) fr to =
      .ite m (substFvar (I := I) c fr to) (substFvar (I := I) t fr to)
        (substFvar (I := I) e fr to) := by
  rw [substFvar]

@[simp] theorem substFvar_eq (m : T.Metadata) (a b : LExpr ⟨T, GenericTy⟩ L) (fr : Identifier I)
    (to : LExpr ⟨T, GenericTy⟩ L) :
    substFvar (I := I) (.eq m a b : LExpr ⟨T, GenericTy⟩ L) fr to =
      .eq m (substFvar (I := I) a fr to) (substFvar (I := I) b fr to) := by
  rw [substFvar]

theorem substFvar_read (m : T.Metadata) (l : L) (ty : Option GenericTy) (fr : Identifier I)
    (to : LExpr ⟨T, GenericTy⟩ L) :
    substFvar (I := I) (.read m l ty : LExpr ⟨T, GenericTy⟩ L) fr to =
      match LocShape.toVar? (T := ⟨T, GenericTy⟩) l with
      | some name => if name == fr then replaceMetadata1 m to else .read m l ty
      | none => .read m (LocShape.mapChildren (T := ⟨T, GenericTy⟩) (I := I) l
          (fun c _ => substFvar (I := I) c fr to)) ty := by
  rw [substFvar]
  rfl

end substFvarEqs

section substFvarIdentifierEq
variable {T : LExprParams} {GenericTy : Type} {I : Type}
  [DecidableEq I]

@[simp] theorem substFvar_read_identifier (m : T.Metadata) (x : Identifier I)
    (ty : Option GenericTy) (fr : Identifier I)
    (to : LExpr ⟨T, GenericTy⟩ (Identifier I)) :
    substFvar (I := I) (.read m x ty : LExpr ⟨T, GenericTy⟩ (Identifier I)) fr to =
      if x == fr then replaceMetadata1 m to else .read m x ty := by
  rw [substFvar_read]
  simp

end substFvarIdentifierEq

section substFvarsLiftingGoEqs
variable {T : LExprParams} {GenericTy : Type} {L I : Type} [LocShape ⟨T, GenericTy⟩ L I]
  [LawfulLocShape ⟨T, GenericTy⟩ L I] [DecidableEq I]

@[simp] theorem substFvarsLifting_go_const (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ L))
    (m : T.Metadata) (c : LConst) (d : Nat) :
    substFvarsLifting.go (I := I) sm (.const m c : LExpr ⟨T, GenericTy⟩ L) d = .const m c := by
  rw [substFvarsLifting.go]

@[simp] theorem substFvarsLifting_go_op (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ L))
    (m : T.Metadata) (o : Identifier T.IDMeta) (ty : Option GenericTy) (d : Nat) :
    substFvarsLifting.go (I := I) sm (.op m o ty : LExpr ⟨T, GenericTy⟩ L) d = .op m o ty := by
  rw [substFvarsLifting.go]

@[simp] theorem substFvarsLifting_go_bvar (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ L))
    (m : T.Metadata) (i : Nat) (d : Nat) :
    substFvarsLifting.go (I := I) sm (.bvar m i : LExpr ⟨T, GenericTy⟩ L) d = .bvar m i := by
  rw [substFvarsLifting.go]

@[simp] theorem substFvarsLifting_go_abs (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ L))
    (m : T.Metadata) (n : String) (ty : Option GenericTy) (e : LExpr ⟨T, GenericTy⟩ L) (d : Nat) :
    substFvarsLifting.go (I := I) sm (.abs m n ty e : LExpr ⟨T, GenericTy⟩ L) d =
      .abs m n ty (substFvarsLifting.go (I := I) sm e (d + 1)) := by
  rw [substFvarsLifting.go]

@[simp] theorem substFvarsLifting_go_quant (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ L))
    (m : T.Metadata) (k : QuantifierKind) (n : String) (ty : Option GenericTy)
    (tr e : LExpr ⟨T, GenericTy⟩ L) (d : Nat) :
    substFvarsLifting.go (I := I) sm (.quant m k n ty tr e : LExpr ⟨T, GenericTy⟩ L) d =
      .quant m k n ty (substFvarsLifting.go (I := I) sm tr (d + 1))
        (substFvarsLifting.go (I := I) sm e (d + 1)) := by
  rw [substFvarsLifting.go]

@[simp] theorem substFvarsLifting_go_app (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ L))
    (m : T.Metadata) (a b : LExpr ⟨T, GenericTy⟩ L) (d : Nat) :
    substFvarsLifting.go (I := I) sm (.app m a b : LExpr ⟨T, GenericTy⟩ L) d =
      .app m (substFvarsLifting.go (I := I) sm a d) (substFvarsLifting.go (I := I) sm b d) := by
  rw [substFvarsLifting.go]

@[simp] theorem substFvarsLifting_go_ite (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ L))
    (m : T.Metadata) (c t e : LExpr ⟨T, GenericTy⟩ L) (d : Nat) :
    substFvarsLifting.go (I := I) sm (.ite m c t e : LExpr ⟨T, GenericTy⟩ L) d =
      .ite m (substFvarsLifting.go (I := I) sm c d) (substFvarsLifting.go (I := I) sm t d)
        (substFvarsLifting.go (I := I) sm e d) := by
  rw [substFvarsLifting.go]

@[simp] theorem substFvarsLifting_go_eq (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ L))
    (m : T.Metadata) (a b : LExpr ⟨T, GenericTy⟩ L) (d : Nat) :
    substFvarsLifting.go (I := I) sm (.eq m a b : LExpr ⟨T, GenericTy⟩ L) d =
      .eq m (substFvarsLifting.go (I := I) sm a d) (substFvarsLifting.go (I := I) sm b d) := by
  rw [substFvarsLifting.go]

theorem substFvarsLifting_go_read (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ L))
    (m : T.Metadata) (l : L) (ty : Option GenericTy) (d : Nat) :
    substFvarsLifting.go (I := I) sm (.read m l ty : LExpr ⟨T, GenericTy⟩ L) d =
      match LocShape.toVar? (T := ⟨T, GenericTy⟩) l with
      | some name => match sm.find? name with
        | some to => replaceMetadata1 m (liftBVars (I := I) d to)
        | none => .read m l ty
      | none => .read m (LocShape.mapChildren (T := ⟨T, GenericTy⟩) (I := I) l
          (fun c _ => substFvarsLifting.go (I := I) sm c d)) ty := by
  rw [substFvarsLifting.go]
  rfl

end substFvarsLiftingGoEqs

section substFvarsLiftingGoIdentifierEq
variable {T : LExprParams} {GenericTy : Type} {I : Type} [DecidableEq I]

@[simp] theorem substFvarsLifting_go_read_identifier
    (sm : Map (Identifier I) (LExpr ⟨T, GenericTy⟩ (Identifier I)))
    (m : T.Metadata) (x : Identifier I) (ty : Option GenericTy) (d : Nat) :
    substFvarsLifting.go (I := I) sm (.read m x ty : LExpr ⟨T, GenericTy⟩ (Identifier I)) d =
      match sm.find? x with
      | some to => replaceMetadata1 m (liftBVars (I := I) d to)
      | none => .read m x ty := by
  rw [substFvarsLifting_go_read]
  simp only [LocShape.toVar?_identifier]
  cases h : sm.find? x <;> simp

end substFvarsLiftingGoIdentifierEq

section identifierReadEqs
variable {T : LExprParams} {GenericTy : Type} {I : Type}

@[simp] theorem substFvarsBy_read_identifier (m : T.Metadata) (x : Identifier I) (ty : Option GenericTy)
    (look : Identifier I → Option (LExpr ⟨T, GenericTy⟩ (Identifier I))) :
    substFvarsBy (I := I) (.read m x ty : LExpr ⟨T, GenericTy⟩ (Identifier I)) look =
      match look x with | some to => replaceMetadata1 m to | none => .read m x ty := by
  rw [substFvarsBy_read]
  cases h : look x <;> simp [h]

@[simp] theorem freeVars_read_identifier (m : T.Metadata) (x : Identifier I) (ty : Option GenericTy) :
    freeVars (I := I) (.read m x ty : LExpr ⟨T, GenericTy⟩ (Identifier I)) = [(x, ty)] := by
  rw [freeVars_read]
  simp

@[simp] theorem annotateFvars_read_identifier (ann : Identifier I → Option LMonoTy)
    (m : T.mono.base.Metadata) (x : Identifier I) (ty : Option LMonoTy) :
    annotateFvars (T := T) (I := I) ann (.read m x ty : LExpr T.mono (Identifier I)) =
      .read m x (match ann x with | some t => some t | none => ty) := by
  rw [annotateFvars_read]
  simp

@[simp] theorem mapFvarNames_read_identifier (g : Identifier I → Identifier I)
    (m : T.mono.base.Metadata) (x : Identifier I) (ty : Option LMonoTy) :
    mapFvarNames (T := T) (I := I) g (.read m x ty : LExpr T.mono (Identifier I)) =
      .read m (g x) ty := by
  rw [mapFvarNames_read]
  simp

end identifierReadEqs

section opAnnotsEqs
variable {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]

@[simp] theorem opAnnots_const (m : T.base.Metadata) (c : LConst) :
    opAnnots (I := I) (.const m c : LExpr T L) = [] := by rw [opAnnots]

@[simp] theorem opAnnots_bvar (m : T.base.Metadata) (i : Nat) :
    opAnnots (I := I) (.bvar m i : LExpr T L) = [] := by rw [opAnnots]

@[simp] theorem opAnnots_op (m : T.base.Metadata) (o : Identifier T.base.IDMeta) (ty : Option T.TypeType) :
    opAnnots (I := I) (.op m o ty : LExpr T L) = ty.toList.map (o, ·) := by rw [opAnnots]

@[simp] theorem opAnnots_read (m : T.base.Metadata) (l : L) (ty : Option T.TypeType) :
    opAnnots (I := I) (.read m l ty : LExpr T L) =
      (LocShape.children (T := T) (I := I) l).flatMap (fun c => opAnnots (I := I) c) := by
  rw [opAnnots, List.flatMap_attach_val']

@[simp] theorem opAnnots_abs (m : T.base.Metadata) (n : String) (ty : Option T.TypeType) (e : LExpr T L) :
    opAnnots (I := I) (.abs m n ty e : LExpr T L) = opAnnots (I := I) e := by rw [opAnnots]

@[simp] theorem opAnnots_quant (m : T.base.Metadata) (qk : QuantifierKind) (n : String) (ty : Option T.TypeType)
    (tr e : LExpr T L) :
    opAnnots (I := I) (.quant m qk n ty tr e : LExpr T L) = opAnnots (I := I) tr ++ opAnnots (I := I) e := by
  rw [opAnnots]

@[simp] theorem opAnnots_app (m : T.base.Metadata) (a b : LExpr T L) :
    opAnnots (I := I) (.app m a b : LExpr T L) = opAnnots (I := I) a ++ opAnnots (I := I) b := by
  rw [opAnnots]

@[simp] theorem opAnnots_ite (m : T.base.Metadata) (c t e : LExpr T L) :
    opAnnots (I := I) (.ite m c t e : LExpr T L) =
      opAnnots (I := I) c ++ opAnnots (I := I) t ++ opAnnots (I := I) e := by
  rw [opAnnots]

@[simp] theorem opAnnots_eq (m : T.base.Metadata) (a b : LExpr T L) :
    opAnnots (I := I) (.eq m a b : LExpr T L) = opAnnots (I := I) a ++ opAnnots (I := I) b := by
  rw [opAnnots]

end opAnnotsEqs

theorem _root_.List.all_attach_val' {α : Type} (l : List α) (f : α → Bool) :
    (l.attach.all fun p => f p.1) = l.all f := by
  calc (l.attach.all fun p => f p.1) = (l.attach.map Subtype.val).all f := by rw [List.all_map]; rfl
    _ = l.all f := by rw [List.attach_map_subtype_val]

section allUserProvidedTypesEqs
variable {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]

@[simp] theorem allUserProvidedTypes_const (m : T.base.Metadata) (c : LConst) (p : T.TypeType → Bool) :
    allUserProvidedTypes (I := I) (.const m c : LExpr T L) p = true := by rw [allUserProvidedTypes]

@[simp] theorem allUserProvidedTypes_bvar (m : T.base.Metadata) (i : Nat) (p : T.TypeType → Bool) :
    allUserProvidedTypes (I := I) (.bvar m i : LExpr T L) p = true := by rw [allUserProvidedTypes]

@[simp] theorem allUserProvidedTypes_op (m : T.base.Metadata) (o : Identifier T.base.IDMeta)
    (uty : Option T.TypeType) (p : T.TypeType → Bool) :
    allUserProvidedTypes (I := I) (.op m o uty : LExpr T L) p = uty.all p := by
  rw [allUserProvidedTypes]

@[simp] theorem allUserProvidedTypes_read (m : T.base.Metadata) (l : L) (uty : Option T.TypeType)
    (p : T.TypeType → Bool) :
    allUserProvidedTypes (I := I) (.read m l uty : LExpr T L) p =
      (uty.all p && (LocShape.children (T := T) (I := I) l).all
        (fun c => allUserProvidedTypes (I := I) c p)) := by
  rw [allUserProvidedTypes]
  exact congrArg _ (List.all_attach_val' _ (fun c => allUserProvidedTypes (I := I) c p))

@[simp] theorem allUserProvidedTypes_app (m : T.base.Metadata) (a b : LExpr T L) (p : T.TypeType → Bool) :
    allUserProvidedTypes (I := I) (.app m a b : LExpr T L) p =
      (allUserProvidedTypes (I := I) a p && allUserProvidedTypes (I := I) b p) := by
  rw [allUserProvidedTypes]

@[simp] theorem allUserProvidedTypes_abs (m : T.base.Metadata) (n : String) (uty : Option T.TypeType)
    (e : LExpr T L) (p : T.TypeType → Bool) :
    allUserProvidedTypes (I := I) (.abs m n uty e : LExpr T L) p =
      (uty.all p && allUserProvidedTypes (I := I) e p) := by
  rw [allUserProvidedTypes]

@[simp] theorem allUserProvidedTypes_quant (m : T.base.Metadata) (qk : QuantifierKind) (n : String)
    (uty : Option T.TypeType) (tr e : LExpr T L) (p : T.TypeType → Bool) :
    allUserProvidedTypes (I := I) (.quant m qk n uty tr e : LExpr T L) p =
      (uty.all p && allUserProvidedTypes (I := I) tr p && allUserProvidedTypes (I := I) e p) := by
  rw [allUserProvidedTypes]

@[simp] theorem allUserProvidedTypes_ite (m : T.base.Metadata) (c t e : LExpr T L) (p : T.TypeType → Bool) :
    allUserProvidedTypes (I := I) (.ite m c t e : LExpr T L) p =
      (allUserProvidedTypes (I := I) c p && allUserProvidedTypes (I := I) t p &&
        allUserProvidedTypes (I := I) e p) := by
  rw [allUserProvidedTypes]

@[simp] theorem allUserProvidedTypes_eq (m : T.base.Metadata) (a b : LExpr T L) (p : T.TypeType → Bool) :
    allUserProvidedTypes (I := I) (.eq m a b : LExpr T L) p =
      (allUserProvidedTypes (I := I) a p && allUserProvidedTypes (I := I) b p) := by
  rw [allUserProvidedTypes]

@[simp] theorem allUserProvidedTypes_read_identifier {T : LExprParamsT} {I : Type}
    (m : T.base.Metadata) (x : Identifier I) (uty : Option T.TypeType) (p : T.TypeType → Bool) :
    allUserProvidedTypes (I := I) (.read m x uty : LExpr T (Identifier I)) p = uty.all p := by
  rw [allUserProvidedTypes_read]
  simp

end allUserProvidedTypesEqs

end groupTwoEquationsB

end LExpr

/-- Every free variable of `e` satisfies `S`. -/
@[expose] def LExpr.NamesIn {T : LExprParams} (S : T.Identifier → Prop) (e : LExprM T) :
    Prop :=
  ∀ x ty, (x, ty) ∈ LExpr.freeVars e → S x

/-- Every operator of `e` satisfies `S`. -/
@[expose] def LExpr.OpsIn {T : LExprParams} (S : T.Identifier → Prop) (e : LExprM T) :
    Prop :=
  ∀ o ∈ LExpr.getOps e, S o

/-- Every free variable of `e` has a type annotation. -/
@[expose] def exprAnn {T : LExprParams} (e : LExprM T) : Bool :=
  (LExpr.freeVars e).all (·.2.isSome)

/-- Apply a function to every user-provided type annotation in an expression. -/
def mapExprTys {T : LExprParams} (f : LMonoTy → LMonoTy)
    (e : LExprM T) : LExprM T :=
  LExpr.replaceUserProvidedType e f

/-- The type annotations on operators, free variables and binders in `e`. -/
def exprAnnotTys {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I]
    (e : LExpr T.mono L) : List LMonoTy :=
  match e with
  | .const _ _ | .bvar _ _ => []
  | .op _ _ uty => uty.toList
  | .read m l uty => uty.toList ++ (LocShape.children (T := T.mono) (I := I) l).attach.flatMap
      (fun q => have := LExpr.rank_lt_read m l uty q; exprAnnotTys (I := I) q.1)
  | .app _ e1 e2 | .eq _ e1 e2 => exprAnnotTys (I := I) e1 ++ exprAnnotTys (I := I) e2
  | .abs _ _ uty body => uty.toList ++ exprAnnotTys (I := I) body
  | .quant _ _ _ argTy tr body => argTy.toList ++ exprAnnotTys (I := I) tr ++ exprAnnotTys (I := I) body
  | .ite _ c t f => exprAnnotTys (I := I) c ++ exprAnnotTys (I := I) t ++ exprAnnotTys (I := I) f
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

/-- Free type variables of every user-provided type annotation in `e`. -/
def annotTyVars {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I]
    (e : LExpr T.mono L) : List String :=
  (exprAnnotTys (I := I) e).flatMap LMonoTy.freeVars

section exprAnnotTysEqs
variable {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I]

@[simp] theorem exprAnnotTys_const (m : T.mono.base.Metadata) (c : LConst) :
    exprAnnotTys (I := I) (.const m c : LExpr T.mono L) = [] := by rw [exprAnnotTys]

@[simp] theorem exprAnnotTys_bvar (m : T.mono.base.Metadata) (i : Nat) :
    exprAnnotTys (I := I) (.bvar m i : LExpr T.mono L) = [] := by rw [exprAnnotTys]

@[simp] theorem exprAnnotTys_op (m : T.mono.base.Metadata) (o : Identifier T.mono.base.IDMeta)
    (uty : Option LMonoTy) :
    exprAnnotTys (I := I) (.op m o uty : LExpr T.mono L) = uty.toList := by rw [exprAnnotTys]

@[simp] theorem exprAnnotTys_read (m : T.mono.base.Metadata) (l : L) (uty : Option LMonoTy) :
    exprAnnotTys (I := I) (.read m l uty : LExpr T.mono L) =
      uty.toList ++ (LocShape.children (T := T.mono) (I := I) l).flatMap
        (fun c => exprAnnotTys (I := I) c) := by
  rw [exprAnnotTys, List.flatMap_attach_val']

@[simp] theorem exprAnnotTys_app (m : T.mono.base.Metadata) (a b : LExpr T.mono L) :
    exprAnnotTys (I := I) (.app m a b : LExpr T.mono L) =
      exprAnnotTys (I := I) a ++ exprAnnotTys (I := I) b := by rw [exprAnnotTys]

@[simp] theorem exprAnnotTys_eq (m : T.mono.base.Metadata) (a b : LExpr T.mono L) :
    exprAnnotTys (I := I) (.eq m a b : LExpr T.mono L) =
      exprAnnotTys (I := I) a ++ exprAnnotTys (I := I) b := by rw [exprAnnotTys]

@[simp] theorem exprAnnotTys_abs (m : T.mono.base.Metadata) (n : String) (uty : Option LMonoTy)
    (e : LExpr T.mono L) :
    exprAnnotTys (I := I) (.abs m n uty e : LExpr T.mono L) =
      uty.toList ++ exprAnnotTys (I := I) e := by rw [exprAnnotTys]

@[simp] theorem exprAnnotTys_quant (m : T.mono.base.Metadata) (k : QuantifierKind) (n : String)
    (uty : Option LMonoTy) (tr e : LExpr T.mono L) :
    exprAnnotTys (I := I) (.quant m k n uty tr e : LExpr T.mono L) =
      uty.toList ++ exprAnnotTys (I := I) tr ++ exprAnnotTys (I := I) e := by rw [exprAnnotTys]

@[simp] theorem exprAnnotTys_ite (m : T.mono.base.Metadata) (c t e : LExpr T.mono L) :
    exprAnnotTys (I := I) (.ite m c t e : LExpr T.mono L) =
      exprAnnotTys (I := I) c ++ exprAnnotTys (I := I) t ++ exprAnnotTys (I := I) e := by
  rw [exprAnnotTys]

@[simp] theorem exprAnnotTys_read_identifier (m : T.mono.base.Metadata) (x : Identifier I)
    (uty : Option LMonoTy) :
    exprAnnotTys (T := T) (I := I) (.read m x uty : LExpr T.mono (Identifier I)) = uty.toList := by
  rw [exprAnnotTys_read]
  simp

end exprAnnotTysEqs

/-- Does every user-provided type annotation in `e` satisfy `p`? -/
abbrev allExprTys {T : LExprParams} (p : LMonoTy → Bool) (e : LExprM T) : Bool :=
  e.allUserProvidedTypes p

/-- Does every user-provided type annotation in each of `es` satisfy `p`? -/
abbrev allExprsTys {T : LExprParams} (p : LMonoTy → Bool) (es : List (LExprM T)) :
    Bool :=
  es.all (allExprTys p)

end -- public section
end Lambda
