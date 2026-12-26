/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Semantics.Monadic.Layered.Tactic
public import Strata.Languages.Core.Monadic.LeanVCGen.CompWP
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalCongr
public meta import Strata.DL.Semantics.Monadic.Layered.Tactic
public meta import Strata.Languages.Core.Monadic.LeanVCGen.CompWP
public meta import Strata.Languages.Core.CallGraph

/-! # The layered VC generator on the compositional semantics of Core

`lean_lwp_comp` proves a `lean-comp` certificate statement `CompCert p q a` with the layered
generator `lwp_vcgen` instead of `wp_vcgen`: the entry steps of `lean_wp_comp` (entry facts, the
factory generalized to `F`), then `sym_wp_M` from the start configuration and `lwp_vcgen` with the
state-forgetting rules. Each `if` of the program is merged, so the rest of the procedure is
generated once; a `match` on an outcome merged from a normal and an exiting branch is read by
the merge condition (the reach flag of the exit); the merged results are named, and so is the
store of every environment passed to a statement (`coreStores`). The leaves are the obligations
of the checks, under the path condition; the facts of each branch are implications from its
guard. Each obligation is stated with its checked condition as target (`obl_of`).

The closing steps keep the merge names of the stores (`hm : (if c then a else b) = m`): a store
merge is never copied into the branches of a later merge, and no leaf is split on the guards of
its merges. Each leaf is put in *passive form* (`lean_lwp_passive`): a lookup `m z` in a merged
store gets the equation `m z = if c then a z else b z` (`lwp_lookup_merge`), and every merge
`if c then w else w'` of integer or Boolean values whose branches have guarded facts
`c → w = ofInt V`, `¬c → w' = ofInt V'` (or `ofBool`) is named as a variable `x` with the
equation `lwp_hex : (if c then V else V') = x` (`lwp_merge_int`, `lwp_merge_bool`). A merge nested
in the branches of other merges is named under their guards, and a guard `w.down = b` on a reach
flag defined as `w = ⟨d⟩` under earlier guards is read as `d = b` (`lwpChain`). Store updates and
projections are unfolded also inside the evaluated expressions of the target (`lwpUnfoldStores`),
where `simp` does not rewrite them. A chain of `n` sequential merges thus becomes `n` equations,
one per merge. `lean_lwp_close` closes a leaf in passive form by `omega` on those equations stated
as guarded equations, after a case split on each Boolean they test (`lean_lwp_int`), and otherwise
by the closer ladder of `lean_vc_close`.

Key definitions: `lean_lwp_comp`, `lean_lwp_run`, `lean_lwp_close`, `lean_lwp_passive`,
`lean_lwp_int`, `lean_lwp_bools`, `coreStores`, `lean_lwp_subst`. Key theorems: `obl_of`,
`obl_of_bool`, `lwp_lookup_merge`, `lwp_merge_int`, `lwp_merge_bool`, `lwp_flag_to`, `lwp_flag_of`,
`lwp_cite_env`.
-/

namespace Core.Monadic.LeanVCGen

public section

open Lean Meta Elab Tactic Strata.Semantics.Monadic Strata.Semantics.Monadic.Layered

/-- An obligation with its check in the target: the path condition `A` and the running path
    `¬E` give the checked condition `p`. -/
theorem obl_of {A E p : Prop} (h : A → ¬E → p) : A ∧ ¬E ∧ ¬p → False :=
  fun ⟨a, e, np⟩ => np (h a e)

/-- An obligation with its check in the target, on a path that has not exited: the path
    condition `A` gives the checked condition `p`. -/
private theorem obl_of' {A p : Prop} (h : A → p) : A ∧ ¬p → False := fun ⟨a, np⟩ => np (h a)

/-- An assertion event that `keep` does not select is accepted: `chkKeep_unkept` at the event of an
    assertion command, which closes the leaves of the assertions other than the certified one. -/
private theorem lwp_unkept {F : Lambda.Factory CoreLParams}
    {keep : Imperative.EventArg Expression → Prop}
    {w : (Core.Logic.DenoteBasedInterp F).World} {l : String} {e : Expression.Expr}
    {md : Imperative.MetaData Expression} {f : Expression.Factory}
    {σ : Expression.Ident → Option Expression.Val} (hk : ¬ keep ⟨f, σ, l, e, md⟩) :
    Imperative.Monadic.chkKeep (Core.Logic.DenoteBasedInterp F) keep w
      (Ref.event .assert l e md f σ) = true :=
  chkKeep_unkept hk

/-- An obligation with its check read as the Boolean `b = false`, on a path that has not exited:
    the path condition `A` gives `b = true`, so `b = false` under `A` is contradictory. -/
theorem obl_of_bool {A : Prop} {b : Bool} (h : A → b = true) : A ∧ b = false → False :=
  fun ⟨a, hb⟩ => Bool.false_ne_true (hb ▸ h a)

/-- An obligation with its check read as the Boolean `b = false`: the path condition `A` and a
    path that has not exited (`¬E`) give `b = true`, so `b = false` under them is contradictory. -/
private theorem obl_of_bool' {A E : Prop} {b : Bool} (h : A → ¬E → b = true) :
    A ∧ ¬E ∧ b = false → False :=
  fun ⟨a, e, hb⟩ => Bool.false_ne_true (hb ▸ h a e)

open Classical in
/-- An evaluated equality is the comparison of the values of its sides, and has no value when a
    side has none, for a left side with ground annotations: `eval_eq_eq_of` without the premises
    that the sides evaluate, so that it rewrites an equality whose sides are lookups in a merged
    store before their values are known. -/
private theorem lwp_eval_eq (f : Expression.Factory) {σ : CoreStore} {m : ExpressionMetadata}
    {x y : Expression.Expr} (hx : x.AnnGround) :
    Lambda.LExpr.denoteEval f σ (.eq m x y) =
      (Lambda.LExpr.denoteEval f σ x).bind fun vx => (Lambda.LExpr.denoteEval f σ y).bind fun vy =>
        if vx.sort = vy.sort then some (Lambda.SemValue.ofBool f.model.tcInterp (decide (vx = vy)))
        else none := by
  cases he : Lambda.LExpr.denoteEval f σ (.eq m x y) with
  | some v =>
    obtain ⟨⟨_, h₁⟩, _, h₂⟩ := Lambda.LExpr.denoteEval_eq_parts hx he
    rw [← he, eval_eq_eq_of f (by simp [h₁]) (by simp [h₂])]
  | none =>
    cases h₁ : Lambda.LExpr.denoteEval f σ x <;> cases h₂ : Lambda.LExpr.denoteEval f σ y <;>
      try rfl
    have := eval_eq_eq_of f (σ := σ) (m := m) (x := x) (y := y) (by simp [h₁]) (by simp [h₂])
    rw [he, h₁, h₂] at this; exact this

/-- Substitutes the variables `σ` of the hypotheses `hs : e = σ` (the store names) and of the
    equations `b = c` between Booleans with `b` or `c` a local variable, leaving the merge names
    `hm : cite g a b = m` and the other equations, such as the factory's `hF`, in place. -/
elab "lean_lwp_subst" : tactic => do
  let [g₀] ← getGoals | return
  let mut g := g₀
  let mut progress := true
  while progress do
    progress := false
    let lctx := (← g.getDecl).lctx
    for d in lctx do
      if d.isImplementationDetail then continue
      let ty ← g.withContext (instantiateMVars d.type)
      let some (α, l, r) := ty.eq? | continue
      let isStore := d.userName == `hs && r.isFVar
      let isGuard := (α.isConstOf ``Bool) && (l.isFVar || r.isFVar)
      unless isStore || isGuard do continue
      if let some g' ← observing? (subst g d.fvarId) then
        g := g'
        progress := true
        break
  replaceMainGoal [g]

/-- The hypotheses of `g` from before the generator ran: those up to the factory's equation
    `hopsF`, which `lean_vc_entry` introduces before `lean_lwp_run`. -/
meta def lwpOld (g : MVarId) : MetaM (Array FVarId) := g.withContext do
  let mut out := #[]
  for d in ← getLCtx do
    out := out.push d.fvarId
    if d.userName.eraseMacroScopes == `hopsF then return out
  return #[]

/-- The stores to name in a program of the compositional semantics: the store of an environment
    literal `⟨σ, F⟩` passed to a statement or a statement list (SSA naming of the store at each
    statement boundary). -/
meta def coreStores (x : Expr) : MetaM (Array Expr) := do
  let some n := x.getAppFn.constName? | return #[]
  unless n == ``Imperative.Monadic.cstmt || n == ``Imperative.Monadic.cstmts do return #[]
  let mut out := #[]
  for a in x.getAppArgs do
    if a.isAppOfArity ``Imperative.Monadic.REnv.mk 4 then
      let σ := a.getArg! 2
      unless σ.isFVar do out := out.push σ
  return out

/-! ## The passive form of a merged leaf -/

/-- Merging the environment `⟨σ, e.factory⟩` with `e` gives the environment whose store is the
    merge of `σ` and `e.store` and whose factory is `e.factory`. -/
theorem lwp_cite_env {P : Imperative.PureExpr} {R : Imperative.Monadic.Runtime P} (c : Prop)
    (σ : Imperative.Monadic.RStore P R) (e : Imperative.Monadic.REnv P R) :
    cite c { store := σ, factory := e.factory } e =
      { store := cite c σ e.store, factory := e.factory } := by
  unfold cite; split <;> rfl

/-- A merge of two environments with one factory is the environment of the merged store. -/
private theorem lwp_cite_mk {P : Imperative.PureExpr} {R : Imperative.Monadic.Runtime P} (c : Prop)
    (σ τ : Imperative.Monadic.RStore P R) (f : R.Fac) :
    cite c ({ store := σ, factory := f } : Imperative.Monadic.REnv P R)
        { store := τ, factory := f } = { store := cite c σ τ, factory := f } := by
  unfold cite; split <;> rfl

/-- The factory of an `if` of environments is the `if` of their factories. -/
private theorem lwp_ite_factory {P : Imperative.PureExpr} {R : Imperative.Monadic.Runtime P}
    (c : Prop) [Decidable c] (a b : Imperative.Monadic.REnv P R) :
    (if c then a else b).factory = if c then a.factory else b.factory := by split <;> rfl

/-- The store of an `if` of environments is the `if` of their stores. -/
private theorem lwp_ite_store {P : Imperative.PureExpr} {R : Imperative.Monadic.Runtime P}
    (c : Prop) [Decidable c] (a b : Imperative.Monadic.REnv P R) :
    (if c then a else b).store = if c then a.store else b.store := by split <;> rfl

/-- An applied `if` of functions is the `if` of the applications. -/
private theorem lwp_ite_app {α : Sort _} {β : Sort _} (c : Prop) [Decidable c] (f g : α → β)
    (a : α) :
    (if c then f else g) a = if c then f a else g a := apply_ite (· a) c f g

/-- An `if` of two `some`s is `some` of the `if`. -/
private theorem lwp_ite_some {α : Type _} (c : Prop) [Decidable c] (a b : α) :
    (if c then some a else some b) = some (if c then a else b) := (apply_ite some c a b).symm

/-- An `if` of two integer values is the integer value of the `if`. -/
private theorem lwp_ite_ofInt (c : Prop) [Decidable c] (tci : Lambda.TyConstrInterp) (a b : Int) :
    (if c then Lambda.SemValue.ofInt tci a else Lambda.SemValue.ofInt tci b) =
      Lambda.SemValue.ofInt tci (if c then a else b) := by split <;> rfl

/-- An `if` of two Boolean values is the Boolean value of the `if`. -/
private theorem lwp_ite_ofBool (c : Prop) [Decidable c] (tci : Lambda.TyConstrInterp) (a b : Bool) :
    (if c then Lambda.SemValue.ofBool tci a else Lambda.SemValue.ofBool tci b) =
      Lambda.SemValue.ofBool tci (if c then a else b) := by split <;> rfl

/-- A guard repeated twice in a chain of implications collapses to one: `(p → p → q) ↔ (p → q)`. -/
private theorem lwp_imp_imp_self {p q : Prop} : (p → p → q) ↔ (p → q) :=
  ⟨fun h hp => h hp hp, fun h hp _ => h hp⟩

/-- A chain of guards that tests a Boolean as `true` and then as `false` holds vacuously: it is
    equivalent to `True`. -/
private theorem lwp_true_false_imp {b : Bool} {q : Prop} : (b = true → b = false → q) ↔ True := by
  cases b <;> simp

/-- A chain of guards that tests a Boolean as `false` and then as `true` holds vacuously: it is
    equivalent to `True`. -/
private theorem lwp_false_true_imp {b : Bool} {q : Prop} : (b = false → b = true → q) ↔ True := by
  cases b <;> simp

/-- A fact that holds under both values of a Boolean guard holds unconditionally:
    `((b = true → q) ∧ (b = false → q)) ↔ q`. -/
private theorem lwp_bool_both {b : Bool} {q : Prop} : ((b = true → q) ∧ (b = false → q)) ↔ q := by
  cases b <;> simp

/-- Every term `v` equals some variable `x`: the existential that names `v`. -/
private theorem lwp_name {α : Sort _} (v : α) : ∃ x, v = x := ⟨v, rfl⟩

/-- A merge of two values whose branches are integers, guarded by `c`, is the integer `x` named
    for the merge of the integers. -/
theorem lwp_merge_int {c : Prop} [Decidable c] {w w' : Lambda.SemValue}
    {tci : Lambda.TyConstrInterp} {V V' x : Int} (h₁ : c → w = Lambda.SemValue.ofInt tci V)
    (h₂ : ¬c → w' = Lambda.SemValue.ofInt tci V') (hx : (if c then V else V') = x) :
    (if c then w else w') = Lambda.SemValue.ofInt tci x := by
  by_cases hc : c <;> simp_all

/-- A merge of two values whose branches are Booleans, guarded by `c`, is the Boolean `x` named
    for the merge of the Booleans. -/
theorem lwp_merge_bool {c : Prop} [Decidable c] {w w' : Lambda.SemValue}
    {tci : Lambda.TyConstrInterp} {V V' x : Bool} (h₁ : c → w = Lambda.SemValue.ofBool tci V)
    (h₂ : ¬c → w' = Lambda.SemValue.ofBool tci V') (hx : (if c then V else V') = x) :
    (if c then w else w') = Lambda.SemValue.ofBool tci x := by
  by_cases hc : c <;> simp_all

/-- An equation on an `if` as the guarded equations of its branches,
    `(c → a = x) ∧ (¬c → b = x)`: the form `omega` reads. -/
private theorem lwp_ite_eq_iff {α : Sort _} (c : Prop) [Decidable c] (a b x : α) :
    ((if c then a else b) = x) ↔ ((c → a = x) ∧ (¬c → b = x)) := by
  by_cases h : c <;> simp [h]

open Meta in
/-- The guarded value fact `h : c₁ → … → cₙ → e = w` with `w` a variable and `e` not, stated as
    `c₁ → … → cₙ → w = e`. -/
meta def lwpFlipGuarded (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let mut t ← instantiateMVars d.type
    let mut gs := #[]
    while true do
      let .forallE _ dom body _ := t | break
      if body.hasLooseBVars then break
      gs := gs.push dom
      t := body
    if gs.isEmpty then continue
    let some (_, l, r) := t.eq? | continue
    unless r.isFVar && !l.isFVar do continue
    let rec go (i : Nat) (hs : Array Expr) : MetaM Expr := do
      if h : i < gs.size then
        withLocalDeclD `hg gs[i] fun hg => do mkLambdaFVars #[hg] (← go (i + 1) (hs.push hg))
      else mkEqSymm (mkAppN d.toExpr hs)
    termination_by gs.size - i
    let pr ← go 0 #[]
    let (_, g') ← (← g.assert d.userName (← inferType pr) pr).intro1
    g ← (try g'.clear d.fvarId catch _ => pure g')
  return g
open Meta in
/-- The guard `c` in the normal form of the guards: `simp` with the rules that read a Boolean test
    of a decided proposition as the proposition and push a negation into a comparison or a
    Boolean test; the normal form and the proof of `c = n`. -/
meta def lwpNorm (c : Expr) : MetaM (Expr × Option Expr) := do
  let mut t : SimpTheorems := {}
  for n in [``Int.not_lt, ``Int.not_le, ``Bool.not_eq_true, ``Bool.not_eq_false,
      ``Bool.not_eq_true', ``Bool.not_eq_false',
      ``decide_eq_false_iff_not, ``decide_eq_true_eq, ``Classical.not_not] do
    t ← t.addConst n
  let ctx ← Simp.mkContext {} #[t] (← getSimpCongrTheorems)
  let (r, _) ← simp c ctx
  return (r.expr, r.proof?)

/-- A reach flag read through its definition: `w.down = b` from `w = ⟨d⟩` and `d = b`. -/
theorem lwp_flag_to {w : ULift Bool} {d b : Bool} (hdef : w = ⟨d⟩) (h : d = b) : w.down = b := by
  subst hdef; exact h

/-- `lwp_flag_to` backwards: `d = b` from `w = ⟨d⟩` and `w.down = b`. -/
theorem lwp_flag_of {w : ULift Bool} {d b : Bool} (hdef : w = ⟨d⟩) (h : w.down = b) : d = b := by
  subst hdef; exact h

/-- A guard of a chain of guards `c₁ → … → cₙ → …` in normal form: the normal form, the proof of
    it from the hypotheses of the guards before it and of the guard (`toN`), and the proof of the
    guard from those hypotheses and of the normal form (`fromN`). -/
abbrev LwpGuard := Expr × (Array Expr → Expr → MetaM Expr) × (Array Expr → Expr → MetaM Expr)

/-- The guarded definitions `c₁ → … → cₙ → w = ⟨d⟩` of the reach flags `w : ULift Bool` of the
    context: the guards in normal form (`lwpNorm`), each with its guard and the proof of its
    normal form, `w`, `d`, and the proof of the definition. -/
meta def lwpFlagDefs : MetaM (Array (Array (Expr × Expr × Option Expr) × Expr × Expr × Expr)) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let mut t ← instantiateMVars d.type
    let mut gs := #[]
    while true do
      let .forallE _ dom body _ := t | break
      if body.hasLooseBVars then break
      unless ← isProp dom do break
      let (n, p) ← lwpNorm dom
      gs := gs.push (n, dom, p)
      t := body
    let some (_, w, v) := t.eq? | continue
    unless w.isFVar && v.isAppOfArity ``ULift.up 2 do continue
    out := out.push (gs, w, v.appArg!, d.toExpr)
  return out

/-- The guards `gs` of a chain in normal form (`LwpGuard`): a guard `w.down = b` on a reach flag
    whose definition `w = ⟨d⟩` (in `flags`) has guards among the guards before it, in normal form
    (`lwpNorm`), is read as `d = b`, then normalized by `lwpNorm`; any other guard is normalized
    by `lwpNorm`. -/
meta def lwpChain (flags : Array (Array (Expr × Expr × Option Expr) × Expr × Expr × Expr))
    (gs : Array Expr) : MetaM (Array LwpGuard) := do
  let mut out : Array LwpGuard := #[]
  for p in gs do
    let (n, pf?) ← lwpNorm p
    let basic : LwpGuard := (n,
      fun _ h => match pf? with | some pf => mkEqMP pf h | none => pure h,
      fun _ h => match pf? with | some pf => mkEqMPR pf h | none => pure h)
    let flag? : Option (Expr × Expr) := do
      let (_, l, b) ← n.eq?
      guard (l.isAppOfArity ``ULift.down 2 && l.appArg!.isFVar)
      return (l.appArg!, b)
    let some (w, b) := flag? | out := out.push basic; continue
    let prev := out
    let some (fgs, _, dv, fpf) := flags.find? fun (fgs, fw, _, _) =>
        fw == w && fgs.all fun (fn, _, _) => prev.any (·.1 == fn)
      | out := out.push basic; continue
    -- the definition `w = ⟨d⟩` from the hypotheses of the guards before `p`
    let hdef (hs : Array Expr) : MetaM Expr := do
      let mut args := #[]
      for (fn, _, fp?) in fgs do
        let some j := prev.findIdx? (·.1 == fn) | throwError "lwpChain"
        let hn ← prev[j]!.2.1 (hs.extract 0 j) hs[j]!
        args := args.push (← match fp? with | some fp => mkEqMPR fp hn | none => pure hn)
      return mkAppN fpf args
    let (dn, dpf?) ← lwpNorm (← mkEq dv b)
    out := out.push (dn,
      fun hs h => do
        let hd ← mkAppM ``lwp_flag_of #[← hdef hs, ← basic.2.1 hs h]
        match dpf? with | some pf => mkEqMP pf hd | none => pure hd,
      fun hs h => do
        let hd ← match dpf? with | some pf => mkEqMPR pf h | none => pure h
        basic.2.2 hs (← mkAppM ``lwp_flag_to #[← hdef hs, hd]))
  return out

open Meta in
/-- The guarded value facts `c₁ → … → cₙ → w = ofInt tci V` and `… → w = ofBool tci V` of the
    context, with `w` a variable or a merge (also stated `… → ofInt tci V = w`): the guards as a
    chain in normal form (`lwpChain`), `w`, and the proof of `… → w = ofInt tci V`. -/
meta def lwpGuardedValues (flags : Array (Array (Expr × Expr × Option Expr) × Expr × Expr × Expr)) :
    MetaM (Array (Array LwpGuard × Expr × Expr)) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let mut t ← instantiateMVars d.type
    let mut gs := #[]
    while true do
      let .forallE _ dom body _ := t | break
      if body.hasLooseBVars then break
      unless ← isProp dom do break
      gs := gs.push dom
      t := body
    if gs.isEmpty then continue
    let some (_, l, r) := t.eq? | continue
    let isVal (v : Expr) :=
      v.isAppOfArity ``Lambda.SemValue.ofInt 2 || v.isAppOfArity ``Lambda.SemValue.ofBool 2
    let isW (w : Expr) := w.isFVar || w.isAppOfArity ``ite 5
    let chain ← lwpChain flags gs
    if isW l && isVal r then out := out.push (chain, l, d.toExpr)
    else if isW r && isVal l then
      -- the fact `… → V = w`, stated as `… → w = V`
      let rec go (i : Nat) (hs : Array Expr) : MetaM Expr := do
        if h : i < gs.size then
          withLocalDeclD `h gs[i] fun hc => do mkLambdaFVars #[hc] (← go (i + 1) (hs.push hc))
        else mkEqSymm (mkAppN d.toExpr hs)
      termination_by gs.size - i
      out := out.push (chain, r, ← go 0 #[])
  return out

open Meta in
/-- A proof of `ctx₁ → … → ctxₙ → t = ofInt tci V` (or `ofBool`) and the value `V`, for the
    guards `ctx` and their chain in normal form `ctxN`: `t` is the value itself, or `t` has a
    guarded fact in `facts` each of whose guards has, in normal form, the normal form of a guard
    of `ctx`. -/
meta def lwpBranch (facts : Array (Array LwpGuard × Expr × Expr)) (ctx : Array Expr)
    (ctxN : Array LwpGuard) (t : Expr) : MetaM (Option (Expr × Expr)) := do
  let close (body : Array Expr → MetaM Expr) : MetaM Expr := do
    let rec go (i : Nat) (hs : Array Expr) : MetaM Expr := do
      if h : i < ctx.size then
        withLocalDeclD `h ctx[i] fun hc => do mkLambdaFVars #[hc] (← go (i + 1) (hs.push hc))
      else body hs
    termination_by ctx.size - i
    go 0 #[]
  if t.isAppOfArity ``Lambda.SemValue.ofInt 2 || t.isAppOfArity ``Lambda.SemValue.ofBool 2 then
    return some (← close fun _ => mkEqRefl t, t.appArg!)
  for (gs, w, h) in facts do
    unless w == t do continue
    let idx := gs.map fun (n : LwpGuard) => ctxN.findIdx? fun (m : LwpGuard) => m.1 == n.1
    unless idx.all (·.isSome) do continue
    let mut body ← instantiateMVars (← inferType h)
    for _ in gs do
      let .forallE _ _ b _ := body | break
      body := b
    let some (_, _, v) := body.eq? | continue
    let pf ← close fun hs => do
      let mut args := #[]
      for (j?, (_, _, fromN)) in idx.zip gs do
        let j := j?.get!
        -- the guard of the fact from the guard of the context, through their normal form
        let hn ← ctxN[j]!.2.1 (hs.extract 0 j) hs[j]!
        args := args.push (← fromN args hn)
      return mkAppN h args
    return some (pf, v.appArg!)
  return none

open Meta in
/-- The merges `if c then w else w'` of values in `e` with the guards of the branches around them
    (`ctx`): the then branch of a merge is under its guard, the else branch under its negation, and
    the conclusion of an implication `p → q` under `p`. A merge under a binder is found when it
    does not read the bound variable; a guard that reads a bound variable is not in `ctx`. -/
meta partial def lwpMergesIn (e : Expr) (ctx : Array Expr) (acc : Array (Expr × Array Expr)) :
    Array (Expr × Array Expr) :=
  if e.isAppOfArity ``ite 5 then
    let a := e.getArg! 3
    let acc := if !e.hasLooseBVars && (a.isFVar || a.isAppOfArity ``ite 5 ||
        a.isAppOfArity ``Lambda.SemValue.ofInt 2 || a.isAppOfArity ``Lambda.SemValue.ofBool 2) then
        acc.push (e, ctx) else acc
    let c := e.getArg! 1
    let under (p : Expr) := if c.hasLooseBVars then ctx else ctx.push p
    lwpMergesIn (e.getArg! 4) (under (mkNot c)) (lwpMergesIn a (under c) acc)
  else match e with
    | .app f x => lwpMergesIn x ctx (lwpMergesIn f ctx acc)
    | .mdata _ b => lwpMergesIn b ctx acc
    | .lam _ _ b _ => lwpMergesIn b ctx acc
    | .forallE _ d b _ =>
      lwpMergesIn b (if d.hasLooseBVars || b.hasLooseBVars then ctx else ctx.push d)
        (lwpMergesIn d ctx acc)
    | _ => acc

open Meta in
/-- Names every merge `if c then w else w'` of values in the goal whose two branches are values
    `ofInt tci V` or `ofBool tci V`, directly or by facts guarded by the guards of the branches
    around the merge (`ctx`) and `c` (then branch) or `¬c` (else branch): a variable `x` with
    `lwp_hex : (if c then V else V') = x` and the merge equation
    `lwp_hv : ctx₁ → … → ctxₙ → (if c then w else w') = ofInt tci x` (`lwp_merge_int`,
    `lwp_merge_bool`). The merges named, and the goal. -/
meta def lwpNameMerges (g : MVarId) (skip : Std.HashSet Expr := {}) :
    MetaM (Array Expr × MVarId) := g.withContext do
  let flags ← lwpFlagDefs
  let facts ← lwpGuardedValues flags
  let mut tys := #[← instantiateMVars (← g.getType)]
  let mut named : Std.HashSet Expr := {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if d.userName.eraseMacroScopes == `lwp_hv then
      let mut b := t
      while b.isForall && !b.bindingBody!.hasLooseBVars do b := b.bindingBody!
      if let some (_, l, _) := b.eq? then named := named.insert l
      continue
    tys := tys.push t
  -- each merge with the contexts of the places that read it
  let mut seen : Std.HashMap Expr (Array (Array Expr)) := {}
  for t in tys do
    for (e, ctx) in lwpMergesIn t #[] #[] do
      if named.contains e || skip.contains e then continue
      let cs := seen.getD e #[]
      unless cs.contains ctx do seen := seen.insert e (cs.push ctx)
  let mut g := g
  let mut out : Array Expr := #[]
  for (e, cs) in seen.toArray do
    let c := e.getArg! 1
    -- the first context, shortest first, under which both branches have values: the contexts
    -- of the places that read the merge and their prefixes
    let mut found := none
    let mut cands : Array (Array Expr) := #[]
    for ctx in cs do
      for k in [0:ctx.size + 1] do
        let p := ctx.extract 0 k
        unless cands.contains p do cands := cands.push p
    for ctx in cands.qsort (·.size < ·.size) do
      let c₁ := ctx.push c
      let c₂ := ctx.push (mkNot c)
      let some (h₁, V) ← lwpBranch facts c₁ (← lwpChain flags c₁) (e.getArg! 3) | continue
      let some (h₂, V') ← lwpBranch facts c₂ (← lwpChain flags c₂) (e.getArg! 4) | continue
      found := some (ctx, h₁, V, h₂, V')
      break
    let some (ctx, h₁, V, h₂, V') := found | continue
    let isInt := (← inferType V).isConstOf ``Int
    let k := if isInt then ``lwp_merge_int else ``lwp_merge_bool
    let vi := mkAppN (mkConst ``ite [.succ .zero]) #[← inferType V, c, e.getArg! 2, V, V']
    let some g' ← observing? <| g.withContext do
      let (fs, g1) ← (← g.assert `lwp_hex (← inferType (← mkAppM ``lwp_name #[vi]))
        (← mkAppM ``lwp_name #[vi])).intro1
      let rs ← g1.cases fs #[{ varNames := [`lwp_x, `lwp_hex] }]
      let some r := rs[0]? | throwError "lwpNameMerges: cases"
      let g2 := r.mvarId
      g2.withContext do
        let hx := r.fields[1]!
        let rec go (i : Nat) (hs : Array Expr) : MetaM Expr := do
          if h : i < ctx.size then
            withLocalDeclD `h ctx[i] fun hc => do mkLambdaFVars #[hc] (← go (i + 1) (hs.push hc))
          else
            -- stated with the merge `e` itself, so that later rounds find it named
            let pf ← mkAppOptM k #[some c, some (e.getArg! 2), none, none, none, none, none, none,
              some (mkAppN h₁ hs), some (mkAppN h₂ hs), some hx]
            let some (_, _, r) := (← instantiateMVars (← inferType pf)).eq?
              | throwError "lwpNameMerges: merge equation"
            mkExpectedTypeHint pf (← mkEq e r)
        termination_by ctx.size - i
        let pf ← go 0 #[]
        let (_, g3) ← (← g2.assert (← mkFreshUserName `lwp_hv) (← inferType pf) pf).intro1
        return g3
      | continue
    g := g'
    out := out.push e |>.push vi
  return (out, g)

/-- Whether `d` is a guarded merge equation `lwp_hv : c₁ → … → (if c then w else w') = ofInt tci x`:
    a fact for naming the merges around it, not a rewrite rule (its guards are not discharged). -/
meta def lwpGuardedHv (d : LocalDecl) : Bool :=
  d.userName.eraseMacroScopes == `lwp_hv && d.type.isForall

open Meta in
/-- The types of the hypotheses of `g` after `hopsF`. -/
meta def lwpHypTypes (g : MVarId) : MetaM (Std.HashSet Expr) := g.withContext do
  let mut out : Std.HashSet Expr := {}
  for h in ← hypsOutside (.ofArray (← lwpOld g)) g do
    out := out.insert (← instantiateMVars (← h.getType))
  return out

open Meta in
/-- Pushes the store lookups into the `if`s of merged stores (`lwp_ite_app`, with `RStore.update`,
    `RStore.project` unfolded and `ite_self`) and flattens guard nests (`imp_and`, a repeated
    guard, contradictory Boolean guards, a fact on both sides of a guard), in the target and in
    the hypotheses whose types are not in `clean`; `none` when the goal is closed. Kept apart from
    `lean_wp`, with which `lwp_ite_app` loops. -/
meta def lwpPushSimp (clean : Std.HashSet Expr) (g : MVarId) : MetaM (Option MVarId) :=
  g.withContext do
    let mut t : SimpTheorems := {}
    for n in [``lwp_ite_app, ``lwp_ite_factory, ``lwp_ite_store, ``ite_self, ``imp_and,
        ``lwp_imp_imp_self, ``lwp_true_false_imp, ``lwp_false_true_imp, ``lwp_bool_both] do
      t ← t.addConst n
    t ← t.addDeclToUnfold ``Imperative.Monadic.RStore.update
    t ← t.addDeclToUnfold ``Imperative.Monadic.RStore.project
    let ctx ← Simp.mkContext {} #[t] (← getSimpCongrTheorems)
    let mut fs := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      unless ← isProp d.type do continue
      if clean.contains (← instantiateMVars d.type) || lwpGuardedHv d then continue
      fs := fs.push d.fvarId
    try
      let (r, _) ← simpGoal g ctx #[← Simp.getSimprocs] (fvarIdsToSimp := fs)
      return r.map (·.2)
    catch ex =>
      if (← ex.toMessageData.toString).startsWith "`simp` made no progress" then return some g
      throw ex

/-- `vcSimpCtx` without the hypotheses as rewrite rules: the set `lean_wp`, and for every
    hypothesis `h : e = F` where some hypothesis `hF : CoreOpsResolve F` holds, the operator
    equations at `CoreOpsResolve e` and the check readings at `h`. -/
meta def lwpSimpCtxNoHyps : MetaM Simp.Context := do
  let some ext ← getSimpExtension? `lean_wp
    | throwError "lean_wp: the simp set lean_wp is not declared"
  let mut thms ← ext.getTheorems
  let lctx ← getLCtx
  let mut opsHyps : Array (Expr × Expr) := #[]
  for d in lctx do
    if ← isSimpHyp d then
      let t ← instantiateMVars d.type
      if t.isAppOfArity ``CoreOpsResolve 1 then opsHyps := opsHyps.push (t.appArg!, d.toExpr)
  for d in lctx do
    unless ← isSimpHyp d do continue
    let t ← instantiateMVars d.type
    let some (_, lhs, rhs) := t.eq? | continue
    let some (_, hopsF) := opsHyps.find? (·.1 == rhs) | continue
    let hops ← mkAppM ``Eq.mpr #[← mkAppM ``congrArg #[mkConst ``CoreOpsResolve, d.toExpr], hopsF]
    unless (← inferType hops).isAppOfArity ``CoreOpsResolve 1 && lhs.isApp do continue
    for n in opsLemmas do
      try thms ← thms.add (.other n) #[] (← mkAppM n #[hops]) catch _ => pure ()
    for n in factoryLemmas do
      try thms ← thms.add (.other n) #[] (← mkAppM n #[d.toExpr]) catch _ => pure ()
    try thms ← thms.add (.other ``eval_eq_eq_of) #[] (← mkAppM ``eval_eq_eq_of #[lhs.appArg!])
    catch _ => pure ()
  Simp.mkContext {} #[thms] (← getSimpCongrTheorems)

/-- The one-point rule under a conjunction, as an evaluation of an operator states its operand. -/
private theorem lwp_exists_eq_and {α : Sort _} {b : α} {p q : α → Prop} :
    (∃ a, (b = a ∧ p a) ∧ q a) ↔ p b ∧ q b :=
  ⟨fun ⟨_, ⟨h, hp⟩, hq⟩ => h ▸ ⟨hp, hq⟩, fun ⟨hp, hq⟩ => ⟨b, ⟨rfl, hp⟩, hq⟩⟩

open Meta in
/-- `vcSimpCtx` without the hypotheses and without the unfolding of `RStore.update` and
    `RStore.project`, with at most 10⁷ simp steps, and the `if` merges of `some`, of integer
    values and of Boolean values, a test `decide p = false` as `¬p`, and the one-point rule
    `lwp_exists_eq_and`. -/
meta def lwpPassiveCtx : MetaM Simp.Context := do
  let ctx ← lwpSimpCtxNoHyps
  let ctx ← ctx.setConfig { ctx.config with maxSteps := 10000000 }
  -- the stores are unfolded by `lwpPushSimp` only, where the lookups are pushed into the merges
  let ctx := ctx.setSimpTheorems (ctx.simpTheorems.eraseTheorem
    (.decl ``Imperative.Monadic.RStore.update) |>.eraseTheorem
    (.decl ``Imperative.Monadic.RStore.project))
  let mut t : SimpTheorems := {}
  for n in [``lwp_ite_some, ``lwp_ite_ofInt, ``lwp_ite_ofBool, ``ite_self,
      ``decide_eq_false_iff_not, ``lwp_exists_eq_and] do
    t ← t.addConst n
  return ctx.setSimpTheorems (ctx.simpTheorems.push t)

/-- `t` with the hypothesis `f` as a rewrite rule, right to left when it is an equation `a = b`
    with `a` closed and `b` not: a rule rewriting a closed term (`true = x`) loops. -/
meta def lwpAddRule (t : SimpTheorems) (f : FVarId) : MetaM SimpTheorems := do
  let inv := match (← instantiateMVars (← f.getType)).eq? with
    | some (_, a, b) => !a.hasFVar && b.hasFVar
    | none => false
  t.add (.fvar f) #[] (mkFVar f) (inv := inv)

open Meta in
/-- Simplifies the target and the hypotheses after `hopsF` whose types are not in `clean` with
    `lwpPassiveCtx` and the hypotheses as rewrite rules, each hypothesis without itself (a
    simplified hypothesis replaces its rule); the goal and the types of its hypotheses after
    `hopsF` (all simplified), or `none` when the goal is closed. -/
meta def lwpPassiveSimp (clean : Std.HashSet Expr) (g : MVarId) :
    MetaM (Option (MVarId × Std.HashSet Expr)) := do
  let noProgress (ex : Exception) : MetaM Bool := do
    return (← ex.toMessageData.toString).startsWith "`simp` made no progress"
  let old ← lwpOld g
  let hs ← hypsOutside (.ofArray old) g
  let ctx₀ ← g.withContext lwpPassiveCtx
  let mut rules ← g.withContext do
    let mut t : SimpTheorems := {}
    for d in ← getLCtx do
      if (← isSimpHyp d) && !(lwpGuardedHv d) then t ← lwpAddRule t d.fvarId
    return t
  let mut g := g
  for h in hs do
    let ok? ← g.withContext do
      unless (← g.getDecl).lctx.contains h do return some (some (g, rules))
      unless ← isProp (← h.getType) do return some (some (g, rules))
      if lwpGuardedHv (← h.getDecl) then return some (some (g, rules))
      if clean.contains (← instantiateMVars (← h.getType)) then return some (some (g, rules))
      let rs := rules.eraseCore (.fvar h)
      try
        let ctx := ctx₀.setSimpTheorems (ctx₀.simpTheorems.push rs)
        let (r, _) ← simpGoal g ctx #[← Simp.getSimprocs]
          (simplifyTarget := false) (fvarIdsToSimp := #[h])
        let some (fs, g') := r | return none
        let rs' ← g'.withContext do
          let mut t := rs
          for f in fs do t ← lwpAddRule t f
          return t
        return some (some (g', rs'))
      catch ex => if ← noProgress ex then return some (some (g, rules)) else throw ex
    match ok? with
    | none => return none
    | some none => return none
    | some (some (g', r')) => g := g'; rules := r'
  let some g' ← g.withContext do
      try
        let (r, _) ← simpGoal g (ctx₀.setSimpTheorems (ctx₀.simpTheorems.push rules))
          #[← Simp.getSimprocs]
        return r.map (·.2)
      catch ex => if ← noProgress ex then return some g else throw ex
    | return none
  return some (g', ← lwpHypTypes g')

open Meta in
/-- Simplifies each guarded definition `c₁ → … → cₙ → ∃ a, …` of a value with `lwpPassiveCtx`
    under its guards (`contextual`) and the other hypotheses as rewrite rules, so that the guarded
    facts of the values it reads, under the same guards, give it a value; `none` when the goal is
    closed. The hypotheses whose types are in `clean` are skipped unless they read a variable `w`
    of a guarded fact `c₁ → … → cₙ → w = v` whose type is not in `clean`; the hypotheses that read
    a merge `if c then w else w'` of values are skipped: they are simplified once a name gives the
    merge a value. -/
meta def lwpGuardedSimp (clean : Std.HashSet Expr) (g : MVarId) : MetaM (Option MVarId) := do
  let isDef (t : Expr) : Bool := Id.run do
    let mut t := t
    let mut n := 0
    while t.isForall && !t.bindingBody!.hasLooseBVars do t := t.bindingBody!; n := n + 1
    return n > 0 && t.isAppOfArity ``Exists 2
  let isMerge (e : Expr) : Bool :=
    e.isAppOfArity ``ite 5 && !e.hasLooseBVars && [e.getArg! 3, e.getArg! 4].any fun a =>
      a.isFVar || a.isAppOfArity ``Lambda.SemValue.ofInt 2 ||
        a.isAppOfArity ``Lambda.SemValue.ofBool 2
  let hs ← g.withContext do
    let lctx ← getLCtx
    -- the variables given a value by a guarded fact whose type is not in `clean`
    let fresh := lctx.foldl (init := (#[] : Array Expr)) fun acc d => Id.run do
      if d.isImplementationDetail || clean.contains d.type then return acc
      let mut t := d.type
      while t.isForall && !t.bindingBody!.hasLooseBVars do t := t.bindingBody!
      let some (_, w, _) := t.eq? | return acc
      return if w.isFVar then acc.push w else acc
    return lctx.foldl (init := #[]) fun acc d =>
      if !d.isImplementationDetail && isDef d.type && (d.type.find? isMerge).isNone &&
        (!clean.contains d.type || fresh.any fun w => (d.type.find? (· == w)).isSome) then
        acc.push d.fvarId
      else acc
  if hs.isEmpty then return some g
  let ctx₀ ← g.withContext do
    let ctx ← lwpPassiveCtx
    ctx.setConfig { ctx.config with contextual := true }
  let rules ← g.withContext do
    let mut t : SimpTheorems := {}
    for d in ← getLCtx do
      if (← isSimpHyp d) && !(lwpGuardedHv d) then t ← t.add (.fvar d.fvarId) #[] d.toExpr
    return t
  let mut g := g
  for h in hs do
    let r? ← g.withContext do
      unless (← g.getDecl).lctx.contains h do return some (some g)
      try
        let ctx := ctx₀.setSimpTheorems (ctx₀.simpTheorems.push (rules.eraseCore (.fvar h)))
        let (r, _) ← simpGoal g ctx #[← Simp.getSimprocs] (simplifyTarget := false)
          (fvarIdsToSimp := #[h])
        return some (r.map (·.2))
      catch _ => return some (some g)
    match r? with
    | some (some g') => g := g'
    | _ => return none
  return some g

open Meta in
/-- The target `decide p = true` as `p`, by `decide_eq_true` at the instance of the target (the
    instance is not always synthesizable); `g` itself otherwise. -/
meta def lwpUndecide (g : MVarId) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some (_, l, r) := t.eq? | return g
  unless l.isAppOfArity ``Decidable.decide 2 && r.isConstOf ``Bool.true do return g
  let p := l.getArg! 0
  let g' ← mkFreshExprSyntheticOpaqueMVar p (← g.getTag)
  g.assign (mkApp3 (mkConst ``decide_eq_true) p (l.getArg! 1) g')
  return g'.mvarId!

open Meta in
/-- Whether `d` is a merge name of a store: `hm : cite c a b = m` or
    `hm : (if c then a else b) = m` with `m` a variable of a function type (a store). -/
meta def lwpIsStoreMerge (d : LocalDecl) : MetaM Bool := do
  unless d.userName.eraseMacroScopes == `hm do return false
  let some (_, l, r) := (← instantiateMVars d.type).eq? | return false
  unless r.isFVar && (l.isAppOfArity ``ite 5 || l.isAppOfArity ``cite 4) do return false
  return (← whnfR (← inferType r)).isForall

/-- A lookup in a merged store is the merge of the lookups. -/
theorem lwp_lookup_merge {α : Sort _} {β : Sort _} {c : Prop} [Decidable c] {a b m : α → β}
    (h : (if c then a else b) = m) (z : α) : m z = if c then a z else b z := by
  rw [← h]; split <;> rfl

open Meta in
/-- For every merge name of a store `hm : (if c then a else b) = m` (`lwpIsStoreMerge`) and every
    lookup `m z` of the target and the hypotheses after `hopsF` that has no such equation yet, adds
    `lwp_hl : m z = if c then a z else b z` (`lwp_lookup_merge`), except the lookups in
    `looked`; the lookups given an equation, and the goal. -/
meta def lwpLookups (looked : Std.HashSet Expr) (g : MVarId) : MetaM (Array Expr × MVarId) :=
    g.withContext do
  let mut merges : Std.HashMap FVarId (Expr × Expr) := {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← lwpIsStoreMerge d then
      let some (_, l, r) := (← instantiateMVars d.type).eq? | continue
      if l.isAppOfArity ``ite 5 then merges := merges.insert r.fvarId! (d.toExpr, l)
  if merges.isEmpty then return (#[], g)
  let found ← IO.mkRef ({} : Std.HashSet Expr)
  let mut tys := #[← instantiateMVars (← g.getType)]
  for h in ← hypsOutside (.ofArray (← lwpOld g)) g do
    tys := tys.push (← instantiateMVars (← h.getType))
  for t in tys do
    t.forEach fun e => do
      if let .app (.fvar m) z := e then
        if merges.contains m && !z.hasLooseBVars then found.modify (·.insert e)
  let mut g := g
  let mut n : Array Expr := #[]
  for e in (← found.get).toArray do
    if looked.contains e then continue
    let .app (.fvar m) z := e | continue
    let some (hm, l) := merges[m]? | continue
    let some pf ← observing? (mkAppOptM ``lwp_lookup_merge
        #[none, none, some (l.getArg! 1), some (l.getArg! 2), none, none, none, some hm, some z])
      | continue
    let (_, g') ← (← g.assert `lwp_hl (← inferType pf) pf).intro1
    g := g'
    n := n.push e
  return (n, g)

open Meta in
/-- Splits the conjunctions and existentials among the hypotheses (`vcCases`), states every
    variable `w : ULift Bool` read in a nest of guards as `⟨a⟩` (cases), and substitutes the
    variables of the equations `x = e` and `e = x` other than the merge names `lwp_hex`, the merge
    names of stores (`lwpIsStoreMerge`), the factory equation and equations between factories;
    `none` when the goal is closed (at most one goal is expected: `vcCases` splits no
    disjunction). -/
meta def lwpCasesSubst (g : MVarId) : MetaM (Option MVarId) := do
  let [g] ← vcCases g | return none
  -- a lifted Boolean `w : ULift Bool` (a reach flag or a condition) as `⟨b⟩`
  let mut g := g
  let ups ← g.withContext do
    let mut cands := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if (← whnfR (← instantiateMVars d.type)).isAppOf ``ULift then cands := cands.push d.fvarId
    if cands.isEmpty then return #[]
    -- only a lifted Boolean read through a projection in a nest of guards (exit reach flags), with
    -- no definition `⟨a⟩ = w` to substitute
    let projected ← IO.mkRef (#[] : Array FVarId)
    let defined ← IO.mkRef (#[] : Array FVarId)
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if let some (_, a, b) := t.eq? then
        if b.isFVar && a.isAppOf ``ULift.up then defined.modify (·.push b.fvarId!)
        if a.isFVar && b.isAppOf ``ULift.up then defined.modify (·.push a.fvarId!)
      -- a nest: an implication under an implication
      let nested := (t.find? fun e => match e with
        | .forallE _ _ b _ => !b.hasLooseBVars && (b.find? fun x => x.isForall).isSome
        | _ => false).isSome
      unless nested do continue
      t.forEach fun e => do
        let w? := match e with
          | .proj _ _ (.fvar w) => some w
          | .app (.app (.app (.const ``ULift.down _) _) _) (.fvar w) => some w
          | _ => none
        if let some w := w? then projected.modify (·.push w)
    let p ← projected.get
    let df ← defined.get
    return cands.filter fun w => p.contains w && !df.contains w
  for u in ups do
    if (← g.getDecl).lctx.contains u then
      if let some rs ← observing? (g.cases u) then
        if let some r := rs[0]? then g := r.mvarId
  let g₀ := g
  g₀.withContext do
    let mut g := g₀
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if d.userName.eraseMacroScopes == `lwp_hex then continue
      if ← lwpIsStoreMerge d then continue
      let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
      let isVar (e : Expr) : MetaM Bool := do
        if !e.isFVar then return false
        return !(← whnfR (← inferType e)).isAppOf ``Lambda.FactoryG
      if (← isVar b) || (← isVar a) then
        try g ← g.withContext (subst g d.fvarId) catch _ => pure ()
    return some g

open Meta in
/-- The target and the hypothesis types of `g`, to detect a round that changes nothing (compared
    as sets: substitutions reorder the hypotheses). -/
meta def lwpGoalKey (g : MVarId) : MetaM (Array Expr) := g.withContext do
  let mut out := #[← instantiateMVars (← g.getType)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do out := out.push (← instantiateMVars d.type)
  return out

open Meta in
/-- Rewrites each merge `e` of a guarded merge equation `lwp_hv : c₁ → … → cₙ → e = v` among
    `named` in the hypotheses `d₁ → … → dₘ → t` that read it and whose guards include, in normal
    form (`lwpChain`), the guards `c₁, …, cₙ`: the hypothesis becomes `d₁ → … → dₘ → t[v/e]`. The
    rewritten hypotheses, and the goal. -/
meta def lwpGuardedRewrite (named : Array Expr) (g : MVarId) :
    MetaM (Array FVarId × MVarId) := g.withContext do
  let peel (t : Expr) : MetaM (Array Expr × Expr) := do
    let mut t := t
    let mut gs := #[]
    while true do
      let .forallE _ dom body _ := t | break
      if body.hasLooseBVars then break
      unless ← isProp dom do break
      gs := gs.push dom
      t := body
    return (gs, t)
  let flags ← lwpFlagDefs
  let mut hvs := #[]
  for d in ← getLCtx do
    unless lwpGuardedHv d do continue
    let (gs, b) ← peel (← instantiateMVars d.type)
    let some (_, e, v) := b.eq? | continue
    unless named.contains e do continue
    hvs := hvs.push (gs, ← lwpChain flags gs, e, v, d.toExpr)
  if hvs.isEmpty then return (#[], g)
  let mut g := g
  let mut out := #[]
  for (_, hvN, e, _, hv) in hvs do
    for d in (← g.getDecl).lctx do
      if d.isImplementationDetail || d.userName.eraseMacroScopes == `lwp_hv then continue
      let ty ← instantiateMVars d.type
      unless (ty.find? (· == e)).isSome && (← isProp ty) do continue
      let (gs, body) ← peel ty
      let gsN ← lwpChain flags gs
      let idx := hvN.map fun (n : LwpGuard) => gsN.findIdx? fun (m : LwpGuard) => m.1 == n.1
      unless idx.all (·.isSome) do continue
      let some g' ← observing? <| g.withContext do
        let abs ← kabstract body e
        unless abs.hasLooseBVars do failure
        let rec go (i : Nat) (hs : Array Expr) : MetaM Expr := do
          if h : i < gs.size then
            withLocalDeclD `h gs[i] fun hc => do mkLambdaFVars #[hc] (← go (i + 1) (hs.push hc))
          else
            let mut args := #[]
            for (j?, (_, _, fromN)) in idx.zip hvN do
              let j := j?.get!
              args := args.push (← fromN args (← gsN[j]!.2.1 (hs.extract 0 j) hs[j]!))
            let pv := mkAppN hv args
            let tyE ← inferType e
            let mot := Expr.lam `z tyE abs .default
            mkEqMP (← mkCongrArg mot pv) (mkAppN d.toExpr hs)
        termination_by gs.size - i
        let pr ← go 0 #[]
        let (h, g1) ← (← g.assert d.userName (← inferType pr) pr).intro1
        return (h, ← try g1.clear d.fvarId catch _ => pure g1)
        | continue
      out := out.push g'.1
      g := g'.2
  return (out, g)

open Meta in
/-- Propagates the merges `named` (the `if`s of the new `lwp_hv` equations) into the hypotheses
    that read them, with a small simp set: the `lwp_hv` and `lwp_hex` equations, the injectivity
    of integer and Boolean values, and the one-point rules of `∃`; `none` when the goal is
    closed. -/
meta def lwpPropagate (named : Array Expr) (g : MVarId) (extra : Array FVarId := #[]) :
    MetaM (Option MVarId) := g.withContext do
  let mut t : SimpTheorems := {}
  for n in [``ofInt_inj, ``ofBool_inj, ``ofInt_inj_ref, ``ofBool_inj_ref, ``exists_eq_left,
      ``exists_eq_left', ``exists_eq_right, ``exists_eq', ``and_true, ``true_and, ``and_self,
      ``implies_true, ``lwp_ite_ofInt, ``lwp_ite_ofBool] do
    t ← t.addConst n
  let mut fs := extra
  for d in ← getLCtx do
    if d.isImplementationDetail || lwpGuardedHv d || extra.contains d.fvarId then continue
    let n := d.userName.eraseMacroScopes
    if n == `lwp_hv || n == `lwp_hex then
      t ← t.add (.fvar d.fvarId) #[] d.toExpr
      continue
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    if named.any fun e => (ty.find? (· == e)).isSome then fs := fs.push d.fvarId
  if fs.isEmpty then return some g
  let ctx ← Simp.mkContext {} #[t] (← getSimpCongrTheorems)
  try
    let (r, _) ← simpGoal g ctx #[] (simplifyTarget := true) (fvarIdsToSimp := fs)
    return r.map (·.2)
  catch ex =>
    if (← ex.toMessageData.toString).startsWith "`simp` made no progress" then return some g
    throw ex

open Meta in
/-- Names the merges of guarded values (`lwpNameMerges`) and propagates each round of names
    (`lwpPropagate`) until no merge is left to name, at most `fuel` times: a chain of `n` merges
    is named in one pass over the hypotheses that read it, not in `n` rounds of the passive form.
    The merges named, and the goal (`none` when closed). -/
meta partial def lwpNameAll (fuel : Nat) (g : MVarId) (acc : Array Expr := #[])
    (seen : Std.HashSet Expr := {}) : MetaM (Option (Array Expr × MVarId)) := do
  let g ← lwpFlipGuarded g
  let (named, g) ← lwpNameMerges g seen
  if named.isEmpty || fuel == 0 then return some (acc, g)
  let (rw, g) ← lwpGuardedRewrite named g
  let some g ← lwpPropagate named g rw | return none
  let some g ← lwpCasesSubst g | return none
  lwpNameAll (fuel - 1) g (acc ++ named) (named.foldl (·.insert ·) seen)

open Meta in
/-- `e` with every primitive projection `x.i` of a structure written as the application of its
    projection function, so that the simp rules on the projection functions (`lwp_ite_factory`)
    apply. -/
meta def lwpUnprojExpr (e : Expr) : MetaM Expr := do
  if (e.find? fun x => x.isProj).isNone then return e
  let env ← getEnv
  Meta.transform e (post := fun x => do
    let .proj s i b := x | return .continue
    let some info := getStructureInfo? env s | return .continue
    let some fn := info.getProjFn? i | return .continue
    let some r ← observing? (mkAppM fn #[b]) | return .continue
    return .done r)

open Meta in
/-- `lwpUnprojExpr` on the target and the hypotheses of `g` after `hopsF`. -/
meta def lwpUnproj (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for h in ← hypsOutside (.ofArray (← lwpOld g)) g do
    let t ← instantiateMVars (← h.getType)
    let t' ← lwpUnprojExpr t
    if t' != t then g ← g.replaceLocalDeclDefEq h t'
  let t ← instantiateMVars (← g.getType)
  let t' ← lwpUnprojExpr t
  if t' != t then g ← g.replaceTargetDefEq t'
  return g

/-- `t` with its evaluated equalities whose left sides have ground annotations read as
    comparisons of the values of their sides (`lwp_eval_eq`), and a proof of `t = t'`; `none`
    when there is none. -/
meta def lwpEvalEqs (t : Expr) : MetaM (Option (Expr × Expr)) := do
  let mut st : SimpTheorems := {}
  for n in [``Lambda.LExpr.AnnGround, ``Lambda.LMonoTy.IsGround] do st ← st.addDeclToUnfold n
  let ctx ← Simp.mkContext { decide := true } #[st] (← getSimpCongrTheorems)
  let evals ← IO.mkRef (#[] : Array Expr)
  forEachExpr t fun e => do
    if e.isAppOfArity ``Lambda.LExpr.denoteEval 11 && (e.getArg! 10).isAppOfArity ``Lambda.LExpr.eq 5
        && !e.hasLooseBVars then evals.modify (·.push e)
  let mut cur := t
  let mut pf? : Option Expr := none
  for e in ← evals.get do
    let q := e.getArg! 10
    let hx ← mkFreshExprMVar (← mkAppM ``Lambda.LExpr.AnnGround #[q.getArg! 3])
    let some (t', p) ← observing? (do
        let (none, _) ← simpGoal hx.mvarId! ctx | failure
        let pe ← mkAppOptM ``lwp_eval_eq
          #[e.getArg! 8, e.getArg! 9, q.getArg! 2, q.getArg! 3, q.getArg! 4, hx]
        let abs ← kabstract cur e
        unless abs.hasLooseBVars do failure
        let some (_, _, rhs) := (← inferType pe).eq? | failure
        let mot := Expr.lam `z (← inferType e) abs .default
        return (abs.instantiate1 rhs, ← mkCongrArg mot pe)) | continue
    pf? ← match pf? with | some p₀ => some <$> mkEqTrans p₀ p | none => pure (some p)
    cur := t'
  return pf?.map (cur, ·)

/-- Unfolds `RStore.update` and `RStore.project` in the target and in the evaluations of the
    hypotheses after `hopsF`, also where the store is the argument of a dependent position (the
    store of `denoteEval`), which `simp` does not rewrite; reads the evaluated equalities of the
    target and of the hypotheses after `hopsF` as comparisons of the values of their sides
    (`lwpEvalEqs`). -/
meta def lwpUnfoldStores (g : MVarId) : MetaM MVarId := do
  let mut g := g
  for n in [``Imperative.Monadic.RStore.update, ``Imperative.Monadic.RStore.project] do
    try g ← unfoldTarget g n catch _ => pure ()
  if let some (t', p) ← g.withContext do lwpEvalEqs (← instantiateMVars (← g.getType)) then
    g ← g.withContext do g.replaceTargetEq t' p
  let hs ← g.withContext do hypsOutside (.ofArray (← lwpOld g)) g
  for h in hs do
    let some d := (← g.getDecl).lctx.find? h | continue
    if d.type.find? (·.isConstOf ``Lambda.LExpr.denoteEval) |>.isSome then
      for n in [``Imperative.Monadic.RStore.update, ``Imperative.Monadic.RStore.project] do
        try g ← unfoldLocalDecl g h n catch _ => pure ()
    let some d := (← g.getDecl).lctx.find? h | continue
    let some (t', p) ← g.withContext do lwpEvalEqs (← instantiateMVars d.type) | continue
    g ← g.withContext do return (← g.replaceLocalDecl h t' p).mvarId
  return g

open Meta in
/-- The passive form of a leaf of `lean_lwp_run`, in at most `fuel` rounds. A round unfolds the
    store updates and projections of the target (`lwpUnfoldStores`), splits and substitutes
    (`lwpCasesSubst`); pushes the store lookups into the `if`s of stores and flattens guard nests
    (`lwpPushSimp`, skipping the hypotheses in its normal form, `pushed`); simplifies the leaf
    with `lwpPassiveCtx` (`lwpPassiveSimp`), then the guarded definitions under their guards
    (`lwpGuardedSimp`), and pushes the lookups again; gives the new lookups in merged stores their
    equations (`lwpLookups`; `looked` holds the lookups that have one); then names the merges
    of guarded integer or Boolean values and propagates the names until none is left to name
    (`lwpNameAll`). A round simplifies only the target and the hypotheses that are new, changed,
    or read a merge named or a lookup given an equation in the previous round (`clean` holds the
    other types); the rounds stop when a round changes nothing. The merges of the leaf become
    equations `(if c then V else V') = x` over integers and Booleans. -/
meta partial def lwpPassive (fuel : Nat) (clean : Std.HashSet Expr) (g : MVarId)
    (looked : Std.HashSet Expr := {}) (pushed : Std.HashSet Expr := {}) :
    MetaM (List MVarId) := do
  let before ← lwpGoalKey g
  let g ← lwpUndecide g
  let g ← lwpUnproj g
  let g ← lwpUnfoldStores g
  let some g ← lwpCasesSubst g | return []
  let some g ← lwpPushSimp (clean.union pushed) g | return []
  let clean₀ := clean
  let some (g, clean) ← lwpPassiveSimp clean g | return []
  let some g ← lwpGuardedSimp clean₀ g | return []
  let some g ← lwpPushSimp pushed g | return []
  -- the hypotheses in normal form for `lwpPushSimp`, whose rules read no hypothesis
  let pushed := (← lwpGoalKey g).foldl (·.insert ·) pushed
  let (nl, g) ← lwpLookups looked g
  let looked := nl.foldl (·.insert ·) looked
  let some (named, g) ← lwpNameAll 4096 g | return []
  let after ← lwpGoalKey g
  let same := after.size == before.size && after.all (before.contains ·)
  if fuel == 0 || (named.isEmpty && nl.isEmpty && same) then return [g]
  -- the hypotheses that read a merge named or a lookup given an equation are simplified again
  let clean := clean.fold (init := {}) fun acc t =>
    if (named ++ nl).any fun e => (t.find? (· == e)).isSome then acc else acc.insert t
  lwpPassive (fuel - 1) clean g looked pushed

/-- `lwpPassive` on every goal, for at most 256 rounds each. -/
elab "lean_lwp_passive" : tactic => do
  let mut out := []
  for g in ← getGoals do
    out := out ++ (← lwpPassive 256 {} g)
  setGoals out

open Meta in
/-- Restates every merge equation `lwp_hex : (if c then a else b) = x` as
    `(c → a = x) ∧ (¬c → b = x)` (`lwp_ite_eq_iff`). -/
elab "lean_lwp_unite" : tactic => withMainContext do
  let mut fs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if d.userName.eraseMacroScopes == `lwp_hex then fs := fs.push d.fvarId
  if fs.isEmpty then return
  let mut t : SimpTheorems := {}
  t ← t.addConst ``lwp_ite_eq_iff
  let ctx ← Simp.mkContext {} #[t] (← getSimpCongrTheorems)
  let (r, _) ← simpGoal (← getMainGoal) ctx (simplifyTarget := false) (fvarIdsToSimp := fs)
  match r with
  | none => replaceMainGoal []
  | some (_, g) => replaceMainGoal [g]

open Meta in
/-- The simp context of `lwpSplitBools`: the Boolean tests of `true` and `false`, and the
    implications and conjunctions they make trivial. -/
meta def lwpBoolCtx : MetaM Simp.Context := do
  let mut t : SimpTheorems := {}
  for n in [``eq_self_iff_true, ``Bool.false_eq_true, ``Bool.true_eq_false, ``imp_false,
      ``Classical.not_not, ``implies_true, ``and_true, ``true_and, ``true_implies,
      ``false_implies, ``not_true_eq_false, ``not_false_eq_true, ``Bool.not_eq_true] do
    t ← t.addConst n
  Simp.mkContext {} #[t] (← getSimpCongrTheorems)

/-- A Boolean term `x` tested in a merge equation (`lwp_hex`) of `g`: `x = b` or `b = x` with `b`
    a literal and `x` not, or a Boolean variable. -/
meta def lwpBoolTest (g : MVarId) : MetaM (Option Expr) := g.withContext do
  let lit (e : Expr) := e.isConstOf ``Bool.true || e.isConstOf ``Bool.false
  for d in ← getLCtx do
    if d.isImplementationDetail || d.userName.eraseMacroScopes != `lwp_hex then continue
    let t ← instantiateMVars d.type
    let test := t.find? fun e => Id.run do
      let some (ty, l, r) := e.eq? | return false
      return ty.isConstOf ``Bool && !e.hasLooseBVars &&
        ((lit l && !lit r) || (lit r && !lit l))
    if let some e := test then
      let some (_, l, r) := e.eq? | continue
      return some (if lit l then r else l)
    for x in (collectFVars {} t).fvarIds do
      if (← instantiateMVars (← x.getType)).isConstOf ``Bool then return some (mkFVar x)
  return none

/-- Splits `g` on the Boolean tests of its merge equations (`lwpBoolTest`), `x = true` and
    `x = false`, each case rewriting the merge equations by its value (`lwpBoolCtx`), at most
    `fuel` levels deep; the goals left. -/
meta partial def lwpSplitBools (fuel : Nat) (g : MVarId) : MetaM (List MVarId) := do
  if fuel == 0 then return [g]
  let some x ← lwpBoolTest g | return [g]
  let ctx ← lwpBoolCtx
  let ⟨pos, neg⟩ ← g.byCases (← mkEq x (mkConst ``Bool.true))
  let mut out := []
  for (s, h) in [(pos.mvarId, pos.fvarId), (neg.mvarId, neg.fvarId)] do
    -- the case as an equation `x = b`, then the merge equations rewritten by it
    let some (fs, s) ← simpStep s ctx (mkFVar h) h | continue
    let some s ← s.withContext do
        let (r, _) ← simpGoal s (ctx.setSimpTheorems (ctx.simpTheorems.push
            (← ({} : SimpTheorems).add (.fvar fs) #[] (mkFVar fs))))
          (simplifyTarget := false) (fvarIdsToSimp := (← getLCtx).foldl (init := #[]) fun acc d =>
            if d.userName.eraseMacroScopes == `lwp_hex then acc.push d.fvarId else acc)
        return r.map (·.2)
      | continue
    out := out ++ (← lwpSplitBools (fuel - 1) s)
  return out
where
  /-- `h` simplified by `ctx`: its new hypothesis and the goal, or `none` when it closes it. -/
  simpStep (g : MVarId) (ctx : Simp.Context) (_ : Expr) (h : FVarId) :
      MetaM (Option (FVarId × MVarId)) := g.withContext do
    try
      let (r, _) ← simpGoal g ctx (simplifyTarget := false) (fvarIdsToSimp := #[h])
      match r with
      | none => return none
      | some (fs, g') => return some (fs[0]!, g')
    catch _ => return some (h, g)

open Meta in
/-- Splits the Boolean tests of the merge equations (`lwp_hex`) into their values
    (`lwpSplitBools`, at most 8 levels deep), so that `omega` reads the merge equations as facts
    on the guards. -/
elab "lean_lwp_bools" : tactic => withMainContext do
  setGoals (← lwpSplitBools 8 (← getMainGoal))

/-- Closes a leaf in passive form whose checked condition is a linear integer fact: reads the
    value existentials of the target by their one-point rules and the injectivity of integer and
    Boolean values, restates the merge equations as guarded equations (`lean_lwp_unite`), then
    splits the Boolean merge names (`lean_lwp_bools`) and runs `omega`; a leaf `omega` does not
    close is first rewritten by the Boolean cases of its hypotheses (`simp_all`). -/
macro "lean_lwp_int" : tactic => `(tactic| (
  try simp only [and_assoc, exists_eq_left', exists_eq_left, exists_eq', exists_eq_right,
    exists_and_left, exists_and_right, and_true, true_and, ofInt_inj, ofBool_inj, ofInt_tc_eq,
    ofBool_tc_eq, ofInt_sort_eq, ofBool_sort_eq, exists_eq_right_right,
    exists_eq_right_right', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true',
    Bool.not_eq_false', Bool.not_not, Bool.or_eq_true, Bool.and_eq_true, lwp_ite_eq_iff] at ⊢
  all_goals (lean_lwp_unite; lean_lwp_bools; all_goals (first | omega |
    (simp_all only [Bool.ite_eq_true_distrib, Bool.ite_eq_false_distrib, Bool.true_eq_false,
      Bool.false_eq_true, ite_true, ite_false, true_or, or_true, not_true_eq_false,
      not_false_eq_true]; all_goals omega)))))


/-- Reads the target `wp c post E s` by `sym_wp_M` from the start configuration and runs the
    layered generator with the state-forgetting rules. On each leaf: unfolds the observations,
    closes the obligations of allowed exits, states each merge of environments as the environment
    of the merged store (`lwp_cite_env`, `lwp_cite_mk`), substitutes the store names, unfolds the
    `cite`s, and states each obligation with its checked condition as target (`obl_of`). The merge
    names stay hypotheses. -/
elab "lean_lwp_run" : tactic => withMainContext do
  evalTactic (← `(tactic| refine sym_wp_M ?_ fun _ _ h => h))
  let (gs, _) ← runLWPVCGen { havoc := true, nameIn := coreStores } (← getMainGoal)
  replaceMainGoal gs
  -- the obligations of allowed exits, closed on their target alone (no pass over the hypotheses)
  evalTactic (← `(tactic| all_goals (try (simp only [obs_M, EPost.toStd, EPost.noFail,
    EPost.partial, cite_True, cite_False, cite_prop, not_false_eq_true, true_and, and_true,
    false_or, or_false, implies_true, Exit.failed.injEq, reduceCtorEq, exists_false]; done))))
  evalTactic (← `(tactic| all_goals (try simp only [obs_M, EPost.toStd, EPost.noFail, EPost.partial,
    cite_True, cite_False, cite_prop, not_false_eq_true, true_and, and_true, false_or,
    or_false, implies_true] at *)))
  evalTactic (← `(tactic| all_goals (try (simp only [EPost.toStd, EPost.noFail, EPost.partial,
    Exit.failed.injEq, reduceCtorEq, exists_false, not_false_eq_true, implies_true]; done))))
  evalTactic (← `(tactic| all_goals (try simp only [Exit.failed.injEq, exists_eq', exists_eq,
    not_true_eq_false, Bool.not_eq_true] at ⊢)))
  evalTactic (← `(tactic| all_goals (try simp only [lwp_cite_env, lwp_cite_mk] at *)))
  evalTactic (← `(tactic| all_goals lean_lwp_subst))
  evalTactic (← `(tactic| all_goals (try simp only [cite] at *)))
  evalTactic (← `(tactic| all_goals (first
    | refine obl_of_bool' ?_
    | refine obl_of_bool ?_
    | refine obl_of ?_
    | refine obl_of' ?_
    | skip)))

/-- Closes a leaf of `lean_lwp_comp`, in passive form: `lean_lwp_int`, else the ladder of
    `lean_vc_close`, each closer within a quarter of the heartbeat limit. -/
macro "lean_lwp_close" : tactic => `(tactic| first
  | lean_vc_closer "int" lean_lwp_int
  | lean_vc_close)

open Lean Meta Elab Tactic in
/-- Fails at once on a certificate statement `CompCert p q a` when the procedure `q` or a
    procedure its calls reach is recursive (`CallGraph.isRecursive`): the layered generator inlines
    every call, so the calls of a recursive procedure would unfold until the heartbeat limit. -/
elab "lean_lwp_norec" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless t.isAppOfArity ``CompCert 3 do return
  let .lit (.strVal q) := (t.getArg! 1) | return
  let p ← unsafe evalExpr Core.Program (mkConst ``Core.Program) (t.getArg! 0)
  let cg := p.toProcedureCG
  if let some n := (q :: cg.getCalleesClosure q).find? cg.isRecursive then
    throwError "lwp_vcgen: recursive procedures are not supported ({n} is recursive)"

/-- Proves a certificate statement `CompCert p q a` with the layered generator, the leaves in
    passive form (`lean_lwp_passive`); the leaves of the assertions whose label is not the label
    of `a` are closed first (`lwp_unkept`). It fails at once on a recursive procedure
    (`lean_lwp_norec`). -/
macro "lean_lwp_comp" : tactic => `(tactic| lean_vc_timed (
  lean_lwp_norec
  intro proc hp params ρ₀ wd ω h
  lean_vc_entry h hp
  lean_lwp_run
  all_goals intros
  all_goals (try (
    refine lwp_unkept ?_
    simp only [keepOf, not_and]
    exact fun hl => absurd hl (by decide)))
  lean_lwp_passive))

end -- public section

end Core.Monadic.LeanVCGen
