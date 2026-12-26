/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Semantics.Monadic.Spec
public import Strata.DL.Semantics.Monadic.VCGen.Attr
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Meta.Tactic.Split
public meta import Lean.Meta.Tactic.SplitIf
public meta import Lean.Meta.Tactic.Apply
public meta import Lean.Meta.Tactic.Intro
public meta import Lean.LabelAttribute
public meta import Strata.DL.Semantics.Monadic.VCGen.Attr

/-! # The generic VC generator `wp_vcgen`

`wp_vcgen` proves a goal `wp c post epost s` about a computation `c` in the framework monad `M` by
walking `c` syntactically, in the manner of Lean 4.35's `vcgen` over `Std.WP`:

- a primitive of `M` (`pure`, `bind`, `map`, `*>`, the exits, `M.check`, `M.assume`,
  `M.ofOption`, `get`, `set`, `modify`, `modifyGet`) is read by its spec lemma, tagged `wp_spec`;
- `iter f a` is read through the annotation `IterAnn f` found by instance synthesis (local
  instances included): an invariant (`wp_spec_iter_inv`), an invariant and a variant
  (`wp_spec_iter_var`) or cut points (`wp_spec_iter_cuts`, with `wpUntil_of_wp` between cuts); an
  occurrence without annotation is unfolded once (`wp_spec_iter_unfold`);
- `if`, `dite` and `match` are reduced when their condition or discriminant evaluates, and split
  into one goal per branch otherwise;
- a computation whose head is a local hypothesis or a term passed in `[…]` with a matching
  conclusion is read through it (a local spec, for example a procedure environment's contract);
- any other constant is unfolded by its unfold equation.

The conjunctions, implications and quantifiers that the rules produce are introduced, and what
remains is returned as leaf goals: the verification conditions. A rule is applied by `applyRule`,
which unifies its conclusion with the target without putting the target in weak head normal form.
With `havoc`, `set` and `modify` forget the state they write (`wp_spec_set_havoc`,
`wp_spec_modify_havoc`). A caller can name goals to leave as leaves (`VCGenCfg.stopAt`), to read
them itself and run the generator on what remains. Every rule is a theorem about the abstract monad,
so the proof the generator builds is checked against the framework alone.

Correspondence with Lean 4.35: `wp` is `Std.WP.wp` on `M` (the probe `fwp_eq`), `wp_spec` is
`spec`, `wp_vcgen` is `vcgen`, and an `IterAnn` instance is a `spec` lemma of the annotated `iter`
occurrence.

Key definitions: `wp_vcgen`, `applyRule`. Key theorems: `wp_spec_ite`, `wp_spec_dite`,
`ite_prop_intro`, `forall_mem_cons_intro`.
-/

namespace Strata.Semantics.Monadic

public section

universe u

section Rules
variable {σ ε κ α : Type u} {post : α → σ → Prop} {E : EPost σ ε κ} {s : σ}

/-- `wp` of an `if`: each branch under its condition. -/
theorem wp_spec_ite {c : Prop} [Decidable c] {x y : M σ ε κ α} (h₁ : c → wp x post E s)
    (h₂ : ¬c → wp y post E s) : wp (if c then x else y) post E s := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact h₁ hc
  · rw [ite_eq_right hc]; exact h₂ hc

/-- `wp` of a dependent `if`: each branch under its condition. -/
theorem wp_spec_dite {c : Prop} [Decidable c] {x : c → M σ ε κ α} {y : ¬c → M σ ε κ α}
    (h₁ : ∀ h, wp (x h) post E s) (h₂ : ∀ h, wp (y h) post E s) :
    wp (dite c x y) post E s := by
  by_cases hc : c
  · rw [dite_eq_left hc]; exact h₁ hc
  · rw [dite_eq_right hc]; exact h₂ hc

/-- A propositional `if` from its two branches. -/
theorem ite_prop_intro {c : Prop} [Decidable c] {p q : Prop} (h₁ : c → p) (h₂ : ¬c → q) :
    if c then p else q := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact h₁ hc
  · rw [ite_eq_right hc]; exact h₂ hc

/-- An `if` whose condition holds is its first branch. -/
theorem ite_pos_eq {β : Sort _} {c : Prop} (inst : Decidable c) (a b : β) (hc : c) :
    @ite β c inst a b = a := ite_eq_left hc

/-- An `if` whose condition fails is its second branch. -/
theorem ite_neg_eq {β : Sort _} {c : Prop} (inst : Decidable c) (a b : β) (hc : ¬c) :
    @ite β c inst a b = b := ite_eq_right hc

/-- A statement about the members of an empty list. -/
theorem forall_mem_nil_intro {β : Type u} {P : β → Prop} : ∀ y ∈ ([] : List β), P y :=
  fun _ h => nomatch h

/-- A statement about the members of a cons list, from its head and its tail. -/
theorem forall_mem_cons_intro {β : Type u} {P : β → Prop} {x : β} {xs : List β} (h₁ : P x)
    (h₂ : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y := by
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact h₁
  · exact h₂ y hy

end Rules

attribute [wp_spec] wp_spec_pure wp_spec_bind wp_spec_map wp_spec_seqRight wp_spec_throw
  wp_spec_stuck wp_spec_raise wp_spec_diverge wp_spec_check wp_spec_assume wp_spec_ofOption
  wp_spec_get wp_spec_getThe wp_spec_set wp_spec_modify wp_spec_modifyGet

open Lean Meta Elab Tactic

/-- Options of one run of the generator. -/
structure VCGenCfg where
  /-- Use the state-forgetting rules for `set` and `modify`. -/
  havoc : Bool := false
  /-- The maximal number of rule applications. -/
  bound : Nat := 100000
  /-- Extra local specs. -/
  specs : Array Expr := #[]
  /-- Run on a goal after the generator introduces the hypothesis `h`; returns the goals that
      replace it (none when the hypothesis closes it). The default keeps the goal. -/
  onHyp : MVarId → FVarId → MetaM (List MVarId) := fun g _ => pure [g]
  /-- An annotation for the step function of an `iter` occurrence that instance synthesis does
      not find: a term of type `IterAnn f`, or `none`. -/
  annFor : Expr → MetaM (Option Expr) := fun _ => pure none
  /-- An annotation for the occurrence `iter f a`, given `f` and its start `a`, tried after
      `annFor`: a term of type `IterAnn f`, or `none`. It lets an invariant relate every head visit
      to the start. -/
  annForAt : Expr → Expr → MetaM (Option Expr) := fun _ _ => pure none
  /-- The goals the generator leaves to the caller: a `wp` or `wpUntil` goal whose target
      satisfies `stopAt` is returned as a leaf, unchanged. -/
  stopAt : Expr → MetaM Bool := fun _ => pure false

/-- The program of a target `wp c post epost s`. -/
meta def wpProg? (t : Expr) : Option Expr :=
  if t.isAppOfArity ``Strata.Semantics.Monadic.wp 8 then some (t.getArg! 4) else none

/-- The head constant of the program in the conclusion of a spec lemma. -/
meta def specKey (lem : Name) : MetaM (Option Name) := do
  let info ← getConstInfo lem
  forallTelescopeReducing info.type fun _ concl => do
    match wpProg? concl with
    | some c => return c.getAppFn.constName?
    | none => return none

/-- The spec lemmas tagged `wp_spec`, by the head constant of their program. -/
meta def specTable : MetaM (Std.HashMap Name (Array Name)) := do
  let mut tbl : Std.HashMap Name (Array Name) := {}
  for lem in ← labelled `wp_spec do
    if let some k ← specKey lem then
      tbl := tbl.insert k ((tbl.getD k #[]).push lem)
  return tbl

/-- Runs `x` within `cap` thousand heartbeats, counted from now; `none`, with the state from before
    `x` restored, when it runs out or fails. -/
meta def capped {β : Type} (cap : Nat) (x : MetaM β) : MetaM (Option β) := do
  let s ← saveState
  tryCatchRuntimeEx
    (withCurrHeartbeats <|
      withTheReader Core.Context (fun c => { c with maxHeartbeats := cap * 1000 }) (some <$> x))
    fun _ => do s.restore; pure none

/-- The heartbeat budget, in thousands, of one attempt to reduce a condition or discriminant. -/
meta def reduceCap : Nat := 2000

/-- Reduces the projections of structure instances inside `e` (`{ m with f := x }.g` and the
    like), bottom up, so that iteration states built by updates stay small. -/
meta def reduceStructProjs (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun x => do
    if x.isHeadBetaTarget then return .visit x.headBeta
    if let .proj .. := x then
      let y ← whnfCore x
      if y != x then return .visit y
    if let some n := x.getAppFn.constName? then
      if let some info ← getProjectionFnInfo? n then
        let args := x.getAppArgs
        if h : info.numParams < args.size then
          let s ← whnfCore args[info.numParams]
          let some (.ctorInfo c) := (← getEnv).find? info.ctorName | return .done x
          if s.isAppOfArity info.ctorName (c.numParams + c.numFields) && info.i < c.numFields then
            return .visit (mkAppN (s.getArg! (c.numParams + info.i))
              (args.extract (info.numParams + 1) args.size))
    return .done x)

/-- Evaluates a decidable proposition to a Boolean, if it reduces to one. -/
meta def tryDecide (c : Expr) : MetaM (Option Bool) := do
  let some r ← capped reduceCap (do withTransparency .default <| whnf (← mkDecide c))
    | return none
  if r.isConstOf ``Bool.true then return some true
  if r.isConstOf ``Bool.false then return some false
  return none

/-- Proves `c` or `¬ c` by evaluation of `decide c` to `b`. -/
meta def decideProof (c : Expr) (b : Bool) : MetaM Expr := do
  let d ← mkDecide c
  let inst := d.appArg!
  if b then
    mkAppOptM ``of_decide_eq_true #[c, inst, ← mkEqRefl (mkConst ``Bool.true)]
  else
    mkAppOptM ``of_decide_eq_false #[c, inst, ← mkEqRefl (mkConst ``Bool.false)]

/-- A proof of `¬ c` by the evaluation of `decide c` to `false`, which only the kernel checks. -/
meta def decideFalseProof (c : Expr) : MetaM Expr := do
  let d ← mkDecide c
  return mkApp3 (mkConst ``of_decide_eq_false) c d.appArg!
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false))

/-- Decides `c` with a proof of `c` or `¬ c`, without evaluating a decision procedure on the data
    of an equation that holds: `c` is built by `∧` and `True` from equations, and definitions
    unfolded at its head (at most `fuel` times). An equation holds when its sides reduce to the
    same term, proved by `Eq.refl`, so that its cost does not depend on the size of the terms,
    such as the length of string literals, and fails when they reduce to two different string
    literals. `none` otherwise. -/
meta partial def fastDecide? (c : Expr) (fuel : Nat := 8) : MetaM (Option (Bool × Expr)) := do
  let c ← instantiateMVars c
  if c.isAppOfArity ``And 2 then
    let some (b₁, h₁) ← fastDecide? (c.getArg! 0) fuel | return none
    unless b₁ do return some (false, ← decideFalseProof c)
    let some (b₂, h₂) ← fastDecide? (c.getArg! 1) fuel | return none
    unless b₂ do return some (false, ← decideFalseProof c)
    return some (true, mkApp4 (mkConst ``And.intro) (c.getArg! 0) (c.getArg! 1) h₁ h₂)
  if c.isConstOf ``True then return some (true, mkConst ``True.intro)
  if c.isAppOfArity ``Eq 3 then
    let some x ← capped reduceCap (whnfD (c.getArg! 1)) | return none
    let some y ← capped reduceCap (whnfD (c.getArg! 2)) | return none
    let x ← instantiateMVars x
    let y ← instantiateMVars y
    if x == y then
      return some (true, ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl c.getAppFn.constLevels!)
        (c.getArg! 0) x) c)
    if let (.lit (.strVal _), .lit (.strVal _)) := (x, y) then
      return some (false, ← decideFalseProof c)
    return none
  if fuel == 0 || !c.getAppFn.isConst then return none
  let some c' ← unfoldDefinition? c | return none
  fastDecide? c'.headBeta (fuel - 1)

/-- Decides `c` with a proof of `c` or `¬ c`: by `fastDecide?`, or by the evaluation of
    `decide c` (`tryDecide`, `decideProof`). -/
meta def decideWithProof? (c : Expr) : MetaM (Option (Bool × Expr)) := do
  if let some r ← fastDecide? c then return some r
  let some b ← tryDecide c | return none
  return some (b, ← decideProof c b)

/-- The number of leading `∀` binders of `e`, read syntactically. -/
meta def forallArity : Expr → Nat
  | .forallE _ _ b _ => forallArity b + 1
  | .mdata _ b => forallArity b
  | _ => 0

/-- Applies the rule `e` to the goal `g` whose target is `t`, its metavariables instantiated,
    without putting `t` in weak head normal form: `e` gets as many arguments as its type has
    leading `∀` binders beyond those of `t`, both read syntactically, and its conclusion is unified
    with `t`. The new goals are those of `MVarId.apply`: the unassigned arguments, those that no
    other one depends on first. `MVarId.apply` counts the binders of the target in weak head
    normal form, which on a `wp` target unfolds `wp` and evaluates the program on its state.
    `none` when the conclusion does not unify with `t`. -/
meta def applyRule? (g : MVarId) (t e : Expr) : MetaM (Option (List MVarId)) := g.withContext do
  let eTy ← inferType e
  let (ea, ta) := (forallArity eTy, forallArity t)
  if ea < ta then return none
  let s ← saveState
  try
    let (xs, bis, concl) ← forallMetaTelescopeReducing eTy (some (ea - ta))
    unless ← isDefEqGuarded concl t do s.restore; return none
    postprocessAppMVars `apply g xs bis (synthAssignedInstances := false)
    g.assign (mkAppN e xs)
    let new ← xs.filterM fun x => return !(← x.mvarId!.isAssigned)
    appendParentTag g new bis
    let dep (x : Expr) : MetaM Bool := new.anyM fun y => do
      return y != x && ((← inferType y).findMVar? (· == x.mvarId!)).isSome
    let nonDeps ← new.filterM fun x => return !(← dep x)
    let deps ← new.filterM dep
    let others := (← getMVarsNoDelayed e).filter fun m => !new.any (·.mvarId! == m)
    let gs := (nonDeps ++ deps).toList.map (·.mvarId!) ++ others.toList
    gs.forM (·.headBetaType)
    return some gs
  catch _ =>
    s.restore
    return none

/-- Applies `e` to `g` by `applyRule?`, or by `MVarId.apply` when `applyRule?` does not apply:
    a rule whose conclusion matches the target only after reduction, such as
    `forall_mem_cons_intro` on a list that reduces to `::`. -/
meta def applyRule (g : MVarId) (e : Expr) : MetaM (List MVarId) := do
  let t ← g.withContext do return (← instantiateMVars (← g.getType)).cleanupAnnotations.headBeta
  if let some gs ← applyRule? g t e then return gs
  g.apply e { synthAssignedInstances := false }

/-- Applies `e` to `g` (`applyRule`), returning the new goals, or `none` if it does not apply. -/
meta def tryApply (g : MVarId) (e : Expr) : MetaM (Option (List MVarId)) := do
  let s ← saveState
  try
    let gs ← applyRule g e
    return some gs
  catch _ =>
    s.restore
    return none

/-- Replaces the program `c` of the target `wp c post epost s` by `c'`, given `h : c = c'`. -/
meta def replaceProg (g : MVarId) (t c' h : Expr) : MetaM MVarId := do
  let fn := t.getAppFn
  let args := t.getAppArgs
  let ty ← inferType (args[4]!)
  let motive ← withLocalDeclD `x ty fun x => mkLambdaFVars #[x] (mkAppN fn (args.set! 4 x))
  let t' := mkAppN fn (args.set! 4 c')
  g.replaceTargetEq t' (← mkCongrArg motive h)

/-- Replaces the program of the target by a definitionally equal one. -/
meta def replaceProgDefEq (g : MVarId) (t c' : Expr) : MetaM MVarId := do
  let args := t.getAppArgs
  g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! 4 c'))

/-- Unfolds the head constant `n` of the program `c` by its unfold equation, or by delta. -/
meta def unfoldProg (g : MVarId) (t c : Expr) (n : Name) : MetaM (Option MVarId) := do
  if let some eqn ← getUnfoldEqnFor? n (nonRec := true) then
    let eq ← mkConstWithFreshMVarLevels eqn
    let (xs, _, ty) ← forallMetaTelescopeReducing (← inferType eq)
    if let some (_, lhs, rhs) := ty.eq? then
      if ← isDefEq lhs c then
        let rhs ← instantiateMVars rhs
        return some (← replaceProg g t rhs.headBeta (← instantiateMVars (mkAppN eq xs)))
  if let some c' ← unfoldDefinition? c then
    return some (← replaceProgDefEq g t c'.headBeta)
  return none

/-- The local hypotheses and passed terms whose conclusion is a `wp` goal about a program with
    the head `fn` (or with a head the hypothesis quantifies over). -/
meta def localSpecs (g : MVarId) (extra : Array Expr) (fn : Expr) : MetaM (Array Expr) :=
  g.withContext do
  let mut out := extra
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let isSpec ← forallTelescopeReducing d.type fun xs concl => do
      let some c := wpProg? concl | return false
      let h := c.headBeta.getAppFn
      return xs.contains h || h == fn ||
        (h.constName?.isSome && h.constName? == fn.constName?)
    if isSpec then out := out.push d.toExpr
  return out

/-- Reads `iter f a`, the program of the target `t` of `g`, through the annotation `IterAnn f`, or
    unfolds it once; an unannotated `iter f a` first has the projections of structure instances
    inside `a` reduced (`reduceStructProjs`), as a cut obligation `wpUntil` does, so that the
    iteration state stays small. -/
meta def iterRule (cfg : VCGenCfg) (g : MVarId) (t c : Expr) : MetaM (List MVarId) := do
  let args := c.getAppArgs
  let f := args[5]!
  let annTy ← mkAppOptM ``IterAnn #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, f]
  let inst? ← match ← synthInstance? annTy with
    | some i => pure (some i)
    | none => match ← cfg.annFor f with
      | some i => pure (some i)
      | none => cfg.annForAt f args[6]!
  match inst? with
  | none =>
    let a' ← reduceStructProjs args[6]!
    if a' != args[6]! then
      return [← replaceProgDefEq g t (mkAppN c.getAppFn (args.set! 6 a'))]
    let e := mkAppN (← mkConstWithFreshMVarLevels ``wp_spec_iter_unfold)
      #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, ← mkFreshExprMVar none,
        ← mkFreshExprMVar none, f]
    applyRule g e
  | some inst =>
    let kind ← withConfig (fun c => { c with zetaDelta := true }) <|
      whnfD (← mkAppOptM ``IterAnn.kind #[none, none, none, none, none, f, inst])
    let kargs := kind.getAppArgs
    let some kn := kind.getAppFn.constName? | throwError "wp_vcgen: annotation does not reduce"
    let pre : Array Expr := #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!,
      ← mkFreshExprMVar none, ← mkFreshExprMVar none, f]
    let lem := if kn == ``IterKind.inv then ``wp_spec_iter_inv
      else if kn == ``IterKind.var then ``wp_spec_iter_var
      else if kn == ``IterKind.cuts then ``wp_spec_iter_cuts
      else ``IterKind
    if lem == ``IterKind then throwError "wp_vcgen: unknown annotation kind {kn}"
    let fields := if kn == ``IterKind.inv then #[kargs[2]!]
      else if kn == ``IterKind.var then #[kargs[2]!, kargs[3]!]
      else #[kargs[2]!, kargs[3]!, kargs[4]!, kargs[5]!, kargs[6]!]
    let e := mkAppN (← mkConstWithFreshMVarLevels lem) (pre ++ fields)
    applyRule g e

/-- Runs `cfg.onHyp` on the hypotheses of `g'` that `g` does not have. -/
meta def onNewHyps (cfg : VCGenCfg) (g g' : MVarId) : MetaM (List MVarId) := do
  let old := (← g.getDecl).lctx
  let new ← g'.withContext do
    (← getLCtx).foldlM (init := #[]) fun acc d => do
      if d.isImplementationDetail || old.contains d.fvarId then return acc
      if ← isProp d.type then return acc.push d.fvarId else return acc
  let mut gs := [g']
  for h in new do
    let mut out := []
    for g'' in gs do
      if (← g''.getDecl).lctx.contains h then out := out ++ (← cfg.onHyp g'' h)
      else out := out ++ [g'']
    gs := out
  return gs

/-- Rewrites every `if` and dependent `if` in the target of `g` whose condition, or the negation
    of its condition, is the type of a hypothesis to the branch it selects, and the branch again.
    A hypothesis is found by one lookup of the condition in a hash map from the hypotheses' types,
    which compares expressions syntactically. -/
meta def simpIfByHyps (g : MVarId) : MetaM MVarId := g.withContext do
  let mut hyps : Std.HashMap Expr Expr := {}
  for d in ← getLCtx do
    unless d.isImplementationDetail do hyps := hyps.insert (← instantiateMVars d.type) d.toExpr
  let target ← instantiateMVars (← g.getType)
  let pre (e : Expr) : Simp.SimpM Simp.Step := do
    let isIte := e.isAppOfArity ``ite 5
    unless isIte || e.isAppOfArity ``dite 5 do return .continue
    let us := e.getAppFn.constLevels!
    let (α, c, i, tb, eb) := (e.getArg! 0, e.getArg! 1, e.getArg! 2, e.getArg! 3, e.getArg! 4)
    if let some h := hyps[c]? then
      return .visit <| if isIte then
          { expr := tb, proof? := mkApp6 (mkConst ``ite_eq_left us) c i h α tb eb }
        else { expr := (mkApp tb h).headBeta,
               proof? := mkApp6 (mkConst ``dite_eq_left us) c i h α tb eb }
    if let some h := hyps[mkNot c]? then
      return .visit <| if isIte then
          { expr := eb, proof? := mkApp6 (mkConst ``ite_eq_right us) c i h α tb eb }
        else { expr := (mkApp eb h).headBeta,
               proof? := mkApp6 (mkConst ``dite_eq_right us) c i h α tb eb }
    return .continue
  let ctx ← Simp.mkContext (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
    (config := { Simp.neutralConfig with dsimp := false, letToHave := true })
  let (r, _) ← Simp.main target ctx (methods := { pre })
  applySimpResultToTarget g target r

/-- Splits the target on the first `if` inside `e` whose condition has no bound variables,
    rewriting the target's `if`s by the new hypothesis (`simpIfByHyps`); `none` when `e` has no
    such `if`. -/
meta def splitInnerIf? (cfg : VCGenCfg) (g : MVarId) (e : Expr) : MetaM (Option (List MVarId)) := do
  unless (e.find? fun x => x.isAppOfArity ``ite 5 && !(x.getArg! 1).hasLooseBVars).isSome do
    return none
  let some (s₁, s₂) ← SplitIf.splitIfAt? g e none | return none
  let mut out := []
  for s in [s₁, s₂] do
    let g' ← simpIfByHyps s.mvarId
    out := out ++ (← onNewHyps cfg g g')
  return some out

/-- Splits or reduces a matcher application `m` occurring in the target. -/
meta def matchRule (cfg : VCGenCfg) (g : MVarId) (m : Expr) (onReduced : Expr → MetaM MVarId) :
    MetaM (List MVarId) := do
  match ← capped reduceCap (reduceMatcher? m) with
  | some (.reduced m') => return [← onReduced m'.headBeta]
  | _ =>
    if let some mi ← matchMatcherApp? m then
      for d in mi.discrs do
        if let some gs ← splitInnerIf? cfg g d then return gs
    let gs ← Split.splitMatch g m
    gs.foldlM (init := []) fun acc g' => return acc ++ (← onNewHyps cfg g g')

/-- One step on the goal `g`: `none` when `g` is a leaf. -/
meta def vcgenStep (cfg : VCGenCfg) (tbl : Std.HashMap Name (Array Name)) (g : MVarId) :
    MetaM (Option (List MVarId)) := g.withContext do
  let t := (← instantiateMVars (← g.getType)).cleanupAnnotations.headBeta
  if t.isForall then
    -- statements about the members of a concrete list
    if let .forallE _ _ (.forallE _ hty _ _) _ := t then
      if hty.isAppOfArity ``Membership.mem 5 then
        let l ← whnfD (hty.getArg! 3)
        if l.isAppOf ``List.nil then
          return some ((← applyRule g (← mkConstWithFreshMVarLevels ``forall_mem_nil_intro)))
        if l.isAppOf ``List.cons then
          return some ((← applyRule g (← mkConstWithFreshMVarLevels ``forall_mem_cons_intro)))
    let (h, g') ← g.intro1P
    if ← g'.withContext do isProp (← h.getType) then return some (← cfg.onHyp g' h)
    if ← g'.withContext do return (← whnfR (← h.getType)).isAppOfArity ``Prod 2 then
      return some ((← g'.cases h).toList.map (·.mvarId))
    return some [g']
  if t.isAppOfArity ``And 2 then
    return some (← applyRule g (mkConst ``And.intro))
  if t.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return some []
  if t.isAppOfArity ``ite 5 && (t.getArg! 0).isProp then
    let c := t.getArg! 1
    let c' ← reduceStructProjs c
    if c' != c then
      let args := t.getAppArgs
      return some [← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! 1 c'))]
    match ← decideWithProof? c with
    | some (b, h) =>
      let pf ← mkAppM (if b then ``ite_pos_eq else ``ite_neg_eq)
        #[t.getArg! 2, t.getArg! 3, t.getArg! 4, h]
      let tgt' := if b then t.getArg! 3 else t.getArg! 4
      let pf ← mkAppOptM ``Eq.mpr #[t, tgt', pf]
      let g' ← mkFreshExprSyntheticOpaqueMVar tgt'
      g.assign (mkApp pf g')
      return some [g'.mvarId!]
    | none =>
      if let some gs ← splitInnerIf? cfg g c then return some gs
      return some (← applyRule g (← mkConstWithFreshMVarLevels ``ite_prop_intro))
  if (← isMatcherApp t) then
    return some (← matchRule cfg g t fun t' => g.replaceTargetDefEq t')
  if ← cfg.stopAt t then return none
  if t.isAppOfArity ``Strata.Semantics.Monadic.wpUntil 12 then
    let args := t.getAppArgs
    let a' ← reduceStructProjs (args[10]!)
    if a' != args[10]! then
      return some [← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! 10 a'))]
    -- the cut predicate is `(cut · = true)`; another shape leaves the goal a leaf
    let some cutB ← lambdaTelescope (args[6]!) fun xs b => do
        let some (_, l, r) := b.eq? | return none
        unless r.isConstOf ``Bool.true do return none
        return some (← mkLambdaFVars xs l)
      | return none
    let e := mkAppN (← mkConstWithFreshMVarLevels ``wpUntil_of_wp)
      #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[8]!, args[9]!, args[5]!,
        cutB, args[7]!]
    return some (← applyRule g e)
  let some c := wpProg? t | return none
  let c := c.headBeta
  if c.isLet then
    return some [← replaceProgDefEq g t (c.letBody!.instantiate1 c.letValue!)]
  if c.isAppOfArity ``ite 5 then
    match ← decideWithProof? (c.getArg! 1) with
    | some (b, h) =>
      let pf ← mkAppM (if b then ``ite_pos_eq else ``ite_neg_eq)
        #[c.getArg! 2, c.getArg! 3, c.getArg! 4, h]
      return some [← replaceProg g t (if b then c.getArg! 3 else c.getArg! 4) pf]
    | none => return some (← applyRule g (← mkConstWithFreshMVarLevels ``wp_spec_ite))
  if c.isAppOfArity ``dite 5 then
    return some (← applyRule g (← mkConstWithFreshMVarLevels ``wp_spec_dite))
  if c.isAppOf ``Strata.Semantics.Monadic.iter && c.getAppNumArgs == 7 then
    return some (← iterRule cfg g t c)
  if (← isMatcherApp c) then
    return some (← matchRule cfg g c fun c' => replaceProgDefEq g t c')
  let fn := c.getAppFn
  -- a primitive whose data argument evaluates is unfolded, so its branch is known
  if let some n := fn.constName? then
    if (n == ``M.ofOption && c.getAppNumArgs == 5) ||
        ((n == ``M.check || n == ``M.assume) && c.getAppNumArgs == 5) then
      let arg := c.getArg! (if n == ``M.ofOption then 4 else 3)
      let r := (← capped reduceCap (whnfD arg)).getD arg
      if r.isAppOf ``Option.some || r.isAppOf ``Option.none || r.isConstOf ``Bool.true ||
          r.isConstOf ``Bool.false then
        if let some g' ← unfoldProg g t c n then return some [g']
  if let some n := fn.constName? then
    let n := if cfg.havoc && (n == ``MonadState.set || n == ``set || n == ``MonadStateOf.set) then
      `havoc_set else n
    if n == `havoc_set then
      return some (← applyRule g (← mkConstWithFreshMVarLevels ``wp_spec_set_havoc))
    if cfg.havoc && n == ``modify then
      return some (← applyRule g (← mkConstWithFreshMVarLevels ``wp_spec_modify_havoc))
    for lem in tbl.getD n #[] do
      if let some gs ← tryApply g (← mkConstWithFreshMVarLevels lem) then return some gs
  for h in ← localSpecs g cfg.specs fn do
    if let some gs ← tryApply g h then return some gs
  if let some n := fn.constName? then
    if let some g' ← unfoldProg g t c n then return some [g']
  if c.getAppFn.isLambda then
    return some [← replaceProgDefEq g t c.headBeta]
  return none

/-- Runs the generator on `goals`, returning the leaf goals. -/
meta partial def vcgenLoop (cfg : VCGenCfg) (tbl : Std.HashMap Name (Array Name))
    (todo : List MVarId) (leaves : Array MVarId) (steps : Nat) : MetaM (Array MVarId) := do
  match todo with
  | [] => return leaves
  | g :: rest =>
    if ← g.isAssigned then return ← vcgenLoop cfg tbl rest leaves steps
    if steps > cfg.bound then
      throwError "{vcgenBoundMessage}: more than {cfg.bound} rule applications"
    match ← vcgenStep cfg tbl g with
    | none => vcgenLoop cfg tbl rest (leaves.push g) (steps + 1)
    | some gs => vcgenLoop cfg tbl (gs ++ rest) leaves (steps + 1)

/-- Runs the generator on `g` with the options `cfg`, returning the leaf goals. -/
meta def runWPVCGen (cfg : VCGenCfg) (g : MVarId) : MetaM (List MVarId) := do
  return (← vcgenLoop cfg (← specTable) [g] #[] 0).toList

/-- `wp_vcgen [h₁, …]` runs the generic VC generator on the main goal; `wp_vcgen havoc` uses the
    state-forgetting rules for `set` and `modify`; `bound n` sets the maximal number of rule
    applications. -/
syntax (name := wpVCGen) "wp_vcgen" (&" havoc")? (&" bound " num)? (" [" term,* "]")? : tactic

@[tactic wpVCGen] meta def evalWPVCGen : Tactic := fun stx => withMainContext do
  let havoc := !stx[1].isNone
  let bnd := if stx[2].isNone then 100000 else stx[2][1].toNat
  let specs ← if stx[3].isNone then pure #[] else
    stx[3][1].getSepArgs.mapM fun t => elabTerm t none
  let cfg : VCGenCfg := { havoc, bound := bnd, specs }
  let tbl ← specTable
  let leaves ← vcgenLoop cfg tbl [← getMainGoal] #[] 0
  replaceMainGoal leaves.toList

end -- public section

end Strata.Semantics.Monadic
