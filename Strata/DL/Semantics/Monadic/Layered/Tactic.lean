/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Semantics.Monadic.Layered.M
public import Strata.DL.Semantics.Monadic.VCGen.Tactic
public meta import Strata.DL.Semantics.Monadic.VCGen.Tactic

/-! # The layered VC generator `lwp_vcgen`

`lwp_vcgen` proves a goal `LSym x E k K` by walking `x` as `wp_vcgen` does (unfolding definitions,
reducing `let`s, `if`s and `match`es whose condition or discriminant evaluates), with the rules of
`Layered.Sym` and `Layered.M`:

- an `if` whose condition does not evaluate is read by the merge rule `sym_ite_M` (`sym_ite` off
  `M`): its branches are generated one after the other and the continuation once;
- a `match` on an `Option` whose `none` alternative is `M.stuck` is read as `M.ofOption d >>= alt`
  (`sym_ofOption_M`), so a failing evaluation does not copy the continuation;
- a `match` whose discriminant contains a merge `cite g a b` of two different constructors, or
  of one constructor at two different literals (exits to two labels), is read as
  `cite g (match a …) (match b …)`, a merge on `g` (`cite_map`): the condition is the reach flag
  of the constructor, and the continuation is generated once;
- any other `match` on a value that does not reduce is split into one goal per alternative (path
  splitting); the number of such splits is counted in `LGenStats.splits`;
- a loop (`iter`) fails the generator at once: no rule reads it, and unfolding its fixpoint
  equation does not terminate;
- when a continuation formula `K a k` is reached, `K` is applied, and every `cite g a b` in the
  goal is normalized by pushing it into equal heads (`cite_app`, `cite_apply`, `cite_fun`,
  `cite_self`): merged results keep their constructors, and merged stores are merged per
  updated variable; the remaining merges of non-propositional values are named (`hm`), and so are
  the subterms a language names at its statement boundaries (`LGenCfg.nameIn`, `hs`).

What remains are the obligations of the checks and of the exits. With `havoc`, `set`, `modify`
and `modifyGet` forget the state they write.

Key definitions: `lwp_vcgen`, `runLWPVCGen`, `LGenCfg`, `LGenStats`, `LGenCache`. Key theorems:
`cite_map`, `cite_app`, `cite_apply`, `cite_fun`, `cite_prop`, `cite_and_factor`, `sym_dite_split`,
`sym_map_M`, `sym_seqRight_M`, `ofOption_bind_eq`, `ite_bind_eq`.
-/

namespace Strata.Semantics.Monadic.Layered

public section

universe u v w w' c

open scoped Std.WP
open Std.WP (Assertion WPMonad)

section Lemmas

/-- `cite` of two applications is the application of the `cite`s. -/
theorem cite_app {α : Sort u} {β : Sort v} (g : Prop) (f f' : α → β) (x x' : α) :
    cite g (f x) (f' x') = cite g f f' (cite g x x') := by
  by_cases hg : g
  · rw [cite_pos hg, cite_pos hg, cite_pos hg]
  · rw [cite_neg hg, cite_neg hg, cite_neg hg]

/-- `cite` of two dependent applications at the same argument. -/
theorem cite_apply {α : Sort u} {β : α → Sort v} (g : Prop) (f f' : ∀ a, β a) (x : α) :
    cite g (f x) (f' x) = cite g f f' x := by
  by_cases hg : g
  · rw [cite_pos hg, cite_pos hg]
  · rw [cite_neg hg, cite_neg hg]

/-- `cite` of two functions is the function of the `cite`s. -/
theorem cite_fun {α : Sort u} {β : α → Sort v} (g : Prop) (f f' : ∀ a, β a) :
    cite g f f' = fun a => cite g (f a) (f' a) := by
  funext a
  exact (cite_apply g f f' a).symm

/-- A function of a `cite` is the `cite` of the function's values. -/
theorem cite_map {α : Sort u} {β : Sort v} (g : Prop) (f : α → β) (a b : α) :
    f (cite g a b) = cite g (f a) (f b) := by
  unfold cite; exact @apply_ite _ _ f g (Classical.propDecidable g) a b

/-- A `cite` of two propositions holds exactly when the first holds under its condition and the
    second holds under the negation. -/
theorem cite_prop (g p q : Prop) : cite g p q ↔ (g → p) ∧ (¬g → q) := by
  by_cases hg : g
  · rw [cite_pos hg]
    exact ⟨fun h => ⟨fun _ => h, fun hn => absurd hg hn⟩, fun h => h.1 hg⟩
  · rw [cite_neg hg]
    exact ⟨fun h => ⟨fun h' => absurd h' hg, fun _ => h⟩, fun h => h.2 hg⟩

/-- `cite` of two propositions with the common conjuncts `C`: the merged path condition after a
    merge whose branches add different conjuncts (an exit merge). -/
theorem cite_and_factor {g C A B A' B' : Prop} (hA : A ↔ C ∧ A') (hB : B ↔ C ∧ B') :
    cite g A B = (C ∧ cite g A' B') := by
  apply propext
  by_cases hg : g
  · rwa [cite_pos hg, cite_pos hg]
  · rwa [cite_neg hg, cite_neg hg]

variable {m : Type u → Type v} {P : Type w} {EP : Type w'} [Monad m] [Assertion P] [Assertion EP]
  [WPMonad m P EP]
  [SymLayer.{u, v, w, w', c} m P EP]

/-- A dependent `if`, split into its two cases (path splitting). -/
theorem sym_dite_split {α : Type u} {g : Prop} [Decidable g] {x : g → m α} {y : ¬g → m α}
    {E : EP} {k : SymLayer.Cfg m} {K : α → SymLayer.Cfg m → Prop}
    (h₁ : ∀ h : g, LSym (x h) E k K) (h₂ : ∀ h : ¬g, LSym (y h) E k K) :
    LSym (dite g x y) E k K := by
  by_cases hg : g
  · exact (dite_eq_left hg).symm ▸ h₁ hg
  · exact (dite_eq_right hg).symm ▸ h₂ hg

end Lemmas

section MRules
variable {σ ε κ α β : Type u} {E : (Exit ε κ → σ → Prop) × (Unit → Prop)}

/-- `g <$> x` on `M` is `x` followed by `pure ∘ g`. -/
theorem sym_map_M {x : M σ ε κ β} {g : β → α} {k : SymLayer.Cfg (M σ ε κ)}
    {K : α → SymLayer.Cfg (M σ ε κ) → Prop} (h : LSym x E k fun b k₁ => K (g b) k₁) :
    LSym (g <$> x) E k K :=
  sym_ofEq (map_eq_pure_bind g x) (sym_bind (sym_mono (fun _ _ hk => sym_pure hk) h))

/-- `x *> y` on `M` is `x` followed by `y`. -/
theorem sym_seqRight_M {x : M σ ε κ β} {y : M σ ε κ α} {k : SymLayer.Cfg (M σ ε κ)}
    {K : α → SymLayer.Cfg (M σ ε κ) → Prop} (h : LSym x E k fun _ k₁ => LSym y E k₁ K) :
    LSym (x *> y) E k K :=
  sym_ofEq (seqRight_eq_bind x y) (sym_bind h)

/-- A `match` on an option whose `none` alternative is `M.stuck`, as `M.ofOption` and a bind. -/
theorem ofOption_bind_eq (d : Option β) (f : β → M σ ε κ α) :
    (M.ofOption d >>= f) = (match d with | some b => f b | none => M.stuck) := by
  cases d <;> rfl

/-- An `if` whose branches both end with the same continuation, as the `if` followed by it. -/
theorem ite_bind_eq {m : Type u → Type v} [Monad m] {β γ : Type u} (c : Prop) [Decidable c]
    (x y : m β) (f : β → m γ) :
    (if c then x >>= f else y >>= f) = (if c then x else y) >>= f := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc]

end MRules

attribute [simp] cite_self

open Lean Meta Elab Tactic

/-- Options of one run of the layered generator. -/
structure LGenCfg where
  /-- Forget the state written by `set`, `modify` and `modifyGet`. -/
  havoc : Bool := false
  /-- The maximal number of rule applications. -/
  bound : Nat := 200000
  /-- Subterms of a program to name before it is read (a language's state passed as a value,
      named at its statement boundaries); none by default. -/
  nameIn : Expr → MetaM (Array Expr) := fun _ => pure #[]

/-- Memo tables of one run: the configurations and programs already normalized by `normSym`, and
    those in which `nameMerges` found nothing to name. A step leaves most of the configuration and
    the program unchanged, so each is examined once instead of at every step. -/
structure LGenCache where
  /-- Arguments of `LSym` that `normSym` leaves unchanged. -/
  normDone : Std.HashSet Expr := {}
  /-- Arguments of `LSym` with no merge to name. -/
  nameDone : Std.HashSet Expr := {}

/-- Counters of one run. -/
structure LGenStats where
  /-- Merges (`if`s read by `sym_ite`). -/
  merges : Nat := 0
  /-- Goal splits on a `match` or a dependent `if` (path splitting). -/
  splits : Nat := 0
  /-- `match`es on a merge of two different constructors, read as a merge on its condition
      (the reach flag of the constructor). -/
  flagMerges : Nat := 0
  /-- Rule applications. -/
  steps : Nat := 0

/-- The program of a target `LSym x E k K`. -/
meta def symProg? (t : Expr) : Option Expr :=
  if t.isAppOfArity ``LSym 13 then some (t.getArg! 9) else none

/-- Replaces the program of the target `LSym x E k K` by `x'`, given `h : x = x'`. -/
meta def replaceSymProg (g : MVarId) (t x' h : Expr) : MetaM MVarId := do
  let args := t.getAppArgs
  let ty ← inferType (args[9]!)
  let motive ← withLocalDeclD `x ty fun x => mkLambdaFVars #[x] (mkAppN t.getAppFn (args.set! 9 x))
  g.replaceTargetEq (mkAppN t.getAppFn (args.set! 9 x')) (← mkCongrArg motive h)

/-- Replaces the program of the target by a definitionally equal one. -/
meta def replaceSymProgDefEq (g : MVarId) (t x' : Expr) : MetaM MVarId := do
  g.replaceTargetDefEq (mkAppN t.getAppFn (t.getAppArgs.set! 9 x'))

/-- The head constant of the program in the conclusion `LSym x …` of the lemma `lem`. -/
meta def symKey (lem : Name) : MetaM (Option Name) := do
  forallTelescopeReducing (← getConstInfo lem).type fun _ concl => do
    match symProg? concl with
    | some x => return x.getAppFn.constName?
    | none => return none

/-- The rules for primitives, by the head constant of their program; `havoc` selects the
    state-forgetting rules. -/
meta def symTable (havoc : Bool) : MetaM (Std.HashMap Name (Array Name)) := do
  let common := #[``sym_pure, ``sym_bind, ``sym_map_M, ``sym_seqRight_M, ``sym_get_M,
    ``sym_check_M, ``sym_assume_M, ``sym_stuck_M, ``sym_ofOption_M]
  let state := if havoc then #[``sym_set_havoc_M, ``sym_modify_havoc_M, ``sym_modifyGet_havoc_M]
    else #[``sym_set_M, ``sym_modify_M, ``sym_modifyGet_M]
  let mut tbl : Std.HashMap Name (Array Name) := {}
  for lem in common ++ state do
    if let some k ← symKey lem then tbl := tbl.insert k ((tbl.getD k #[]).push lem)
  return tbl

/-- `cite g a b` as its three last arguments. -/
meta def cite? (e : Expr) : Option (Expr × Expr × Expr) :=
  if e.isAppOfArity ``cite 4 then some (e.getArg! 1, e.getArg! 2, e.getArg! 3) else none

/-- The conjuncts of `e` (nested `And`s flattened). -/
meta partial def conjAtoms (e : Expr) : Array Expr :=
  if e.isAppOfArity ``And 2 then conjAtoms (e.getArg! 0) ++ conjAtoms (e.getArg! 1) else #[e]

/-- The conjunction of `es` (`True` for none), nested to the right. -/
meta def mkConj (es : Array Expr) : Expr :=
  if es.isEmpty then mkConst ``True else
  es.pop.foldr (fun a acc => mkApp2 (mkConst ``And) a acc) es.back!

/-- A proof of the conjunct `a` from `h : e`, by projections; `none` when `a` is not a conjunct of
    `e`. -/
meta partial def conjProj? (h e a : Expr) : MetaM (Option Expr) := do
  if e == a then return some h
  if e.isAppOfArity ``And 2 then
    if let some p ← conjProj? (mkApp3 (mkConst ``And.left) (e.getArg! 0) (e.getArg! 1) h)
        (e.getArg! 0) a then return some p
    return ← conjProj? (mkApp3 (mkConst ``And.right) (e.getArg! 0) (e.getArg! 1) h)
      (e.getArg! 1) a
  return none

/-- A proof of `src → tgt` when every conjunct of `tgt` is `True` or a conjunct of `src`. -/
meta partial def conjImp (src tgt : Expr) : MetaM Expr :=
  withLocalDeclD `h src fun h => do
    let rec go (t : Expr) : MetaM Expr := do
      if t.isConstOf ``True then return mkConst ``True.intro
      if let some p ← conjProj? h src t then return p
      if t.isAppOfArity ``And 2 then
        return mkApp4 (mkConst ``And.intro) (t.getArg! 0) (t.getArg! 1) (← go (t.getArg! 0))
          (← go (t.getArg! 1))
      throwError "conjImp: {t} is not a conjunct"
    mkLambdaFVars #[h] (← go tgt)

/-- `cite g a b` of two conjunctions with common conjuncts `C`, as `C ∧ cite g a' b'`
    (`cite_and_factor`) with `a'`, `b'` the other conjuncts: the term and its proof; `none` without
    common conjuncts. -/
meta def factorConj? (g a b : Expr) : MetaM (Option (Expr × Expr)) := do
  let as := conjAtoms a
  let bs := conjAtoms b
  let cs := as.filter (bs.contains ·)
  if cs.isEmpty then return none
  let as' := as.filter (!cs.contains ·)
  let bs' := bs.filter (!cs.contains ·)
  let C := mkConj cs
  let A' := mkConj as'
  let B' := mkConj bs'
  let iff (x y : Expr) : MetaM Expr := do
    return mkApp4 (mkConst ``Iff.intro) x y (← conjImp x y) (← conjImp y x)
  let hA ← iff a (mkApp2 (mkConst ``And) C A')
  let hB ← iff b (mkApp2 (mkConst ``And) C B')
  let pf := mkAppN (mkConst ``cite_and_factor) #[g, C, a, b, A', B', hA, hB]
  let rhs := mkApp2 (mkConst ``And) C (← mkAppOptM ``cite #[none, g, A', B'])
  return some (rhs, pf)

/-- Whether the applications `a` and `b` of one head have two different literals as one argument
    (two exits to different labels): such applications are merged whole, not into a merge of the
    literals, so that a `match` or a comparison of the literal reads the merge by its condition. -/
meta def litClash (a b : Expr) : Bool :=
  (a.getAppArgs.zip b.getAppArgs).any fun (x, y) => x.isLit && y.isLit && x != y

/-- Pushes `cite g a b` into the heads `a` and `b` share: the normalized term and a proof that
    `cite g a b` equals it (`none` for `rfl`). -/
meta partial def mergeTerm (g a b : Expr) : MetaM (Expr × Option Expr) := do
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  if a == b then
    return (a, some (← mkAppM ``cite_self #[g, a]))
  let mk := do return (← mkAppOptM ``cite #[none, g, a, b], none)
  -- propositions are merged only through shared conjunctions, common conjuncts first: after an
  -- exit merge the branches' path conditions share the path condition before the merge
  if ← isProp a then
    unless a.isAppOfArity ``And 2 && b.isAppOfArity ``And 2 do return ← mk
    if let some (rhs, pf) ← factorConj? g a b then return (rhs, some pf)
  match a, b with
  | .app fa xa, .app fb xb =>
    unless a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs do return ← mk
    if litClash a b then return ← mk
    -- a `match` is not merged into its discriminant: it is read by its merge condition
    if ← isMatcherApp a then return ← mk
    let fty ← whnf (← inferType fa)
    let .forallE _ dom body _ := fty | return ← mk
    unless ← withReducible (isDefEq fty (← whnf (← inferType fb))) do return ← mk
    let (rf, pf) ← mergeTerm g fa fb
    let pf ← match pf with
      | some p => pure p
      | none => mkEqRefl (← mkAppOptM ``cite #[none, g, fa, fb])
    if xa == xb then
      -- `cite g (fa x) (fb x) = cite g fa fb x = rf x`
      let h₁ ← mkAppOptM ``cite_apply #[dom, none, g, fa, fb, xa]
      let h₂ ← mkCongrFun pf xa
      return (mkApp rf xa, some (← mkEqTrans h₁ h₂))
    if body.hasLooseBVars then return ← mk
    let (rx, px) ← mergeTerm g xa xb
    let px ← match px with
      | some p => pure p
      | none => mkEqRefl (← mkAppOptM ``cite #[none, g, xa, xb])
    let h₁ ← mkAppOptM ``cite_app #[dom, body, g, fa, fb, xa, xb]
    let h₂ ← mkCongr pf px
    return (mkApp rf rx, some (← mkEqTrans h₁ h₂))
  | .lam n ta ba bi, .lam _ tb bb _ =>
    unless ← isDefEq ta tb do return ← mk
    withLocalDecl n bi ta fun y => do
      let (r, p) ← mergeTerm g (ba.instantiate1 y) (bb.instantiate1 y)
      let some p := p | return ← mk
      let h₁ ← mkAppM ``cite_fun #[g, a, b]
      let fx ← mkLambdaFVars #[y] r
      let h₂ ← mkFunExt (← mkLambdaFVars #[y] (← instantiateMVars p))
      return (fx, some (← mkEqTrans h₁ h₂))
  | _, _ => mk

/-- Reduces the projections of constructor applications inside `e` (`(a, b).1`, `⟨p⟩.down`). -/
meta def reduceProjs (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun x => do
    let isCtor (y : Expr) : MetaM Bool := do
      let some n := y.getAppFn.constName? | return false
      return (← getEnv).isConstructor n
    if let some n := x.getAppFn.constName? then
      if let some info ← getProjectionFnInfo? n then
        if x.getAppNumArgs > info.numParams then
          if ← isCtor (x.getArg! info.numParams) then
            let y ← whnfR x
            if y != x then return .visit y
    if let .proj _ _ s := x then
      if ← isCtor s then
        let y ← whnfCore x
        if y != x then return .visit y
    return .done x)

/-- Whether `cite g a b` can be normalized by `mergeTerm`. -/
meta def citeNormable (e : Expr) : Bool :=
  !e.hasLooseBVars && match cite? e with
    | some (_, a, b) => a == b || (a.isApp && b.isApp && a.getAppFn == b.getAppFn) ||
        (a.isLambda && b.isLambda)
    | none => false

/-- Normalizes the closed `cite` terms of `e` by `mergeTerm`: the result and a proof that `e`
    equals it (`none` when nothing changed). -/
meta partial def normCitesIn (e : Expr) : MetaM (Expr × Option Expr) := do
  let r ← IO.mkRef (#[] : Array Expr)
  e.forEach fun x => do
    if citeNormable x then unless (← r.get).contains x do r.modify (·.push x)
  for c in ← r.get do
    let some (gc, a, b) := cite? c | continue
    let (res, some p) ← mergeTerm gc a b | continue
    let motive ← withLocalDeclD `x (← inferType c) fun x =>
      mkLambdaFVars #[x] (e.replace fun y => if y == c then some x else none)
    let e₁ := e.replace fun y => if y == c then some res else none
    let p₁ ← mkCongrArg motive p
    let (e₂, p₂) ← normCitesIn e₁
    match p₂ with
    | some p₂ => return (e₂, some (← mkEqTrans p₁ p₂))
    | none => return (e₁, some p₁)
  return (e, none)

/-- Normalizes the configuration and the program of a target `LSym x E k K`: projections of
    literals are reduced and the `cite`s pushed into equal heads. An argument found unchanged is
    recorded in `cache` and not examined again. -/
meta def normSym (cache : IO.Ref LGenCache) (g : MVarId) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``LSym 13 do return g
  let mut g := g
  for i in [11, 9] do
    let t ← instantiateMVars (← g.getType)
    let a := t.getArg! i
    if (← cache.get).normDone.contains a then continue
    let hasCite := (a.find? (·.isAppOf ``cite)).isSome
    if i == 9 && !hasCite then
      cache.modify fun c => { c with normDone := c.normDone.insert a }
      continue
    unless hasCite || (a.find? fun e => e.isProj || e.isAppOf ``Prod.fst ||
        e.isAppOf ``Prod.snd || e.isAppOf ``PLift.down).isSome do
      cache.modify fun c => { c with normDone := c.normDone.insert a }
      continue
    let a₁ ← if i == 11 then reduceProjs a else pure a
    let (a₂, p) ← normCitesIn a₁
    let args := t.getAppArgs
    if p.isNone && a₁ == a then
      cache.modify fun c => { c with normDone := c.normDone.insert a }
    if let some p := p then
      let ty ← inferType a
      let motive ← withLocalDeclD `x ty fun x =>
        mkLambdaFVars #[x] (mkAppN t.getAppFn (args.set! i x))
      let g₁ ← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! i a₁))
      g ← g₁.replaceTargetEq (mkAppN t.getAppFn (args.set! i a₂)) (← mkCongrArg motive p)
    else if a₁ != a then
      g ← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! i a₁))
  return g

/-- The program `A` with `X = A >>= jp` (checked by `factorJoin?`): `X` binds into `jp`, or is
    `jp a`, read as `pure a >>= jp`. -/
meta def asBindInto? (jp X : Expr) : MetaM (Option Expr) := do
  let X := X.headBeta
  if X.isAppOfArity ``Bind.bind 6 then
    if ← withReducible (isDefEq (X.getArg! 5) jp) then return some (X.getArg! 4)
  if X.isApp && X.appFn! == jp then return some (← mkAppM ``Pure.pure #[X.appArg!])
  return none

/-- A join point of the `do` elaborator, `let jp := f; if c then X else Y` with both branches
    ending in `jp`, as `(if c then A else B) >>= f`, with a proof that `if c then X else Y`
    equals it. -/
meta def factorJoin? (f x : Expr) : MetaM (Option (Expr × Expr)) := do
  unless x.isAppOfArity ``ite 5 && f.isLambda do return none
  let some A ← asBindInto? f (x.getArg! 3) | return none
  let some B ← asBindInto? f (x.getArg! 4) | return none
  let c := x.getArg! 1
  let x₁ ← mkAppOptM ``ite #[none, c, x.getArg! 2, ← mkAppM ``Bind.bind #[A, f],
    ← mkAppM ``Bind.bind #[B, f]]
  unless ← isDefEq x x₁ do return none
  let h₀ ← mkAppOptM ``ite_bind_eq #[none, none, none, none, c, x.getArg! 2, A, B, f]
  let y ← mkAppM ``Bind.bind #[← mkAppOptM ``ite #[none, c, x.getArg! 2, A, B], f]
  return some (y, ← mkExpectedTypeHint h₀ (← mkEq x y))

/-- Whether `e` is `cite g a b` merging applications of different constructors, or of one
    constructor at two different literals (`litClash`) (`a` and `b` are constructor applications
    or such merges themselves), a merge that a `match` reads by its
    condition and that is therefore left unnamed. -/
meta partial def ctorMerge (e : Expr) : MetaM Bool := do
  let some (_, a, b) := cite? e | return false
  let env ← getEnv
  let isCtorOrMerge (x : Expr) : MetaM Bool := do
    if let some n := x.getAppFn.constName? then
      if env.isConstructor n then return true
    ctorMerge x
  unless (← isCtorOrMerge a) && (← isCtorOrMerge b) do return false
  return a.getAppFn != b.getAppFn || litClash a b || (cite? a).isSome || (cite? b).isSome

/-- A closed `cite` of two different constructors among the discriminants of the `match` `x`. -/
meta def ctorMergeIn? (x : Expr) : MetaM (Option Expr) := do
  let some mi ← matchMatcherApp? x | return none
  for d in mi.discrs do
    let r ← IO.mkRef (none : Option Expr)
    d.forEach fun e => do
      if (← r.get).isNone && !e.hasLooseBVars && (← ctorMerge e) then r.set (some e)
    if let some c ← r.get then return some c
  return none

/-- Names the merged values and states: every closed `cite` of a non-propositional type left in
    the configuration or the program of the target becomes a fresh variable `m` with the
    hypothesis `cite g a b = m` (SSA naming of the merge), except a merge of two different
    constructors (`ctorMerge`) and a merge of two computations (the program, read by `if`). An
    argument with nothing to name is recorded in `cache` and not examined again. -/
meta def nameMerges (cache : IO.Ref LGenCache) (g : MVarId) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``LSym 13 do return g
  let r ← IO.mkRef (#[] : Array Expr)
  let progTy ← instantiateMVars (← inferType (t.getArg! 9))
  for i in [9, 11] do
    let a := t.getArg! i
    if (← cache.get).nameDone.contains a then continue
    let n₀ := (← r.get).size
    if (a.find? (·.isAppOf ``cite)).isSome then
      a.forEach fun e => do
        if e.isAppOfArity ``cite 4 && !e.hasLooseBVars then
          unless (← ctorMerge e) || (← instantiateMVars (← inferType e)) == progTy do
            unless (← r.get).contains e || (← isProp e) do r.modify (·.push e)
    if (← r.get).size == n₀ then cache.modify fun c => { c with nameDone := c.nameDone.insert a }
  let cs ← r.get
  if cs.isEmpty then return g
  let args := cs.map fun c => ({ expr := c, xName? := `m, hName? := `hm } : GeneralizeArg)
  let (_, g') ← g.generalize args
  return g'

/-- A term of type `ty`, found by instance synthesis (`Inhabited`, `Nonempty`), as a function
    into a witness, or as a constructor applied to witnesses (at most `depth` levels). -/
meta partial def mkWitness? (ty : Expr) (depth : Nat := 5) : MetaM (Option Expr) := do
  if ← isProp ty then return none
  if let some i ← observing? (synthInstance (← mkAppM ``Inhabited #[ty])) then
    return some (← mkAppOptM ``Inhabited.default #[ty, i])
  if let some i ← observing? (synthInstance (← mkAppM ``Nonempty #[ty])) then
    return some (← mkAppOptM ``Classical.ofNonempty #[ty, i])
  if depth == 0 then return none
  let ty' ← whnfD ty
  if let .forallE n d b bi := ty' then
    return ← withLocalDecl n bi d fun y => do
      let some w ← mkWitness? (b.instantiate1 y) (depth - 1) | return none
      return some (← mkLambdaFVars #[y] w)
  let some iname := ty'.getAppFn.constName? | return none
  let some (.inductInfo ii) := (← getEnv).find? iname | return none
  let params := ty'.getAppArgs.extract 0 ii.numParams
  for cn in ii.ctors do
    let ctor := mkAppN (mkConst cn ty'.getAppFn.constLevels!) params
    let r ← observing? do
      let (xs, _, _) ← forallMetaTelescopeReducing (← inferType ctor)
      for x in xs do
        unless ← x.mvarId!.isAssigned do
          let some w ← mkWitness? (← instantiateMVars (← inferType x)) (depth - 1)
            | throwError "no witness"
          x.mvarId!.assign w
      let e ← instantiateMVars (mkAppN ctor xs)
      if e.hasExprMVar then throwError "no witness"
      return e
    if let some e := r then return some e
  return none

/-- Applies the rule `lem` to `g`, synthesizing its `Nonempty` instance arguments by
    `mkWitness?` when instance synthesis fails; `none` when it does not apply. -/
meta def applyRule (g : MVarId) (lem : Name) : MetaM (Option (List MVarId)) := do
  let s ← saveState
  try
    let e ← mkConstWithFreshMVarLevels lem
    let (xs, bis, concl) ← forallMetaTelescopeReducing (← inferType e)
    unless ← isDefEq concl (← g.getType) do
      s.restore
      return none
    let mut goals := #[]
    for (x, bi) in xs.zip bis do
      if ← x.mvarId!.isAssigned then continue
      if bi.isInstImplicit then
        let ty ← instantiateMVars (← inferType x)
        match ← observing? (synthInstance ty) with
        | some i => x.mvarId!.assign i
        | none =>
          unless ty.isAppOfArity ``Nonempty 1 do throwError "no instance"
          let some w ← mkWitness? ty.appArg! | throwError "no witness"
          x.mvarId!.assign (← mkAppM ``Nonempty.intro #[w])
      else goals := goals.push x.mvarId!
    g.assign (mkAppN e xs)
    return some goals.toList
  catch _ =>
    s.restore
    return none

/-- A type `M σ ε κ α` that `e` unfolds to (at most `fuel` unfoldings). -/
meta partial def asM? (e : Expr) (fuel : Nat) : MetaM (Option Expr) := do
  let e := (← instantiateMVars e).headBeta
  if e.isAppOfArity ``M 4 then return some e
  if fuel == 0 then return none
  let some e' ← unfoldDefinition? e | return none
  asM? e'.headBeta (fuel - 1)

/-- For a `match` `x` on the option `d` whose `some` alternative is `f` and whose `none`
    alternative is `M.stuck`: `M.ofOption d >>= f` and a proof that `x` equals it, by cases on
    `d` (each case by definitional unfolding). -/
meta def optionStuckEq? (x d f : Expr) : MetaM (Option (Expr × Expr)) := do
  let some mx ← asM? (← inferType x) 4 | return none
  let ms := mx.getAppArgs
  let mM := mkAppN mx.getAppFn (ms.extract 0 3)
  let dty ← inferType d
  let α := dty.appArg!
  let levelOf (t : Expr) : MetaM (Option Level) := do
    match ← whnf (← inferType t) with
    | .sort (.succ l) => return some l
    | _ => return none
  let some lM ← levelOf ms[3]! | return none
  let some lα ← levelOf α | return none
  -- a discriminant in a lower universe is lifted: `d.map ULift.up` and `fun u => f u.down`
  let lift := !(← isLevelDefEq lM lα)
  let αM := if lift then mkApp (mkConst ``ULift [lM, lα]) α else α
  let toM (o : Expr) : MetaM Expr := do
    if lift then mkAppM ``Option.map #[mkApp (mkConst ``ULift.up [lM, lα]) α, o] else pure o
  let fM ← if lift then withLocalDeclD `u αM fun u => do
      mkLambdaFVars #[u] (mkApp f (mkApp2 (mkConst ``ULift.down [lM, lα]) α u))
    else pure f
  let bindTo (o : Expr) : MetaM Expr := do
    let oM ← mkAppOptM ``M.ofOption ((ms.extract 0 3).map some ++ #[some αM, some (← toM o)])
    mkAppOptM ``Bind.bind #[mM, none, αM, ms[3]!, oM, fM]
  let some rhs ← observing? (bindTo d) | return none
  let motive ← withLocalDeclD `o dty fun o => do
    let xo := x.replace fun e => if e == d then some o else none
    mkLambdaFVars #[o] (← mkEq xo (← bindTo o))
  let hnone ← do
    let ty := (← whnfR (mkApp motive (← mkAppOptM ``Option.none #[dty.appArg!])))
    let some (_, a, b) := ty.eq? | return none
    unless ← isDefEq a b do return none
    mkExpectedTypeHint (← mkEqRefl a) ty
  let hsome ← withLocalDeclD `a dty.appArg! fun a => do
    let ty := (← whnfR (mkApp motive (← mkAppM ``Option.some #[a])))
    let some (_, l, r) := ty.eq? | return none
    unless ← isDefEq l r do return none
    return some (← mkLambdaFVars #[a] (← mkExpectedTypeHint (← mkEqRefl l) ty))
  let some hsome := hsome | return none
  let pf ← mkAppOptM ``Option.casesOn #[dty.appArg!, motive, d, hnone, hsome]
  return some (rhs, pf)

/-- One step on the goal `g`: `none` when `g` is a leaf. -/
meta def lgenStep (cfg : LGenCfg) (tbl : Std.HashMap Name (Array Name)) (st : IO.Ref LGenStats)
    (cache : IO.Ref LGenCache) (g : MVarId) : MetaM (Option (List MVarId)) := g.withContext do
  let t := (← instantiateMVars (← g.getType)).cleanupAnnotations.headBeta

  if t.isForall then
    -- an obligation (a hypothesis with no generator goal after it) is a leaf, left unintroduced
    if (← isProp t.bindingDomain!) && !(t.bindingBody!.find? (·.isAppOf ``LSym)).isSome then
      return none
    let (_, g') ← g.intro1P
    return some [g']
  if t.isAppOfArity ``And 2 then
    return some (← g.apply (mkConst ``And.intro))
  if t.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return some []
  if t.getAppFn.isLambda then
    return some [← g.replaceTargetDefEq t.headBeta]
  let some _ := symProg? t | return none
  let g ← normSym cache g
  let g' ← nameMerges cache g
  if g' != g then return some [g']
  if let some x₀ := symProg? (← instantiateMVars (← g.getType)) then
    let ns ← (← cfg.nameIn x₀.headBeta).filterM fun e => return !e.isFVar && !e.hasLooseBVars
    unless ns.isEmpty do
      let args := ns.map fun c => ({ expr := c, xName? := `σ, hName? := `hs } : GeneralizeArg)
      let (_, g') ← g.generalize args
      return some [g']
  let t ← instantiateMVars (← g.getType)
  let some x := symProg? t | return none
  let x := x.headBeta
  if x.isLet then
    let x' := x.letBody!.instantiate1 x.letValue!
    if let some (y, h) ← factorJoin? x.letValue! x' then
      return some [← replaceSymProg g t y h]
    return some [← replaceSymProgDefEq g t x']
  if x.getAppFn.isLambda then
    return some [← replaceSymProgDefEq g t x.headBeta]
  if x.isAppOfArity ``ite 5 then
    match ← decideWithProof? (x.getArg! 1) with
    | some (b, h) =>
      let pf ← mkAppM (if b then ``ite_pos_eq else ``ite_neg_eq)
        #[x.getArg! 2, x.getArg! 3, x.getArg! 4, h]
      return some [← replaceSymProg g t (if b then x.getArg! 3 else x.getArg! 4) pf]
    | none =>
      let isStuck (e : Expr) : Bool := e.getAppFn.isConstOf ``M.stuck
      for (lem, b) in [(``sym_iteStuck_M, x.getArg! 4), (``sym_stuckIte_M, x.getArg! 3)] do
        if isStuck b then
          if let some gs ← tryApply g (← mkConstWithFreshMVarLevels lem) then return some gs
      st.modify fun s => { s with merges := s.merges + 1 }
      if let some gs ← tryApply g (← mkConstWithFreshMVarLevels ``sym_ite_M) then
        return some gs
      return some (← g.apply (← mkConstWithFreshMVarLevels ``sym_ite))
  if x.isAppOfArity ``dite 5 then
    match ← decideWithProof? (x.getArg! 1) with
    | some (b, h) =>
      let lem := if b then ``dif_pos else ``dif_neg
      let pf ← mkAppOptM lem #[x.getArg! 1, x.getArg! 2, h, none, x.getArg! 3, x.getArg! 4]
      return some [← replaceSymProg g t (← whnfCore (mkApp (x.getArg! (if b then 3 else 4)) h)) pf]
    | none =>
      st.modify fun s => { s with splits := s.splits + 1 }
      return some (← g.apply (← mkConstWithFreshMVarLevels ``sym_dite_split))
  if ← isMatcherApp x then
    match ← capped reduceCap (reduceMatcher? x) with
    | some (.reduced x') => return some [← replaceSymProgDefEq g t x'.headBeta]
    | _ =>
      -- an option match whose `none` alternative is `M.stuck`
      if let some mi ← matchMatcherApp? x then
        if mi.discrs.size == 1 && mi.alts.size == 2 then
          let d := mi.discrs[0]!
          if (← whnfR (← inferType d)).isAppOf ``Option &&
              !(x.getAppFn.isConstOf ``M.ofOption.match_1) then
            let some f := (← lambdaTelescope mi.alts[0]! fun ys b => do
                if ys.size == 1 then return some (← mkLambdaFVars ys b) else return none)
              | pure ()
            if let some (lhs, pf) ← optionStuckEq? x d f then
              return some [← replaceSymProg g t lhs pf]
      -- a match on a merge of two constructors: the merge on its condition
      if let some c ← ctorMergeIn? x then
        if let some (gc, a, b) := cite? c then
          let F ← withLocalDeclD `z (← inferType c) fun z =>
            mkLambdaFVars #[z] (x.replace fun e => if e == c then some z else none)
          -- each side is a `match` on a constructor: reduced here (definitionally), so that the
          -- sides do not share the matcher head into which `normSym` would push the merge back
          let side (z : Expr) : MetaM Expr := do
            let e := (mkApp F z).headBeta
            match ← capped reduceCap (reduceMatcher? e) with
            | some (.reduced e') => return e'.headBeta
            | _ => return e
          let y ← mkAppOptM ``cite #[none, gc, ← side a, ← side b]
          let pf ← mkExpectedTypeHint (← mkAppM ``cite_map #[gc, F, a, b]) (← mkEq x y)
          st.modify fun s => { s with flagMerges := s.flagMerges + 1 }
          return some [← replaceSymProg g t y pf]
      st.modify fun s => { s with splits := s.splits + 1 }
      return some (← Split.splitMatch g x)
  let fn := x.getAppFn
  -- a loop: no rule reads `iter`, and unfolding its fixpoint equation does not terminate
  if fn.isConstOf ``iter then
    throwError "lwp_vcgen: loops (`iter`) are not supported"
  -- a primitive whose data argument evaluates is unfolded, so its branch is known
  if let some n := fn.constName? then
    if (n == ``M.ofOption || n == ``M.check || n == ``M.assume) && x.getAppNumArgs == 5 then
      let arg := x.getArg! (if n == ``M.ofOption then 4 else 3)
      let r := (← capped reduceCap (whnfD arg)).getD arg
      if r.isAppOf ``Option.some || r.isAppOf ``Option.none || r.isConstOf ``Bool.true ||
          r.isConstOf ``Bool.false then
        if let some x' ← unfoldDefinition? x then
          return some [← replaceSymProgDefEq g t x'.headBeta]
  if let some n := fn.constName? then
    for lem in tbl.getD n #[] do
      if let some gs ← applyRule g lem then return some gs
    if let some eqn ← getUnfoldEqnFor? n (nonRec := true) then
      let eq ← mkConstWithFreshMVarLevels eqn
      let (xs, _, ty) ← forallMetaTelescopeReducing (← inferType eq)
      if let some (_, lhs, rhs) := ty.eq? then
        if ← isDefEq lhs x then
          let rhs ← instantiateMVars rhs
          return some [← replaceSymProg g t rhs.headBeta (← instantiateMVars (mkAppN eq xs))]
    if let some x' ← unfoldDefinition? x then
      return some [← replaceSymProgDefEq g t x'.headBeta]
  return none

/-- Runs the layered generator on `todo`, returning the leaf goals. -/
meta partial def lgenLoop (cfg : LGenCfg) (tbl : Std.HashMap Name (Array Name))
    (st : IO.Ref LGenStats) (cache : IO.Ref LGenCache) (todo : List MVarId)
    (leaves : Array MVarId) : MetaM (Array MVarId) := do
  match todo with
  | [] => return leaves
  | g :: rest =>
    if ← g.isAssigned then return ← lgenLoop cfg tbl st cache rest leaves
    let s ← st.get
    if s.steps > cfg.bound then throwError "lwp_vcgen: more than {cfg.bound} rule applications"
    st.set { s with steps := s.steps + 1 }
    match ← lgenStep cfg tbl st cache g with
    | none => lgenLoop cfg tbl st cache rest (leaves.push g)
    | some gs => lgenLoop cfg tbl st cache (gs ++ rest) leaves

/-- Runs the layered generator on `g` with the options `cfg`: the leaf goals and the counters. -/
meta def runLWPVCGen (cfg : LGenCfg) (g : MVarId) : MetaM (List MVarId × LGenStats) := do
  let st ← IO.mkRef ({} : LGenStats)
  let leaves ← lgenLoop cfg (← symTable cfg.havoc) st (← IO.mkRef {}) [g] #[]
  return (leaves.toList, ← st.get)

/-- `lwp_vcgen` runs the layered generator on the main goal `LSym x E k K`; `lwp_vcgen havoc`
    forgets the written states. -/
syntax (name := lwpVCGen) "lwp_vcgen" (&" havoc")? : tactic

@[tactic lwpVCGen] meta def evalLWPVCGen : Tactic := fun stx => withMainContext do
  let (leaves, _) ← runLWPVCGen { havoc := !stx[1].isNone } (← getMainGoal)
  replaceMainGoal leaves

end -- public section

end Strata.Semantics.Monadic.Layered
