/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.StmtSemanticsProps
public import Strata.Transform.CoreTransform
import all Strata.Transform.CoreTransform
import all Strata.Languages.Core.CoreGen
import all Strata.Languages.Core.Procedure
public import Strata.Languages.Core.CoreGenProps
import Init.Internal.Order.While
public import Strata.Languages.Core.StatementSemantics
import Strata.Languages.Core.ExpressionsProps
import Strata.DL.Imperative.CFGSemanticsProps
import Strata.DL.Imperative.CmdSemanticsProps
import Strata.Util.ListUtilsProps
import Strata.Util.StringProps
import Strata.Languages.Core.ProgramProps
public import Strata.Languages.Core.MarkerLabels
import all Strata.Languages.Core.MarkerLabels

public section

/-! # Transformation-generic store helpers

Small, transformation-agnostic store lemmas shared across the
structured-to-unstructured passes (`projectStore_undef_at`).  They depend only on
the base statement semantics, so they sit below every pass-specific correctness
proof.

`Core.Transform.recordIdentPrefixes_run` and `Core.Transform.withClaimedPrefixes_run` reduce a
successful run of a pass that records or claims name prefixes to a run of the pass itself, with
the same declarations (`Core.Transform.withClaimedPrefixes_run_check` also gives the answer the
pass is told and the factory it starts from); `Core.Transform.recordIdentPrefixes_run_of_run`
goes the other way.
`Core.Transform.Post.recordIdentPrefixes` and `Core.Transform.Post.withClaimedPrefixes` carry a
property of the output program through recording, when recording keeps it. Pipeline-phase
correctness proofs use them.
`Core.Transform.liftDiag_ok`: a successful `liftDiag e` returns the value `e` holds and keeps the
state.

`Core.Transform.genArgExprIdentsTrip_run` and `genOutExprIdentsTrip_run` describe a successful
run of the generators of argument and output names, and `createInitCmds_definedVars` and
`createInitVarCmds_definedVars` the names the `init`s built by `createInitCmds` and
`createInitVarCmds` define. `createInitCmds_run` and `createInitCmds_run'` run those `init`s
over fresh distinct names, binding each to its expression's value, and `createHavocCmds_run`
runs the havocs `createHavocCmds` builds to any positional update of their variables. -/

namespace Imperative

variable {P : PureExpr}

/-! ## Store helpers -/

/-- `projectStore` reverts to `none` on parent-undefined keys. -/
theorem projectStore_undef_at {P : PureExpr}
    {σ_parent σ_inner : SemanticStore P} {x : P.Ident}
    (h : σ_parent x = none) :
    projectStore σ_parent σ_inner x = none := by
  unfold projectStore
  simp [h]

end Imperative

/-! # Core Transform — Theorems

Properties of the per-call-site opaque types of `freshenTypeArgsSubst` in
`Strata.Transform.CoreTransform`, and of the successful runs of the generic runners
(`Post m Q`: every successful run of `m` returns a value satisfying `Q`; `PostGen P m Q`: every
successful run of `m` from a generator state satisfying `P` ends with a value and a generator
state satisfying `Q`). Key results:

- `runProgram_post` — `runProgram f p` replaces each structured procedure body by the result
  of a run of `runStmtsRec f` on it when that run reports a change, keeps a CFG body when its
  rewrite reports no change (`DeclStep`, `runCFGCmds_keep`), and reports a
  change exactly when one of these runs does.
- `runProgramUntil_post` — `runProgramUntil f p (some n)` keeps any invariant that each pass
  keeps, and returns a program of measure zero when the measure of `p` is below `n` and each
  pass lowers the measure when it reports a change and returns measure zero otherwise.
- `runProgram_postGen`, `runProgramUntil_postGen` — the same, following the generator state,
  so that a transformation can show that the names it draws in different passes differ; the
  two results above are their instances.
- `runProgramUntil_bodyRel` — iterating a rewrite of procedure bodies relates each structured
  body to the one it returns (`Decl.BodyRel`), by a relation that one pass extends from a
  well-formed generator state, and leaves a measure of the bodies (`declBodyMeasure`) at zero.
- `Post.forIn_list`, `Post.forIn_loop`, `Post.mapM`, `Post.flatMapM`, `Post.filterMapM` —
  `Post` through `for` loops over lists, `while` loops (with a decreasing measure), `mapM`,
  `flatMapM` and `filterMapM`.
- `Good I m` — every successful run of `m` from a state satisfying `I` ends in one satisfying `I`
  and keeps the generator's names; it is closed under the monad operations, `mapM`, `flatMapM` and
  `for` loops, and holds of a lifted generator computation that keeps the generator well formed
  (`GenOK`, `Good.lift`), and so are the generic runners (`Good.runStmtsRecTyped`,
  `Good.runProgramTyped`, `Good.runProgramUntilTyped`, `Good.withClaimedPrefixes`);
  `withClaimedPrefixes_runProgramUntil_factory` gives that a phase of that shape keeps the
  factory.
  `forIn_inv` carries an invariant of the whole state through a `for` loop whose steps all
  continue.

- `freshenTypeArgsSubst_fresh` — every type in the substitution's range is a
  nullary type constant with a fresh `<prefix>_<n>` name, present in the output
  generator state and absent from the input's.
- `freshenTypeArgsSubst_disjoint` — two successive call sites draw disjoint
  ranges, so facts about one call's types say nothing about another's.
- `freshenTypeArgsSubst_empty` — monomorphic callees (`typeArgs = []`) yield
  `Subst.empty` without touching the generator.
- `callElimTemps_spec` — the argument, output and `old` temporaries call elimination draws for
  one call are pairwise distinct, new to the generator, and none is in `taken`, the program's
  variable names, so initializing them overwrites no program variable; `mapM_fresh_spec` and
  `fresh_names_append` are the freshness facts it rests on, for names with any property `Q`.

The theorems are generic in the prefix string; call elimination and procedure
inlining instantiate it with `Core.CallElim.callElimTyPrefix` and
`Core.ProcedureInlining.inlineTyPrefix`.
The counter does not ingest existing program identifiers, so both passes give the
generator the program's internal names that start with the prefix, type parameters and type
variables included (`Program.takenWithPrefix`), and a drawn name among them is drawn again.
-/

namespace Core
namespace Transform

/-! ## Monad plumbing for `CoreTransformM`

`CoreTransformM = ExceptT Err (StateM CoreTransformState)`, so a computation
applied to a state `σ` returns an `(Except Err _) × CoreTransformState` pair.
The lemmas here expose the facts about `pure`, `throw`, `>>=`, and `Except.ok`
pair equalities that transform-correctness proofs need — letting them treat the
effectful sub-computations (`genLiftVar`, `mapM`, `capturedVars`, …) as opaque. -/

/-- Running `pure v` from state `σ` yields `.ok v` with `σ` unchanged. -/
theorem pure_apply {α : Type} (v : α) (σ : CoreTransformState) :
    (pure v : CoreTransformM α) σ = (Except.ok v, σ) := rfl

/-- Running `throw e` from state `σ` yields `.error e` with `σ` unchanged. -/
theorem throw_apply {α : Type} (e : Err) (σ : CoreTransformState) :
    (throw e : CoreTransformM α) σ = (Except.error e, σ) := rfl

/-- Inversion for a successful `>>=` run: if `(x >>= k) σ` returns `.ok b`, then
`x` first ran to some `.ok a` at an intermediate state `σ2`, and `k a` ran from
`σ2` to `.ok b`. -/
theorem bind_ok_inv {α β : Type} (x : CoreTransformM α) (k : α → CoreTransformM β)
    {σ σ' : CoreTransformState} {b : β}
    (h : (x >>= k) σ = (Except.ok b, σ')) :
    ∃ a σ2, x σ = (Except.ok a, σ2) ∧ k a σ2 = (Except.ok b, σ') := by
  rcases hx : x σ with ⟨r, σ2⟩
  cases r with
  | ok a =>
    refine ⟨a, σ2, rfl, ?_⟩
    have hred : (x >>= k) σ = k a σ2 := by
      simp only [bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont, hx]
    rw [hred] at h; exact h
  | error e =>
    exfalso
    have hred : (x >>= k) σ = (Except.error e, σ2) := by
      simp only [bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont, hx, pure, StateT.pure]
    rw [hred] at h
    injection h with he _
    nomatch he

/-- Injectivity of `(Except.ok _, _)` pairs: from
`(Except.ok a, s) = (Except.ok b, t)` recover `a = b ∧ s = t`. -/
theorem ok_pair_inj {ε α σT : Type} {a b : α} {s t : σT}
    (h : ((@Except.ok ε α a), s) = (Except.ok b, t)) : a = b ∧ s = t := by
  simp only [Prod.mk.injEq, Except.ok.injEq] at h
  exact h

/-- A successful run of `liftDiag e` leaves the state alone and returns the value `e` holds. -/
theorem liftDiag_ok {α : Type} {e : Except Strata.Message α} {σ σ' : CoreTransformState} {a : α}
    (h : (liftDiag e) σ = (.ok a, σ')) : e = .ok a ∧ σ' = σ := by
  cases e with
  | error m => cases h
  | ok v =>
    obtain ⟨rfl, rfl⟩ := ok_pair_inj h
    exact ⟨rfl, rfl⟩

/-- `get` returns the state. -/
theorem get_apply (σ : CoreTransformState) :
    (MonadState.get : CoreTransformM CoreTransformState) σ = (.ok σ, σ) := rfl

/-- A successful run of a lifted generator computation runs it on the generator state. -/
theorem liftM_run {α : Type} {m : CoreGenM α} {σ σ' : CoreTransformState} {a : α}
    (h : (liftM m : CoreTransformM α) σ = (.ok a, σ')) :
    ∃ γ', m σ.genState = (a, γ') ∧ σ' = { σ with genState := γ' } := by
  obtain ⟨rfl, rfl⟩ := ok_pair_inj h
  exact ⟨_, rfl, rfl⟩

/-- `set s` replaces the state by `s`. -/
theorem set_apply (s σ : CoreTransformState) :
    (MonadStateOf.set s : CoreTransformM PUnit) σ = (.ok PUnit.unit, s) := rfl

/-- A successful run of a lifted `Except` computation keeps the state. -/
theorem liftExcept_run {α : Type} {e : Except Err α} {σ σ' : CoreTransformState} {a : α}
    (h : (liftM e : CoreTransformM α) σ = (.ok a, σ')) : σ' = σ := by
  cases e with
  | error => cases h
  | ok v => exact (ok_pair_inj h).2.symm

/-- A successful run of `modify g` ends in `g` of the state. -/
theorem modify_run {g : CoreTransformState → CoreTransformState} {σ σ' : CoreTransformState}
    {a : PUnit} (h : (modify g : CoreTransformM PUnit) σ = (.ok a, σ')) : σ' = g σ :=
  (ok_pair_inj h).2.symm

/-! ## Successful runs

`Post m Q` says that every successful run of `m`, from any state, returns a value satisfying
`Q`.  It ignores the state, so a property of the values a statement-level transformation
returns carries through `runStmtsRec`, `runProgram` and `runProgramUntil` (`runProgram_post`,
`runProgramUntil_post`). -/

/-- Every successful run of `m`, from any state, returns a value satisfying `Q`. -/
@[expose] def Post {α : Type} (m : CoreTransformM α) (Q : α → Prop) : Prop :=
  ∀ σ a σ', m σ = (Except.ok a, σ') → Q a

/-- A run of `pure a` returns `a`. -/
theorem Post.pure {α : Type} {a : α} {Q : α → Prop} (h : Q a) :
    Post (Pure.pure a : CoreTransformM α) Q :=
  fun _ _ _ hr => (ok_pair_inj hr).1 ▸ h

/-- A failing computation has no successful run. -/
theorem Post.throw {α : Type} {e : Err} {Q : α → Prop} :
    Post (MonadExcept.throw e : CoreTransformM α) Q :=
  fun σ _ _ hr => by rw [throw_apply] at hr; cases hr

/-- A run of `liftDiag e` returns the value `e` holds. -/
theorem Post.liftDiag {α : Type} {e : Except Strata.Message α} :
    Post (Transform.liftDiag e) fun a => e = .ok a := by
  unfold Transform.liftDiag
  split
  · exact Post.pure rfl
  · exact Post.throw

/-- Every successful run returns a value satisfying `True`. -/
theorem Post.true {α : Type} (m : CoreTransformM α) : Post m fun _ => True :=
  fun _ _ _ _ => trivial

/-- A run of `x >>= f` returns a value with `Q` when `x` returns values with `Q₁` and `f` maps
    each such value to a computation returning values with `Q`. -/
theorem Post.bind {α β : Type} {x : CoreTransformM α} {f : α → CoreTransformM β}
    {Q₁ : α → Prop} {Q : β → Prop} (hx : Post x Q₁) (hf : ∀ a, Q₁ a → Post (f a) Q) :
    Post (x >>= f) Q := fun _ _ _ h =>
  have ⟨a, _, ha, hk⟩ := bind_ok_inv x f h
  hf a (hx _ _ _ ha) _ _ _ hk

/-- A computation returning values with `Q` returns values with any weaker property. -/
theorem Post.mono {α : Type} {m : CoreTransformM α} {Q Q' : α → Prop} (h : Post m Q)
    (himp : ∀ a, Q a → Q' a) : Post m Q' :=
  fun _ _ _ hr => himp _ (h _ _ _ hr)

/-- A `for` loop over `l` returns a value with `Q` when its state satisfies `I rest` before the
    elements `rest` remain, each step from such a state yields one satisfying `I` on the
    remaining elements or stops with one satisfying `Q`, and `I []` implies `Q`. -/
theorem Post.forIn {α β : Type} {I : List α → β → Prop} {Q : β → Prop}
    {f : α → β → CoreTransformM (ForInStep β)} (hend : ∀ b, I [] b → Q b)
    (hstep : ∀ x rest b, I (x :: rest) b → Post (f x b) fun
      | .yield b' => I rest b'
      | .done b' => Q b') :
    ∀ (l : List α) (b : β), I l b → Post (forIn l b f) Q
  | [], _, hb => (List.forIn_nil (m := CoreTransformM)).symm ▸ Post.pure (hend _ hb)
  | x :: l, b, hb => (List.forIn_cons f x l b).symm ▸ Post.bind (hstep x l b hb) fun
    | .done _, hc => Post.pure hc
    | .yield c, hc => Post.forIn hend hstep l c hc

/-- A `while` loop returns a value with `Q` when every step from a state satisfying `I` either
    stops with a value satisfying `Q` or continues from a state satisfying `I` whose measure `μ`
    is smaller. -/
theorem Post.loop {β : Type} {f : Unit → β → CoreTransformM (ForInStep β)} (μ : β → Nat)
    {I Q : β → Prop}
    (hf : ∀ b, I b → Post (f () b) fun
      | .done b' => Q b'
      | .yield b' => I b' ∧ μ b' < μ b) :
    ∀ b, I b → Post (Lean.Loop.forIn Lean.Loop.mk b f) Q := by
  suffices h : ∀ n b, μ b < n → I b → Post (Lean.Loop.forIn Lean.Loop.mk b f) Q from
    fun b hb => h _ b (Nat.lt_succ_self _) hb
  intro n
  induction n with
  | zero => intro b h; omega
  | succ n ih =>
    intro b hlt hb
    rw [Lean.Loop.forIn_eq_of_monadTail]
    refine Post.bind (hf b hb) fun r hr => ?_
    cases r with
    | done b' => exact Post.pure hr
    | yield b' => exact ih b' (by have := hr.2; omega) hr.1

/-- `for x in xs` preserves an invariant `I` of its accumulator: if `I init` holds and,
    for every element `x` of `xs` and accumulator `b` with `I b`, every successful run of
    the body returns a step whose accumulator satisfies `I`, every successful run of the
    loop returns an accumulator satisfying `I`. -/
theorem Post.forIn_list {α β : Type} (xs : List α) {init : β}
    {f : α → β → CoreTransformM (ForInStep β)} (I : β → Prop) (hinit : I init)
    (hstep : ∀ x ∈ xs, ∀ b, I b → Post (f x b) (fun r => I r.value)) :
    Post (ForIn.forIn xs init f) I := by
  induction xs generalizing init with
  | nil => exact .pure hinit
  | cons x _ ih =>
    rw [List.forIn_cons]
    exact .bind (hstep x (.head _) _ hinit) fun
      | .done _, hr => .pure hr
      | .yield _, hr => ih hr fun y hy => hstep y (.tail _ hy)

/-- If, for every element `x` of `xs`, every successful run of `f x` returns `none` or a
    value satisfying `P`, every successful run of `xs.filterMapM f` returns a list whose
    elements all satisfy `P`. -/
theorem Post.filterMapM {α β : Type} (xs : List α) {f : α → CoreTransformM (Option β)}
    (P : β → Prop) (hf : ∀ x ∈ xs, Post (f x) (fun o => ∀ y, o = some y → P y)) :
    Post (xs.filterMapM f) (fun ys => ∀ y ∈ ys, P y) := by
  induction xs with
  | nil => exact .pure nofun
  | cons x _ ih =>
    rw [List.filterMapM_cons]
    have hrest := ih fun y hy => hf y (.tail _ hy)
    exact .bind (hf x (.head _)) fun
      | none, _ => hrest
      | some _, _ => .bind hrest fun _ _ => .pure (by grind)

/-- If every successful run of `f x` returns a value related to `x` by `R`, every
    successful run of `xs.mapM f` returns a list related to `xs` elementwise by `R`
    (`List.Rel₂ R`). -/
theorem Post.mapM {α β : Type} {f : α → CoreTransformM β} (R : α → β → Prop)
    (hf : ∀ x, Post (f x) (R x)) :
    ∀ xs : List α, Post (xs.mapM f) (List.Rel₂ R xs) := fun xs => by
  induction xs with
  | nil => exact .pure .nil
  | cons x xs ih =>
    simp only [List.mapM_cons, bind_pure_comp]
    exact .bind (hf x) fun y hy => .bind ih fun _ hys => .pure (.cons hy hys)

/-- If every successful run of `f x` returns a list related to `x` by `R`, every successful run
    of `xs.flatMapM f` returns the concatenation of lists related to `xs` elementwise by `R`. -/
theorem Post.flatMapM {α β : Type} {f : α → CoreTransformM (List β)} (R : α → List β → Prop)
    (hf : ∀ x, Post (f x) (R x)) :
    ∀ xs : List α, Post (xs.flatMapM f) fun ys => ∃ yss, List.Rel₂ R xs yss ∧ ys = yss.flatten
  | [] => by rw [List.flatMapM_nil]; exact .pure ⟨[], .nil, rfl⟩
  | x :: xs => by
    rw [List.flatMapM_cons]
    exact .bind (hf x) fun y hy => .bind (Post.flatMapM R hf xs) fun _ ⟨yss, hrel, h⟩ =>
      .pure ⟨y :: yss, .cons hy hrel, by rw [h]; rfl⟩

/-- A `while` loop (`Loop.forIn`): let `I init` hold, and let every successful run of an
    iteration from an accumulator `b` with `I b` either stop with an accumulator
    satisfying `J`, or continue with an accumulator satisfying `I` whose measure `μ` is
    smaller than `μ b`.  Then every successful run of the loop returns an accumulator
    satisfying `J`. -/
theorem Post.forIn_loop {β : Type} {init : β}
    {f : Unit → β → CoreTransformM (ForInStep β)} (I J : β → Prop) (μ : β → Nat)
    (hinit : I init)
    (hstep : ∀ b, I b → Post (f () b) (fun r => match r with
      | .done b' => J b'
      | .yield b' => I b' ∧ μ b' < μ b)) :
    Post (ForIn.forIn Lean.Loop.mk init f) J := by
  have hne : Nonempty β := ⟨init⟩
  suffices H : ∀ n b, μ b = n → I b → Post (repeatM (fun b => do
      match ← f () b with
      | .done i => .pure (.inr i)
      | .yield i => .pure (.inl i)) b) J from
    H _ _ rfl hinit
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b hμ hb
    rw [repeatM.Internal.eq_of_monadTail]
    exact .bind (Q₁ := fun x => match x with | .inl a => I a ∧ μ a < μ b | .inr c => J c)
      (.bind (hstep b hb) fun r hr => by cases r <;> exact .pure hr) fun
        | .inl a, hr => ih _ (hμ ▸ hr.2) a rfl hr.1
        | .inr _, hr => .pure hr

/-! ## Successful runs and the generator state

`PostGen P m Q` says that every successful run of `m` from a state whose generator state
satisfies `P` returns a value `a` in a state whose generator state `γ'` satisfies `Q a γ'`.
`Post m Q` is its instance ignoring the generator (`Post.of_postGen`).  Tracking the generator
lets a transformation show that the names it draws in different runs differ: a run moves the
generator state to one that extends it (`GenLe`), having drawn every name it had drawn. -/

/-- Every successful run of `m` from a state whose generator state satisfies `P` returns a value
    `a` in a state whose generator state `γ'` satisfies `Q a γ'`. -/
@[expose] def PostGen {α : Type} (P : CoreGenState → Prop) (m : CoreTransformM α)
    (Q : α → CoreGenState → Prop) : Prop :=
  ∀ σ a σ', P σ.genState → m σ = (Except.ok a, σ') → Q a σ'.genState

/-- A run of `pure a` returns `a` in the generator state it starts in. -/
theorem PostGen.pure {α : Type} {a : α} {P : CoreGenState → Prop} {Q : α → CoreGenState → Prop}
    (h : ∀ γ, P γ → Q a γ) : PostGen P (Pure.pure a : CoreTransformM α) Q :=
  fun _ _ _ hP hr => by obtain ⟨rfl, rfl⟩ := ok_pair_inj hr; exact h _ hP

/-- A failing computation has no successful run. -/
theorem PostGen.throw {α : Type} {e : Err} {P : CoreGenState → Prop}
    {Q : α → CoreGenState → Prop} : PostGen P (MonadExcept.throw e : CoreTransformM α) Q :=
  fun σ _ _ _ hr => by rw [throw_apply] at hr; cases hr

/-- A run of `x >>= f` ends with `Q` when `x` ends with `Q₁ a` and `f a` runs from there to
    `Q`. -/
theorem PostGen.bind {α β : Type} {x : CoreTransformM α} {f : α → CoreTransformM β}
    {P : CoreGenState → Prop} {Q₁ : α → CoreGenState → Prop} {Q : β → CoreGenState → Prop}
    (hx : PostGen P x Q₁) (hf : ∀ a, PostGen (Q₁ a) (f a) Q) : PostGen P (x >>= f) Q :=
  fun _ _ _ hP h =>
    have ⟨a, _, ha, hk⟩ := bind_ok_inv x f h
    hf a _ _ _ (hx _ _ _ hP ha) hk

/-- Strengthening the precondition and weakening the postcondition. -/
theorem PostGen.mono {α : Type} {m : CoreTransformM α} {P P' : CoreGenState → Prop}
    {Q Q' : α → CoreGenState → Prop} (h : PostGen P m Q) (hP : ∀ γ, P' γ → P γ)
    (hQ : ∀ a γ, Q a γ → Q' a γ) : PostGen P' m Q' :=
  fun _ _ _ hP' hr => hQ _ _ (h _ _ _ (hP _ hP') hr)

/-- The generator state `γ'` extends `γ`: it has drawn every name `γ` has, and is well formed
    when `γ` is. -/
@[expose] def GenLe (γ γ' : CoreGenState) : Prop :=
  (γ.WF → γ'.WF) ∧ ∀ x ∈ γ.generated, x ∈ γ'.generated

/-- Every generator state extends itself. -/
theorem GenLe.refl (γ : CoreGenState) : GenLe γ γ := ⟨id, fun _ h => h⟩

/-- Extending generator states twice extends them. -/
theorem GenLe.trans {γ₁ γ₂ γ₃ : CoreGenState} (h₁ : GenLe γ₁ γ₂) (h₂ : GenLe γ₂ γ₃) :
    GenLe γ₁ γ₃ := ⟨fun h => h₂.1 (h₁.1 h), fun x hx => h₂.2 x (h₁.2 x hx)⟩

/-- A computation runs from every generator state satisfying `P` to `Q` when it does from each
    such state `γ`, fixed. -/
theorem PostGen.of_forall {α : Type} {m : CoreTransformM α} {P : CoreGenState → Prop}
    {Q : α → CoreGenState → Prop} (h : ∀ γ, P γ → PostGen (· = γ) m Q) : PostGen P m Q :=
  fun _ _ _ hP hr => h _ hP _ _ _ rfl hr

/-- A change of the state that keeps the generator state keeps it. -/
theorem PostGen.modify {g : CoreTransformState → CoreTransformState}
    (hg : ∀ σ, (g σ).genState = σ.genState) {P : CoreGenState → Prop}
    {Q : Unit → CoreGenState → Prop} (h : ∀ γ, P γ → Q () γ) :
    PostGen P (modify g : CoreTransformM Unit) Q :=
  fun σ _ _ hP hr => by
    obtain ⟨rfl, rfl⟩ := ok_pair_inj (show (Except.ok (), g σ) = _ from hr)
    rw [hg]
    exact h _ hP

/-- A `for` loop over `l` ends with `Q` when it starts from a generator state satisfying
    `I l b`, each step from a state satisfying `I` on the elements left either continues to one
    satisfying `I` on the remaining elements or stops with `Q`, and `I []` implies `Q`. -/
theorem PostGen.forIn {α β : Type} {I : List α → β → CoreGenState → Prop}
    {Q : β → CoreGenState → Prop} {f : α → β → CoreTransformM (ForInStep β)}
    (hend : ∀ b γ, I [] b γ → Q b γ)
    (hstep : ∀ x rest b, PostGen (I (x :: rest) b) (f x b) fun r γ => match r with
      | .yield b' => I rest b' γ
      | .done b' => Q b' γ) :
    ∀ (l : List α) (b : β), PostGen (I l b) (forIn l b f) Q
  | [], _ => (List.forIn_nil (m := CoreTransformM)).symm ▸ PostGen.pure (hend _)
  | x :: l, b => (List.forIn_cons f x l b).symm ▸ PostGen.bind (hstep x l b) fun
    | .done _ => PostGen.pure fun _ h => h
    | .yield c => PostGen.forIn hend hstep l c

/-- A computation's successful runs from every state satisfy `Q` when they do from every
    generator state. -/
theorem Post.of_postGen {α : Type} {m : CoreTransformM α} {Q : α → Prop}
    (h : PostGen (fun _ => True) m fun a _ => Q a) : Post m Q :=
  fun σ a σ' hr => h σ a σ' trivial hr

/-- A computation whose successful runs satisfy `Q` runs from every generator state to `Q`. -/
theorem Post.postGen {α : Type} {m : CoreTransformM α} {Q : α → Prop} (h : Post m Q)
    (P : CoreGenState → Prop) : PostGen P m fun a _ => Q a :=
  fun σ a σ' _ hr => h σ a σ' hr

/-! ## Invariants of the whole state

`Good I m` says that every successful run of `m` from a state satisfying `I` ends in a state
satisfying `I`, and that its generator keeps its names; `GenOK m` says that the generator
computation `m` keeps the generator well formed and its names.  Both are closed under the monad
operations, and a lifted generator computation with `GenOK` is `Good` for an invariant that
asks the generator to be well formed and depends on nothing else of it (`Good.lift`). -/

/-- A generator computation that keeps the generator well formed and its names. -/
@[expose] def GenOK {α : Type} (m : CoreGenM α) : Prop :=
  ∀ γ, γ.WF → (m γ).2.WF ∧ γ.generated ⊆ (m γ).2.generated

/-- `pure` keeps the generator. -/
theorem GenOK.pure {α : Type} (a : α) : GenOK (Pure.pure a : CoreGenM α) :=
  fun _ h => ⟨h, fun _ hx => hx⟩

/-- `GenOK` is closed under `>>=`. -/
theorem GenOK.bind {α β : Type} {x : CoreGenM α} {f : α → CoreGenM β} (hx : GenOK x)
    (hf : ∀ a, GenOK (f a)) : GenOK (x >>= f) := fun γ h => by
  have ⟨h1, s1⟩ := hx γ h
  have ⟨h2, s2⟩ := hf (x γ).1 _ h1
  exact ⟨h2, fun _ hy => s2 (s1 hy)⟩

/-- `GenOK` is closed under `List.mapM`. -/
theorem GenOK.mapM {α β : Type} {f : α → CoreGenM β} (hf : ∀ a, GenOK (f a)) :
    ∀ xs : List α, GenOK (xs.mapM f)
  | [] => GenOK.pure _
  | x :: xs => by
    rw [List.mapM_cons]
    exact .bind (hf x) fun _ => .bind (GenOK.mapM hf xs) fun _ => .pure _

/-- Drawing a name keeps the generator well formed and its names. -/
theorem GenOK.gen (pf : CoreIdent) : GenOK (CoreGenState.gen pf) := fun γ h => by
  have hwf := CoreGenState.WFMono γ _ pf _ rfl h
  exact ⟨hwf.1, hwf.2.2⟩

/-- Drawing a name that avoids `taken` keeps the generator well formed and its names. -/
theorem GenOK.genAvoiding (taken : Std.HashSet String) (pf : CoreIdent) :
    GenOK (CoreGenState.genAvoiding taken pf) := fun γ h => by
  have hspec := CoreGenState.genAvoiding_spec taken pf h rfl
  exact ⟨hspec.1, hspec.2.2.2.1⟩

/-- Drawing a label keeps the generator well formed and its names. -/
theorem GenOK.genIdent (ident : Expression.Ident) (pf : String → String) :
    GenOK (genIdent ident pf) :=
  GenOK.gen _

/-- Drawing a call's opaque types keeps the generator well formed and its names. -/
theorem GenOK.freshenTypeArgsSubst (prefixStr : String) (taken : Std.HashSet String)
    (typeArgs : List Lambda.TyIdentifier) :
    GenOK (freshenTypeArgsSubst prefixStr taken typeArgs) := by
  unfold Transform.freshenTypeArgsSubst
  split
  · exact .pure _
  · refine .bind (GenOK.mapM (fun _ => ?_) _) fun _ => .pure _
    exact .bind (GenOK.genAvoiding _ _) fun _ => .pure _

/-- Computing a call's type instance keeps the generator well formed and its names. -/
theorem GenOK.callTypeSubst (prefixStr : String) (taken : Std.HashSet String)
    (vt : TypeSpec.TypeScopes) (proc : Procedure)
    (callArgs : List (Imperative.CallArg Expression))
    (tyArgs : Option (List Expression.Ty)) :
    GenOK (callTypeSubst prefixStr taken vt proc callArgs tyArgs) := by
  unfold Transform.callTypeSubst
  dsimp only
  split
  · exact .pure _
  · exact .bind (GenOK.freshenTypeArgsSubst _ _ _) fun _ => .pure _
  · exact .bind (GenOK.freshenTypeArgsSubst _ _ _) fun _ => .pure _

/-- Every successful run of `m` from a state with `I` ends in a state with `I`, and its
    generator keeps its names. -/
@[expose] def Good (I : CoreTransformState → Prop) {α : Type} (m : CoreTransformM α) : Prop :=
  ∀ σ a σ', I σ → m σ = (.ok a, σ') → I σ' ∧ σ.genState.generated ⊆ σ'.genState.generated

/-- `pure` keeps the invariant. -/
theorem Good.pure {I : CoreTransformState → Prop} {α : Type} (a : α) :
    Good I (Pure.pure a : CoreTransformM α) :=
  fun _ _ _ h hr => by obtain ⟨rfl, rfl⟩ := ok_pair_inj hr; exact ⟨h, fun _ hx => hx⟩

/-- A failing computation has no successful run. -/
theorem Good.throw {I : CoreTransformState → Prop} {α : Type} (e : Err) :
    Good I (MonadExcept.throw e : CoreTransformM α) :=
  fun σ _ _ _ hr => by rw [throw_apply] at hr; cases hr

/-- `Good` is closed under `>>=`. -/
theorem Good.bind {I : CoreTransformState → Prop} {α β : Type} {x : CoreTransformM α}
    {f : α → CoreTransformM β} (hx : Good I x) (hf : ∀ a, Good I (f a)) :
    Good I (x >>= f) := fun _ _ _ h hr => by
  obtain ⟨a, σ1, h1, h2⟩ := bind_ok_inv x f hr
  have ⟨i1, s1⟩ := hx _ _ _ h h1
  have ⟨i2, s2⟩ := hf a _ _ _ i1 h2
  exact ⟨i2, fun _ hy => s2 (s1 hy)⟩

/-- `Good` is closed under `<$>`. -/
theorem Good.map {I : CoreTransformState → Prop} {α β : Type} {x : CoreTransformM α}
    (f : α → β) (hx : Good I x) : Good I (f <$> x) := by
  rw [← bind_pure_comp]; exact hx.bind fun _ => .pure _

/-- `Good` is closed under `List.mapM`. -/
theorem Good.mapM {I : CoreTransformState → Prop} {α β : Type} {f : α → CoreTransformM β}
    (hf : ∀ a, Good I (f a)) : ∀ xs : List α, Good I (xs.mapM f)
  | [] => Good.pure _
  | x :: xs => by
    rw [List.mapM_cons]
    exact .bind (hf x) fun _ => .bind (Good.mapM hf xs) fun _ => .pure _

/-- `Good` is closed under `List.flatMapM`. -/
theorem Good.flatMapM {I : CoreTransformState → Prop} {α β : Type}
    {f : α → CoreTransformM (List β)} (hf : ∀ a, Good I (f a)) :
    ∀ xs : List α, Good I (xs.flatMapM f)
  | [] => by rw [List.flatMapM_nil]; exact Good.pure _
  | x :: xs => by
    rw [List.flatMapM_cons]
    exact .bind (hf x) fun _ => .bind (Good.flatMapM hf xs) fun _ => .pure _

/-- `Good` is closed under `for` loops over lists. -/
theorem Good.forIn {I : CoreTransformState → Prop} {α β : Type}
    {f : α → β → CoreTransformM (ForInStep β)} (hf : ∀ x b, Good I (f x b)) :
    ∀ (l : List α) (b : β), Good I (forIn l b f)
  | [], _ => (List.forIn_nil (m := CoreTransformM)).symm ▸ Good.pure _
  | x :: l, b => (List.forIn_cons f x l b).symm ▸ Good.bind (hf x b) fun
    | .done _ => Good.pure _
    | .yield c => Good.forIn hf l c

/-- `foldlM` keeps every invariant each step keeps. -/
theorem Good.foldlM {I : CoreTransformState → Prop} {α β : Type}
    {f : β → α → CoreTransformM β} (hf : ∀ b a, Good I (f b a)) :
    ∀ (l : List α) (b : β), Good I (l.foldlM f b)
  | [], _ => Good.pure _
  | a :: l, b => by
    rw [List.foldlM_cons]
    exact .bind (hf b a) fun _ => Good.foldlM hf l _

/-- A change of the state that keeps the generator and the invariant keeps the invariant. -/
theorem Good.modify {I : CoreTransformState → Prop}
    {g : CoreTransformState → CoreTransformState} (hg : ∀ σ, (g σ).genState = σ.genState)
    (hI : ∀ σ, I σ → I (g σ)) : Good I (modify g : CoreTransformM Unit) := fun σ _ _ h hr => by
  obtain ⟨rfl, rfl⟩ := ok_pair_inj (show (Except.ok (), g σ) = _ from hr)
  exact ⟨hI σ h, fun _ hx => by rw [hg σ]; exact hx⟩

/-- A generator computation lifted to the transform monad keeps an invariant that asks the
    generator to be well formed and holds whatever well-formed generator replaces it. -/
theorem Good.lift {I : CoreTransformState → Prop} {α : Type} {m : CoreGenM α} (hm : GenOK m)
    (hI : ∀ σ, I σ → σ.genState.WF ∧ ∀ γ : CoreGenState, γ.WF → I { σ with genState := γ }) :
    Good I (liftM m : CoreTransformM α) := fun σ _ _ h hr => by
  obtain ⟨rfl, rfl⟩ := ok_pair_inj hr
  obtain ⟨hw, hset⟩ := hI σ h
  exact ⟨hset _ (hm _ hw).1, (hm _ hw).2⟩

/-- Reading the state keeps every invariant. -/
private theorem Good.get {I : CoreTransformState → Prop} :
    Good I (get : CoreTransformM CoreTransformState) :=
  fun σ _ _ h hr => by
    rw [get_apply] at hr
    obtain ⟨rfl, rfl⟩ := ok_pair_inj hr
    exact ⟨h, fun _ hx => hx⟩

/-- `runStmtsRecTyped f` keeps every invariant each run of `f` keeps. -/
theorem Good.runStmtsRecTyped {I : CoreTransformState → Prop}
    {f : TypeSpec.TypeScopes → Statement → CoreTransformM (Option (List Statement))}
    (hf : ∀ vt s, Good I (f vt s)) (vt : TypeSpec.TypeScopes) (ss : List Statement) :
    Good I (Transform.runStmtsRecTyped f vt ss) := by
  induction vt, ss using Transform.runStmtsRecTyped.induct with
  | case1 vt =>
    rw [Transform.runStmtsRecTyped.eq_def]
    exact .pure _
  | case2 vt s ss hsub htail =>
    rw [Transform.runStmtsRecTyped.eq_def]
    dsimp only
    refine .bind (.bind (hf _ _) fun o => ?_) fun r => ?_
    · cases o with
      | some _ => exact .pure _
      | none =>
        cases s with
        | cmd => exact .pure _
        | block => exact .bind hsub fun _ => .pure _
        | ite => exact .bind hsub.1 fun _ => .bind hsub.2 fun _ => .pure _
        | loop => exact .bind hsub fun _ => .pure _
        | exit => exact .pure _
    · exact .bind (htail _) fun _ => .pure _

/-- `runCFGCmdsTyped f` keeps every invariant each run of `f` keeps. -/
theorem Good.runCFGCmdsTyped {I : CoreTransformState → Prop}
    {f : TypeSpec.TypeScopes → Command → CoreTransformM (Option (List Command))}
    (hf : ∀ vt c, Good I (f vt c)) (vt : TypeSpec.TypeScopes) (g : DetCFG) :
    Good I (Transform.runCFGCmdsTyped f vt g) := by
  unfold Transform.runCFGCmdsTyped
  refine .bind (Good.forIn (fun x b => ?_) _ _) fun _ => .pure _
  dsimp only
  refine .bind (Good.forIn (fun c b => ?_) _ _) fun _ => .pure _
  refine .bind (hf _ _) fun o => ?_
  split <;> exact .pure _

/-- `runProgramTyped f` keeps every invariant that each run of `f`, of the CFG rewrites `cfgCmd`
    and `cfgBody`, and each change of the current program or procedure name keeps. -/
theorem Good.runProgramTyped {I : CoreTransformState → Prop}
    (hI : ∀ σ, I σ → (∀ cp, I { σ with currentProgram := cp }) ∧
      ∀ cn, I { σ with currentProcedureName := cn })
    {f : TypeSpec.TypeScopes → Statement → CoreTransformM (Option (List Statement))}
    (hf : ∀ vt s, Good I (f vt s)) (p : Program) (tl : Option (List String))
    {cfgCmd : Option (TypeSpec.TypeScopes → Command → CoreTransformM (Option (List Command)))}
    (hcfg : ∀ h, cfgCmd = some h → ∀ vt c, Good I (h vt c))
    {cfgBody : Option (Procedure → DetCFG → CoreTransformM (Bool × DetCFG))}
    (hbody : ∀ k, cfgBody = some k → ∀ proc g, Good I (k proc g)) :
    Good I (Transform.runProgramTyped f p tl cfgCmd cfgBody) := by
  unfold Transform.runProgramTyped
  repeat first
    | exact Good.pure _
    | exact Good.throw _
    | exact .modify (fun _ => rfl) fun σ h => (hI σ h).1 _
    | exact .modify (fun _ => rfl) fun σ h => (hI σ h).2 _
    | exact Good.runStmtsRecTyped hf _ _
    | exact hbody _ rfl _ _
    | exact Good.runCFGCmdsTyped (hcfg _ rfl) _ _
    | (refine Good.forIn (fun _ _ => ?_) _ _; dsimp only)
    | refine Good.bind ?_ fun _ => ?_
    | split


/-- A bounded `runProgramUntilTyped f` keeps every invariant that each run of `f` and of the CFG
    rewrite `cfgCmd`, and each change of the current program or procedure name keeps. -/
theorem Good.runProgramUntilTyped {I : CoreTransformState → Prop}
    (hI : ∀ σ, I σ → (∀ cp, I { σ with currentProgram := cp }) ∧
      ∀ cn, I { σ with currentProcedureName := cn })
    {f : TypeSpec.TypeScopes → Statement → CoreTransformM (Option (List Statement))}
    (hf : ∀ vt s, Good I (f vt s)) (p : Program) (n : Nat) (tl : Option (List String))
    {cfgCmd : Option (TypeSpec.TypeScopes → Command → CoreTransformM (Option (List Command)))}
    (hcfg : ∀ h, cfgCmd = some h → ∀ vt c, Good I (h vt c)) :
    Good I (Transform.runProgramUntilTyped f p (some n) tl cfgCmd) := by
  unfold Transform.runProgramUntilTyped
  repeat first
    | exact Good.pure _
    | exact Good.runProgramTyped hI hf _ _ hcfg (fun _ h => nomatch h)
    | (refine Good.forIn (fun _ _ => ?_) _ _; dsimp only)
    | refine Good.bind ?_ fun _ => ?_
    | split

/-- `withClaimedPrefixes` keeps every invariant that each run of the wrapped transform and each
    change of the warnings keeps. -/
theorem Good.withClaimedPrefixes {I : CoreTransformState → Prop}
    (hI : ∀ σ, I σ → ∀ w, I { σ with warnings := w })
    {pass : String} {pfxs : List String} {p : Program}
    {t : Bool → CoreTransformM (Bool × Program)} {recorded : Bool → Program → List String}
    (ht : ∀ free, Good I (t free)) :
    Good I (Transform.withClaimedPrefixes pass pfxs p t recorded) := by
  unfold Transform.withClaimedPrefixes
  repeat first
    | exact Good.pure _
    | exact Good.get
    | exact ht _
    | exact .modify (fun _ => rfl) fun σ h => hI σ h _
    | refine Good.bind ?_ fun _ => ?_
    | split

/-- Rejecting the marker labels of a phase changes no state. -/
theorem Good.rejectMarkerLabels {I : CoreTransformState → Prop} (phase pfx : String) (p : Program)
    (what : String) : Good I (Core.rejectMarkerLabels phase pfx p what) := by
  unfold Core.rejectMarkerLabels
  split
  · exact Good.throw _
  · exact Good.pure _

/-- **A phase that checks the program and then iterates a statement rewrite keeps the factory.**
    Let `check` and every run of the rewrite `f free` keep the factory and the well-formedness
    of the generator. A successful run of `withClaimedPrefixes` around `check` followed by the
    bounded iteration of `f free`, from a state whose generator is well formed, ends in a state
    with the factory it started with. -/
theorem withClaimedPrefixes_runProgramUntil_factory {pass : String} {pfxs : List String}
    {p : Program} {recorded : Bool → Program → List String} {check : CoreTransformM Unit}
    {f : Bool → Statement → CoreTransformM (Option (List Statement))} {n : Nat}
    {s s' : CoreTransformState} {r : Bool × Program}
    (hcheck : ∀ F, Good (fun σ => σ.genState.WF ∧ σ.factory = F) check)
    (hf : ∀ F free st, Good (fun σ => σ.genState.WF ∧ σ.factory = F) (f free st))
    (hwf : s.genState.WF)
    (h : (withClaimedPrefixes pass pfxs p (fun free => do
        check
        runProgramUntil (f free) p (some n) (cfgCmd := some fun _ => pure none)) recorded).run.run
      s = (.ok r, s')) :
    s'.factory = s.factory := by
  have hgood : Good (fun σ => σ.genState.WF ∧ σ.factory = s.factory)
      (withClaimedPrefixes pass pfxs p (fun free => do
        check
        runProgramUntil (f free) p (some n) (cfgCmd := some fun _ => pure none)) recorded) :=
    Good.withClaimedPrefixes (fun _ h _ => h) fun _ =>
      .bind (hcheck _) fun _ => Good.runProgramUntilTyped (fun _ h => ⟨fun _ => h, fun _ => h⟩)
        (fun _ st => hf _ _ st) _ _ _ (fun _ h _ _ => by cases h; exact Good.pure _)
  exact (hgood s _ s' ⟨hwf, rfl⟩ h).1.2

/-- A `for` loop over a list whose steps all continue and keep an invariant `I` of the elements
    left, the accumulator and the state, ends with `I []`. -/
theorem forIn_inv {α β : Type} {f : α → β → CoreTransformM (ForInStep β)}
    (I : List α → β → CoreTransformState → Prop)
    (hstep : ∀ x rest b σ r σ', I (x :: rest) b σ → f x b σ = (.ok r, σ') →
      ∃ b', r = .yield b' ∧ I rest b' σ') :
    ∀ (l : List α) (b : β) (σ : CoreTransformState) (b' : β) (σ' : CoreTransformState),
      I l b σ → forIn l b f σ = (.ok b', σ') → I [] b' σ'
  | [], b, σ, b', σ', hI, h => by
    rw [List.forIn_nil] at h
    obtain ⟨rfl, rfl⟩ := ok_pair_inj h
    exact hI
  | x :: l, b, σ, b', σ', hI, h => by
    rw [List.forIn_cons] at h
    replace h := bind_ok_inv _ _ h
    obtain ⟨r, σ1, h1, h⟩ := h
    obtain ⟨c, rfl, hc⟩ := hstep x l b σ r σ1 hI h1
    exact forIn_inv I hstep l c σ1 b' σ' hc h

/-- A run of `runStmtsRecTyped` whose step ignores the variable types does not depend on the
    variable types it starts from. -/
private theorem runStmtsRecTyped_const (f : Statement → CoreTransformM (Option (List Statement)))
    (vt vt' : TypeSpec.TypeScopes) (ss : List Statement) :
    runStmtsRecTyped (fun _ => f) vt ss = runStmtsRecTyped (fun _ => f) vt' ss := by
  induction vt, ss using runStmtsRecTyped.induct generalizing vt' with
  | case1 vt => simp only [runStmtsRecTyped]
  | case2 vt s ss' hsub htail =>
    have htail' : ∀ sres, runStmtsRecTyped (fun _ => f) (vt.addInits sres) ss' =
        runStmtsRecTyped (fun _ => f) (vt'.addInits sres) ss' := fun sres => htail sres _
    cases s with
    | cmd c => simp only [runStmtsRecTyped, htail']
    | block lbl b md =>
      have hb : ∀ v, runStmtsRecTyped (fun _ => f) (vt.push .empty) b =
          runStmtsRecTyped (fun _ => f) v b := hsub
      simp only [runStmtsRecTyped, htail', hb (vt'.push .empty)]
    | ite c thenb elseb md =>
      have ht : ∀ v, runStmtsRecTyped (fun _ => f) (vt.push .empty) thenb =
          runStmtsRecTyped (fun _ => f) v thenb := hsub.1
      have he : ∀ v, runStmtsRecTyped (fun _ => f) (vt.push .empty) elseb =
          runStmtsRecTyped (fun _ => f) v elseb := hsub.2
      simp only [runStmtsRecTyped, htail', ht (vt'.push .empty), he (vt'.push .empty)]
    | loop guard measure invariant body md =>
      have hb : ∀ v, runStmtsRecTyped (fun _ => f) (vt.push .empty) body =
          runStmtsRecTyped (fun _ => f) v body := hsub
      simp only [runStmtsRecTyped, htail', hb (vt'.push .empty)]
    | exit label md => simp only [runStmtsRecTyped, htail']

/-- A run of `runStmtsRecTyped` whose step ignores the variable types is `runStmtsRec`. -/
private theorem runStmtsRecTyped_eq_runStmtsRec
    (f : Statement → CoreTransformM (Option (List Statement))) (vt : TypeSpec.TypeScopes)
    (ss : List Statement) : runStmtsRecTyped (fun _ => f) vt ss = runStmtsRec f ss :=
  runStmtsRecTyped_const f vt [] ss

/-- `runStmtsRec f` unfolds as a recursion over the statement list: it runs `f` on each
    statement and, where `f` declines, on the statement's bodies. -/
theorem runStmtsRec_eq (f : Statement → CoreTransformM (Option (List Statement)))
    (ss : List Statement) :
    runStmtsRec f ss = (do
      match ss with
      | [] => return (false, [])
      | s :: ss' =>
        let (changed, sres) ← (do
          match ← f s with
          | .some s' => return (true, s')
          | .none =>
            match s with
            | .cmd _ => return (false, [s])
            | .block lbl b md => do
              let (changed, b') ← runStmtsRec f b
              return (changed, [.block lbl b' md])
            | .ite c thenb elseb md => do
              let (changed, thenb') ← runStmtsRec f thenb
              let (changed', elseb') ← runStmtsRec f elseb
              return (changed || changed', [.ite c thenb' elseb' md])
            | .loop guard measure invariant body md => do
              let (changed, body') ← runStmtsRec f body
              return (changed, [.loop guard measure invariant body' md])
            | .exit _ _ => return (false, [s]))
        let (changed0, ss'') ← runStmtsRec f ss'
        return ⟨changed || changed0, sres ++ ss''⟩ : CoreTransformM (Bool × List Statement)) := by
  show runStmtsRecTyped (fun _ => f) [] ss = _
  rw [runStmtsRecTyped.eq_def]
  cases ss with
  | nil => rfl
  | cons s ss' =>
    simp only [runStmtsRecTyped_eq_runStmtsRec]
    rfl

/-- `runCFGCmdsTyped` with a step that ignores the variable types does not depend on them. -/
theorem runCFGCmdsTyped_const (f : Command → CoreTransformM (Option (List Command)))
    (vt : TypeSpec.TypeScopes) (g : DetCFG) :
    runCFGCmdsTyped (fun _ => f) vt g = runCFGCmds f g := by
  simp only [runCFGCmds, runCFGCmdsTyped]

/-- `runCFGCmds` with a rewrite that changes no command reports no change and keeps the
    generator state. -/
theorem runCFGCmds_keep (g : DetCFG) (γ : CoreGenState) :
    PostGen (· = γ) (runCFGCmds (fun _ => pure none) g) fun r γ' => r.1 = false ∧ γ' = γ := by
  -- A fold whose step keeps the first component keeps it.
  have hfold : ∀ {α δ : Type} (F : Bool × δ → α → Bool × δ), (∀ b a, (F b a).1 = b.1) →
      ∀ (l : List α) (b : Bool × δ), (l.foldl F b).1 = b.1 := by
    intro α δ F hF l
    induction l with
    | nil => intro; rfl
    | cons x _ ih => intro b; rw [List.foldl_cons, ih, hF]
  intro σ a σ' hP hr
  unfold runCFGCmds runCFGCmdsTyped at hr
  simp only [pure_bind, bind_pure_comp, map_pure, List.forIn_pure_yield_eq_foldl] at hr
  obtain ⟨rfl, rfl⟩ := ok_pair_inj hr
  refine ⟨?_, hP⟩
  dsimp only
  rw [hfold]
  intro b _
  dsimp only
  rw [hfold]
  intros; rfl

/-- `r` is what `runProgram` makes of the declaration `d`, with its change flag, when every
    successful run of `runStmtsRec` on a list `ss` returning `(c, ss')` satisfies
    `Q ss (c, ss')` and the rewrite of CFG bodies reports no change: a procedure with a
    structured body `ss` gets the body `ss'` when `c` is set and is kept otherwise; a procedure
    with a CFG body, an abstract procedure and any other declaration are kept, with no change. -/
@[expose] def DeclStep (Q : Statements → Bool × Statements → Prop) (d : Decl)
    (r : Bool × Decl) : Prop :=
  match d with
  | .proc proc md => (∃ ss ss' opq, proc.body = .structured ss opq ∧ Q ss (r.1, ss') ∧
      r.2 = if r.1 then .proc { proc with body := .structured ss' opq } md else .proc proc md) ∨
    (∃ g opq, proc.body = .cfg g opq ∧ r = (false, d)) ∨ (proc.body = .abstract ∧ r = (false, d))
  | _ => r = (false, d)

/-- **What `runProgram` does to each declaration, tracking the generator state.**  Let `le` be
    a preorder on generator states, and let every successful run of `runStmtsRec f` on a list
    `ss` from a generator state `γ` end in a generator state `γ'` with `le γ γ'` and return a
    value `r` with `Q ss γ r γ'`, a property kept by any wider pair of generator states.  Let
    the rewrites of CFG bodies, `cfgCmd` (per command) and `cfgBody` (whole graph), when there
    are any, report no change and keep the generator state.  A successful run of
    `runProgram f p` from `γ₀` ends in some `γ₁` with `le γ₀ γ₁`, and returns the program of the
    declarations `rs` makes of those of `p` (`DeclStep (Q · γ₀ · γ₁)`), reporting a change
    exactly when one of them does. -/
theorem runProgram_postGen {f : Statement → CoreTransformM (Option (List Statement))}
    {le : CoreGenState → CoreGenState → Prop} (hrefl : ∀ γ, le γ γ)
    (htrans : ∀ {γ₁ γ₂ γ₃}, le γ₁ γ₂ → le γ₂ γ₃ → le γ₁ γ₃)
    {Q : Statements → CoreGenState → Bool × Statements → CoreGenState → Prop}
    (hQ : ∀ {ss γ₀ γ r γ' γ₁}, le γ₀ γ → le γ' γ₁ → Q ss γ r γ' → Q ss γ₀ r γ₁)
    (hf : ∀ ss γ, PostGen (· = γ) (runStmtsRec f ss) fun r γ' => le γ γ' ∧ Q ss γ r γ')
    {cfgCmd : Option (Command → CoreTransformM (Option (List Command)))}
    (hcfg : ∀ h, cfgCmd = some h → ∀ g γ,
      PostGen (· = γ) (runCFGCmds h g) fun r γ' => r.1 = false ∧ γ' = γ)
    {cfgBody : Option (Procedure → DetCFG → CoreTransformM (Bool × DetCFG))}
    (hwhole : ∀ k, cfgBody = some k → ∀ proc g γ,
      PostGen (· = γ) (k proc g) fun r γ' => r.1 = false ∧ γ' = γ)
    (p : Program) (γ₀ : CoreGenState) :
    PostGen (· = γ₀) (runProgram f p (cfgCmd := cfgCmd) (cfgBody := cfgBody)) fun r γ₁ =>
      le γ₀ γ₁ ∧
      ∃ rs : List (Bool × Decl),
      List.Rel₂ (DeclStep fun ss r => Q ss γ₀ r γ₁) p.decls rs ∧ r.2.decls = rs.map (·.2) ∧
      r.1 = rs.any (·.1) := by
  -- The declarations made so far keep their property in a wider generator state.
  have hwiden : ∀ {γ γ'}, le γ γ' → ∀ {ds : List Decl} {rs : List (Bool × Decl)},
      List.Rel₂ (DeclStep fun ss r => Q ss γ₀ r γ) ds rs →
      List.Rel₂ (DeclStep fun ss r => Q ss γ₀ r γ') ds rs := fun hle _ _ h =>
    h.imp fun {d r} hd => by
      cases d
      case proc proc md =>
        rcases hd with ⟨ss, ss', o, hb, hq, hr⟩ | hd
        · exact .inl ⟨ss, ss', o, hb, hQ (hrefl _) hle hq, hr⟩
        · exact .inr hd
      all_goals exact hd
  unfold runProgram runProgramTyped
  refine PostGen.bind (PostGen.modify (Q := fun _ γ => γ = γ₀) (by intro; rfl) fun _ h => h)
    fun _ => ?_
  refine PostGen.bind (Q₁ := fun (s : Bool × List Decl) γ => le γ₀ γ ∧
      ∃ rs : List (Bool × Decl),
      List.Rel₂ (DeclStep fun ss r => Q ss γ₀ r γ) p.decls rs ∧ s.2 = rs.map (·.2) ∧
      s.1 = rs.any (·.1))
    ?_ fun s => ?_
  rotate_left
  · refine PostGen.bind (PostGen.modify (Q := fun _ γ => le γ₀ γ ∧ ∃ rs : List (Bool × Decl),
      List.Rel₂ (DeclStep fun ss r => Q ss γ₀ r γ) p.decls rs ∧ s.2 = rs.map (·.2) ∧
      s.1 = rs.any (·.1)) (by intro; rfl) fun _ h => h) fun _ => ?_
    exact PostGen.pure fun _ h => h
  refine PostGen.mono
    (PostGen.forIn (I := fun rest s γ => le γ₀ γ ∧ ∃ k rs, rest = p.decls.zipIdx.drop k ∧
      rs.length = k ∧ List.Rel₂ (DeclStep fun ss r => Q ss γ₀ r γ) (p.decls.take k) rs ∧
      s.2 = rs.map (·.2) ++ p.decls.drop k ∧ s.1 = rs.any (·.1)) ?_ ?_ _ _)
    (fun γ h => by subst h; exact ⟨hrefl _, 0, [], by simp, rfl, .nil, by simp, rfl⟩)
    (fun _ _ h => h)
  · rintro s γ ⟨hle, k, rs, hrest, -, hrel, h2, h1⟩
    have hk : p.decls.length ≤ k := by
      have := congrArg List.length hrest
      simp only [List.length_nil, List.length_drop, List.length_zipIdx] at this
      omega
    exact ⟨hle, rs, by rwa [List.take_of_length_le hk] at hrel,
      by rw [h2, List.drop_of_length_le hk, List.append_nil], h1⟩
  · intro x rest s
    refine PostGen.of_forall fun γ ⟨hle, k, rs, hrest, hlen, hrel, h2, h1⟩ => ?_
    have hk : k < p.decls.length := by
      have := congrArg List.length hrest
      simp only [List.length_cons, List.length_drop, List.length_zipIdx] at this
      omega
    rw [List.drop_eq_getElem_cons (by simpa using hk)] at hrest
    obtain ⟨rfl, rfl⟩ := List.cons.inj hrest
    simp only [List.getElem_zipIdx, Nat.zero_add]
    -- The declarations after this step.
    have hdrop : p.decls.drop k = p.decls[k] :: p.decls.drop (k + 1) :=
      List.drop_eq_getElem_cons hk
    have htake : p.decls.take (k + 1) = p.decls.take k ++ [p.decls[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
    have hnext : ∀ γ' (r : Bool × Decl), le γ γ' →
        DeclStep (fun ss r => Q ss γ₀ r γ') p.decls[k] r →
        ∃ k' rs', p.decls.zipIdx.drop (k + 1) = p.decls.zipIdx.drop k' ∧ rs'.length = k' ∧
          List.Rel₂ (DeclStep fun ss r => Q ss γ₀ r γ') (p.decls.take k') rs' ∧
          rs.map (·.2) ++ r.2 :: p.decls.drop (k + 1) = rs'.map (·.2) ++ p.decls.drop k' ∧
          (s.1 || r.1) = rs'.any (·.1) := fun γ' r hle' hr =>
      ⟨k + 1, rs ++ [r], rfl, by simp [hlen], htake ▸ (hwiden hle' hrel).append (.cons hr .nil),
        by simp, by simp [h1]⟩
    generalize hd : p.decls[k] = d at hnext hdrop
    cases d
    case proc proc md =>
      simp only [↓reduceIte]
      refine PostGen.bind (PostGen.modify (Q := fun _ γ' => γ' = γ) (by intro; rfl)
        fun _ h => h) fun _ => ?_
      split
      · rename_i ss o hbody
        rw [runStmtsRecTyped_eq_runStmtsRec]
        refine PostGen.bind (hf ss γ) fun r => ?_
        obtain ⟨c, ss'⟩ := r
        refine PostGen.bind (PostGen.pure (Q := fun a γ' => a = (c, .structured ss' o) ∧
          le γ γ' ∧ Q ss γ (c, ss') γ') fun _ h => ⟨rfl, h⟩) fun a => ?_
        refine PostGen.of_forall fun γ' ⟨ha, hle', hq⟩ => ?_
        subst ha
        cases c
        · refine PostGen.pure fun γ₂ hγ => ?_
          subst hγ
          obtain ⟨k', rs', h₁, h₂, h₃, h₄, h₅⟩ := hnext γ₂ (false, .proc proc md) hle'
            (.inl ⟨ss, ss', o, hbody, hQ hle (hrefl _) hq, by simp⟩)
          exact ⟨htrans hle hle', k', rs', h₁, h₂, h₃, by rw [h2, hdrop]; exact h₄,
            by simpa using h₅⟩
        · refine PostGen.bind (PostGen.modify (Q := fun _ γ'' => γ'' = γ') (by intro; rfl)
            fun _ h => h) fun _ => PostGen.pure fun γ₂ hγ => ?_
          subst hγ
          have hset : s.2.set k (.proc { proc with body := .structured ss' o } md) =
              rs.map (·.2) ++ .proc { proc with body := .structured ss' o } md ::
                p.decls.drop (k + 1) := by
            rw [h2, hdrop, List.set_append_right _ _ (by simp [hlen])]
            simp [hlen]
          obtain ⟨k', rs', h₁, h₂, h₃, h₄, h₅⟩ :=
            hnext γ₂ (true, .proc { proc with body := .structured ss' o } md) hle'
              (.inl ⟨ss, ss', o, hbody, hQ hle (hrefl _) hq, by simp⟩)
          exact ⟨htrans hle hle', k', rs', h₁, h₂, h₃, hset.trans h₄, by simpa using h₅⟩
      · -- A CFG body rewritten whole: the rewrite reports no change, so the declaration is
        -- kept.
        rename_i g o k hbody'
        refine PostGen.bind (hwhole k rfl proc g γ) fun r => ?_
        obtain ⟨c, g'⟩ := r
        refine PostGen.bind (PostGen.pure (Q := fun a γ' => a = (c, .cfg g' o) ∧
          c = false ∧ γ' = γ) fun _ h => ⟨rfl, h⟩) fun a => ?_
        refine PostGen.of_forall fun γ' ⟨ha, hc, hγ'⟩ => ?_
        subst ha hc hγ'
        refine PostGen.pure fun γ₂ hγ => ?_
        subst hγ
        obtain ⟨k', rs', h₁, h₂, h₃, h₄, h₅⟩ :=
          hnext _ (false, .proc proc md) (hrefl _) (.inr (.inl ⟨g, o, hbody', rfl⟩))
        exact ⟨hle, k', rs', h₁, h₂, h₃, by rw [h2, hdrop]; exact h₄, by simpa using h₅⟩
      · exact PostGen.bind (Q₁ := fun _ _ => False) PostGen.throw fun _ _ _ _ h _ => h.elim
      · -- A CFG body: the rewrite reports no change, so the declaration is kept.
        rename_i g o gf hbody hmap
        obtain ⟨h0, hc, rfl⟩ := Option.map_eq_some_iff.mp hmap
        rw [runCFGCmdsTyped_const]
        refine PostGen.bind (hcfg h0 hc g γ) fun r => ?_
        obtain ⟨c, g'⟩ := r
        refine PostGen.bind (PostGen.pure (Q := fun a γ' => a = (c, .cfg g' o) ∧
          c = false ∧ γ' = γ) fun _ h => ⟨rfl, h⟩) fun a => ?_
        refine PostGen.of_forall fun γ' ⟨ha, hc, hγ'⟩ => ?_
        subst ha hc hγ'
        refine PostGen.pure fun γ₂ hγ => ?_
        subst hγ
        obtain ⟨k', rs', h₁, h₂, h₃, h₄, h₅⟩ :=
          hnext _ (false, .proc proc md) (hrefl _) (.inr (.inl ⟨g, o, hbody, rfl⟩))
        exact ⟨hle, k', rs', h₁, h₂, h₃, by rw [h2, hdrop]; exact h₄, by simpa using h₅⟩
      · -- An abstract procedure: kept, with no change.
        rename_i hbody
        refine PostGen.bind (PostGen.pure (Q := fun a γ' => a = (false, .abstract) ∧ γ' = γ)
          fun _ h => ⟨rfl, h⟩) fun a => ?_
        refine PostGen.of_forall fun γ' ⟨ha, hγ'⟩ => ?_
        subst ha hγ'
        refine PostGen.pure fun γ₂ hγ => ?_
        subst hγ
        obtain ⟨k', rs', h₁, h₂, h₃, h₄, h₅⟩ :=
          hnext _ (false, .proc proc md) (hrefl _) (.inr (.inr ⟨hbody, rfl⟩))
        exact ⟨hle, k', rs', h₁, h₂, h₃, by rw [h2, hdrop]; exact h₄, by simpa using h₅⟩
    all_goals
      refine PostGen.pure fun _ h => ?_
      rw [h]
      obtain ⟨k', rs', h₁, h₂, h₃, h₄, h₅⟩ := hnext γ (false, _) (hrefl _) rfl
      exact ⟨hle, k', rs', h₁, h₂, h₃, by rw [h2, hdrop]; exact h₄, by simpa using h₅⟩

/-- **What `runProgram` does to each declaration.**  When every successful run of
    `runStmtsRec f` on a list `ss` returns a value satisfying `Q ss`, and the rewrites of CFG
    bodies (`cfgCmd`, `cfgBody`), when there are any, report no change and keep the generator
    state, a successful run of `runProgram f p` (over every procedure) returns the program of the
    declarations `rs` makes of those of `p` (`DeclStep Q`), and reports a change exactly when one
    of them does. -/
theorem runProgram_post {f : Statement → CoreTransformM (Option (List Statement))}
    {Q : Statements → Bool × Statements → Prop} (hf : ∀ ss, Post (runStmtsRec f ss) (Q ss))
    {cfgCmd : Option (Command → CoreTransformM (Option (List Command)))}
    (hcfg : ∀ h, cfgCmd = some h → ∀ g γ,
      PostGen (· = γ) (runCFGCmds h g) fun r γ' => r.1 = false ∧ γ' = γ)
    {cfgBody : Option (Procedure → DetCFG → CoreTransformM (Bool × DetCFG))}
    (hwhole : ∀ k, cfgBody = some k → ∀ proc g γ,
      PostGen (· = γ) (k proc g) fun r γ' => r.1 = false ∧ γ' = γ)
    (p : Program) :
    Post (runProgram f p (cfgCmd := cfgCmd) (cfgBody := cfgBody)) fun r =>
      ∃ rs : List (Bool × Decl),
      List.Rel₂ (DeclStep Q) p.decls rs ∧ r.2.decls = rs.map (·.2) ∧ r.1 = rs.any (·.1) :=
  fun σ a σ' hr => (runProgram_postGen (le := fun _ _ => True) (Q := fun ss _ r _ => Q ss r)
    (fun _ => trivial) (fun _ _ => trivial) (fun _ _ h => h)
    (fun ss _ => ((hf ss).postGen _).mono (fun _ h => h) fun _ _ h => ⟨trivial, h⟩)
    hcfg hwhole p σ.genState σ a σ' rfl hr).2

/-- **Bounded iteration of a statement-level transformation reaches measure zero, tracking the
    generator state.**  Let every successful run of `runProgram f q` from a generator state with
    `Inv q` end in one with `Inv` of the program it returns, of smaller measure `μ` when it
    reports a change and of measure zero when it reports none.  Then every successful run of
    `runProgramUntil f p (some n)` from a generator state with `Inv p`, where `μ p < n`, ends in
    one with `Inv` of the program it returns, of measure zero. -/
theorem runProgramUntil_postGen {f : Statement → CoreTransformM (Option (List Statement))}
    {Inv : Program → CoreGenState → Prop} {μ : Program → Nat}
    {cfgCmd : Option (Command → CoreTransformM (Option (List Command)))}
    (hstep : ∀ q, PostGen (Inv q) (runProgram f q (cfgCmd := cfgCmd)) fun r γ =>
      Inv r.2 γ ∧ (r.1 = true → μ r.2 < μ q) ∧ (r.1 = false → μ r.2 = 0))
    {p : Program} {n : Nat} (hn : μ p < n) :
    PostGen (Inv p) (runProgramUntil f p (some n) (cfgCmd := cfgCmd)) fun r γ =>
      Inv r.2 γ ∧ μ r.2 = 0 := by
  simp only [runProgramUntil]
  refine PostGen.bind (Q₁ := fun s γ => Inv s.1 γ ∧ μ s.1 = 0) ?_ fun _ =>
    PostGen.pure fun _ h => h
  refine PostGen.mono (PostGen.forIn
    (I := fun rest s γ => Inv s.1 γ ∧ μ s.1 + (n - rest.length) ≤ μ p) ?_ ?_ _ _)
    (fun _ h => ⟨h, by simp⟩) (fun _ _ h => h)
  · rintro s γ ⟨hi, hμ⟩
    refine ⟨hi, ?_⟩
    simp only [List.length_nil, Nat.sub_zero] at hμ
    omega
  · intro x rest s
    refine PostGen.of_forall fun γ ⟨hi, hμ⟩ => ?_
    refine PostGen.bind ((hstep s.1).mono (fun _ h => h ▸ hi) fun _ _ h => h) fun r => ?_
    obtain ⟨c, q'⟩ := r
    cases c <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · exact PostGen.pure fun _ ⟨hi', _, hz⟩ => ⟨hi', hz trivial⟩
    · refine PostGen.pure fun _ ⟨hi', hlt, _⟩ => ⟨hi', ?_⟩
      have hlt' := hlt trivial
      simp only [List.length_cons] at hμ
      dsimp only at hlt' ⊢
      omega

/-- **Bounded iteration of a statement-level transformation reaches measure zero.**  Let every
    successful run of `runProgram f` from a program satisfying `Inv` return a program satisfying
    `Inv`, of smaller measure `μ` when it reports a change and of measure zero when it reports
    none.  Then every successful run of `runProgramUntil f p (some n)`, from `p` satisfying `Inv`
    with `μ p < n`, returns a program satisfying `Inv` of measure zero. -/
theorem runProgramUntil_post {f : Statement → CoreTransformM (Option (List Statement))}
    {Inv : Program → Prop} {μ : Program → Nat}
    {cfgCmd : Option (Command → CoreTransformM (Option (List Command)))}
    (hstep : ∀ q, Inv q → Post (runProgram f q (cfgCmd := cfgCmd)) fun r =>
      Inv r.2 ∧ (r.1 = true → μ r.2 < μ q) ∧ (r.1 = false → μ r.2 = 0))
    {p : Program} {n : Nat} (hp : Inv p) (hn : μ p < n) :
    Post (runProgramUntil f p (some n) (cfgCmd := cfgCmd)) fun r => Inv r.2 ∧ μ r.2 = 0 :=
  fun σ a σ' hr => runProgramUntil_postGen (Inv := fun q _ => Inv q)
    (fun q σ a σ' hq hr => hstep q hq σ a σ' hr) hn σ a σ' hp hr

/-! ## Iterating a rewrite of procedure bodies

A pass that iterates `runProgram f` relates each structured procedure body of its input to the
body it returns by a relation `R γ` that depends on the generator state `γ` (`Decl.BodyRel`),
when one pass from a well-formed generator state extends that relation and lowers a measure `μ`
of the bodies when it reports a change (`runProgramUntil_bodyRel`). -/

/-- The measure `μ` of the structured procedure body of a declaration, zero for any other
    declaration. -/
@[expose] def declBodyMeasure (μ : Statements → Nat) : Decl → Nat
  | .proc proc _ => match proc.body with
    | .structured ss _ => μ ss
    | .cfg _ _ | .abstract => 0
  | _ => 0

section BodyIter

variable {R : CoreGenState → Statements → Statements → Prop}
  {Q : Statements → CoreGenState → Bool × Statements → CoreGenState → Prop}
  {μ : Statements → Nat}

/-- After one pass from `γ` to `γ'`, a declaration whose procedure body is related to that of
    `d₀` by `R γ` is related to it by `R γ'`, with a lower measure when the pass reports a
    change and measure zero when it reports none. -/
private theorem declStep_bodyRel {γ γ' : CoreGenState}
    (hmono : ∀ {ss₀ ss}, R γ ss₀ ss → R γ' ss₀ ss)
    (hstep : ∀ {ss₀ ss ss'}, R γ ss₀ ss → Q ss γ (Bool.true, ss') γ' → R γ' ss₀ ss')
    (hmeas : ∀ {ss r}, Q ss γ r γ' →
      (r.1 = Bool.true → μ r.2 < μ ss) ∧ (r.1 = Bool.false → μ ss = 0))
    {d₀ d : Decl} {r : Bool × Decl}
    (h₁ : Decl.BodyRel (R γ) d₀ d) (h₂ : DeclStep (fun ss r => Q ss γ r γ') d r) :
    Decl.BodyRel (R γ') d₀ r.2 ∧ declBodyMeasure μ r.2 ≤ declBodyMeasure μ d ∧
      (r.1 = Bool.true → declBodyMeasure μ r.2 < declBodyMeasure μ d) ∧
      (r.1 = Bool.false → declBodyMeasure μ r.2 = 0) := by
  cases d₀
  case proc proc₀ md₀ =>
    cases hb : proc₀.body
    · rw [Decl.BodyRel.structured_iff hb] at h₁ ⊢
      obtain ⟨ss₁, hrel, rfl⟩ := h₁
      rcases h₂ with ⟨ss, ss', o, hss, hq, hr⟩ | ⟨g, o, hg, -⟩ | ⟨hg, -⟩
      · obtain ⟨rfl, rfl⟩ := Imperative.Body.structured.inj hss
        obtain ⟨hlt, hz⟩ := hmeas hq
        obtain ⟨c, d'⟩ := r
        cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr <;> subst hr
        · refine ⟨⟨ss₁, hmono hrel, rfl⟩, ?_, nofun, fun _ => ?_⟩ <;>
            simp only [declBodyMeasure]
          · exact Nat.le_refl _
          · exact hz rfl
        · refine ⟨⟨ss', hstep hrel hq, rfl⟩, ?_, fun _ => ?_, nofun⟩ <;>
            simp only [declBodyMeasure]
          · exact Nat.le_of_lt (hlt rfl)
          · exact hlt rfl
      · cases hg
      · cases hg
    all_goals
      -- A CFG body and an abstract procedure are kept.
      simp only [Decl.BodyRel, hb] at h₁
      subst h₁
      rcases h₂ with ⟨ss, _, _, hss, -⟩ | ⟨_, _, _, rfl⟩ | ⟨-, rfl⟩
      · rw [hb] at hss
        cases hss
      all_goals
        refine ⟨by simp only [Decl.BodyRel, hb], Nat.le_refl _, nofun, fun _ => ?_⟩
        simp [declBodyMeasure, hb]
  all_goals
    obtain rfl := h₁
    obtain rfl := h₂
    exact ⟨rfl, Nat.le_refl _, nofun, fun _ => by simp [declBodyMeasure]⟩

/-- `declStep_bodyRel` over a list of declarations: one pass keeps the procedure bodies related
    to those of `ds₀`, lowers the total measure when it reports a change, and leaves it zero
    when it reports none. -/
private theorem rel₂_declStep_bodyRel {γ γ' : CoreGenState}
    (hmono : ∀ {ss₀ ss}, R γ ss₀ ss → R γ' ss₀ ss)
    (hstep : ∀ {ss₀ ss ss'}, R γ ss₀ ss → Q ss γ (Bool.true, ss') γ' → R γ' ss₀ ss')
    (hmeas : ∀ {ss r}, Q ss γ r γ' →
      (r.1 = Bool.true → μ r.2 < μ ss) ∧ (r.1 = Bool.false → μ ss = 0))
    {ds₀ ds : List Decl} {rs : List (Bool × Decl)}
    (h₁ : List.Rel₂ (Decl.BodyRel (R γ)) ds₀ ds)
    (h₂ : List.Rel₂ (DeclStep fun ss r => Q ss γ r γ') ds rs) :
    List.Rel₂ (Decl.BodyRel (R γ')) ds₀ (rs.map (·.2)) ∧
      ((rs.map (·.2)).map (declBodyMeasure μ)).sum ≤ (ds.map (declBodyMeasure μ)).sum ∧
      (rs.any (·.1) = Bool.true →
        ((rs.map (·.2)).map (declBodyMeasure μ)).sum < (ds.map (declBodyMeasure μ)).sum) ∧
      (rs.any (·.1) = Bool.false → ((rs.map (·.2)).map (declBodyMeasure μ)).sum = 0) := by
  induction h₁ generalizing rs with
  | nil => cases h₂; exact ⟨.nil, by simp, by simp, by simp⟩
  | cons hd _ ih =>
    cases h₂ with
    | cons hd₂ hs₂ =>
      obtain ⟨hr, hle₁, hlt, hz⟩ := ih hs₂
      obtain ⟨hd', hle', hlt', hz'⟩ := declStep_bodyRel hmono hstep hmeas hd hd₂
      refine ⟨.cons hd' hr, ?_, fun h => ?_, fun h => ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        omega
      · simp only [List.map_cons, List.sum_cons, List.any_cons, Bool.or_eq_true] at h ⊢
        rcases h with h | h
        · have hlt₁ := hlt' h
          omega
        · have hlt₂ := hlt h
          omega
      · simp only [List.map_cons, List.sum_cons, List.any_cons, Bool.or_eq_false_iff] at h ⊢
        have hz₁ := hz' h.1
        have hz₂ := hz h.2
        omega

/-- **Iterating a rewrite of procedure bodies relates each body to the one it returns.**  Let
    `R γ` be a reflexive relation on bodies, kept by extending the generator state `γ`, and let
    every successful run of `runStmtsRec f` on a list `ss` from `γ` end in a generator state `γ'`
    extending `γ` and return a value `r` with `Q ss γ r γ'`, a property kept by any wider pair of
    generator states. Let `Q` from a well-formed `γ` extend `R` by a changed body, and lower the
    measure `μ` of a body when it reports a change and find it zero when it reports none. Then
    every successful run of `runProgramUntil f p (some n)` from a well-formed generator state,
    where the total measure of `p` is below `n`, ends in a well-formed generator state `γ` and
    returns a program whose procedure bodies are related to those of `p` by `R γ`
    (`Decl.BodyRel`), of total measure zero. -/
theorem runProgramUntil_bodyRel {f : Statement → CoreTransformM (Option (List Statement))}
    (hrefl : ∀ γ ss, R γ ss ss)
    (hmono : ∀ {γ γ' ss₀ ss}, GenLe γ γ' → R γ ss₀ ss → R γ' ss₀ ss)
    (hQ : ∀ {ss γ₀ γ γ' γ₁ r}, GenLe γ₀ γ → GenLe γ' γ₁ → Q ss γ r γ' → Q ss γ₀ r γ₁)
    (hf : ∀ ss γ, PostGen (· = γ) (runStmtsRec f ss) fun r γ' => GenLe γ γ' ∧ Q ss γ r γ')
    (hstep : ∀ {γ γ' ss₀ ss ss'}, γ.WF → GenLe γ γ' → R γ ss₀ ss →
      Q ss γ (Bool.true, ss') γ' → R γ' ss₀ ss')
    (hmeas : ∀ {γ γ' ss r}, γ.WF → Q ss γ r γ' →
      (r.1 = Bool.true → μ r.2 < μ ss) ∧ (r.1 = Bool.false → μ ss = 0))
    {p : Program} {n : Nat} (hn : (p.decls.map (declBodyMeasure μ)).sum < n) :
    PostGen CoreGenState.WF (runProgramUntil f p (some n) (cfgCmd := some fun _ => pure none))
      fun r γ => γ.WF ∧ List.Rel₂ (Decl.BodyRel (R γ)) p.decls r.2.decls ∧
        (r.2.decls.map (declBodyMeasure μ)).sum = 0 := by
  have hiter := runProgramUntil_postGen (f := f) (cfgCmd := some fun _ => pure none)
    (Inv := fun q γ => γ.WF ∧ List.Rel₂ (Decl.BodyRel (R γ)) p.decls q.decls)
    (μ := fun q => (q.decls.map (declBodyMeasure μ)).sum) (fun q => by
      refine PostGen.of_forall fun γ ⟨hwf, hrel⟩ => ?_
      refine (runProgram_postGen (Q := Q) GenLe.refl GenLe.trans hQ hf
        (fun _ hh g γ => by cases hh; exact runCFGCmds_keep g γ)
        (fun _ hh => by cases hh) q γ).mono (fun _ h => h)
        fun r γ' ⟨hle, rs, hrs, hdecls, hc⟩ => ?_
      obtain ⟨hrel', -, hlt, hz⟩ :=
        rel₂_declStep_bodyRel (hmono hle) (hstep hwf hle) (hmeas hwf) hrel hrs
      refine ⟨⟨hle.1 hwf, hdecls ▸ hrel'⟩, ?_, ?_⟩ <;> rw [hdecls, hc]
      · exact hlt
      · exact hz) hn
  exact fun σ a σ' hwf h =>
    have ⟨⟨h₁, h₂⟩, h₃⟩ := hiter σ a σ' ⟨hwf, Decl.BodyRel.refl (hrefl _) _⟩ h
    ⟨h₁, h₂, h₃⟩

end BodyIter

variable (prefixStr : String)

variable (taken : Std.HashSet String)
-- The prefix call elimination's temporaries carry (`CallElim.callElimPrefix` in the pass); the
-- freshness results below hold for any.
variable {pfx : String}

/-- A name `CoreGenState.gen` draws at the prefix `prefixStr` has the `<prefix>_<n>` shape. -/
private theorem gen_form (γ : CoreGenState) :
    ∃ n : Nat, (CoreGenState.gen (⟨prefixStr, ()⟩ : CoreIdent) γ).1.name =
      prefixStr ++ "_" ++ toString n := by
  have hname : (CoreGenState.gen (⟨prefixStr, ()⟩ : CoreIdent) γ).1.name =
      prefixStr ++ "_" ++ toString (Counter.genCounter γ.cs.cs).1 := by
    simp only [CoreGenState.gen, StringGenState.gen]
  exact ⟨_, hname⟩

/-- A drawn type-var name is new, has the `<prefix>_<n>` shape, and lands in the output
    generator state, which is well formed and keeps every name of the input state. -/
private theorem genTyVarName_spec (γ γ' : CoreGenState) (f : Lambda.TyIdentifier)
    (hwf : γ.WF) (h : genTyVarName prefixStr taken γ = (f, γ')) :
    γ'.WF ∧ (⟨f, ()⟩ : CoreIdent) ∈ γ'.generated ∧ (⟨f, ()⟩ : CoreIdent) ∉ γ.generated ∧
      γ.generated ⊆ γ'.generated ∧ ∃ n : Nat, f = prefixStr ++ "_" ++ toString n := by
  unfold genTyVarName at h
  simp only [bind, StateT.bind, pure, StateT.pure] at h
  generalize hg : CoreGenState.genAvoiding taken ⟨prefixStr, ()⟩ γ = r at h
  obtain ⟨id, γ1⟩ := r
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  obtain ⟨hwf', hmem, hnot, hsub, -, γ₀, hγ₀⟩ := CoreGenState.genAvoiding_spec taken _ hwf hg
  obtain ⟨n, hn⟩ := gen_form prefixStr γ₀
  rw [hγ₀] at hn
  exact ⟨hwf', hmem, hnot, hsub, n, hn⟩

/-- Every name `genTyVarNames` draws is new, has the `<prefix>_<n>` shape, and lands in the
    output generator state, which is well formed and keeps every name of the input state. -/
private theorem genTyVarNames_spec (n : Nat) :
    ∀ (γ γ' : CoreGenState) (fs : List Lambda.TyIdentifier),
    γ.WF → genTyVarNames prefixStr taken n γ = (fs, γ') →
    γ'.WF ∧ γ.generated ⊆ γ'.generated ∧
      ∀ f ∈ fs, (⟨f, ()⟩ : CoreIdent) ∈ γ'.generated ∧ (⟨f, ()⟩ : CoreIdent) ∉ γ.generated ∧
        ∃ k : Nat, f = prefixStr ++ "_" ++ toString k := by
  induction n with
  | zero =>
    intro γ γ' fs hwf h
    simp only [genTyVarNames, List.replicate, List.mapM_nil, pure, StateT.pure] at h
    injection h with hfs hγ
    subst hfs hγ
    exact ⟨hwf, fun _ hx => hx, fun f hf => absurd hf List.not_mem_nil⟩
  | succ k ih =>
    intro γ γ' fs hwf h
    simp only [genTyVarNames, List.replicate, List.mapM_cons, bind, StateT.bind,
      pure, StateT.pure] at h
    split at h
    next f γ1 h1 =>
      split at h
      next fs' γ2 h2 =>
        injection h with hfs hγ
        subst hfs hγ
        obtain ⟨hwf1, hmem1, hnot1, hsub1, hform1⟩ :=
          genTyVarName_spec prefixStr taken γ γ1 f hwf h1
        obtain ⟨hwf2, hsub2, hall⟩ := ih γ1 γ2 fs' hwf1 h2
        refine ⟨hwf2, fun x hx => hsub2 (hsub1 hx), ?_⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact ⟨hsub2 hmem1, hnot1, hform1⟩
        · obtain ⟨hm, hn, hf⟩ := hall g hg'
          exact ⟨hm, fun hγ => hn (hsub1 hγ), hf⟩

/-- A monomorphic callee (`typeArgs = []`) yields the empty substitution and does
    not touch the generator — the exact no-op the docstring promises. -/
theorem freshenTypeArgsSubst_empty (γ : CoreGenState) :
    freshenTypeArgsSubst prefixStr taken [] γ = (Lambda.Subst.empty, γ) := by
  simp [freshenTypeArgsSubst, pure, StateT.pure]

/-- A polymorphic callee yields one substitution scope pairing each declared
    type variable with a type constant named by `genTyVarNames`. -/
private theorem freshenTypeArgsSubst_nonempty {S : Lambda.Subst}
    (typeArgs : List Lambda.TyIdentifier) (γ γ' : CoreGenState)
    (hne : typeArgs ≠ []) (h : freshenTypeArgsSubst prefixStr taken typeArgs γ = (S, γ')) :
    ∃ fresh, genTyVarNames prefixStr taken typeArgs.length γ = (fresh, γ') ∧
      S = Lambda.Subst.ofNullaryConsts (typeArgs.zip fresh) := by
  unfold freshenTypeArgsSubst at h
  rw [ite_eq_right (by simp [hne])] at h
  simp only [bind, StateT.bind, pure, StateT.pure] at h
  split at h
  next fresh γ1 hgen =>
    injection h with hS hγ
    exact ⟨fresh, by rw [← hγ]; exact hgen, hS.symm⟩

/-- Every type in the substitution's range is a type constant whose name the generator
    produced for this call site. -/
private theorem freshenTypeArgsSubst_range {S : Lambda.Subst}
    (typeArgs : List Lambda.TyIdentifier) (γ γ' : CoreGenState)
    (hne : typeArgs ≠ []) (h : freshenTypeArgsSubst prefixStr taken typeArgs γ = (S, γ')) :
    ∃ fresh, genTyVarNames prefixStr taken typeArgs.length γ = (fresh, γ') ∧
      ∀ v ∈ S.values, ∃ f ∈ fresh, v = Lambda.LMonoTy.tcons f [] := by
  obtain ⟨fresh, hgen, hS⟩ :=
    freshenTypeArgsSubst_nonempty prefixStr taken typeArgs γ γ' hne h
  refine ⟨fresh, hgen, ?_⟩
  intro v hv
  subst hS
  obtain ⟨tf, htf, hveq⟩ := Lambda.Subst.mem_values_ofNullaryConsts hv
  exact ⟨tf.2, (List.of_mem_zip htf).2, hveq⟩

/-- Freshness: for a polymorphic callee, every type in the range of the
    per-call-site substitution is a nullary type constant whose name (a) has the
    `<prefix>_<n>` shape, (b) is in the output generator state, and (c) is absent from
    the input state; the generator stays well-formed. -/
theorem freshenTypeArgsSubst_fresh {S : Lambda.Subst}
    (typeArgs : List Lambda.TyIdentifier) (γ γ' : CoreGenState)
    (hwf : γ.WF) (h : freshenTypeArgsSubst prefixStr taken typeArgs γ = (S, γ')) :
    γ'.WF ∧
    ∀ v ∈ S.values, ∃ f, v = Lambda.LMonoTy.tcons f [] ∧
      (∃ n : Nat, f = prefixStr ++ "_" ++ toString n) ∧
      (⟨f, ()⟩ : CoreIdent) ∈ γ'.generated ∧ (⟨f, ()⟩ : CoreIdent) ∉ γ.generated := by
  by_cases hne : typeArgs = []
  · subst hne
    have hempty := freshenTypeArgsSubst_empty prefixStr taken γ
    rw [h] at hempty; injection hempty with hS hγ; subst hS hγ
    refine ⟨hwf, fun v hv => ?_⟩
    obtain ⟨m, hm, _⟩ := (Strata.Util.HMaps.mem_values_iff_exists_scope _ v).mp hv
    simp at hm
  obtain ⟨fresh, hgen, hrange⟩ :=
    freshenTypeArgsSubst_range prefixStr taken typeArgs γ γ' hne h
  obtain ⟨hwf', -, hall⟩ := genTyVarNames_spec prefixStr taken _ γ γ' fresh hwf hgen
  refine ⟨hwf', ?_⟩
  intro v hv
  obtain ⟨f, hf_mem, hveq⟩ := hrange v hv
  obtain ⟨hm, hn, hform⟩ := hall f hf_mem
  exact ⟨f, hveq, hform, hm, hn⟩

/-- Cross-call-site disjointness: the substitutions from two successive call
    sites (the second threaded through the first's output generator state) have
    disjoint ranges. -/
theorem freshenTypeArgsSubst_disjoint {S1 S2 : Lambda.Subst}
    (ta1 ta2 : List Lambda.TyIdentifier) (γ γ1 γ2 : CoreGenState)
    (hwf : γ.WF)
    (h1 : freshenTypeArgsSubst prefixStr taken ta1 γ = (S1, γ1))
    (h2 : freshenTypeArgsSubst prefixStr taken ta2 γ1 = (S2, γ2)) :
    ∀ v ∈ S1.values, v ∉ S2.values := by
  have hwf1 : γ1.WF := (freshenTypeArgsSubst_fresh prefixStr taken ta1 γ γ1 hwf h1).1
  intro v hv1 hv2
  obtain ⟨g, hveq, _, hg_in1, _⟩ :=
    (freshenTypeArgsSubst_fresh prefixStr taken ta1 γ γ1 hwf h1).2 v hv1
  obtain ⟨g', hveq', _, _, hg'_notin1⟩ :=
    (freshenTypeArgsSubst_fresh prefixStr taken ta2 γ1 γ2 hwf1 h2).2 v hv2
  have hgg : g = g' := by rw [hveq] at hveq'; injection hveq'
  rw [hgg] at hg_in1
  exact hg'_notin1 hg_in1

/-! ## Call elimination temporaries

Call elimination names a call's temporaries with `genTempIdent`, avoiding `taken`, the
program's variable names (`Program.varNames`). The lemmas below show the temporaries of a call
are pairwise distinct, new to the generator, and none is a program variable, so initializing
them overwrites no variable. -/

/-- A temporary `genTempIdent` draws is new to the generator and not in `taken`; the generator
    stays well formed and keeps its names. -/
private theorem genTempIdent_spec (ident : Expression.Ident) (pf : String → String)
    {γ γ' : CoreGenState} {n : Expression.Ident} (hwf : γ.WF)
    (h : genTempIdent taken ident pf γ = (n, γ')) :
    γ'.WF ∧ n ∈ γ'.generated ∧ n ∉ γ.generated ∧ γ.generated ⊆ γ'.generated ∧
      n.name ∉ taken := by
  obtain ⟨hwf', hmem, hnot, hsub, hnt, -⟩ := CoreGenState.genAvoiding_spec taken _ hwf h
  exact ⟨hwf', hmem, hnot, hsub, hnt⟩

/-- Drawing one name per element of `xs` with a generator `g` whose names are new and satisfy `Q`
    gives pairwise distinct names, each new to the generator and satisfying `Q`. -/
theorem mapM_fresh_spec {α : Type} (Q : Expression.Ident → Prop)
    (g : α → CoreGenM Expression.Ident)
    (hg : ∀ x {γ γ' : CoreGenState} {n : Expression.Ident}, γ.WF → g x γ = (n, γ') →
      γ'.WF ∧ n ∈ γ'.generated ∧ n ∉ γ.generated ∧ γ.generated ⊆ γ'.generated ∧ Q n) :
    ∀ (xs : List α) {γ γ' : CoreGenState} {ns : List Expression.Ident}, γ.WF →
      List.mapM g xs γ = (ns, γ') →
      γ'.WF ∧ γ.generated ⊆ γ'.generated ∧ ns.Nodup ∧
        ∀ n ∈ ns, n ∈ γ'.generated ∧ n ∉ γ.generated ∧ Q n
  | [], γ, γ', ns, hwf, h => by
    simp only [List.mapM_nil, pure, StateT.pure] at h
    injection h with hns hγ
    subst hns hγ
    exact ⟨hwf, fun _ hx => hx, List.nodup_nil, fun _ hn => absurd hn List.not_mem_nil⟩
  | x :: xs, γ, γ', ns, hwf, h => by
    simp only [List.mapM_cons, bind, StateT.bind, pure, StateT.pure] at h
    split at h
    next n γ1 h1 =>
      split at h
      next ns' γ2 h2 =>
        injection h with hns hγ
        subst hns hγ
        obtain ⟨hwf1, hmem1, hnot1, hsub1, hnt1⟩ := hg x hwf h1
        obtain ⟨hwf2, hsub2, hnd2, hall⟩ := mapM_fresh_spec Q g hg xs hwf1 h2
        refine ⟨hwf2, fun _ hx => hsub2 (hsub1 hx),
          List.nodup_cons.mpr ⟨fun hn => (hall n hn).2.1 hmem1, hnd2⟩, ?_⟩
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨hsub2 hmem1, hnot1, hnt1⟩
        · obtain ⟨hm1, hm2, hm3⟩ := hall m hm
          exact ⟨hm1, fun hγ => hm2 (hsub1 hγ), hm3⟩

/-- The argument temporaries `genArgExprIdents` draws are pairwise distinct, new, and not in
    `taken`. -/
private theorem genArgExprIdents_spec (k : Nat) {γ γ' : CoreGenState} {ns : List Expression.Ident}
    (hwf : γ.WF) (h : genArgExprIdents pfx taken k γ = (ns, γ')) :
    γ'.WF ∧ γ.generated ⊆ γ'.generated ∧ ns.Nodup ∧
      ∀ n ∈ ns, n ∈ γ'.generated ∧ n ∉ γ.generated ∧ n.name ∉ taken :=
  mapM_fresh_spec (fun n => n.name ∉ taken) (fun _ => genArgExprIdent pfx taken)
    (fun _ _ _ _ hwf h => genTempIdent_spec taken _ _ hwf h) _ hwf h

/-- The output temporaries `genOutExprIdents` draws are pairwise distinct, new, and not in
    `taken`. -/
private theorem genOutExprIdents_spec (idents : List Expression.Ident) {γ γ' : CoreGenState}
    {ns : List Expression.Ident} (hwf : γ.WF) (h : genOutExprIdents pfx taken idents γ = (ns, γ')) :
    γ'.WF ∧ γ.generated ⊆ γ'.generated ∧ ns.Nodup ∧
      ∀ n ∈ ns, n ∈ γ'.generated ∧ n ∉ γ.generated ∧ n.name ∉ taken :=
  mapM_fresh_spec (fun n => n.name ∉ taken) (genOutExprIdent pfx taken)
    (fun _ _ _ _ hwf h => genTempIdent_spec taken _ _ hwf h) _ hwf h

/-- The `old` variables `genOldExprIdents` draws are pairwise distinct, new, and not in
    `taken`. -/
private theorem genOldExprIdents_spec (idents : List Expression.Ident) {γ γ' : CoreGenState}
    {ns : List Expression.Ident} (hwf : γ.WF) (h : genOldExprIdents pfx taken idents γ = (ns, γ')) :
    γ'.WF ∧ γ.generated ⊆ γ'.generated ∧ ns.Nodup ∧
      ∀ n ∈ ns, n ∈ γ'.generated ∧ n ∉ γ.generated ∧ n.name ∉ taken :=
  mapM_fresh_spec (fun n => n.name ∉ taken) (genOldExprIdent pfx taken)
    (fun _ _ _ _ hwf h => genTempIdent_spec taken _ _ hwf h) _ hwf h

/-- Names drawn in two consecutive runs, each giving pairwise distinct names new to its input
    state, are pairwise distinct and new to the first input state. -/
private theorem fresh_append {γ γ1 γ2 : CoreGenState} {ns1 ns2 : List Expression.Ident}
    (hsub2 : γ1.generated ⊆ γ2.generated)
    (hnd1 : ns1.Nodup) (h1 : ∀ n ∈ ns1, n ∈ γ1.generated ∧ n ∉ γ.generated ∧ n.name ∉ taken)
    (hsub1 : γ.generated ⊆ γ1.generated)
    (hnd2 : ns2.Nodup) (h2 : ∀ n ∈ ns2, n ∈ γ2.generated ∧ n ∉ γ1.generated ∧ n.name ∉ taken) :
    (ns1 ++ ns2).Nodup ∧
      ∀ n ∈ ns1 ++ ns2, n ∈ γ2.generated ∧ n ∉ γ.generated ∧ n.name ∉ taken := by
  refine ⟨List.nodup_append.mpr ⟨hnd1, hnd2, ?_⟩, ?_⟩
  · intro a ha b hb hab
    subst hab
    exact (h2 a hb).2.1 (h1 a ha).1
  · intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · exact ⟨hsub2 (h1 n hn).1, (h1 n hn).2.1, (h1 n hn).2.2⟩
    · exact ⟨(h2 n hn).1, fun hγ => (h2 n hn).2.1 (hsub1 hγ), (h2 n hn).2.2⟩

/-- The temporaries call elimination draws for one call (`callElimCall`): its argument
    temporaries, then its output temporaries, then its `old` variables. Together they are
    pairwise distinct, new to the generator, and none is in `taken`. -/
theorem callElimTemps_spec (k : Nat) (outs olds : List Expression.Ident)
    {γ γ1 γ2 γ3 : CoreGenState} {as os ds : List Expression.Ident} (hwf : γ.WF)
    (ha : genArgExprIdents pfx taken k γ = (as, γ1))
    (ho : genOutExprIdents pfx taken outs γ1 = (os, γ2))
    (hd : genOldExprIdents pfx taken olds γ2 = (ds, γ3)) :
    γ3.WF ∧ (as ++ os ++ ds).Nodup ∧ ∀ n ∈ as ++ os ++ ds, n ∉ γ.generated ∧ n.name ∉ taken := by
  obtain ⟨hwf1, hsub1, hnd1, h1⟩ := genArgExprIdents_spec taken k hwf ha
  obtain ⟨hwf2, hsub2, hnd2, h2⟩ := genOutExprIdents_spec taken outs hwf1 ho
  obtain ⟨hwf3, hsub3, hnd3, h3⟩ := genOldExprIdents_spec taken olds hwf2 hd
  obtain ⟨hnd12, h12⟩ := fresh_append taken hsub2 hnd1 h1 hsub1 hnd2 h2
  obtain ⟨hnd, h⟩ := fresh_append taken hsub3 hnd12 h12 (fun _ hx => hsub2 (hsub1 hx)) hnd3 h3
  exact ⟨hwf3, hnd, fun n hn => (h n hn).2⟩

/-- Names drawn in two consecutive runs, each new to its input state, are distinct and new to the
    first input state. -/
theorem fresh_names_append {γ γ1 γ2 : CoreGenState} {ns1 ns2 : List Expression.Ident}
    (hsub1 : γ.generated ⊆ γ1.generated) (hsub2 : γ1.generated ⊆ γ2.generated)
    (hnd1 : ns1.Nodup) (h1 : ∀ n ∈ ns1, n ∈ γ1.generated ∧ n ∉ γ.generated)
    (hnd2 : ns2.Nodup) (h2 : ∀ n ∈ ns2, n ∈ γ2.generated ∧ n ∉ γ1.generated) :
    (ns1 ++ ns2).Nodup ∧ ∀ n ∈ ns1 ++ ns2, n ∈ γ2.generated ∧ n ∉ γ.generated := by
  refine ⟨List.nodup_append.mpr ⟨hnd1, hnd2, ?_⟩, ?_⟩
  · intro a ha b hb hab
    subst hab
    exact (h2 a hb).2 (h1 a ha).1
  · intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · exact ⟨hsub2 (h1 n hn).1, (h1 n hn).2⟩
    · exact ⟨(h2 n hn).1, fun hγ => (h2 n hn).2 (hsub1 hγ)⟩

/-! ## Statement builders and command builders -/

/-- The havoc statements are the havoc commands, each as a statement. -/
theorem createHavocs_eq_cmds (ids : List Expression.Ident) (md : Imperative.MetaData Expression) :
    createHavocs ids md = (createHavocCmds ids md).map .cmd := by
  simp [createHavocs, createHavocCmds, createHavoc, createHavocCmd, Function.comp_def]

/-- The init statements are the init commands, each as a statement. -/
theorem createInits_eq_cmds
    (trips : List ((Expression.Ident × Expression.Ty) × Expression.Expr))
    (md : Imperative.MetaData Expression) :
    createInits trips md = (createInitCmds trips md).map .cmd := by
  simp only [createInits, createInitCmds, List.map_map]
  congr 1

/-- The variable-init statements are the variable-init commands, each as a statement. -/
theorem createInitVars_eq_cmds
    (trips : List ((Expression.Ident × Expression.Ty) × Expression.Ident))
    (md : Imperative.MetaData Expression) :
    createInitVars trips md = (createInitVarCmds trips md).map .cmd := by
  simp only [createInitVars, createInitVarCmds, List.map_map]
  congr 1

/-- A successful run of `recordIdentPrefixes` is a run of `t` with the same declarations: only
    the recorded prefixes of the output differ. -/
theorem recordIdentPrefixes_run {pfxs : List String} {p : Program}
    {t : CoreTransformM (Bool × Program)} {s s' : CoreTransformState} {changed : Bool}
    {out : Program}
    (h : (recordIdentPrefixes pfxs p t).run s = (.ok (changed, out), s')) :
    ∃ out₀, t.run s = (.ok (changed, out₀), s') ∧
      out = out₀.addIdentPrefixes (p.knownIdentPrefixes ++ pfxs) := by
  unfold recordIdentPrefixes at h
  rcases ht : t.run s with ⟨_ | ⟨c, o⟩, σ⟩ <;>
    simp_all only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, pure, ExceptT.pure,
      StateT.bind, ExceptT.bindCont, StateT.pure]
  · cases h
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨o, rfl, rfl⟩

/-- A property of the output program that holds after every run of `t` holds after every run of
    `recordIdentPrefixes`, when recording prefixes keeps it. -/
theorem Post.recordIdentPrefixes {pfxs : List String} {p : Program}
    {t : CoreTransformM (Bool × Program)} {Q : Program → Prop} (h : Post t fun r => Q r.2)
    (hQ : ∀ q pfxs, Q q → Q (q.addIdentPrefixes pfxs)) :
    Post (Transform.recordIdentPrefixes pfxs p t) fun r => Q r.2 := fun _ _ _ hr => by
  obtain ⟨_, ht, hout⟩ := recordIdentPrefixes_run (s := _) (s' := _) hr
  exact hout ▸ hQ _ _ (h _ _ _ ht)

/-- When `t` succeeds, so does `recordIdentPrefixes`, with the prefixes added to its output. -/
theorem recordIdentPrefixes_run_of_run {pfxs : List String} {p : Program}
    {t : CoreTransformM (Bool × Program)} {s s' : CoreTransformState} {changed : Bool}
    {out : Program} (h : t.run s = (.ok (changed, out), s')) :
    (recordIdentPrefixes pfxs p t).run s =
      (.ok (changed, out.addIdentPrefixes (p.knownIdentPrefixes ++ pfxs)), s') := by
  unfold recordIdentPrefixes
  simp only [ExceptT.run] at h
  simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, pure, ExceptT.pure, StateT.bind,
    ExceptT.bindCont, StateT.pure, h]

/-- A successful run of `withClaimedPrefixes` is a run of `t` at `claimedPrefixesCheck`'s
    answer to whether the prefixes `pfxs` are free, recording the prefixes `known` it read (the
    recorded ones of `p` when the state trusts them, `Program.knownIdentPrefixes`, or those
    collected from `p`), from a state that may hold one more warning, with the same declarations,
    generator and factory. -/
theorem withClaimedPrefixes_run_check {pass : String} {pfxs : List String} {p : Program}
    {t : Bool → CoreTransformM (Bool × Program)} {recorded : Bool → Program → List String}
    {s s' : CoreTransformState} {changed : Bool} {out : Program}
    (h : (withClaimedPrefixes pass pfxs p t recorded).run s = (.ok (changed, out), s')) :
    ∃ known s₀ out₀,
      (t (claimedPrefixesCheck s.identPrefixesTrusted p pfxs).2).run s₀ =
        (.ok (changed, out₀), s') ∧
      s₀.genState = s.genState ∧ s₀.factory = s.factory ∧
      out = out₀.addIdentPrefixes (known ++ recorded changed out₀) := by
  unfold withClaimedPrefixes at h
  simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, pure, ExceptT.pure,
      StateT.bind, ExceptT.bindCont, get, getThe,
      MonadStateOf.get, StateT.get, ExceptT.lift, liftM, monadLift,
      modify, modifyGet, MonadStateOf.modifyGet,
      MonadLift.monadLift, Functor.map, StateT.map] at h
  generalize claimedPrefixesCheck s.identPrefixesTrusted p pfxs = kf at h ⊢
  obtain ⟨known, free⟩ := kf
  refine ⟨known, ?_⟩
  cases free <;>
    simp only [↓reduceIte, Bool.false_eq_true, StateT.bind,
      StateT.map, StateT.modifyGet, ExceptT.bindCont, pure_bind] at h
  · generalize hr : t false _ = r at h
    obtain ⟨_ | ⟨c, o⟩, σ⟩ := r
    · cases h
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨_, o, hr, rfl, rfl, rfl⟩
  · generalize hr : t true s = r at h
    obtain ⟨_ | ⟨c, o⟩, σ⟩ := r
    · cases h
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨_, o, hr, rfl, rfl, rfl⟩

/-- A successful run of `withClaimedPrefixes` is a run of `t` at its answer to whether the
    prefixes `pfxs` are free, recording the prefixes `known` it read, from a state that may hold
    one more warning, with the same declarations and generator (`withClaimedPrefixes_run_check`). -/
theorem withClaimedPrefixes_run {pass : String} {pfxs : List String} {p : Program}
    {t : Bool → CoreTransformM (Bool × Program)} {recorded : Bool → Program → List String}
    {s s' : CoreTransformState} {changed : Bool} {out : Program}
    (h : (withClaimedPrefixes pass pfxs p t recorded).run s = (.ok (changed, out), s')) :
    ∃ known free s₀ out₀, (t free).run s₀ = (.ok (changed, out₀), s') ∧
      s₀.genState = s.genState ∧ out = out₀.addIdentPrefixes (known ++ recorded changed out₀) :=
  let ⟨known, s₀, out₀, ht, hg, _, hout⟩ := withClaimedPrefixes_run_check h
  ⟨known, _, s₀, out₀, ht, hg, hout⟩

/-- A property of the output program that holds after every run of `t`, whichever way it is told
    the prefixes are, holds after every run of `withClaimedPrefixes`, when recording prefixes
    keeps it. -/
theorem Post.withClaimedPrefixes {pass : String} {pfxs : List String} {p : Program}
    {t : Bool → CoreTransformM (Bool × Program)} {recorded : Bool → Program → List String}
    {Q : Program → Prop} (h : ∀ b, Post (t b) fun r => Q r.2)
    (hQ : ∀ q pfxs, Q q → Q (q.addIdentPrefixes pfxs)) :
    Post (Transform.withClaimedPrefixes pass pfxs p t recorded) fun r => Q r.2 :=
  fun _ _ _ hr => by
    obtain ⟨_, _, _, _, ht, -, hout⟩ := withClaimedPrefixes_run (s := _) (s' := _) hr
    exact hout ▸ hQ _ _ (h _ _ _ _ ht)

/-- The reference `createTypedFvars` makes at position `i`. -/
theorem createTypedFvars_zip_getElem? {xs : List Expression.Ident} {tys : List Expression.Ty}
    {i : Nat} {a : Expression.Ident} {ty : Expression.Ty} (ha : xs[i]? = some a)
    (hty : tys[i]? = some ty) :
    (createTypedFvars (xs.zip tys))[i]? = some (createFvar a ty.toMonoType?) := by
  have hz : (xs.zip tys)[i]? = some (a, ty) := List.getElem?_zip_eq_some.2 ⟨ha, hty⟩
  simp [createTypedFvars, hz]

/-- The number of references `createTypedFvars` makes. -/
theorem createTypedFvars_length (vs : List (Expression.Ident × Expression.Ty)) :
    (createTypedFvars vs).length = vs.length := by
  simp [createTypedFvars]

/-- A free-variable occurrence of a reference `createTypedFvars` makes for `xs.zip tys` is the
    variable at some position, annotated with the monotype of the type there. -/
theorem mem_freeVars_createTypedFvars {xs : List Expression.Ident} {tys : List Expression.Ty}
    {r : Expression.Expr} (hr : r ∈ createTypedFvars (xs.zip tys)) {x : Expression.Ident}
    {τ : Option Lambda.LMonoTy} (hx : (x, τ) ∈ Lambda.LExpr.freeVars r) :
    ∃ (i : Nat) (ty : Expression.Ty), xs[i]? = some x ∧ tys[i]? = some ty ∧ τ = ty.toMonoType? := by
  obtain ⟨⟨a, ty⟩, hm, rfl⟩ := List.mem_map.1 hr
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
  obtain ⟨ha, hty⟩ := List.getElem?_zip_eq_some.1 hi
  simp only [createFvar, Lambda.LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  exact ⟨i, ty, ha, hty, rfl⟩

/-- A reference made by `createTypedFvars` refers to no operator. -/
theorem getOps_createTypedFvars {vs : List (Expression.Ident × Expression.Ty)}
    {r : Expression.Expr} (hr : r ∈ createTypedFvars vs) : Lambda.LExpr.getOps r = [] := by
  obtain ⟨⟨a, ty⟩, -, rfl⟩ := List.mem_map.1 hr
  simp [createFvar]

/-- The `init`s of variables from variables are the `init`s from references to them. -/
theorem createInitVarCmds_eq
    (trips : List ((Expression.Ident × Expression.Ty) × Expression.Ident))
    (md : Imperative.MetaData Expression) :
    createInitVarCmds trips md =
      createInitCmds (trips.map fun t => (t.1, createFvar t.2 t.1.2.toMonoType?)) md := by
  induction trips with
  | nil => rfl
  | cons t trips ih =>
    obtain ⟨⟨v', ty⟩, v⟩ := t
    simp only [createInitVarCmds, createInitCmds, List.map_cons] at ih ⊢
    rw [ih]
    rfl

/-- The substitution of `old` names `createOldVarsSubst` builds sends each name to a reference
    to its temporary. -/
theorem createOldVarsSubst_eq :
    ∀ (xs : List Expression.Ident) (tys : List Expression.Ty) (ks : List Expression.Ident),
      createOldVarsSubst ((xs.zip tys).zip ks) = ks.zip (createTypedFvars (xs.zip tys))
  | [], _, _ => by simp [createOldVarsSubst, createTypedFvars]; rfl
  | _ :: _, [], _ => by simp [createOldVarsSubst, createTypedFvars]; rfl
  | _ :: _, _ :: _, [] => by simp [createOldVarsSubst, createTypedFvars]; rfl
  | x :: xs, ty :: tys, k :: ks => by
    have ih := createOldVarsSubst_eq xs tys ks
    simp only [createOldVarsSubst, createTypedFvars] at ih ⊢
    simp [createOldVarsSubst.go, ih]
    rfl

/-- A successful `genArgExprIdentsTrip` pairs the names `genArgExprIdents` generates, one per
    argument, with the input types and the arguments, and changes only the generator. -/
theorem genArgExprIdentsTrip_run {Visibility : Type} {pfx : String}
    {taken : Std.HashSet String} {inputs : @Lambda.LTySignature Visibility}
    {args : List Expression.Expr} {σ σ' : CoreTransformState}
    {r : List ((Expression.Ident × Lambda.LTy) × Expression.Expr)}
    (h : genArgExprIdentsTrip pfx taken inputs args σ = (.ok r, σ')) :
    inputs.length = args.length ∧ ∃ as γ', genArgExprIdents pfx taken args.length σ.genState =
      (as, γ') ∧ σ' = { σ with genState := γ' } ∧ as.length = args.length ∧
      r = (as.zip inputs.unzip.2).zip args := by
  unfold genArgExprIdentsTrip at h
  split at h
  · cases h
  rename_i hlen
  replace h := bind_ok_inv _ _ h
  obtain ⟨as, σ1, h1, h⟩ := h
  obtain ⟨rfl, rfl⟩ := ok_pair_inj h
  obtain ⟨γ', hg, rfl⟩ := liftM_run h1
  refine ⟨by simpa using hlen, as, γ', hg, rfl, ?_, rfl⟩
  have hlen := List.mapM_stateM_length (fun _ => genArgExprIdent pfx taken)
    (List.replicate args.length ()) σ.genState
  simp only [genArgExprIdents] at hg
  rw [hg] at hlen
  simpa using hlen

/-- A successful `genOutExprIdentsTrip` pairs the names `genOutExprIdents` generates, one per
    result variable, with the output types and the result variables, and changes only the
    generator. -/
theorem genOutExprIdentsTrip_run {Visibility : Type} {pfx : String}
    {taken : Std.HashSet String} {outputs : @Lambda.LTySignature Visibility}
    {lhs : List Expression.Ident} {σ σ' : CoreTransformState}
    {r : List ((Expression.Ident × Expression.Ty) × Expression.Ident)}
    (h : genOutExprIdentsTrip pfx taken outputs lhs σ = (.ok r, σ')) :
    outputs.length = lhs.length ∧ ∃ os γ', genOutExprIdents pfx taken lhs σ.genState =
      (os, γ') ∧ σ' = { σ with genState := γ' } ∧ os.length = lhs.length ∧
      r = (os.zip outputs.unzip.2).zip lhs := by
  unfold genOutExprIdentsTrip at h
  split at h
  · cases h
  rename_i hlen
  replace h := bind_ok_inv _ _ h
  obtain ⟨os, σ1, h1, h⟩ := h
  obtain ⟨rfl, rfl⟩ := ok_pair_inj h
  obtain ⟨γ', hg, rfl⟩ := liftM_run h1
  refine ⟨by simpa using hlen, os, γ', hg, rfl, ?_, rfl⟩
  have hlen := List.mapM_stateM_length (genOutExprIdent pfx taken) lhs σ.genState
  simp only [genOutExprIdents] at hg
  rw [hg] at hlen
  exact hlen

/-- The `init`s `createInitCmds` builds define the names of its triples. -/
theorem createInitCmds_definedVars
    (trips : List ((Expression.Ident × Expression.Ty) × Expression.Expr))
    (md : Imperative.MetaData Expression) :
    (createInitCmds trips md).flatMap Imperative.CmdExt.definedVars = trips.map (·.1.1) := by
  induction trips with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨⟨v, ty⟩, e⟩ := t
    simp only [createInitCmds, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [ih]; rfl

/-- The `init`s `createInitVarCmds` builds define the names of its triples. -/
theorem createInitVarCmds_definedVars
    (trips : List ((Expression.Ident × Expression.Ty) × Expression.Ident))
    (md : Imperative.MetaData Expression) :
    (createInitVarCmds trips md).flatMap Imperative.CmdExt.definedVars = trips.map (·.1.1) := by
  induction trips with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨⟨v, ty⟩, e⟩ := t
    simp only [createInitVarCmds, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [ih]; rfl

section CmdRuns

open Imperative

/-- Running the `init`s `createInitCmds trips md`, whose names are distinct and unbound in `σ`
    and whose expressions evaluate, in every store agreeing with `σ` off those names, to values
    `vs` of their declared types, binds each name to its value and changes nothing else. -/
theorem createInitCmds_run (π : String → Option Procedure) {fac : Expression.Factory}
    (hvar : WellFormedSemanticEvalVar (P := Expression) fac) (md : Imperative.MetaData Expression) :
    ∀ (trips : List ((Expression.Ident × Expression.Ty) × Expression.Expr))
      (vs : List Expression.Val)
      (σ : CoreStore),
      (trips.map (·.1.1)).Nodup → (∀ x ∈ trips.map (·.1.1), σ x = none) →
      List.Rel₂ (fun (t : (Expression.Ident × Expression.Ty) × Expression.Expr) v =>
        (∀ σ' : CoreStore, (∀ y, y ∉ trips.map (·.1.1) → σ' y = σ y) →
          Expression.eval fac σ' t.2 = some v) ∧ HasVal.valueOfTy fac v t.1.2) trips vs →
      ∃ σ', CmdsRun (EvalCommandE π) fac σ (createInitCmds trips md) [] σ' [] ∧
        (∀ y, y ∉ trips.map (·.1.1) → σ' y = σ y) ∧
        List.Rel₂ (fun (t : (Expression.Ident × Expression.Ty) × Expression.Expr) v =>
          σ' t.1.1 = some v) trips vs
  | [], _, σ, _, _, .nil =>
    ⟨σ, by simpa [createInitCmds] using CmdsRun.stop _ [], fun _ _ => rfl, .nil⟩
  | ((x, ty), e) :: trips, v :: vs, σ, hnd, hund, .cons ⟨hev, hty⟩ hrest => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    let σ₁ : CoreStore := fun y => if y = x then some v else σ y
    have hσ₁ : ∀ y, y ≠ x → σ₁ y = σ y := fun y hy => by simp [σ₁, hy]
    obtain ⟨σ', hrun, hfr, hvals⟩ := createInitCmds_run π hvar md trips vs σ₁ hnd.2
      (fun y hy => by
        rw [hσ₁ y fun h => hnd.1 (h ▸ hy)]
        exact hund y (List.mem_cons_of_mem _ hy))
      (hrest.imp fun {t w} ⟨h1, h2⟩ => ⟨fun σ'' h'' => h1 σ'' fun y hy => by
        rw [h'' y fun h => hy (List.mem_cons_of_mem _ h)]
        exact hσ₁ y fun h => hy (h ▸ List.mem_cons_self), h2⟩)
    have hx : σ x = none := hund x List.mem_cons_self
    have hinit : EvalCommandE π fac σ (createInitCmd ((x, ty), e) md) σ₁ [] := by
      simp only [createInitCmd]
      exact EvalCmdExtE.cmd_sem (.eval_init (hev σ fun _ _ => rfl)
        (.init hx (by simp [σ₁]) fun y hy => hσ₁ y (Ne.symm hy)) hty hvar)
    refine ⟨σ', by simpa [createInitCmds] using CmdsRun.step hinit hrun, fun y hy => ?_,
      .cons ?_ ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hy
      rw [hfr y hy.2]
      exact hσ₁ y hy.1
    · show σ' x = some v
      rw [hfr x hnd.1]
      simp [σ₁]
    · exact hvals

/-- **Running fresh `init`s.**  Running `createInitCmds trips md` from `σ`, where the names of
    `trips` are distinct and unbound and each expression evaluates at `σ` to a value of its
    declared type and reads none of the names, binds each name to the value of its expression
    and changes nothing else. -/
theorem createInitCmds_run' (π : String → Option Procedure) {fac : Expression.Factory}
    (hvar : WellFormedSemanticEvalVar (P := Expression) fac) (md : Imperative.MetaData Expression)
    (trips : List ((Expression.Ident × Expression.Ty) × Expression.Expr)) (σ : CoreStore)
    (hnd : (trips.map (·.1.1)).Nodup) (hund : ∀ x ∈ trips.map (·.1.1), σ x = none)
    (hval : ∀ t ∈ trips, ∃ v, Expression.eval fac σ t.2 = some v ∧
      HasVal.valueOfTy fac v t.1.2 ∧
      ∀ y ∈ HasFvars.getFvars (P := Expression) t.2, y ∉ trips.map (·.1.1)) :
    ∃ σ', CmdsRun (EvalCommandE π) fac σ (createInitCmds trips md) [] σ' [] ∧
      (∀ y, y ∉ trips.map (·.1.1) → σ' y = σ y) ∧
      ∀ t ∈ trips, σ' t.1.1 = Expression.eval fac σ t.2 := by
  obtain ⟨vs, hvs⟩ := List.exists_rel₂_of_forall_mem (R := fun
      (t : (Expression.Ident × Expression.Ty) × Expression.Expr) v =>
      Expression.eval fac σ t.2 = some v ∧ HasVal.valueOfTy fac v t.1.2 ∧
      ∀ y ∈ HasFvars.getFvars (P := Expression) t.2, y ∉ trips.map (·.1.1)) trips hval
  obtain ⟨σ', hrun, hfr, hvals⟩ := createInitCmds_run π hvar md trips vs σ hnd hund
    (hvs.imp_mem fun t _ v ⟨hev, hty, hfv⟩ =>
      ⟨fun σ'' h'' => by
        rw [Core.Expression.eval_congr t.2 fun y hy => h'' y (hfv y hy)]; exact hev, hty⟩)
  refine ⟨σ', hrun, hfr, ?_⟩
  have key : List.Rel₂ (fun (t : (Expression.Ident × Expression.Ty) × Expression.Expr) v =>
      σ' t.1.1 = some v ∧ Expression.eval fac σ t.2 = some v) trips vs := by
    have hvs' : List.Rel₂ (fun (t : (Expression.Ident × Expression.Ty) × Expression.Expr) v =>
        Expression.eval fac σ t.2 = some v) trips vs := hvs.imp_mem fun _ _ _ h => h.1
    clear hrun hfr hval hund hnd hvs
    induction hvals with
    | nil => exact .nil
    | cons h _ ih =>
      cases hvs' with
      | cons h' hs' => exact .cons ⟨h, h'⟩ (ih hs')
  exact List.Rel₂.forall_mem (fun t v ⟨h1, h2⟩ => h1.trans h2.symm) key

/-- Havocking distinct variables `xs` from a store `τ` agreeing with `σ` on them can reach the
    values a positional update of `σ` writes, each of the type of the value it replaces. -/
theorem createHavocCmds_run (π : String → Option Procedure) {fac : Expression.Factory}
    (hvar : WellFormedSemanticEvalVar (P := Expression) fac) (md : Imperative.MetaData Expression)
    {xs : List Expression.Ident} {vs : List Expression.Val} {σ σ' : CoreStore}
    (hups : UpdateStates σ xs vs σ') :
    ∀ (τ : CoreStore), List.Rel₂ (HasVal.valueOfStoredTy (P := Expression) fac σ) xs vs →
      xs.Nodup → (∀ x ∈ xs, τ x = σ x) →
      ∃ τ', CmdsRun (EvalCommandE π) fac τ (createHavocCmds xs md) [] τ' [] ∧
        (∀ y, y ∉ xs → τ' y = τ y ∧ σ' y = σ y) ∧ (∀ x ∈ xs, τ' x = σ' x) := by
  induction hups with
  | update_none =>
    exact fun τ _ _ _ => ⟨τ, by simpa [createHavocCmds] using CmdsRun.stop _ [],
      fun _ _ => ⟨rfl, rfl⟩, fun _ h => nomatch h⟩
  | @update_some σ x v σ₁ xs vs σ' hup hrest ih =>
    intro τ htys' hnd hag
    cases htys' with | cons hty htys => ?_
    obtain ⟨hprev, hsome, hfr⟩ := hup
    rw [List.nodup_cons] at hnd
    let τ₁ : CoreStore := fun y => if y = x then some v else τ y
    have hτx : τ x = σ x := hag x List.mem_cons_self
    obtain ⟨τ', hrun, hfr', hxs⟩ := ih τ₁
      (htys.imp_mem fun y hy w h => by
        obtain ⟨p, t, hp, h1, h2⟩ := h
        exact ⟨p, t, by rw [hfr y fun e => hnd.1 (e ▸ hy)]; exact hp, h1, h2⟩)
      hnd.2 fun y hy => by
        have hyx : y ≠ x := fun e => hnd.1 (e ▸ hy)
        simp only [τ₁, hyx, ↓reduceIte]
        rw [hag y (List.mem_cons_of_mem _ hy), hfr y (Ne.symm hyx)]
    have hset : EvalCommandE π fac τ (createHavocCmd x md) τ₁ [] := by
      simp only [createHavocCmd]
      refine EvalCmdExtE.cmd_sem (.eval_set_nondet (v := v) (.update (by rw [hτx]; exact hprev)
        (by simp [τ₁]) fun y hy => by simp [τ₁, Ne.symm hy]) ?_ hvar)
      obtain ⟨p, t, hp, h1, h2⟩ := hty
      exact ⟨p, t, by rw [hτx]; exact hp, h1, h2⟩
    refine ⟨τ', by simpa [createHavocCmds] using CmdsRun.step hset hrun, fun y hy => ?_,
      fun y hy => ?_⟩
    · simp only [List.mem_cons, not_or] at hy
      obtain ⟨h1, h2⟩ := hfr' y hy.2
      refine ⟨by rw [h1]; simp [τ₁, hy.1], by rw [h2, hfr y (Ne.symm hy.1)]⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · rw [(hfr' y hnd.1).1, (hfr' y hnd.1).2]
        simp [τ₁, hsome]
      · exact hxs y hy

end CmdRuns

end Transform

end Core

end -- public section
