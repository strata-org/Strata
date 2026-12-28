/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.SymExecProps
import all Strata.Languages.Core.SymExec
import all Strata.DL.Imperative.Interpreter

/-! # A Hoare logic over the path explorer's monad

The path explorer runs each step in `ForkM`, whose computations map a path state to a list of
outcomes, each with its path state. `ForkM.Triple c Inv Rel P x Q` says: from every path state
satisfying the precondition `P` and the invariant `Inv`, every outcome of `x` under the
configuration `c` satisfies `Inv`, is related to the start by `Rel`, and, if it continues with a
value `a`, satisfies the postcondition `Q a`. The relation is a preorder (`ForkM.PathPreorder`).

* The structural rules: `Triple.pure`, `Triple.throw`, `Triple.bind` (and `Triple.bindV`, for a
  postcondition that does not depend on the path state), `Triple.conseq`, `Triple.post`,
  `Triple.frame`, `Triple.and`, `Triple.of_pre`, `Triple.forM`; `Triple.triv`: every computation
  meets the triple that is `True` throughout.
* The effects of the path explorer, each by what it does to the path state: `Triple.choose`,
  `Triple.evalCond`, `Triple.assumeCond`, `Triple.record`, `Triple.branch`, `Triple.nameValue`.
* One base command, case by case: `Triple.stepBaseCmdStore`.
-/

namespace Core.SymExec

open Imperative Lambda

public section

namespace ForkM

/-- A reflexive and transitive relation on path states. -/
class PathPreorder (R : PathState → PathState → Prop) : Prop where
  refl : ∀ st, R st st
  trans : ∀ {a b d}, R a b → R b d → R a d

/-- The total relation is a preorder. -/
instance : PathPreorder (fun _ _ => True) := ⟨fun _ => trivial, fun _ _ => trivial⟩

/-- From every path state with `P` and `Inv`, every outcome of `x` has `Inv`, is related by
    `Rel` to the start, and its value, if any, satisfies `Q` at the outcome's path state. -/
@[expose] def Triple {α : Type} (c : ExploreCfg) (Inv : PathState → Prop)
    (Rel : PathState → PathState → Prop) (P : PathState → Prop) (x : ForkM α)
    (Q : α → PathState → Prop) : Prop :=
  ∀ st, P st → Inv st → ∀ o ∈ x c st, Inv o.2 ∧ Rel st o.2 ∧ ∀ a, o.1 = .ok a → Q a o.2

/-- The outcomes of a bind: those of the continuation from a continuing outcome of the first
    computation, and the first computation's stopped outcomes. -/
private theorem mem_bind {α β : Type} {c : ExploreCfg} {x : ForkM α} {f : α → ForkM β}
    {st : PathState} {o : Out β × PathState} (ho : o ∈ (x >>= f) c st) :
    ∃ o1 ∈ x c st, (∃ a, o1.1 = .ok a ∧ o ∈ f a c o1.2) ∨
      (∃ r, o1.1 = .stop r ∧ o = (.stop r, o1.2)) := by
  have ho' : o ∈ (x c st).flatMap fun (o, st') => match o with
      | .ok a => f a c st'
      | .stop r => [(.stop r, st')] := ho
  obtain ⟨⟨o1, st1⟩, h1, ho⟩ := List.mem_flatMap.1 ho'
  refine ⟨_, h1, ?_⟩
  cases o1 with
  | ok a => exact Or.inl ⟨a, rfl, ho⟩
  | stop r =>
    simp only [List.mem_singleton] at ho
    exact Or.inr ⟨r, rfl, ho⟩

namespace Triple

variable {c : ExploreCfg} {Inv : PathState → Prop} {Rel : PathState → PathState → Prop}

/-- A computation with one outcome satisfies a triple when that outcome does. -/
theorem of_single {α : Type} {P : PathState → Prop} {Q : α → PathState → Prop} {x : ForkM α}
    (hx : ∀ st, P st → Inv st → ∃ o, x c st = [o] ∧
      Inv o.2 ∧ Rel st o.2 ∧ ∀ a, o.1 = .ok a → Q a o.2) :
    Triple c Inv Rel P x Q := by
  intro st hp hi o ho
  obtain ⟨o', he, h⟩ := hx st hp hi
  rw [he, List.mem_singleton] at ho
  subst ho
  exact h

/-- A stronger precondition and a weaker postcondition. -/
theorem conseq {α : Type} {P P' : PathState → Prop} {Q Q' : α → PathState → Prop}
    {x : ForkM α} (hx : Triple c Inv Rel P x Q) (hp : ∀ st, P' st → P st)
    (hq : ∀ a st, Q a st → Q' a st) : Triple c Inv Rel P' x Q' := by
  intro st hp' hi o ho
  obtain ⟨h1, h2, h3⟩ := hx st (hp _ hp') hi o ho
  exact ⟨h1, h2, fun a ha => hq _ _ (h3 a ha)⟩

/-- A weaker postcondition. -/
theorem post {α : Type} {P : PathState → Prop} {Q Q' : α → PathState → Prop} {x : ForkM α}
    (hx : Triple c Inv Rel P x Q) (hq : ∀ a st, Q a st → Q' a st) : Triple c Inv Rel P x Q' :=
  hx.conseq (fun _ h => h) hq

/-- A fact the precondition gives can be used to prove the triple. -/
theorem of_pre {α : Type} {P : PathState → Prop} {Q : α → PathState → Prop} {x : ForkM α}
    {T : Prop} (h : ∀ st, P st → T) (hx : T → Triple c Inv Rel P x Q) : Triple c Inv Rel P x Q :=
  fun st hp => hx (h _ hp) st hp

/-- A property kept along `Rel` between states with `Inv` holds after when it holds before. -/
theorem frame {α : Type} {P R : PathState → Prop} {Q : α → PathState → Prop} {x : ForkM α}
    (hx : Triple c Inv Rel P x Q) (hR : ∀ st st', R st → Inv st' → Rel st st' → R st') :
    Triple c Inv Rel (fun st => P st ∧ R st) x (fun a st => Q a st ∧ R st) := by
  intro st hp hi o ho
  obtain ⟨h1, h2, h3⟩ := hx st hp.1 hi o ho
  exact ⟨h1, h2, fun a ha => ⟨h3 a ha, hR _ _ hp.2 h1 h2⟩⟩

/-- Two triples of the same computation give the triple of their conjunctions. -/
theorem and {α : Type} {Inv' : PathState → Prop} {Rel' : PathState → PathState → Prop}
    {P P' : PathState → Prop} {Q Q' : α → PathState → Prop} {x : ForkM α}
    (h₁ : Triple c Inv Rel P x Q) (h₂ : Triple c Inv' Rel' P' x Q') :
    Triple c (fun st => Inv st ∧ Inv' st) (fun st st' => Rel st st' ∧ Rel' st st')
      (fun st => P st ∧ P' st) x (fun a st => Q a st ∧ Q' a st) := by
  intro st hp hi o ho
  obtain ⟨a1, a2, a3⟩ := h₁ st hp.1 hi.1 o ho
  obtain ⟨b1, b2, b3⟩ := h₂ st hp.2 hi.2 o ho
  exact ⟨⟨a1, b1⟩, ⟨a2, b2⟩, fun a ha => ⟨a3 a ha, b3 a ha⟩⟩

/-- Every computation meets the triple whose invariant, relation, precondition and
    postcondition are all `True`. -/
theorem triv {α : Type} (x : ForkM α) :
    Triple c (fun _ => True) (fun _ _ => True) (fun _ => True) x (fun _ _ => True) :=
  fun _ _ _ _ _ => ⟨trivial, trivial, fun _ _ => trivial⟩

variable [PathPreorder Rel]

/-- `pure a` satisfies `Q` when the precondition implies `Q a`. -/
theorem pure {α : Type} {P : PathState → Prop} {Q : α → PathState → Prop} (a : α)
    (h : ∀ st, P st → Q a st) : Triple c Inv Rel P (Pure.pure a : ForkM α) Q := by
  intro st hp hi o ho
  simp only [Pure.pure, List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho
  exact ⟨hi, PathPreorder.refl _, fun b hb => by cases hb; exact h _ hp⟩

/-- `throw r` satisfies every postcondition. -/
theorem throw {α : Type} {P : PathState → Prop} {Q : α → PathState → Prop} (r : StopReason) :
    Triple c Inv Rel P (MonadExcept.throw r : ForkM α) Q := by
  intro st _ hi o ho
  simp only [MonadExcept.throw, List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho
  exact ⟨hi, PathPreorder.refl _, fun _ hb => by simp at hb⟩

/-- Sequencing: the continuation runs from the first computation's postcondition. -/
theorem bind {α β : Type} {P : PathState → Prop} {Q₁ : α → PathState → Prop}
    {Q₂ : β → PathState → Prop} {x : ForkM α} {f : α → ForkM β}
    (hx : Triple c Inv Rel P x Q₁) (hf : ∀ a, Triple c Inv Rel (Q₁ a) (f a) Q₂) :
    Triple c Inv Rel P (x >>= f) Q₂ := by
  intro st hp hi o ho
  obtain ⟨o1, h1, ⟨a, ha, h⟩ | ⟨r, -, rfl⟩⟩ := mem_bind ho
  · obtain ⟨i1, r1, q1⟩ := hx st hp hi o1 h1
    obtain ⟨i2, r2, q2⟩ := hf a o1.2 (q1 a ha) i1 o h
    exact ⟨i2, PathPreorder.trans r1 r2, q2⟩
  · obtain ⟨i1, r1, -⟩ := hx st hp hi o1 h1
    exact ⟨i1, r1, fun _ hb => by simp at hb⟩

/-- Sequencing, for a first computation whose postcondition does not depend on the path state:
    the continuation runs on every value satisfying it. -/
theorem bindV {α β : Type} {P : PathState → Prop} {Q₁ : α → Prop} {Q₂ : β → PathState → Prop}
    {x : ForkM α} {f : α → ForkM β} (hx : Triple c Inv Rel P x (fun a _ => Q₁ a))
    (hf : ∀ a, Q₁ a → Triple c Inv Rel (fun _ => True) (f a) Q₂) :
    Triple c Inv Rel P (x >>= f) Q₂ :=
  hx.bind fun a => of_pre (fun _ h => h) fun h => (hf a h).conseq (fun _ _ => trivial)
    fun _ _ h => h

/-- `forM` of computations that each keep `P` keeps `P`. -/
theorem forM {α : Type} {P : PathState → Prop} (f : α → ForkM PUnit) :
    ∀ l : List α, (∀ a ∈ l, Triple c Inv Rel P (f a) (fun _ => P)) →
      Triple c Inv Rel P (l.forM f) (fun _ => P)
  | [], _ => Triple.pure _ fun _ h => h
  | a :: as, h => (h a (by simp)).bind fun _ =>
      Triple.forM f as fun b hb => h b (List.mem_cons_of_mem _ hb)

/-! ## The effects -/

/-- `choose` gives the symbol at the counter and records it as a choice. -/
theorem choose {P : PathState → Prop} {Q : Expression.Expr → PathState → Prop} (name : String)
    (F : Lambda.Factory CoreLParams) (σ : RStore Expression) (ty : Expression.Ty)
    (h : ∀ st, P st → Inv st → ∀ mty, ty.toMonoType? = some mty →
      Inv { st with next := st.next + 1,
                    choices := .sym (mkSym c.pre st.next mty name) :: st.choices } ∧
      Rel st { st with next := st.next + 1,
                       choices := .sym (mkSym c.pre st.next mty name) :: st.choices } ∧
      Q (mkSym c.pre st.next mty name)
        { st with next := st.next + 1,
                  choices := .sym (mkSym c.pre st.next mty name) :: st.choices }) :
    Triple c Inv Rel P
      (@InterpEffects.choose Expression (symLang c) ForkM (forkEffects c name) F σ ty) Q := by
  intro st hp hi o ho
  have he := choose_eq c name F σ ty c st
  rw [he] at ho
  split at ho
  · rename_i mty hmty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    obtain ⟨h1, h2, h3⟩ := h st hp hi mty hmty
    exact ⟨h1, h2, fun a ha => by cases ha; exact h3⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    exact ⟨hi, PathPreorder.refl _, fun _ hb => by simp at hb⟩

/-- `evalCond` keeps the path state and gives the value of the condition. -/
theorem evalCond {P : PathState → Prop} {Q : Expression.Expr → PathState → Prop}
    (arg : REventArg Expression (Lambda.Factory CoreLParams))
    (h : ∀ st, P st → Inv st → ∀ v, symEval c arg.factory arg.store arg.expr = some v →
      Q v st) :
    Triple c Inv Rel P (SymExec.evalCond arg) Q := by
  intro st hp hi o ho
  unfold SymExec.evalCond at ho
  split at ho
  · rename_i v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    exact ⟨hi, PathPreorder.refl _, fun a ha => by cases ha; exact h st hp hi v hv⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    exact ⟨hi, PathPreorder.refl _, fun _ hb => by simp at hb⟩

/-- `assumeCond` keeps the path state, or adds the condition, over the path's named values, in
    front of the path condition. -/
theorem assumeCond {P : PathState → Prop} {Q : Unit → PathState → Prop} (l : String)
    (v : Expression.Expr) (md : MetaData Expression)
    (h₀ : ∀ st, P st → Inv st → Q () st)
    (h₁ : ∀ st, P st → Inv st →
      Inv { st with pc := (l, st.memo.rewrite v, md) :: st.pc } ∧
      Rel st { st with pc := (l, st.memo.rewrite v, md) :: st.pc } ∧
      Q () { st with pc := (l, st.memo.rewrite v, md) :: st.pc }) :
    Triple c Inv Rel P (SymExec.assumeCond l v md) Q := by
  intro st hp hi o ho
  unfold SymExec.assumeCond at ho
  dsimp only at ho
  split at ho <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ho <;> subst ho
  · exact ⟨hi, PathPreorder.refl _, fun _ _ => h₀ st hp hi⟩
  · obtain ⟨h1, h2, h3⟩ := h₁ st hp hi
    exact ⟨h1, h2, fun _ _ => h3⟩

omit [PathPreorder Rel] in
/-- `record` records an obligation at the path's current point, of the given condition. -/
theorem record {P : PathState → Prop} {Q : Unit → PathState → Prop} (k : OblKind)
    (arg : REventArg Expression (Lambda.Factory CoreLParams)) (v : Expression.Expr)
    (h : ∀ st, P st → Inv st → ∀ o : Obl, o.pc = st.pc → o.cond = v →
      o.choices = st.choices → o.defs = st.defs →
      Inv { st with segment := o :: st.segment } ∧
      Rel st { st with segment := o :: st.segment } ∧
      Q () { st with segment := o :: st.segment }) :
    Triple c Inv Rel P (SymExec.record k arg v) Q := by
  intro st hp hi o ho
  unfold SymExec.record at ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho
  exact (fun H => ⟨H.1, H.2.1, fun _ _ => H.2.2⟩) (h st hp hi
    { kind := k, label := arg.label, pc := st.pc, cond := v, md := arg.metadata,
      choices := st.choices, merged := st.merged, defs := st.defs, varsAt := _ } rfl rfl rfl rfl)

/-- `branch` keeps the path state, or forks it, adding the guard, over the path's named values,
    or its negation in front of the path condition. -/
theorem branch {P : PathState → Prop} {Q : Bool → PathState → Prop}
    (F : Lambda.Factory CoreLParams) (σ : RStore Expression) (g : Expression.Expr)
    (h₀ : ∀ st, P st → Inv st → ∀ b, Q b st)
    (h₁ : ∀ st, P st → Inv st → ∀ (l : String) (e : Expression.Expr) (b : Bool),
      (e = st.memo.rewrite g ∨ e = negate (st.memo.rewrite g)) →
      Inv { st with pc := (l, e, #[]) :: st.pc } ∧
      Rel st { st with pc := (l, e, #[]) :: st.pc } ∧
      Q b { st with pc := (l, e, #[]) :: st.pc }) :
    Triple c Inv Rel P
      (@InterpEffects.branch Expression (symLang c) ForkM (forkEffects c) _ F σ g) Q := by
  intro st hp hi o ho
  have he : @InterpEffects.branch Expression (symLang c) ForkM (forkEffects c) _ F σ g c st = _ :=
      forkBranch_eq c F σ g c st
  rw [he] at ho
  dsimp only at ho
  split at ho
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho; exact ⟨hi, PathPreorder.refl _, fun _ _ => h₀ st hp hi _⟩
  · split at ho
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; exact ⟨hi, PathPreorder.refl _, fun _ _ => h₀ st hp hi _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · obtain ⟨h1, h2, h3⟩ := h₁ st hp hi _ _ true (Or.inl rfl)
        exact ⟨h1, h2, fun a ha => by cases ha; exact h3⟩
      · obtain ⟨h1, h2, h3⟩ := h₁ st hp hi _ _ false (Or.inr rfl)
        exact ⟨h1, h2, fun a ha => by cases ha; exact h3⟩

/-- `nameValue x v` gives `v`, keeping the path state; or a symbol the memo records for `v` at
    `x`'s recorded type, keeping the path state; or the symbol at the counter, defined as `v`. -/
theorem nameValue {P : PathState → Prop} {Q : Expression.Expr → PathState → Prop}
    (x : CoreIdent) (v : Expression.Expr)
    (h₀ : ∀ st, P st → Inv st → Q v st)
    (h₁ : ∀ st ty t, P st → Inv st → st.types[x]? = some ty → st.memo.find? ty v = some t →
      Q t st)
    (h₂ : ∀ st ty, P st → Inv st → st.types[x]? = some ty → st.memo.find? ty v = none →
      Inv { st with next := st.next + 1,
                    defs := { sym := mkSym c.pre st.next ty x.name, value := v,
                              idx := st.next } :: st.defs,
                    memo := st.memo.insert ty v (mkSym c.pre st.next ty x.name) } ∧
      Rel st { st with next := st.next + 1,
                       defs := { sym := mkSym c.pre st.next ty x.name, value := v,
                                 idx := st.next } :: st.defs,
                       memo := st.memo.insert ty v (mkSym c.pre st.next ty x.name) } ∧
      Q (mkSym c.pre st.next ty x.name)
        { st with next := st.next + 1,
                  defs := { sym := mkSym c.pre st.next ty x.name, value := v,
                            idx := st.next } :: st.defs,
                  memo := st.memo.insert ty v (mkSym c.pre st.next ty x.name) }) :
    Triple c Inv Rel P (SymExec.nameValue x v) Q := by
  intro st hp hi o ho
  rcases nameValue_spec x v c st with hn | ⟨ty, t, hty, hf, hn⟩ | ⟨ty, hty, hf, hn⟩ <;>
    rw [hn] at ho <;> simp only [List.mem_singleton] at ho <;> subst ho
  · exact ⟨hi, PathPreorder.refl _, fun a ha => by cases ha; exact h₀ st hp hi⟩
  · exact ⟨hi, PathPreorder.refl _, fun a ha => by cases ha; exact h₁ st ty t hp hi hty hf⟩
  · obtain ⟨h1, h2, h3⟩ := h₂ st ty hp hi hty hf
    exact ⟨h1, h2, fun a ha => by cases ha; exact h3⟩

/-! ## Base commands -/

/-- A base command meets a triple when each of its cases does: a deterministic `init` of an
    unbound variable or `set` of a bound one, with the value its right-hand side evaluates to;
    a nondeterministic one, with the value `choose` draws; and an `assert`, `check`, `assume`
    or `cover`, whose emitted events keep `P` and whose store is unchanged. -/
theorem stepBaseCmdStore {P : PathState → Prop}
    {Q : @IStore Expression (symLang c) → PathState → Prop} (fuel : Nat)
    (F : Lambda.Factory CoreLParams) (σ : @IStore Expression (symLang c))
    (base : Imperative.Cmd Expression) :
    letI := symLang c
    letI := forkEffects c (havocName base)
    (∀ name ty e md v, base = .init name ty (.det e) md → σ.get name = none →
      symEval c F σ.get e = some v → ∀ st, P st → Q (σ.update name v) st) →
    (∀ name ty md, base = .init name ty .nondet md → σ.get name = none →
      Triple c Inv Rel P (InterpEffects.choose (P := Expression) F σ.get ty)
        fun v => Q (σ.update name v)) →
    (∀ name e md old v, base = .set name (.det e) md → σ.get name = some old →
      symEval c F σ.get e = some v → ∀ st, P st → Q (σ.update name v) st) →
    (∀ name md old ty, base = .set name .nondet md → σ.get name = some old →
      InterpLang.typeOf (P := Expression) F old = some ty →
      Triple c Inv Rel P (InterpEffects.choose (P := Expression) F σ.get ty)
        fun v => Q (σ.update name v)) →
    (∀ k l e md, base = .event k l e md →
      (∀ ev ∈ Cmd.rEmittedEvents base F σ.get,
        Triple c Inv Rel P (InterpEffects.emit (P := Expression) ev) fun _ => P) ∧
      ∀ st, P st → Q σ st) →
    Triple c Inv Rel P (Imperative.stepBaseCmdStore (m := ForkM) fuel F σ base) Q := by
  letI := symLang c
  letI := forkEffects c (havocName base)
  intro hinit hinitN hset hsetN hev
  unfold Imperative.stepBaseCmdStore
  cases base with
  | init name ty e md =>
    cases e with
    | det e =>
      dsimp only [InterpMeter.evalE_unmetered]
      split
      · exact Triple.throw _
      · rename_i hnone
        split
        · exact Triple.throw _
        · rename_i v hv
          split
          · exact Triple.pure _ (hinit _ _ _ _ _ rfl (by simpa using hnone) hv)
          · exact Triple.throw _
    | nondet =>
      dsimp only
      split
      · exact Triple.throw _
      · rename_i hnone
        exact (hinitN _ _ _ rfl (by simpa using hnone)).bind fun _ =>
          Triple.pure _ fun _ h => h
  | set name e md =>
    cases e with
    | det e =>
      dsimp only [InterpMeter.evalE_unmetered]
      split
      · exact Triple.throw _
      · rename_i old hold
        split
        · exact Triple.throw _
        · rename_i v hv
          split
          · exact Triple.pure _ (hset _ _ _ _ _ rfl hold hv)
          · exact Triple.throw _
    | nondet =>
      dsimp only
      split
      · exact Triple.throw _
      · rename_i old hold
        split
        · exact Triple.throw _
        · rename_i ty hty
          refine (hsetN _ _ _ _ rfl hold hty).bind fun _ => ?_
          split
          · exact Triple.pure _ fun _ h => h
          · exact Triple.throw _
  | assert l e md | check l e md | assume l e md | cover l e md =>
    obtain ⟨hemit, hkeep⟩ := hev _ _ _ _ rfl
    exact (Triple.forM _ _ hemit).bind fun _ => Triple.pure _ hkeep

end Triple

end ForkM

end -- public section

end Core.SymExec
