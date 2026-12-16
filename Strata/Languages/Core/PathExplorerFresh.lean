/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.SymExecProps
public import Strata.DL.Lambda.LExprEvalFuelProps
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
public import Strata.DL.Imperative.StmtProps
public import Strata.DL.Imperative.InterpreterConfigProps
public import Strata.Languages.Core.PathExplorerObligations
import all Strata.DL.Imperative.InterpreterConfig
import all Strata.DL.Imperative.Interpreter
import all Strata.DL.Imperative.InterpreterCFG
import all Strata.Languages.Core.SymExec
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerCoverage
import all Strata.Languages.Core.PathExplorerComplete
import all Strata.Languages.Core.PathExplorerObligations
import all Strata.Languages.Core.PathExplorerProps
import all Strata.DL.Imperative.Procedure
import all Strata.DL.Lambda.LExprEvalFuelProps

/-! # Freshness of symbols

A path's data mentions only symbols below its counter: every free variable of a stored value,
of a path-condition entry, of a definition and of an obligation is a symbol created with an
index below the counter (`SymsBelow`, `StoreBelow`, `PathBelow`, `DefsBelow`, `OblBelow`). With
it goes the memo invariant (`MemoSound`): the memo records only definitions of the path, so a
symbol `nameValue` reuses from it is below the counter too. The index is read off the name
`mkSym` builds (`symIdent`): `SymBelow pre n x` says that `x` is the name of the `k`-th symbol
for some `k < n`.

* `symEval_symsBelow`: evaluating an expression that mentions no name with the symbol prefix
  (`exprNoSym`) on a store below `n` gives a value below `n`. It rests on `eval_getVars_origin`
  (every free variable of `eval`'s result is one of the input or of a value the store gives a
  variable of the input) and needs a well-formed factory and a store that binds no symbol.
* `structured_step_fresh`, `cfg_step_fresh`, and `structured_step_seed_fresh`,
  `cfg_step_seed_fresh` for the call the explorer makes (counter seeded at `seed`, no recorded
  obligations): one engine step keeps the configuration's statements free of symbol names and
  its stores below the counter (`CfgBelow`, `BlockCfgBelow`), gives path conditions and
  obligations below the outcome's counter, never lowers the counter, and records the
  symbols it creates, numbered from the start's counter up to below the outcome's, newest first
  (`Created`; a number a definition takes, `nameValue`, is recorded as no choice).
* `structured_stepKeeps_below`, `cfg_stepKeeps_below`: the same, the memo invariant included,
  as a property every step at a fresh seed keeps (`StepKeeps`), with the path's own counter as
  the bound, to add to a property for `exploreWith_covers_obls` (`StepClosedObls.and`).
* `exploreWith_fresh`, with `structured_exploreWith_fresh` and `cfg_exploreWith_fresh`: in a run
  that never merges, every ended path's store and path condition,
  every recorded obligation and every obligation in the tree mention only symbols below the
  final counter `Explored.next` (`ExploredBelow`). The explorer seeds each step with its own
  counter `DState.next`, and raises it past every outcome's counter (`recordStep`); every path
  still to run has its data below it.
* `exploreProcWith_fresh`: the same for a procedure's run. Its contract and body mention no
  name with the prefix the run picks (`procNoSym`: the prefix avoids every name the procedure
  reads or declares); the start binds each formal to the symbol whose index is its position,
  below the start counter, the number of formals.
* `denoteEval_agree_below`: two value stores that agree on the symbols below `n` give a term
  below `n` the same denotation.

The side condition on the program's text is needed: `symEval` keeps an unbound name with the
symbol prefix in its result, so a program that names such a variable puts it in its data
whatever the counter.
-/

namespace Core.SymExec

open Imperative Lambda

@[expose] public section

/-! ## Symbols below a counter -/

/-- `x` has the form of a symbol name, `symIdent pre k name`, for some `k < n`. -/
def SymBelow (pre : String) (n : Nat) (x : CoreIdent) : Prop :=
  ∃ k < n, ∃ name, x = symIdent pre k name

/-- Every free variable of `e` has the form of a symbol name with index below `n`. Stored values,
    path conditions and obligations mention no program variable (`symEval` replaces each by its
    value, or fails), so the property asks this of every free variable, not only of the names with
    the prefix `pre`. -/
def SymsBelow (pre : String) (n : Nat) (e : Expression.Expr) : Prop :=
  ∀ p ∈ LExpr.freeVars e, SymBelow pre n p.1

/-- A symbol's name starts with the prefix. -/
theorem isSymName_symIdent (pre : String) (k : Nat) (name : String) :
    isSymName pre (symIdent pre k name) = true := by
  unfold isSymName symIdent
  rw [String.startsWith_string_iff]
  split
  · exact ⟨(toString k).toList, by simp [String.toList_append]⟩
  · exact ⟨(name ++ "_" ++ toString k).toList, by simp [String.toList_append, String.append_assoc]⟩

/-- A symbol below a counter is a symbol. -/
theorem SymBelow.isSymName {pre : String} {n : Nat} {x : CoreIdent} (h : SymBelow pre n x) :
    isSymName pre x = true := by
  obtain ⟨k, _, name, rfl⟩ := h
  exact isSymName_symIdent pre k name

/-- A symbol below a counter is below every larger counter. -/
theorem SymBelow.mono {pre : String} {n m : Nat} {x : CoreIdent} (h : SymBelow pre n x)
    (hnm : n ≤ m) : SymBelow pre m x := by
  obtain ⟨k, hk, name, rfl⟩ := h
  exact ⟨k, by omega, name, rfl⟩

/-- A term below the counter mentions no symbol numbered at the counter or more
    (`NoSymFrom`): a symbol's name determines its number (`symIdent_index_inj`). -/
theorem SymsBelow.noSymFrom {pre : String} {n : Nat} {e : Expression.Expr}
    (h : SymsBelow pre n e) : NoSymFrom pre n e := by
  unfold NoSymFrom SymFrom
  intro p hp ⟨k', hk', name', he⟩
  obtain ⟨k, hk, name, hx⟩ := h p hp
  have hkk := symIdent_index_inj pre k k' name name' (hx.symm.trans he)
  omega

/-- `SymsBelow` holds at every larger counter. -/
theorem SymsBelow.mono {pre : String} {n m : Nat} {e : Expression.Expr} (h : SymsBelow pre n e)
    (hnm : n ≤ m) : SymsBelow pre m e := fun p hp => (h p hp).mono hnm

/-- `SymsBelow` through the variable list `getVars`. -/
private theorem symsBelow_iff_getVars {pre : String} {n : Nat} {e : Expression.Expr} :
    SymsBelow pre n e ↔ ∀ y ∈ LExpr.LExpr.getVars e, SymBelow pre n y := by
  rw [getVars_eq_freeVars_idents]
  constructor
  · intro h y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    exact h p hp
  · intro h p hp
    exact h p.1 (List.mem_map.2 ⟨p, hp, rfl⟩)

/-- The `k`-th symbol is below every counter above `k`. -/
theorem symsBelow_mkSym (pre : String) {k n : Nat} (ty : LMonoTy) (name : String)
    (hk : k < n) : SymsBelow pre n (mkSym pre k ty name) := by
  intro p hp
  simp only [mkSym_eq, LExpr.freeVars, List.mem_singleton] at hp
  subst hp
  exact ⟨k, hk, name, rfl⟩

/-- Agreement below the counter: two value stores that agree on every symbol below `n` give an
    expression that mentions only symbols below `n` the same denotation, whatever they give the
    symbols at or above `n` and the other names. -/
theorem denoteEval_agree_below {M : ModeledFactory CoreLParams} {σ σ' : ValStore CoreLParams}
    {pre : String} {n : Nat} {e : Expression.Expr} (he : SymsBelow pre n e)
    (h : ∀ x, SymBelow pre n x → σ x = σ' x) : e.denoteEval M σ = e.denoteEval M σ' :=
  LExpr.denoteEval_congr e fun x ty hx => h x (he (x, ty) hx)

/-! ## Stores -/

/-- The store binds no symbol, and every value it holds mentions only symbols below `n`. -/
def StoreBelow (pre : String) (n : Nat) (σ : RStore Expression) : Prop :=
  ∀ x v, σ x = some v → isSymName pre x = false ∧ SymsBelow pre n v

/-- `StoreBelow` holds at every larger counter. -/
theorem StoreBelow.mono {pre : String} {n m : Nat} {σ : RStore Expression}
    (h : StoreBelow pre n σ) (hnm : n ≤ m) : StoreBelow pre m σ :=
  fun x v hv => ⟨(h x v hv).1, (h x v hv).2.mono hnm⟩

/-- `e` mentions no name with the prefix `pre`. -/
def exprNoSym (pre : String) (e : Expression.Expr) : Bool :=
  (LExpr.freeVars e).all fun p => !isSymName pre p.1

/-- Identifiers of Core are equal when their names are. -/
private theorem coreIdent_eq_of_name {a b : CoreIdent} (h : a.name = b.name) : a = b := by
  cases a; cases b; simp_all

/-- A store that binds no symbol and holds values that mention only symbols is idempotent. -/
private theorem storeBelow_idempotent {pre : String} {n : Nat} {σ : RStore Expression}
    (h : StoreBelow pre n σ) : Env.Idempotent (T := CoreLParams) σ := by
  intro x v hv y hy
  cases hσy : σ y with
  | none => rfl
  | some w =>
    have h1 := (h y w hσy).1
    have h2 := ((symsBelow_iff_getVars.1 (h x v hv).2) y hy).isSymName
    rw [h1] at h2; cases h2

/-- For a well-formed factory, `symEval` on a store `StoreBelow pre n`, of an expression that
    mentions no name with the prefix `pre`, gives a value that mentions only symbols below
    `n`. -/
theorem symEval_symsBelow {cfg : ExploreCfg} {F : Lambda.Factory CoreLParams}
    (hF : FactoryWF F) {n : Nat} {σ : RStore Expression} {e v : Expression.Expr}
    (hσ : StoreBelow cfg.pre n σ) (he : exprNoSym cfg.pre e = true)
    (h : symEval cfg F σ e = some v) : SymsBelow cfg.pre n v := by
  unfold symEval at h
  split at h
  · rename_i hall
    cases h
    rw [symsBelow_iff_getVars]
    intro y hy
    rcases eval_getVars_origin (fun _ _ h => coreIdent_eq_of_name h) F σ cfg.simpFuel e hF
        (storeBelow_idempotent hσ) y hy with ⟨hye, hnone⟩ | ⟨x, w, _, hxw, hyw⟩
    · exfalso
      rw [getVars_eq_freeVars_idents] at hye
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hye
      have h1 := List.all_eq_true.1 hall p hp
      have h2 := List.all_eq_true.1 he p hp
      simp only [hnone, Option.isSome_none, Bool.or_false] at h1
      rw [h1] at h2; cases h2
    · exact symsBelow_iff_getVars.1 (hσ x w hxw).2 y hyw
  · cases h

/-! ## Path states -/

/-- The obligation's path condition and condition mention only symbols below `n`. -/
def OblBelow (pre : String) (n : Nat) (o : Obl) : Prop :=
  (∀ p ∈ o.pc, SymsBelow pre n p.2.1) ∧ SymsBelow pre n o.cond

/-- Each definition of `defs` has a symbol and a value that mention only symbols below `n`. -/
def DefsBelow (pre : String) (n : Nat) (defs : List Def) : Prop :=
  ∀ d ∈ defs, SymsBelow pre n d.sym ∧ SymsBelow pre n d.value

/-- The path condition, the recorded obligations and the definitions of `st` mention only
    symbols below `n`, and its memo records only definitions of the path (`MemoSound`), so a
    symbol the memo returns is below `n` too. -/
structure PathBelow (pre : String) (n : Nat) (st : PathState) : Prop where
  pc : ∀ p ∈ st.pc, SymsBelow pre n p.2.1
  segment : ∀ o ∈ st.segment, OblBelow pre n o
  defs : DefsBelow pre n st.defs
  memo : MemoSound st.memo st.defs

/-- `OblBelow` holds at every larger counter. -/
theorem OblBelow.mono {pre : String} {n m : Nat} {o : Obl} (h : OblBelow pre n o)
    (hnm : n ≤ m) : OblBelow pre m o :=
  ⟨fun p hp => (h.1 p hp).mono hnm, h.2.mono hnm⟩

/-- `PathBelow` holds at every larger counter. -/
theorem PathBelow.mono {pre : String} {n m : Nat} {st : PathState} (h : PathBelow pre n st)
    (hnm : n ≤ m) : PathBelow pre m st :=
  ⟨fun p hp => (h.pc p hp).mono hnm, fun o ho => (h.segment o ho).mono hnm,
    fun d hd => ⟨(h.defs d hd).1.mono hnm, (h.defs d hd).2.mono hnm⟩, h.memo⟩

/-- `DefsBelow` holds at every larger counter. -/
theorem DefsBelow.mono {pre : String} {n m : Nat} {defs : List Def} (h : DefsBelow pre n defs)
    (hnm : n ≤ m) : DefsBelow pre m defs :=
  fun d hd => ⟨(h d hd).1.mono hnm, (h d hd).2.mono hnm⟩

/-- `Created pre a l b`: `l` (newest first) has `sym` entries only, the `k`-th symbol for strictly
    decreasing indices `k` from below `b` down to at least `a`. An index in that range with no
    entry was taken by a definition (`nameValue`), which records no choice. -/
def Created (pre : String) (a : Nat) : List Choice → Nat → Prop
  | [], b => a ≤ b
  | .sym x :: l, b => ∃ k ty name, k < b ∧ x = mkSym pre k ty name ∧ Created pre a l k
  | .merge _ _ _ :: _, _ => False

/-- A record of created symbols ends at a counter no smaller than where it starts. -/
theorem Created.le {pre : String} {a : Nat} :
    ∀ {l : List Choice} {b : Nat}, Created pre a l b → a ≤ b
  | [], _, h => h
  | .sym _ :: _, _, h => by
    obtain ⟨k, _, _, hk, _, h⟩ := h
    have := Created.le h; omega
  | .merge _ _ _ :: _, _, h => h.elim

/-- A record of created symbols up to `b` is one up to any larger counter. -/
theorem Created.mono {pre : String} {a : Nat} :
    ∀ {l : List Choice} {b b' : Nat}, Created pre a l b → b ≤ b' → Created pre a l b'
  | [], _, _, h, hb => Nat.le_trans h hb
  | .sym _ :: _, _, _, h, hb => by
    obtain ⟨k, ty, name, hk, hx, h⟩ := h
    exact ⟨k, ty, name, Nat.lt_of_lt_of_le hk hb, hx, h⟩
  | .merge _ _ _ :: _, _, _, h, _ => h.elim

/-- Records of created symbols compose: the symbols from `a` up to `m`, then from `m` up to
    `b`. -/
theorem Created.append {pre : String} {a m : Nat} {l₁ : List Choice} (h₁ : Created pre a l₁ m) :
    ∀ {l₂ : List Choice} {b : Nat}, Created pre m l₂ b → Created pre a (l₂ ++ l₁) b
  | [], _, h => h₁.mono h
  | .sym _ :: _, _, h => by
    obtain ⟨k, ty, name, hb, hx, h⟩ := h
    exact ⟨k, ty, name, hb, hx, Created.append h₁ h⟩
  | .merge _ _ _ :: _, _, h => h.elim

/-- Every symbol a record of created symbols from `a` up to `b` lists is the `k`-th symbol for
    some `k` with `a ≤ k < b`. -/
theorem Created.mem {pre : String} {a : Nat} :
    ∀ {l : List Choice} {b : Nat} {x : Expression.Expr}, Created pre a l b → .sym x ∈ l →
      ∃ k ty name, a ≤ k ∧ k < b ∧ x = mkSym pre k ty name
  | [], _, _, _, hx => by simp at hx
  | .sym y :: l, _, x, h, hx => by
    obtain ⟨k, ty, name, hk, rfl, h⟩ := h
    rcases List.mem_cons.1 hx with hx | hx
    · cases hx; exact ⟨k, ty, name, h.le, hk, rfl⟩
    · obtain ⟨k', ty', name', h1, h2, h3⟩ := Created.mem h hx
      exact ⟨k', ty', name', h1, by omega, h3⟩
  | .merge _ _ _ :: _, _, _, h, _ => h.elim

/-! ## A program logic for `ForkM` -/

/-- From every path state whose counter satisfies `Pre` and whose path condition and
    obligations mention only symbols below its counter, every outcome of `x` keeps that, its
    value satisfies `Q` at the outcome's counter, and the outcome's record of choices adds to
    the start's symbols numbered from the start's counter up to below the outcome's
    (`Created`). -/
private def Fr {α : Type} (c : ExploreCfg) (Pre : Nat → Prop) (x : ForkM α)
    (Q : α → Nat → Prop) : Prop :=
  ∀ st, Pre st.next → PathBelow c.pre st.next st → ∀ o ∈ x c st,
    PathBelow c.pre o.2.next o.2 ∧ (∀ a, o.1 = .ok a → Q a o.2.next) ∧
    ∃ new, o.2.choices = new ++ st.choices ∧ Created c.pre st.next new o.2.next

variable {c : ExploreCfg}

/-- A property of the counter is monotone. -/
private def MonoN (R : Nat → Prop) : Prop := ∀ n m, n ≤ m → R n → R m

/-- An outcome that keeps the path state. -/
private theorem fr_same {st : PathState} (h : PathBelow c.pre st.next st) :
    PathBelow c.pre st.next st ∧ ∃ new, st.choices = new ++ st.choices ∧
      Created c.pre st.next new st.next :=
  ⟨h, [], rfl, Nat.le_refl _⟩

/-- `pure a` satisfies `Q` when `Pre` implies `Q a`. -/
private theorem fr_pure {α : Type} {Pre : Nat → Prop} {Q : α → Nat → Prop} (a : α)
    (h : ∀ n, Pre n → Q a n) : Fr c Pre (pure a : ForkM α) Q := by
  intro st hp hs o ho
  simp only [pure, List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho
  exact ⟨hs, fun b hb => by cases hb; exact h _ hp, [], rfl, Nat.le_refl _⟩

/-- `throw r` satisfies every postcondition. -/
private theorem fr_throw {α : Type} {Pre : Nat → Prop} {Q : α → Nat → Prop} (r : StopReason) :
    Fr c Pre (throw r : ForkM α) Q := by
  intro st _ hs o ho
  simp only [throw, List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho
  exact ⟨hs, fun _ hb => by simp at hb, [], rfl, Nat.le_refl _⟩

/-- Sequencing: `x` establishes `Q₁`, from which each continuation establishes `Q₂`. -/
private theorem fr_bind {α β : Type} {Pre : Nat → Prop} {Q₁ : α → Nat → Prop}
    {Q₂ : β → Nat → Prop} {x : ForkM α} {f : α → ForkM β} (hx : Fr c Pre x Q₁)
    (hf : ∀ a, Fr c (Q₁ a) (f a) Q₂) : Fr c Pre (x >>= f) Q₂ := by
  intro st hp hs o ho
  have ho' : o ∈ (x c st).flatMap fun (o, st') => match o with
      | .ok a => f a c st'
      | .stop r => [(.stop r, st')] := ho
  obtain ⟨⟨o1, st1⟩, h1, ho⟩ := List.mem_flatMap.1 ho'
  obtain ⟨hs1, hq1, new1, hc1, hcr1⟩ := hx st hp hs _ h1
  cases o1 with
  | ok a =>
    obtain ⟨hs2, hq2, new2, hc2, hcr2⟩ := hf a st1 (hq1 a rfl) hs1 o ho
    exact ⟨hs2, hq2, new2 ++ new1, by rw [hc2, hc1, List.append_assoc], hcr1.append hcr2⟩
  | stop r =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    exact ⟨hs1, fun _ hb => by simp at hb, new1, hc1, hcr1⟩

/-- A stronger precondition and a weaker postcondition. -/
private theorem fr_conseq {α : Type} {Pre Pre' : Nat → Prop} {Q Q' : α → Nat → Prop}
    {x : ForkM α} (hx : Fr c Pre x Q) (hp : ∀ n, Pre' n → Pre n)
    (hq : ∀ a n, Q a n → Q' a n) : Fr c Pre' x Q' := by
  intro st hp' hs o ho
  obtain ⟨h1, h2, h3⟩ := hx st (hp _ hp') hs o ho
  exact ⟨h1, fun a ha => hq _ _ (h2 a ha), h3⟩

/-- A monotone property of the counter that holds before holds after. -/
private theorem fr_frame {α : Type} {Pre R : Nat → Prop} {Q : α → Nat → Prop} {x : ForkM α}
    (hx : Fr c Pre x Q) (hR : MonoN R) :
    Fr c (fun n => Pre n ∧ R n) x (fun a n => Q a n ∧ R n) := by
  intro st hp hs o ho
  obtain ⟨h1, h2, new, h3, h4⟩ := hx st hp.1 hs o ho
  exact ⟨h1, fun a ha => ⟨h2 a ha, hR _ _ h4.le hp.2⟩, new, h3, h4⟩

/-- `forM` of computations that each keep `Pre` keeps `Pre`. -/
private theorem fr_forM {α : Type} {Pre : Nat → Prop} (f : α → ForkM PUnit) :
    ∀ l : List α, (∀ a ∈ l, Fr c Pre (f a) (fun _ => Pre)) →
      Fr c Pre (l.forM f) (fun _ => Pre)
  | [], _ => fr_pure _ fun _ h => h
  | a :: as, h => fr_bind (h a (by simp)) fun _ =>
      fr_forM f as fun b hb => h b (List.mem_cons_of_mem _ hb)

/-! ## The effects -/

/-- `negate g` has the free variables of `g`. -/
private theorem symsBelow_negate {pre : String} {n : Nat} {g : Expression.Expr}
    (h : SymsBelow pre n g) : SymsBelow pre n (negate g) := by
  intro p hp
  simp only [negate, LExpr.freeVars, Core.false, Core.true, List.append_nil] at hp
  exact h p hp

/-- `choose` gives the symbol at the counter and moves the counter past it. -/
private theorem fr_choose {Pre : Nat → Prop} (hPre : MonoN Pre) (name : String)
    (F : Lambda.Factory CoreLParams) (σ : RStore Expression) (ty : Expression.Ty) :
    Fr c Pre (@InterpEffects.choose Expression (symLang c) ForkM (forkEffects c name) F σ ty)
      (fun a n => SymsBelow c.pre n a ∧ Pre n) := by
  intro st hp hs o ho
  have he : @InterpEffects.choose Expression (symLang c) ForkM (forkEffects c name) F σ ty c
      st =
      match ty.toMonoType? with
      | some mty => [(.ok (mkSym c.pre st.next mty name),
          { st with next := st.next + 1,
                    choices := .sym (mkSym c.pre st.next mty name) :: st.choices })]
      | none => [(.stop .illTypedValue, st)] := rfl
  rw [he] at ho
  split at ho
  · rename_i mty _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    refine ⟨⟨fun p hp => (hs.pc p hp).mono (Nat.le_succ _),
      fun o ho => (hs.segment o ho).mono (Nat.le_succ _), hs.defs.mono (Nat.le_succ _), hs.memo⟩,
      fun a ha => ?_, [.sym (mkSym c.pre st.next mty name)], rfl,
      st.next, mty, name, Nat.lt_succ_self _, rfl, Nat.le_refl _⟩
    cases ha
    exact ⟨symsBelow_mkSym _ _ _ (by simp), hPre _ _ (by simp) hp⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    exact ⟨hs, fun _ hb => by simp at hb, [], rfl, Nat.le_refl _⟩

/-- The condition of an event mentions no name with the symbol prefix, and is evaluated on a
    store below the counter under a well-formed factory. -/
private def ArgOK (c : ExploreCfg) (n : Nat)
    (arg : REventArg Expression (Lambda.Factory CoreLParams)) : Prop :=
  StoreBelow c.pre n arg.store ∧ exprNoSym c.pre arg.expr = true ∧ FactoryWF arg.factory

/-- `evalCond` gives a value below the counter. -/
private theorem fr_evalCond {Pre : Nat → Prop}
    (arg : REventArg Expression (Lambda.Factory CoreLParams))
    (harg : ∀ n, Pre n → ArgOK c n arg) :
    Fr c Pre (evalCond arg) (fun v n => SymsBelow c.pre n v ∧ Pre n) := by
  intro st hp hs o ho
  unfold evalCond at ho
  split at ho
  · rename_i v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    obtain ⟨h1, h2, h3⟩ := harg _ hp
    exact ⟨hs, fun a ha => by cases ha; exact ⟨symEval_symsBelow h3 h1 h2 hv, hp⟩, [], rfl,
      Nat.le_refl _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    exact ⟨hs, fun _ hb => by simp at hb, [], rfl, Nat.le_refl _⟩

/-- Replacing subterms of a term by symbols of definitions (`Replaced`) that are below the counter
    keeps the term below it. -/
private theorem Replaced.symsBelow {pre : String} {n : Nat} {defs : List Def}
    (hd : DefsBelow pre n defs) {e e' : Expression.Expr} (h : Replaced defs e e') :
    SymsBelow pre n e → SymsBelow pre n e' := by
  induction h with
  | refl => exact id
  | sym _ hdef _ =>
    intro _
    obtain ⟨_, _, hi, -⟩ := hdef
    exact (hd _ hi).1
  | app _ _ ihf iha =>
    intro he p hp
    simp only [LExpr.freeVars, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ihf (fun q hq => he q (by simp [LExpr.freeVars, hq])) p hp
    · exact iha (fun q hq => he q (by simp [LExpr.freeVars, hq])) p hp
  | ite _ _ _ ihc iht ihf =>
    intro he p hp
    simp only [LExpr.freeVars, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact ihc (fun q hq => he q (by simp [LExpr.freeVars, hq])) p hp
    · exact iht (fun q hq => he q (by simp [LExpr.freeVars, hq])) p hp
    · exact ihf (fun q hq => he q (by simp [LExpr.freeVars, hq])) p hp
  | eq _ _ ihx ihy =>
    intro he p hp
    simp only [LExpr.freeVars, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ihx (fun q hq => he q (by simp [LExpr.freeVars, hq])) p hp
    · exact ihy (fun q hq => he q (by simp [LExpr.freeVars, hq])) p hp

/-- The rewrite over a path's named values (`Memo.rewrite`) keeps a term below the counter. -/
private theorem PathBelow.rewrite {pre : String} {n : Nat} {st : PathState}
    (hs : PathBelow pre n st) {e : Expression.Expr} (he : SymsBelow pre n e) :
    SymsBelow pre n (st.memo.rewrite e) :=
  (Memo.rewrite_replaced hs.memo e).symsBelow hs.defs he

/-- `assumeCond` of a condition below the counter keeps the path condition below it. -/
private theorem fr_assumeCond {R : Nat → Prop} (l : String) (v : Expression.Expr)
    (md : MetaData Expression) :
    Fr c (fun n => SymsBelow c.pre n v ∧ R n) (assumeCond l v md) (fun _ n => R n) := by
  intro st hp hs o ho
  unfold assumeCond at ho
  dsimp only at ho
  split at ho
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    exact ⟨hs, fun _ _ => hp.2, [], rfl, Nat.le_refl _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    refine ⟨⟨fun p hp' => ?_, hs.segment, hs.defs, hs.memo⟩, fun _ _ => hp.2, [], rfl,
      Nat.le_refl _⟩
    rcases List.mem_cons.1 hp' with rfl | hp'
    · exact hs.rewrite hp.1
    · exact hs.pc p hp'

/-- `record` of a condition below the counter keeps the obligations below it. -/
private theorem fr_record {R : Nat → Prop} (k : OblKind)
    (arg : REventArg Expression (Lambda.Factory CoreLParams)) (v : Expression.Expr) :
    Fr c (fun n => SymsBelow c.pre n v ∧ R n) (record k arg v) (fun _ n => R n) := by
  intro st hp hs o ho
  unfold record at ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho
  refine ⟨⟨hs.pc, fun ob hob => ?_, hs.defs, hs.memo⟩, fun _ _ => hp.2, [], rfl,
    Nat.le_refl _⟩
  rcases List.mem_cons.1 hob with rfl | hob
  · exact ⟨hs.pc, hp.1⟩
  · exact hs.segment ob hob

/-- An event's argument. -/
private def evArg {c : ExploreCfg} :
    @IEvent Expression (symLang c) → REventArg Expression (Lambda.Factory CoreLParams)
  | .assume a | .assert a | .cover a => a

/-- `emit` keeps `Pre` when the event's argument is `ArgOK`. -/
private theorem fr_emit {Pre : Nat → Prop} (name : String)
    (ev : @IEvent Expression (symLang c)) (harg : ∀ n, Pre n → ArgOK c n (evArg ev)) :
    Fr c Pre (@InterpEffects.emit Expression (symLang c) ForkM (forkEffects c name) ev)
      (fun _ => Pre) := by
  cases ev with
  | assume arg =>
    exact fr_bind (fr_evalCond arg harg) fun v => fr_assumeCond _ v _
  | assert arg =>
    exact fr_bind (fr_evalCond arg harg) fun v => fr_record _ arg v
  | cover arg =>
    exact fr_bind (fr_evalCond arg harg) fun v => fr_record _ arg v

/-- `branch` on a guard below the counter keeps the path condition below it. -/
private theorem fr_branch {Pre : Nat → Prop} (F : Lambda.Factory CoreLParams)
    (σ : RStore Expression) (g : Expression.Expr) (hg : ∀ n, Pre n → SymsBelow c.pre n g) :
    Fr c Pre (@InterpEffects.branch Expression (symLang c) ForkM (forkEffects c) _ F σ g)
      (fun _ => Pre) := by
  intro st hp hs o ho
  have he : @InterpEffects.branch Expression (symLang c) ForkM (forkEffects c) _ F σ g c st =
      let g := st.memo.rewrite g
      if pcContains (pcExprs st.pc) g then [(.ok true, st)]
      else if pcRefutes (pcExprs st.pc) g then [(.ok false, st)]
      else
        [(.ok true,
          { st with pc := (toString f!"<label_ite_cond_true: {g.eraseTypes}>", g, #[]) :: st.pc }),
         (.ok false, { st with pc := (toString f!"<label_ite_cond_false: !({g.eraseTypes})>",
            negate g, #[]) :: st.pc })] := rfl
  rw [he] at ho
  dsimp only at ho
  have hg' : SymsBelow c.pre st.next (st.memo.rewrite g) := hs.rewrite (hg _ hp)
  have hcons : ∀ (l : String) (e : Expression.Expr), SymsBelow c.pre st.next e →
      PathBelow c.pre st.next { st with pc := (l, e, #[]) :: st.pc } := fun l e he' =>
    ⟨fun p hp' => by
      rcases List.mem_cons.1 hp' with rfl | hp'
      · exact he'
      · exact hs.pc p hp', hs.segment, hs.defs, hs.memo⟩
  split at ho
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho; exact ⟨hs, fun _ _ => hp, [], rfl, Nat.le_refl _⟩
  · split at ho
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; exact ⟨hs, fun _ _ => hp, [], rfl, Nat.le_refl _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact ⟨hcons _ _ hg', fun _ _ => hp, [], rfl, Nat.le_refl _⟩
      · exact ⟨hcons _ _ (symsBelow_negate hg'), fun _ _ => hp, [], rfl, Nat.le_refl _⟩

/-! ## Commands -/

/-- A guard mentions no name with the symbol prefix. -/
def guardNoSym (pre : String) : ExprOrNondet Expression → Bool
  | .det e => exprNoSym pre e
  | .nondet => true

/-- A command mentions no name with the symbol prefix: neither in its expressions nor as the
    variable an `init` declares. -/
def cmdNoSym (pre : String) : Command → Bool
  | .cmd (.init x _ e _) => !isSymName pre x && guardNoSym pre e
  | .cmd (.set _ e _) => guardNoSym pre e
  | .cmd (.assert _ e _) | .cmd (.assume _ e _) | .cmd (.cover _ e _) => exprNoSym pre e
  | .call _ _ _ _ => true

/-- The environment's store is `StoreBelow pre n` and its factory is well formed. -/
def EnvBelow (c : ExploreCfg) (n : Nat) (ρ : @IEnv Expression (symLang c)) : Prop :=
  StoreBelow c.pre n (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) ρ)) ∧
    FactoryWF (@IEnv.factory _ (symLang c) ρ)

/-- `EnvBelow` holds at every larger counter. -/
theorem EnvBelow.mono {n m : Nat} {ρ : @IEnv Expression (symLang c)} (h : EnvBelow c n ρ)
    (hnm : n ≤ m) : EnvBelow c m ρ :=
  ⟨h.1.mono hnm, h.2⟩

/-- Binding a name that is not a symbol to a value below the counter keeps `StoreBelow`. -/
private theorem storeBelow_update {pre : String} {n : Nat} {σ : RStore Expression}
    {x : CoreIdent} {v : Expression.Expr} (hσ : StoreBelow pre n σ)
    (hx : isSymName pre x = false) (hv : SymsBelow pre n v) :
    StoreBelow pre n (RStore.update σ x v) := by
  intro y w hy
  unfold RStore.update at hy
  split at hy
  · rename_i h; subst h; cases hy; exact ⟨hx, hv⟩
  · exact hσ y w hy

/-- Naming an assigned value `v` (`nameValue`) gives `v`, a symbol the memo records for it (a
    symbol of a definition of the path, so below the counter), or the symbol at the counter,
    defined as `v`, and then moves the counter past it; it records no choice. -/
private theorem fr_nameValue {Pre : Nat → Prop} (hPre : MonoN Pre) (x : CoreIdent)
    (v : Expression.Expr) :
    Fr c (fun n => Pre n ∧ SymsBelow c.pre n v) (nameValue x v)
      (fun a n => SymsBelow c.pre n a ∧ Pre n) := by
  intro st hp hs o ho
  rcases nameValue_spec x v c st with hn | ⟨_, t, -, hf, hn⟩ | ⟨ty, -, -, hn⟩ <;>
    rw [hn] at ho <;> simp only [List.mem_singleton] at ho <;> subst ho
  · exact ⟨hs, fun a ha => by cases ha; exact ⟨hp.2, hp.1⟩, [], rfl, Nat.le_refl _⟩
  · obtain ⟨_, i, hi, -⟩ := hs.memo.find? hf
    exact ⟨hs, fun a ha => by cases ha; exact ⟨(hs.defs _ hi).1, hp.1⟩, [], rfl, Nat.le_refl _⟩
  · have hsym : SymsBelow c.pre (st.next + 1) (mkSym c.pre st.next ty x.name) :=
      symsBelow_mkSym _ _ _ (Nat.lt_succ_self _)
    refine ⟨⟨fun p hp' => (hs.pc p hp').mono (Nat.le_succ _),
      fun o ho' => (hs.segment o ho').mono (Nat.le_succ _), fun d hd => ?_,
      (hs.memo.mono fun d hd => List.mem_cons_of_mem _ hd).insert ⟨_, List.mem_cons_self⟩⟩,
      fun a ha => ?_, [], rfl, Nat.le_succ _⟩
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨hsym, hp.2.mono (Nat.le_succ _)⟩
      · exact ⟨(hs.defs d hd).1.mono (Nat.le_succ _), (hs.defs d hd).2.mono (Nat.le_succ _)⟩
    · cases ha
      exact ⟨hsym, hPre _ _ (Nat.le_succ _) hp.1⟩

/-- One base command keeps the store below the counter. -/
private theorem fr_stepBase (fuel : Nat) (env : @IEnv Expression (symLang c))
    (base : Imperative.Cmd Expression) (hb : cmdNoSym c.pre (.cmd base) = true) :
    Fr c (fun n => EnvBelow c n env) (stepBase c fuel env base)
      (fun σ' n => StoreBelow c.pre n (@IStore.get Expression (symLang c) _ σ') ∧
        EnvBelow c n env) := by
  letI := symLang c
  have hmono : MonoN (fun n => EnvBelow c n env) := fun _ _ h hn => hn.mono h
  have hupd : ∀ n (x : CoreIdent) (v : Expression.Expr), EnvBelow c n env →
      isSymName c.pre x = false → SymsBelow c.pre n v →
      StoreBelow c.pre n (env.store.update x v).get ∧ EnvBelow c n env := fun n x v hn hx hv =>
    ⟨by rw [IStore.get_update]; exact storeBelow_update hn.1 hx hv, hn⟩
  letI := forkEffects c (havocName base)
  have hstore : Fr c (fun n => EnvBelow c n env)
      (stepBaseCmdStore (m := ForkM) fuel env.factory env.store base)
      (fun σ' n => StoreBelow c.pre n (@IStore.get Expression (symLang c) _ σ') ∧
        EnvBelow c n env) := by
    unfold stepBaseCmdStore
    cases base with
    | init name ty e md =>
      simp only [cmdNoSym, Bool.and_eq_true, Bool.not_eq_true'] at hb
      cases e with
      | det e =>
        simp only [guardNoSym] at hb
        dsimp only [InterpMeter.evalE_unmetered]
        split
        · exact fr_throw _
        · split
          · exact fr_throw _
          · rename_i v hv
            split
            · exact fr_pure _ fun n hn =>
                hupd n name v hn hb.1 (symEval_symsBelow hn.2 hn.1 hb.2 hv)
            · exact fr_throw _
      | nondet =>
        dsimp only
        split
        · exact fr_throw _
        · exact fr_bind (fr_choose hmono _ _ _ _) fun v =>
            fr_pure _ fun n hn => hupd n name v hn.2 hb.1 hn.1
    | set name e md =>
      simp only [cmdNoSym] at hb
      cases e with
      | det e =>
        simp only [guardNoSym] at hb
        dsimp only [InterpMeter.evalE_unmetered]
        split
        · exact fr_throw _
        · rename_i old hold
          split
          · exact fr_throw _
          · rename_i v hv
            split
            · exact fr_pure _ fun n hn =>
                hupd n name v hn (hn.1 name old hold).1 (symEval_symsBelow hn.2 hn.1 hb hv)
            · exact fr_throw _
      | nondet =>
        dsimp only
        split
        · exact fr_throw _
        · rename_i old hold
          split
          · exact fr_throw _
          · refine fr_bind (fr_choose hmono _ _ _ _) fun v => ?_
            split
            · exact fr_pure _ fun n hn => hupd n name v hn.2 (hn.2.1 name old hold).1 hn.1
            · exact fr_throw _
    | assert l e md | assume l e md | cover l e md =>
      simp only [cmdNoSym] at hb
      dsimp only
      refine fr_bind (Q₁ := fun _ n => EnvBelow c n env)
        (fr_forM _ _ fun ev hev => fr_emit _ ev fun n hn => ?_) fun _ =>
          fr_pure _ fun n hn => ⟨hn.1, hn⟩
      simp only [Cmd.rEmittedEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
      subst hev
      exact ⟨hn.1, hb, hn.2⟩
  have hmono2 : ∀ σ' : @IStore Expression (symLang c), MonoN (fun n =>
      StoreBelow c.pre n (@IStore.get Expression (symLang c) _ σ') ∧ EnvBelow c n env) :=
    fun _ _ _ h hn => ⟨hn.1.mono h, hn.2.mono h⟩
  unfold stepBase
  refine fr_bind hstore fun σ' => ?_
  dsimp only
  split
  · rename_i x _
    split
    · rename_i v hv
      refine fr_bind (fr_conseq (fr_nameValue (hmono2 σ') x v)
        (fun n hn => ⟨hn, (hn.1 x v hv).2⟩) (fun _ _ h => h)) fun t => ?_
      exact fr_pure _ fun n hn => ⟨by
        rw [IStore.get_update]
        exact storeBelow_update hn.2.1 (hn.2.1 x v hv).1 hn.1, hn.2.2⟩
    · exact fr_pure _ fun _ hn => hn
  · exact fr_pure _ fun _ hn => hn

/-- A command step of `symStepCmd` ends at a terminal configuration with the store below the
    counter. -/
private theorem fr_symStepCmd (fuel : Nat) (env : @IEnv Expression (symLang c)) (cmd : Command)
    (hc : cmdNoSym c.pre cmd = true) :
    Fr c (fun n => EnvBelow c n env) (symStepCmd c fuel env cmd)
      (fun k n => ∃ σ', k = @IConfig.terminal Expression (symLang c) Command
          (@IEnv.mk _ (symLang c) σ' (@IEnv.factory _ (symLang c) env)) ∧
        EnvBelow c n (@IEnv.mk _ (symLang c) σ' (@IEnv.factory _ (symLang c) env))) := by
  letI := symLang c
  cases cmd with
  | call _ _ _ => exact fr_throw _
  | cmd base =>
    show Fr c _ (stepBase c fuel env base >>= fun store => pure _) _
    exact fr_bind (fr_stepBase fuel env base hc) fun σ' =>
      fr_pure _ fun n hn => ⟨σ', rfl, hn.1, hn.2.2⟩

/-! ## Structured configurations -/

/-- Uses an `n`-independent fact of the precondition. -/
private theorem fr_of_pre {α : Type} {Pre : Nat → Prop} {x : ForkM α} {Q : α → Nat → Prop}
    {T : Prop} (h : ∀ n, Pre n → T) (hx : T → Fr c Pre x Q) : Fr c Pre x Q :=
  fun st hp => hx (h _ hp) st hp

/-- A statement's own form mentions no name with the symbol prefix: its command, or the guard
    of an `if` or a loop. -/
def stmtNoSym (pre : String) : Statement → Bool
  | .cmd cmd => cmdNoSym pre cmd
  | .ite g _ _ _ => guardNoSym pre g
  | .loop g _ _ _ _ => guardNoSym pre g
  | _ => true

/-- Every statement of `ss`, nested ones included, mentions no name with the symbol prefix. -/
abbrev BlockNoSym (pre : String) (ss : List Statement) : Prop :=
  Block.allSubstmts (stmtNoSym pre) ss = true

/-- The statements a structured configuration has still to run mention no name with the symbol
    prefix, and every store it holds (each environment's and each block's parent store) is
    `StoreBelow pre n` under a well-formed factory. -/
def CfgBelow (c : ExploreCfg) (n : Nat) : StmtConfig c → Prop
  | @IConfig.stmt _ (symLang c) _ s ρ => Stmt.allSubstmts (stmtNoSym c.pre) s = true ∧
      EnvBelow c n ρ
  | @IConfig.stmts _ (symLang c) _ ss ρ => BlockNoSym c.pre ss ∧ EnvBelow c n ρ
  | @IConfig.terminal _ (symLang c) _ ρ => EnvBelow c n ρ
  | @IConfig.exiting _ (symLang c) _ _ ρ => EnvBelow c n ρ
  | @IConfig.block _ (symLang c) _ _ fr inner =>
    StoreBelow c.pre n (@IStore.get _ (symLang c) _ (@ScopeFrame.parent _ (symLang c) fr)) ∧
      CfgBelow c n inner
  | @IConfig.seq _ (symLang c) _ inner rest => CfgBelow c n inner ∧ BlockNoSym c.pre rest
  | @IConfig.seqs _ (symLang c) _ inner _ => CfgBelow c n inner

/-- `CfgBelow` holds at every larger counter. -/
theorem CfgBelow.mono {n m : Nat} (hnm : n ≤ m) :
    ∀ {k : StmtConfig c}, CfgBelow c n k → CfgBelow c m k := by
  intro k
  induction k with
  | stmt => exact fun h => ⟨h.1, h.2.mono hnm⟩
  | stmts => exact fun h => ⟨h.1, h.2.mono hnm⟩
  | terminal => exact fun h => EnvBelow.mono h hnm
  | exiting => exact fun h => EnvBelow.mono h hnm
  | block _ _ _ ih => exact fun h => ⟨h.1.mono hnm, ih h.2⟩
  | seq _ _ ih => exact fun h => ⟨ih h.1, h.2⟩
  | seqs _ _ ih => exact fun h => ih h

/-- Dropping names keeps `StoreBelow`. -/
private theorem storeBelow_dropVars {pre : String} {n : Nat} {σ : RStore Expression}
    (D : List CoreIdent) (h : StoreBelow pre n σ) : StoreBelow pre n (RStore.dropVars D σ) := by
  intro x v hv
  unfold RStore.dropVars at hv
  split at hv
  · cases hv
  · exact h x v hv

/-- Projecting onto the names of a parent store keeps `StoreBelow`. -/
private theorem storeBelow_project {pre : String} {n : Nat} {σ : RStore Expression}
    (σp : RStore Expression) (h : StoreBelow pre n σ) :
    StoreBelow pre n (RStore.project σp σ) := by
  intro x v hv
  unfold RStore.project at hv
  split at hv
  · exact h x v hv
  · cases hv

/-- The store after leaving a block is `StoreBelow` when the inner store is. -/
private theorem storeBelow_exit {n : Nat} (fr : @ScopeFrame Expression (symLang c))
    (σ : @IStore Expression (symLang c))
    (h : StoreBelow c.pre n (@IStore.get _ (symLang c) _ σ)) :
    StoreBelow c.pre n (@IStore.get _ (symLang c) _ (@ScopeFrame.exit _ (symLang c) _ fr σ)) := by
  letI := symLang c
  unfold ScopeFrame.exit
  split
  · rw [IStore.get_drop]; exact storeBelow_dropVars _ h
  · rw [IStore.get_ofStore]; exact storeBelow_project _ h

/-- Recording a step in a frame keeps its parent store. -/
private theorem record_parent (fr : @ScopeFrame Expression (symLang c)) (cmd? : Option Command) :
    @ScopeFrame.parent _ (symLang c) (@ScopeFrame.record _ _ (symLang c) _ _ fr cmd?) =
      @ScopeFrame.parent _ (symLang c) fr := by
  letI := symLang c
  unfold ScopeFrame.record
  split <;> rfl

/-- Resolving a guard that mentions no symbol name, on a store below the counter, keeps a
    monotone precondition. -/
private theorem fr_resolveGuard {Pre : Nat → Prop} (hPre : MonoN Pre) (fuel : Nat)
    (env : @IEnv Expression (symLang c)) (g : ExprOrNondet Expression)
    (hg : guardNoSym c.pre g = true) (hPE : ∀ n, Pre n → EnvBelow c n env) :
    Fr c Pre (@resolveGuard Expression ForkM _ _ (symLang c) _ (forkEffects c) _ _ fuel env g)
      (fun _ => Pre) := by
  cases g with
  | det e =>
    simp only [guardNoSym] at hg
    unfold resolveGuard
    dsimp only [InterpMeter.evalE_unmetered]
    split
    · rename_i v hv
      split
      · exact fr_pure _ fun _ h => h
      · exact fr_pure _ fun _ h => h
      · exact fr_branch _ _ _ fun n hn =>
          symEval_symsBelow (hPE n hn).2 (hPE n hn).1 hg hv
    · exact fr_throw _
  | nondet =>
    unfold resolveGuard
    dsimp only [InterpMeter.evalE_unmetered]
    refine fr_bind (fr_choose hPre _ _ _ _) fun v => ?_
    split
    · exact fr_pure _ fun _ h => h.2
    · exact fr_pure _ fun _ h => h.2
    · exact fr_throw _

/-- One `stepInterp` step from a configuration `CfgBelow` its counter gives configurations
    `CfgBelow` theirs. -/
private theorem fr_stepInterp (fuel : Nat) (k : StmtConfig c) :
    Fr c (fun n => CfgBelow c n k)
      (@stepInterp Expression Command ForkM _ _ _ (symLang c) _ _ (forkEffects c) _ _
        (symStepCmd c) fuel k)
      (fun k' n => CfgBelow c n k') := by
  induction k with
  | stmt stmt env =>
    cases stmt with
    | cmd cmd =>
      refine fr_of_pre (fun n h => h.1) fun ht => ?_
      rw [Stmt.allSubstmts_cmd] at ht
      exact fr_conseq (fr_symStepCmd fuel env cmd ht) (fun _ h => h.2)
        fun _ _ ⟨_, h1, h2⟩ => h1 ▸ h2
    | block l body md =>
      refine fr_pure _ fun n h => ?_
      obtain ⟨h1, h2⟩ := h
      rw [Stmt.allSubstmts_block, Bool.and_eq_true] at h1
      exact ⟨h2.1, h1.2, h2⟩
    | ite g t e md =>
      refine fr_of_pre (fun n h => h.1) fun ht => ?_
      rw [Stmt.allSubstmts_ite, Bool.and_eq_true, Bool.and_eq_true] at ht
      refine fr_bind (fr_resolveGuard (fun _ _ h hn => CfgBelow.mono h hn) fuel env g ht.1
        fun _ h => h.2) fun b => fr_pure _ fun n h => ?_
      refine ⟨h.2.1, ?_, h.2⟩
      split
      · exact ht.2.1
      · exact ht.2.2
    | loop g m i body md =>
      refine fr_of_pre (fun n h => h.1)
        fun ht => ?_
      have ht' := ht
      rw [Stmt.allSubstmts_loop, Bool.and_eq_true] at ht'
      refine fr_bind (fr_resolveGuard (fun _ _ h hn => CfgBelow.mono h hn) fuel env g ht'.1
        fun _ h => h.2) fun b => fr_pure _ fun n h => ?_
      split
      · exact ⟨⟨h.2.1, ht'.2, h.2⟩, by simp [BlockNoSym, Block.allSubstmts_cons, ht,
          Block.allSubstmts_nil]⟩
      · exact h.2
    | exit l md => exact fr_pure _ fun _ h => h.2
  | stmts ss env =>
    match ss with
    | [] => exact fr_pure _ fun _ h => h.2
    | [s] =>
      refine fr_pure _ fun n h => ?_
      have h1 := h.1
      simp only [BlockNoSym, Block.allSubstmts_cons, Bool.and_eq_true] at h1
      exact ⟨h1.1, h.2⟩
    | s :: s' :: rest =>
      refine fr_pure _ fun n h => ?_
      have h1 := h.1
      simp only [BlockNoSym, Block.allSubstmts_cons, Bool.and_eq_true] at h1
      exact ⟨⟨h1.1, h.2⟩, by simp [BlockNoSym, Block.allSubstmts_cons, h1.2]⟩
  | terminal => exact fr_pure _ fun _ h => h
  | exiting => exact fr_pure _ fun _ h => h
  | seq inner rest ih =>
    cases inner with
    | terminal env => exact fr_pure _ fun _ h => ⟨h.2, h.1⟩
    | exiting l env => exact fr_pure _ fun _ h => h.1
    | _ =>
      exact fr_bind (fr_frame ih (R := fun _ => BlockNoSym c.pre rest) fun _ _ _ h => h)
        fun _ => fr_pure _ fun _ h => h
  | seqs inner k ih =>
    cases inner with
    | terminal env => cases k <;> exact fr_pure _ fun _ h => ⟨Block.allSubstmts_nil _, h⟩
    | exiting l env => cases k <;> exact fr_pure _ fun _ h => h
    | _ =>
      refine fr_bind ih fun i => ?_
      cases i <;> exact fr_pure _ fun _ h => h
  | block label frame inner ih =>
    cases inner with
    | terminal env =>
      exact fr_pure _ fun _ h => ⟨storeBelow_exit frame _ h.2.1, h.2.2⟩
    | exiting l env =>
      show Fr c _ (if label = some l then pure _ else pure _) _
      split
      · exact fr_pure _ fun _ h => ⟨storeBelow_exit frame _ h.2.1, h.2.2⟩
      · exact fr_pure _ fun _ h => ⟨storeBelow_exit frame _ h.2.1, h.2.2⟩
    | _ =>
      refine fr_bind (fr_conseq (fr_frame ih (R := fun n => StoreBelow c.pre n
          (@IStore.get _ (symLang c) _ (@ScopeFrame.parent _ (symLang c) frame)))
          fun _ _ h hn => hn.mono h) (fun _ h => ⟨h.2, h.1⟩) fun _ _ h => h)
        fun _ => fr_pure _ fun _ h => ⟨?_, h.1⟩
      rw [record_parent]; exact h.2

/-! ## CFG configurations -/

/-- A block's transfer mentions no name with the symbol prefix. -/
def transferNoSym (pre : String) : TransferCmd String Expression → Bool
  | .condGoto p _ _ _ => exprNoSym pre p
  | .finish _ | .nondetGoto .. => true

/-- No command or transfer of a block of `g` mentions a name with the symbol prefix. -/
def CFGNoSym (pre : String) (g : Core.DetCFG) : Prop :=
  ∀ lb ∈ g.blocks, lb.2.cmds.all (cmdNoSym pre) = true ∧ transferNoSym pre lb.2.transfer = true

/-- The CFG of a CFG configuration, and the commands and transfer it has still to run, mention
    no name with the symbol prefix, and its store is `StoreBelow pre n` under a well-formed
    factory. -/
def BlockCfgBelow (c : ExploreCfg) (n : Nat) : BlockConfig c → Prop
  | @ICFGConfig.atBlock _ _ _ (symLang c) g _ ρ => CFGNoSym c.pre g ∧ EnvBelow c n ρ
  | @ICFGConfig.inBlock _ _ _ (symLang c) g _ cs tr ρ =>
    CFGNoSym c.pre g ∧ cs.all (cmdNoSym c.pre) = true ∧ transferNoSym c.pre tr = true ∧
      EnvBelow c n ρ
  | @ICFGConfig.terminal _ _ _ (symLang c) ρ => EnvBelow c n ρ

/-- `BlockCfgBelow` holds at every larger counter. -/
theorem BlockCfgBelow.mono {n m : Nat} (hnm : n ≤ m) {k : BlockConfig c}
    (h : BlockCfgBelow c n k) : BlockCfgBelow c m k := by
  cases k with
  | atBlock => exact ⟨h.1, h.2.mono hnm⟩
  | inBlock => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono hnm⟩
  | terminal => exact EnvBelow.mono h hnm

/-- One `stepInterpCFG` step from a configuration `BlockCfgBelow` its counter gives
    configurations `BlockCfgBelow` theirs. -/
private theorem fr_stepInterpCFG (fuel : Nat) (k : BlockConfig c) :
    Fr c (fun n => BlockCfgBelow c n k)
      (@stepInterpCFG Expression String Command ForkM _ _ (symLang c) _ (forkEffects c) _ _ _
        (@StepCmdM.toStore Expression (symLang c) Command ForkM _ (symStepCmd c)) fuel k)
      (fun k' n => BlockCfgBelow c n k') := by
  cases k with
  | atBlock g t ρ =>
    simp only [stepInterpCFG]
    split
    · rename_i b hb
      exact fr_pure _ fun n h =>
        ⟨h.1, (h.1 _ (List.mem_of_lookup_eq_some hb)).1,
          (h.1 _ (List.mem_of_lookup_eq_some hb)).2, h.2⟩
    · exact fr_throw _
  | inBlock g t cs tr ρ =>
    cases cs with
    | cons cmd cs =>
      refine fr_of_pre (fun n h => (h : BlockCfgBelow c n _).2.1) fun ht => ?_
      simp only [List.all_cons, Bool.and_eq_true] at ht
      let R : Nat → Prop := fun n =>
        BlockCfgBelow c n (@ICFGConfig.inBlock _ _ _ (symLang c) g t (cmd :: cs) tr ρ)
      have hR : MonoN R := fun _ _ h hn => BlockCfgBelow.mono h hn
      have h1 := fr_conseq (Pre' := R) (fr_frame (fr_symStepCmd fuel _ cmd ht.1) hR)
        (fun n h => ⟨h.2.2.2, h⟩) fun _ _ h => h
      refine fr_bind (fr_bind h1 fun r => fr_pure (Q := fun σ' n =>
          StoreBelow c.pre n (@IStore.get _ (symLang c) _ σ') ∧ R n) _ fun n h => ?_)
        fun σ' => fr_pure _ fun n h => ⟨h.2.1, ht.2, h.2.2.2.1, h.1, h.2.2.2.2.2⟩
      obtain ⟨⟨σ'', rfl, h2⟩, h3⟩ := h
      exact ⟨h2.1, h3⟩
    | nil =>
      cases tr with
      | condGoto p lt lf md =>
        simp only [stepInterpCFG, InterpMeter.evalE_unmetered]
        split
        · rename_i v hv
          split
          · exact fr_pure _ fun n h => ⟨h.1, h.2.2.2⟩
          · exact fr_pure _ fun n h => ⟨h.1, h.2.2.2⟩
          · refine fr_bind (fr_branch _ _ _ fun n h => ?_) fun _ =>
              fr_pure _ fun n h => ⟨h.1, h.2.2.2⟩
            exact symEval_symsBelow h.2.2.2.2 h.2.2.2.1 h.2.2.1 hv
        · exact fr_throw _
      | nondetGoto lt lf md =>
        simp only [stepInterpCFG]
        refine fr_bind (fr_choose (fun _ _ hnm h => BlockCfgBelow.mono hnm h) _ _ _ _)
          fun v => ?_
        split
        · exact fr_pure _ fun n h => ⟨h.2.1, h.2.2.2.2⟩
        · exact fr_pure _ fun n h => ⟨h.2.1, h.2.2.2.2⟩
        · exact fr_bind (fr_branch _ _ _ fun n h => h.1) fun _ =>
            fr_pure _ fun n h => ⟨h.2.1, h.2.2.2.2⟩
      | finish md => exact fr_pure _ fun _ h => h.2.2.2
  | terminal ρ => exact fr_pure _ fun _ h => h

/-! ## One engine step -/

/-- A step of a structured body from a configuration `CfgBelow` and a path state `PathBelow` its
    counter: every outcome's path state is `PathBelow` the outcome's counter, a continuing
    outcome's configuration is `CfgBelow` it, and the outcome's record of choices adds to the
    start's symbols numbered from the start's counter up to below the outcome's (`Created`). -/
theorem structured_step_fresh (fuel : Nat) (k : StmtConfig c) (st : PathState)
    (hk : CfgBelow c st.next k) (hst : PathBelow c.pre st.next st) :
    ∀ o ∈ (structuredShape c).step fuel k c st,
      PathBelow c.pre o.2.next o.2 ∧ (∀ k', o.1 = .ok k' → CfgBelow c o.2.next k') ∧
      ∃ new, o.2.choices = new ++ st.choices ∧ Created c.pre st.next new o.2.next :=
  fr_stepInterp fuel k st hk hst

/-- A step of a CFG body from a configuration `BlockCfgBelow` and a path state `PathBelow` its
    counter: every outcome's path state is `PathBelow` the outcome's counter, a continuing
    outcome's configuration is `BlockCfgBelow` it, and the outcome's record of choices adds to
    the start's symbols numbered from the start's counter up to below the outcome's
    (`Created`). -/
theorem cfg_step_fresh (g : Core.DetCFG) (fuel : Nat) (k : BlockConfig c) (st : PathState)
    (hk : BlockCfgBelow c st.next k) (hst : PathBelow c.pre st.next st) :
    ∀ o ∈ (cfgShape c g).step fuel k c st,
      PathBelow c.pre o.2.next o.2 ∧ (∀ k', o.1 = .ok k' → BlockCfgBelow c o.2.next k') ∧
      ∃ new, o.2.choices = new ++ st.choices ∧ Created c.pre st.next new o.2.next :=
  fr_stepInterpCFG fuel k st hk hst

/-- A structured step as the explorer runs it, with the counter seeded at `seed` and no recorded
    obligations: from a configuration `CfgBelow seed` and a path condition below `seed`, every
    outcome's counter is at least `seed`, its path condition and obligations and (if it
    continues) its configuration mention only symbols below its counter, and the symbols it
    recorded are numbered from `seed` up to below its counter (`Created`). -/
theorem structured_step_seed_fresh (fuel seed : Nat) (k : StmtConfig c) (st : PathState)
    (hk : CfgBelow c seed k) (hpc : ∀ p ∈ st.pc, SymsBelow c.pre seed p.2.1)
    (hdefs : DefsBelow c.pre seed st.defs) (hmemo : MemoSound st.memo st.defs) :
    ∀ o ∈ (structuredShape c).step fuel k c (stepInput (structuredShape c) k st seed),
      seed ≤ o.2.next ∧ PathBelow c.pre o.2.next o.2 ∧
      (∀ k', o.1 = .ok k' → CfgBelow c o.2.next k') ∧
      ∃ new, o.2.choices = new ++ st.choices ∧ Created c.pre seed new o.2.next := by
  intro o ho
  obtain ⟨h1, h2, new, h3, h4⟩ :=
    structured_step_fresh fuel k (stepInput (structuredShape c) k st seed) hk
      ⟨hpc, (fun _ h => by cases h), hdefs, hmemo⟩ o ho
  exact ⟨h4.le, h1, h2, new, h3, h4⟩

/-- A CFG step as the explorer runs it, with the counter seeded at `seed` and no recorded
    obligations: as `structured_step_seed_fresh`, for `BlockCfgBelow`. -/
theorem cfg_step_seed_fresh (g : Core.DetCFG) (fuel seed : Nat) (k : BlockConfig c)
    (st : PathState) (hk : BlockCfgBelow c seed k)
    (hpc : ∀ p ∈ st.pc, SymsBelow c.pre seed p.2.1) (hdefs : DefsBelow c.pre seed st.defs)
    (hmemo : MemoSound st.memo st.defs) :
    ∀ o ∈ (cfgShape c g).step fuel k c (stepInput (cfgShape c g) k st seed),
      seed ≤ o.2.next ∧ PathBelow c.pre o.2.next o.2 ∧
      (∀ k', o.1 = .ok k' → BlockCfgBelow c o.2.next k') ∧
      ∃ new, o.2.choices = new ++ st.choices ∧ Created c.pre seed new o.2.next := by
  intro o ho
  obtain ⟨h1, h2, new, h3, h4⟩ :=
    cfg_step_fresh g fuel k (stepInput (cfgShape c g) k st seed) hk
      ⟨hpc, (fun _ h => by cases h), hdefs, hmemo⟩ o ho
  exact ⟨h4.le, h1, h2, new, h3, h4⟩

/-! ## The explorer -/

section Explorer

variable {scfg : ExploreCfg} {C σ : Type}

/-- In a structured body, every step at a fresh seed keeps "the configuration and the path state
    mention only symbols below the path state's counter" (`CfgBelow`: also, the statements
    still to run name no symbol and the factory is well formed; `PathBelow`: also, the memo
    records only definitions of the path, `MemoSound`). -/
theorem structured_stepKeeps_below :
    StepKeeps (structuredShape scfg)
      (fun k st => CfgBelow scfg st.next k ∧ PathBelow scfg.pre st.next st) := by
  intro k st ⟨hk, hst⟩ fuel seed hseed x hx k' hk'
  obtain ⟨_, h2, h3, _⟩ := structured_step_seed_fresh fuel seed k st (CfgBelow.mono hseed hk)
    (fun p hp => (hst.pc p hp).mono hseed) (hst.defs.mono hseed) hst.memo x hx
  exact ⟨h3 k' hk', h2.pc, (fun _ h => by cases h), h2.defs, h2.memo⟩

/-- In a CFG body, every step at a fresh seed keeps "the configuration and the path state
    mention only symbols below the path state's counter" (`BlockCfgBelow`: also, the CFG names
    no symbol and the factory is well formed; `PathBelow`: also, the memo records only
    definitions of the path, `MemoSound`). -/
theorem cfg_stepKeeps_below (g : Core.DetCFG) :
    StepKeeps (cfgShape scfg g)
      (fun k st => BlockCfgBelow scfg st.next k ∧ PathBelow scfg.pre st.next st) := by
  intro k st ⟨hk, hst⟩ fuel seed hseed x hx k' hk'
  obtain ⟨_, h2, h3, _⟩ := cfg_step_seed_fresh g fuel seed k st (BlockCfgBelow.mono hseed hk)
    (fun p hp => (hst.pc p hp).mono hseed) (hst.defs.mono hseed) hst.memo x hx
  exact ⟨h3 k' hk', h2.pc, (fun _ h => by cases h), h2.defs, h2.memo⟩

/-- Every condition of the path condition `pc` mentions only symbols below `n`. -/
def PcBelow (pre : String) (n : Nat) (pc : List PCEntry) : Prop :=
  ∀ p ∈ pc, SymsBelow pre n p.2.1

/-- `PcBelow` holds at every larger counter. -/
theorem PcBelow.mono {pre : String} {n m : Nat} {pc : List PCEntry}
    (h : PcBelow pre n pc) (hnm : n ≤ m) : PcBelow pre m pc := fun p hp => (h p hp).mono hnm

/-- What a path state brings to a step: its path condition and definitions mention only symbols
    below `n`, and its memo records only its definitions (`MemoSound`). -/
def StateBelow (pre : String) (n : Nat) (st : PathState) : Prop :=
  PcBelow pre n st.pc ∧ DefsBelow pre n st.defs ∧ MemoSound st.memo st.defs

/-- `StateBelow` holds at every larger counter. -/
theorem StateBelow.mono {pre : String} {n m : Nat} {st : PathState} (h : StateBelow pre n st)
    (hnm : n ≤ m) : StateBelow pre m st :=
  ⟨h.1.mono hnm, h.2.1.mono hnm, h.2.2⟩

/-- An outcome's path state, its obligations dropped, brings what it has to the next step. -/
theorem PathBelow.stateBelow {pre : String} {n : Nat} {st : PathState} (h : PathBelow pre n st) :
    StateBelow pre n st :=
  ⟨h.pc, h.defs, h.memo⟩

/-- Every obligation of every node of the tree mentions only symbols below `n`. -/
def NodesBelow (pre : String) (n : Nat) (nodes : Array Node) : Prop :=
  ∀ (k : Nat) (nd : Node), nodes[k]? = some nd → ∀ o ∈ nd.obls, OblBelow pre n o

/-- `NodesBelow` holds at every larger counter. -/
theorem NodesBelow.mono {pre : String} {n m : Nat} {nodes : Array Node}
    (h : NodesBelow pre n nodes) (hnm : n ≤ m) : NodesBelow pre m nodes :=
  fun k nd hk o ho => (h k nd hk o ho).mono hnm

/-- A tree with the same parents and obligations at every index is `NodesBelow` when the other
    one is. -/
private theorem nodesBelow_of_po {pre : String} {n : Nat} {a b : Array Node}
    (h : ∀ k, po a k = po b k) (hb : NodesBelow pre n b) : NodesBelow pre n a := by
  intro k nd hk o ho
  have hpo := h k
  unfold po at hpo
  rw [hk] at hpo
  cases hbk : b[k]? with
  | none => rw [hbk] at hpo; cases hpo
  | some nd' =>
    rw [hbk] at hpo
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpo
    exact hb k nd' hbk o (hpo.2.2 ▸ ho)

/-- What a step of the engine keeps, for a property `P` of a configuration at a counter: from a
    configuration with `P` at `seed` and a path condition below `seed`, every outcome's counter
    is at least `seed`, its path condition and obligations mention only symbols below its
    counter, and a continuing outcome's configuration has `P` at it. -/
def StepFresh (sh : ProcBodyShape scfg C) (P : C → Nat → Prop) : Prop :=
  ∀ fuel seed k (st : PathState), P k seed → StateBelow scfg.pre seed st →
    ∀ o ∈ sh.step fuel k scfg (stepInput sh k st seed),
      seed ≤ o.2.next ∧ PathBelow scfg.pre o.2.next o.2 ∧ ∀ k', o.1 = .ok k' → P k' o.2.next

/-- The explorer's state at the counter `n`: every path still to run has `P` and a path
    condition below `n`, every ended path has a store and a path condition below `n`, and every
    recorded obligation and every obligation in the tree mentions only symbols below `n`. -/
private def InvAt (P : C → Nat → Prop) (n : Nat) (s : DState C σ) : Prop :=
  (∀ k ∈ s.liveKeys, P k.1 n ∧ StateBelow scfg.pre n k.2.1) ∧
  (∀ en ∈ s.ended, StoreBelow scfg.pre n en.env.store.get ∧ PcBelow scfg.pre n en.st.pc) ∧
  (∀ co ∈ s.obls, OblBelow scfg.pre n co.obl) ∧
  NodesBelow scfg.pre n s.nodes

/-- `InvAt` holds at every larger counter, for a monotone `P`. -/
private theorem InvAt.mono {P : C → Nat → Prop} (hPm : ∀ k n m, n ≤ m → P k n → P k m)
    {n m : Nat} {s : DState C σ} (h : InvAt (scfg := scfg) P n s) (hnm : n ≤ m) :
    InvAt (scfg := scfg) P m s :=
  ⟨fun k hk => ⟨hPm _ _ _ hnm (h.1 k hk).1, (h.1 k hk).2.mono hnm⟩,
   fun en hen => ⟨(h.2.1 en hen).1.mono hnm, (h.2.1 en hen).2.mono hnm⟩,
   fun co hco => (h.2.2.1 co hco).mono hnm, h.2.2.2.mono hnm⟩

/-! ### The tree -/

/-- Adding obligations below the counter to a node keeps `NodesBelow`. -/
private theorem nodesBelow_addObls {pre : String} {n : Nat} {nodes : Array Node} (i : Nat)
    {os : List Obl} (h : NodesBelow pre n nodes) (hos : ∀ o ∈ os, OblBelow pre n o) :
    NodesBelow pre n (addObls nodes i os) := by
  intro k nd hk o ho
  unfold addObls at hk
  rw [Array.getElem?_modify] at hk
  split at hk
  · cases hnk : nodes[k]? with
    | none => rw [hnk] at hk; cases hk
    | some nd0 =>
      rw [hnk] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      subst hk
      rcases Array.mem_append.1 ho with ho | ho
      · exact h k nd0 hnk o ho
      · exact hos o (List.mem_reverse.1 (List.mem_toArray.1 ho))
  · exact h k nd hk o ho

/-- Setting a node's status keeps `NodesBelow`. -/
private theorem nodesBelow_setStatus {pre : String} {n : Nat} {nodes : Array Node} (i : Nat)
    (st : NodeStatus) (h : NodesBelow pre n nodes) : NodesBelow pre n (setStatus nodes i st) :=
  nodesBelow_of_po (fun k => po_setStatus nodes i st k) h

/-- Adding a node with no obligations keeps `NodesBelow`. -/
private theorem nodesBelow_push {pre : String} {n : Nat} {nodes : Array Node} {nd : Node}
    (h : NodesBelow pre n nodes) (hnd : nd.obls = #[]) : NodesBelow pre n (nodes.push nd) := by
  intro k nd' hk o ho
  rw [Array.getElem?_push] at hk
  split at hk
  · cases hk; rw [hnd] at ho; simp at ho
  · exact h k nd' hk o ho

/-- Putting a step's outcomes in the tree keeps `NodesBelow` when the outcomes' obligations
    are below the counter; every target is an outcome. -/
private theorem placeInTree_fresh {pre : String} {n : Nat} (nodes : Array Node) (e : Entry C σ)
    (outs : Outcomes C) (hn : NodesBelow pre n nodes)
    (ho : ∀ x ∈ outs, ∀ o ∈ x.2.segment, OblBelow pre n o) :
    NodesBelow pre n (placeInTree nodes e outs).1 ∧
      ∀ t ∈ (placeInTree nodes e outs).2, (t.1, t.2.1) ∈ outs := by
  have hfold : ∀ (l : List ((Out C × PathState) × Nat)) (ns : Array Node)
      (ts : List (Out C × PathState × Nat × Bool)), (∀ x ∈ l, x.1 ∈ outs) →
      NodesBelow pre n ns → (∀ t ∈ ts, (t.1, t.2.1) ∈ outs) →
      let r := l.foldl (fun (acc : Array Node × List (Out C × PathState × Nat × Bool))
        (x : (Out C × PathState) × Nat) =>
          let i := acc.1.size
          let ns := acc.1.push { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1),
                                 startPc := x.1.2.pc, startDefs := x.1.2.defs }
          (addObls ns i x.1.2.segment, acc.2 ++ [(x.1.1, x.1.2, i, x.2 == 0)])) (ns, ts)
      NodesBelow pre n r.1 ∧ ∀ t ∈ r.2, (t.1, t.2.1) ∈ outs := by
    intro l
    induction l with
    | nil => intro ns ts _ h1 h2; exact ⟨h1, h2⟩
    | cons x l ih =>
      intro ns ts hl h1 h2
      simp only [List.foldl_cons]
      refine ih _ _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        (nodesBelow_addObls _ (nodesBelow_push h1 rfl) (ho _ (hl x (List.mem_cons_self ..))))
        fun t ht => ?_
      rcases List.mem_append.1 ht with ht | ht
      · exact h2 t ht
      · simp only [List.mem_singleton] at ht
        subst ht
        exact hl x (List.mem_cons_self ..)
  unfold placeInTree
  split
  · rename_i o st
    refine ⟨nodesBelow_addObls _ hn (ho _ (List.mem_singleton_self _)), fun t ht => ?_⟩
    simp only [List.mem_singleton] at ht
    subst ht
    exact List.mem_singleton_self _
  · exact hfold outs.zipIdx _ [] (fun x hx => List.fst_mem_of_mem_zipIdx hx)
      (nodesBelow_setStatus _ _ hn) (by simp)

/-! ### Placing outcomes -/

/-- What placing an outcome `o` of `e`'s step with path state `st` adds to the ended paths: a
    path with `st` without its obligations, at `e`'s configuration or, if `o` continues, at
    `o`'s. -/
private def NewEnded (R : Run scfg C σ) (e : Entry C σ) (o : Out C) (st : PathState)
    (en : Ended σ) : Prop :=
  en.st = { st with segment := [] } ∧
    (en.env = IEnv.ofSym (R.sh.env e.cfg) ∨ ∃ c', o = .ok c' ∧ en.env = IEnv.ofSym (R.sh.env c'))

/-- Under the policy that never merges, placing an outcome
    keeps the obligations and the counter, and adds at most a `NewEnded` path. -/
private theorem placeOutcome_fresh {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (s : DState C σ)
    (e : Entry C σ) (b : Nat) (joins : List Join) (o : Out C) (st : PathState) (i : Nat)
    (client : σ) (regions : List OpenRegion) (hs : s.WF)
    (hj : ∀ j ∈ joins, j.fork < s.waiting.size) :
    (placeOutcome R s e b joins o st i client regions).obls = s.obls ∧
      (placeOutcome R s e b joins o st i client regions).next = s.next ∧
      ∀ en ∈ (placeOutcome R s e b joins o st i client regions).ended,
        en ∈ s.ended ∨ NewEnded R e o st en := by
  unfold placeOutcome
  cases o with
  | ok c' =>
    dsimp only
    split
    · rename_i status _
      obtain ⟨_, he, _⟩ := endPath_keys hpol hcol s
        { cfg := c', st := { st with segment := [] }, node := i, budget := b, joins, client,
          regions } status hs
      obtain ⟨h1, h2⟩ := endPath_frame (R := R) hpol s
        { cfg := c', st := { st with segment := [] }, node := i, budget := b, joins, client,
          regions } status
      refine ⟨h1, h2, fun en hen => ?_⟩
      rw [he] at hen
      rcases Array.mem_push.1 hen with h | rfl
      · exact Or.inl h
      · exact Or.inr ⟨rfl, Or.inr ⟨c', rfl, rfl⟩⟩
    simp only [place]
    obtain ⟨_, he, _⟩ := placeF_live hpol (·.key) (fun _ _ => rfl) _ s
      { cfg := c', st := { st with segment := [] }, node := i, budget := b, joins, client,
        regions } hs hj
    obtain ⟨h1, h2⟩ := placeF_frame (R := R) hpol _ s
      { cfg := c', st := { st with segment := [] }, node := i, budget := b, joins, client,
        regions }
    exact ⟨h1, h2, fun en hen => Or.inl (he ▸ hen)⟩
  | stop r =>
    obtain ⟨_, he, _⟩ := endPath_keys hpol hcol s
      { e with st := { st with segment := [] }, node := i, joins, client, regions } (.stopped r) hs
    obtain ⟨h1, h2⟩ := endPath_frame (R := R) hpol s
      { e with st := { st with segment := [] }, node := i, joins, client, regions } (.stopped r)
    refine ⟨h1, h2, fun en hen => ?_⟩
    rw [he] at hen
    rcases Array.mem_push.1 hen with h | rfl
    · exact Or.inl h
    · exact Or.inr ⟨rfl, Or.inl rfl⟩

/-- Recording a step's obligations adds records of them. -/
private theorem mem_record_obls (i base : Nat) (client : σ) :
    ∀ (l : List (Obl × Nat)) (acc : Array (ClientObl σ)),
      ∀ co ∈ l.foldl (fun acc (x : Obl × Nat) =>
        acc.push { node := i, index := base + x.2, obl := x.1, client }) acc,
        co ∈ acc ∨ co.obl ∈ l.map Prod.fst
  | [], acc, co, h => Or.inl h
  | x :: l, acc, co, h => by
    simp only [List.foldl_cons] at h
    rcases mem_record_obls i base client l _ co h with h | h
    · rcases Array.mem_push.1 h with h | rfl
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- Under the policy that never merges, placing a target keeps
    the counter, adds records of the target's obligations, and adds at most a `NewEnded` path. -/
private theorem placeTarget_fresh {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (e : Entry C σ) (b : Nat)
    (outs : Outcomes C) (mkJoin : Bool → List Join) (rid N : Nat)
    (hj : ∀ side, ∀ j ∈ mkJoin side, j.fork < N) (t : Out C × PathState × Nat × Bool)
    (u : DState C σ) (hw : u.WF) (hz : u.waiting.size = N) :
    (placeTarget R e b outs mkJoin rid t u).next = u.next ∧
      (∀ co ∈ (placeTarget R e b outs mkJoin rid t u).obls,
        co ∈ u.obls ∨ co.obl ∈ t.2.1.segment) ∧
      ∀ en ∈ (placeTarget R e b outs mkJoin rid t u).ended,
        en ∈ u.ended ∨ NewEnded R e t.1 t.2.1 en := by
  obtain ⟨o, st, i, side⟩ := t
  have key : ∀ X client regions,
      (∀ co ∈ X, co ∈ u.obls ∨ co.obl ∈ st.segment) →
      (placeOutcome R { u with obls := X } e b (mkJoin side) o st i client regions).next =
          u.next ∧
        (∀ co ∈ (placeOutcome R { u with obls := X } e b (mkJoin side) o st i client
          regions).obls, co ∈ u.obls ∨ co.obl ∈ st.segment) ∧
        ∀ en ∈ (placeOutcome R { u with obls := X } e b (mkJoin side) o st i client
          regions).ended, en ∈ u.ended ∨ NewEnded R e o st en := by
    intro X client regions hX
    obtain ⟨h1, h2, h3⟩ := placeOutcome_fresh hpol hcol { u with obls := X } e b
      (mkJoin side) o st i client regions hw (fun j h => hz ▸ hj side j h)
    exact ⟨h2, fun co hco => hX co (by rw [h1] at hco; exact hco), h3⟩
  have hrec : ∀ client, ∀ co ∈ (st.segment.reverse.zipIdx.foldl (fun acc (x : Obl × Nat) =>
      acc.push { node := i, index := ((u.nodes[i]?.map (·.obls.size)).getD 0 -
        st.segment.length) + x.2, obl := x.1, client }) u.obls),
      co ∈ u.obls ∨ co.obl ∈ st.segment := by
    intro client co hco
    rcases mem_record_obls _ _ _ _ _ co hco with h | h
    · exact Or.inl h
    · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h
      exact Or.inr (hxe ▸ List.mem_reverse.1 (List.fst_mem_of_mem_zipIdx hx))
  unfold placeTarget
  dsimp only
  simp only [hcol, ↓reduceIte]
  split
  · exact key _ _ _ (hrec _)
  · exact key _ _ _ (hrec _)

/-- Under the policy that never merges, placing the targets of
    a step keeps the counter, adds records of the targets' obligations, and adds only
    `NewEnded` paths of the targets. -/
private theorem foldr_fresh {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (e : Entry C σ) (b : Nat)
    (outs : Outcomes C) (mkJoin : Bool → List Join) (rid N : Nat)
    (hj : ∀ side, ∀ j ∈ mkJoin side, j.fork < N) :
    ∀ (T : List (Out C × PathState × Nat × Bool)) (u : DState C σ), u.WF →
    u.waiting.size = N →
    (T.foldr (placeTarget R e b outs mkJoin rid) u).next = u.next ∧
      (∀ co ∈ (T.foldr (placeTarget R e b outs mkJoin rid) u).obls,
        co ∈ u.obls ∨ ∃ t ∈ T, co.obl ∈ t.2.1.segment) ∧
      ∀ en ∈ (T.foldr (placeTarget R e b outs mkJoin rid) u).ended,
        en ∈ u.ended ∨ ∃ t ∈ T, NewEnded R e t.1 t.2.1 en
  | [], u, _, _ => ⟨rfl, fun co h => Or.inl h, fun en h => Or.inl h⟩
  | t :: T, u, hw, hz => by
    obtain ⟨h1, h2, h3⟩ := foldr_fresh hpol hcol e b outs mkJoin rid N hj T u hw hz
    obtain ⟨_, hw', hzw', _⟩ := foldr_kept (E := fun _ _ => True) (N := N)
      (fun _ _ _ _ _ => trivial) T
      (fun t' _ u' hu hzu =>
        let h := placeTarget_ok hpol hcol e b outs mkJoin rid N hj t' u' hu hzu
        ⟨h.1, h.2.1, h.2.2.1, trivial⟩) u hw hz
    obtain ⟨g1, g2, g3⟩ := placeTarget_fresh hpol hcol e b outs mkJoin rid N hj t _ hw' hzw'
    simp only [List.foldr_cons]
    refine ⟨g1.trans h1, fun co hco => ?_, fun en hen => ?_⟩
    · rcases g2 co hco with h | h
      · rcases h2 co h with h' | ⟨t', ht', h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨t', List.mem_cons_of_mem _ ht', h'⟩
      · exact Or.inr ⟨t, List.mem_cons_self .., h⟩
    · rcases g3 en hen with h | h
      · rcases h3 en h with h' | ⟨t', ht', h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨t', List.mem_cons_of_mem _ ht', h'⟩
      · exact Or.inr ⟨t, List.mem_cons_self .., h⟩

/-! ### A step -/

/-- Under the policy that never merges, ending a path that has
    `P` and a path condition below the counter keeps `InvAt`. -/
private theorem endPath_fresh {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) {P : C → Nat → Prop}
    (henv : ∀ k n, P k n → StoreBelow scfg.pre n (IEnv.ofSym (R.sh.env k)).store.get)
    (s : DState C σ) (e : Entry C σ) (status : NodeStatus) (hs : s.WF)
    (hI : InvAt (scfg := scfg) P s.next s) (hE : P e.cfg s.next ∧ StateBelow scfg.pre s.next e.st) :
    InvAt (scfg := scfg) P (endPath R s e status).next (endPath R s e status) := by
  obtain ⟨hn, hen, hl⟩ := endPath_keys hpol hcol s e status hs
  obtain ⟨ho, hnx⟩ := endPath_frame (R := R) hpol s e status
  rw [hnx]
  refine ⟨fun k hk => hI.1 k (hl.mem_iff.1 hk), fun en h => ?_, fun co h => hI.2.2.1 co (ho ▸ h),
    hn ▸ nodesBelow_setStatus _ _ hI.2.2.2⟩
  rw [hen] at h
  rcases Array.mem_push.1 h with h | rfl
  · exact hI.2.1 en h
  · exact ⟨henv _ _ hE.1, hE.2.1⟩

/-- Under the policy that never merges, advancing a path that
    has `P` and a path condition below the counter keeps `InvAt` at the new counter, when steps
    keep `P` (`StepFresh`) and `P` gives a store below the counter. -/
private theorem stepPath_fresh {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) {P : C → Nat → Prop}
    (hPm : ∀ k n m, n ≤ m → P k n → P k m) (hstep : StepFresh R.sh P)
    (henv : ∀ k n, P k n → StoreBelow scfg.pre n (IEnv.ofSym (R.sh.env k)).store.get)
    (s : DState C σ) (e : Entry C σ) (hs : s.WF) (he : ∀ j ∈ e.joins, j.fork < s.waiting.size)
    (hI : InvAt (scfg := scfg) P s.next s) (hE : P e.cfg s.next ∧ StateBelow scfg.pre s.next e.st) :
    s.next ≤ (stepPath R s e).next ∧
      InvAt (scfg := scfg) P (stepPath R s e).next (stepPath R s e) := by
  unfold stepPath
  split
  · rename_i status _
    exact ⟨Nat.le_of_eq (endPath_frame (R := R) hpol s e status).2.symm,
      endPath_fresh hpol hcol henv s e status hs hI hE⟩
  · split
    · exact ⟨Nat.le_of_eq (endPath_frame (R := R) hpol s e _).2.symm,
        endPath_fresh hpol hcol henv s e _ hs hI hE⟩
    · rename_i b _
      dsimp only
      generalize houts : R.sh.step (b + 1) e.cfg scfg (stepInput R.sh e.cfg e.st s.next)
        = outs
      split
      · exact ⟨Nat.le_of_eq (endPath_frame (R := R) hpol s e _).2.symm,
          endPath_fresh hpol hcol henv s e _ hs hI hE⟩
      have hout : ∀ x ∈ outs, s.next ≤ x.2.next ∧ PathBelow scfg.pre x.2.next x.2 ∧
          ∀ k', x.1 = .ok k' → P k' x.2.next := by
        rw [← houts]; exact hstep (b + 1) s.next e.cfg e.st hE.1 hE.2
      have hN : s.next ≤ (recordStep R s e outs).next ∧
          ∀ x ∈ outs, x.2.next ≤ (recordStep R s e outs).next := by
        unfold recordStep
        exact foldl_max_le _ (fun n x => ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩) outs _
      have hw2 : (recordStep R s e outs).WF := hs
      obtain ⟨_, hw3, _, hj3⟩ := openJoin_ok R.sh (recordStep R s e outs) e outs hw2 he
      obtain ⟨hn3, he3, hk3⟩ := openJoin_tree R.sh (recordStep R s e outs) e outs
      have hf3 := openJoin_frame R.sh (recordStep R s e outs) e outs
      generalize (recordStep R s e outs).next = N at hN hf3
      generalize hoj : openJoin R.sh (recordStep R s e outs) e outs = oj at hw3 hj3 hn3 he3 hk3 hf3
      obtain ⟨s3, mkJoin⟩ := oj
      dsimp only at hw3 hj3 hn3 he3 hk3 hf3 ⊢
      have hn3' : s3.nodes = s.nodes := hn3
      have he3' : s3.ended = s.ended := he3
      have hk3' : s3.liveKeys = s.liveKeys := by unfold DState.liveKeys; rw [hk3]; rfl
      have ho3' : s3.obls = s.obls := hf3.1
      have hx3' : s3.next = N := hf3.2
      have hI' := hI.mono hPm hN.1
      have hseg : ∀ x ∈ outs, ∀ o ∈ x.2.segment, OblBelow scfg.pre N o := fun x hx o ho =>
        ((hout x hx).2.1.2 o ho).mono (hN.2 x hx)
      have hpt := placeInTree_fresh (pre := scfg.pre) s3.nodes e outs (hn3' ▸ hI'.2.2.2) hseg
      generalize placeInTree s3.nodes e outs = pt at hpt
      obtain ⟨nodes, targets⟩ := pt
      dsimp only at hpt ⊢
      have hw4 : ({ s3 with nodes } : DState C σ).WF := hw3
      obtain ⟨f1, _, _, f4⟩ := foldr_keys hpol hcol e b outs mkJoin s.nextRegion
        s3.waiting.size hj3 targets { s3 with nodes } hw4 rfl
      obtain ⟨g1, g2, g3⟩ := foldr_fresh hpol hcol e b outs mkJoin s.nextRegion
        s3.waiting.size hj3 targets { s3 with nodes } hw4 rfl
      generalize targets.foldr (placeTarget R e b outs mkJoin s.nextRegion) { s3 with nodes } = u
        at f1 f4 g1 g2 g3 ⊢
      have hu : u.next = N := g1.trans hx3'
      rw [hu]
      refine ⟨hN.1, fun k hk => ?_, fun en hen => ?_, fun co hco => ?_,
        nodesBelow_of_po f1 hpt.1⟩
      · rcases List.mem_append.1 (f4.mem_iff.1 hk) with hk | hk
        · obtain ⟨t, ht, hkt⟩ := List.mem_flatMap.1 hk
          have hto := hpt.2 t ht
          obtain ⟨_, h2, h3⟩ := hout _ hto
          obtain ⟨o, st, i, side⟩ := t
          cases o with
          | ok c' =>
            simp only [outKeys] at hkt
            split at hkt
            · simp only [List.mem_singleton] at hkt
              subst hkt
              exact ⟨hPm _ _ _ (hN.2 _ hto) (h3 c' rfl), h2.stateBelow.mono (hN.2 _ hto)⟩
            · simp at hkt
          | stop r => simp [outKeys] at hkt
        · have hk' : k ∈ s.liveKeys := by rw [← hk3']; exact hk
          exact hI'.1 k hk'
      · rcases g3 en hen with h | ⟨t, ht, h2, h1⟩
        · exact hI'.2.1 en (he3' ▸ h)
        · have hto := hpt.2 t ht
          refine ⟨?_, ?_⟩
          · rcases h1 with h1 | ⟨c', hc', h1⟩
            · exact h1 ▸ (henv _ _ hE.1).mono hN.1
            · exact h1 ▸ (henv _ _ ((hout _ hto).2.2 c' hc')).mono (hN.2 _ hto)
          rw [h2]
          exact PcBelow.mono (hout _ hto).2.1.pc (hN.2 _ hto)
      · rcases g2 co hco with h | ⟨t, ht, h⟩
        · exact hI'.2.2.1 co (ho3' ▸ h)
        · exact hseg _ (hpt.2 t ht) _ h

/-! ### The run -/

/-- Recording the paths still to run when the run stops early keeps `InvAt` and the counter. -/
private theorem markUnfinished_fresh (sh : ProcBodyShape scfg C) {P : C → Nat → Prop}
    (henv : ∀ k n, P k n → StoreBelow scfg.pre n (IEnv.ofSym (sh.env k)).store.get)
    (s : DState C σ) (status : NodeStatus) {n : Nat} (hI : InvAt (scfg := scfg) P n s) :
    InvAt (scfg := scfg) P n (markUnfinished sh s status true) ∧
      (markUnfinished sh s status true).next = s.next := by
  have key : ∀ (l : List (Entry C σ)) (t : DState C σ),
      (∀ x ∈ l, P x.cfg n ∧ StateBelow scfg.pre n x.st) →
      (∀ en ∈ t.ended, StoreBelow scfg.pre n en.env.store.get ∧
        PcBelow scfg.pre n en.st.pc) →
      NodesBelow scfg.pre n t.nodes →
      let r := l.foldl (fun s e =>
        let status := (sh.ended e.cfg).getD status
        { s with nodes := setStatus s.nodes e.node status,
                 ended := s.ended.push (Ended.ofEntry sh e status) }) t
      r.work = t.work ∧ r.waiting = t.waiting ∧ r.obls = t.obls ∧ r.next = t.next ∧
        (∀ en ∈ r.ended, StoreBelow scfg.pre n en.env.store.get ∧
          PcBelow scfg.pre n en.st.pc) ∧ NodesBelow scfg.pre n r.nodes := by
    intro l
    induction l with
    | nil => intro t _ h1 h2; exact ⟨rfl, rfl, rfl, rfl, h1, h2⟩
    | cons y l ih =>
      intro t hl h1 h2
      simp only [List.foldl_cons]
      have hy := hl y (List.mem_cons_self ..)
      exact ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        (fun en hen => by
          rcases Array.mem_push.1 hen with h | rfl
          · exact h1 en h
          · exact ⟨henv _ _ hy.1, hy.2.1⟩)
        (nodesBelow_setStatus _ _ h2)
  unfold markUnfinished
  simp only [↓reduceIte]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := key (s.work ++ s.waiting.toList.flatten) s
    (fun x hx => hI.1 x.key (key_mem_liveKeys hx)) hI.2.1 hI.2.2.2
  refine ⟨⟨fun k hk => ?_, h5, fun co hco => hI.2.2.1 co (h3 ▸ hco), h6⟩, h4⟩
  apply hI.1 k
  simpa only [DState.liveKeys, DState.live, h1, h2] using hk

/-- What the run's result keeps at the counter `n`: every ended path's store and path
    condition, every recorded obligation and every obligation in the tree mention only symbols
    below `n`. -/
def ExploredBelow (pre : String) (n : Nat) (r : Explored σ) : Prop :=
  (∀ en ∈ r.ended, StoreBelow pre n en.env.store.get ∧ PcBelow pre n en.st.pc) ∧
  (∀ co ∈ r.obls, OblBelow pre n co.obl) ∧ NodesBelow pre n r.result.nodes

/-- The run's result from the explorer's state, as `exploreWith` builds it. -/
private def finishF (s : DState C σ) : Explored σ :=
  { result := done s, ended := s.ended, obls := s.obls, next := s.next }

/-- The result of a state that is `InvAt` its counter is `ExploredBelow` it. -/
private theorem exploredBelow_finish {P : C → Nat → Prop} {s : DState C σ}
    (h : InvAt (scfg := scfg) P s.next s) : ExploredBelow scfg.pre s.next (finishF s) :=
  ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- Under the policy that never merges, the explorer's loop
    from a state `InvAt` its counter ends with a result `ExploredBelow` its counter, which is at
    least the start's. -/
private theorem go_fresh {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) {P : C → Nat → Prop}
    (hPm : ∀ k n m, n ≤ m → P k n → P k m) (hstep : StepFresh R.sh P)
    (henv : ∀ k n, P k n → StoreBelow scfg.pre n (IEnv.ofSym (R.sh.env k)).store.get) :
    ∀ (fuel : Nat) (s : DState C σ), s.WF → InvAt (scfg := scfg) P s.next s →
      s.next ≤ (exploreWith.go R.sh R finishF fuel s).next ∧
      ExploredBelow scfg.pre (exploreWith.go R.sh R finishF fuel s).next
        (exploreWith.go R.sh R finishF fuel s) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s _ hI
    simp only [exploreWith.go, hcol]
    obtain ⟨h1, h2⟩ := markUnfinished_fresh R.sh henv s .outOfWork hI
    refine ⟨Nat.le_of_eq h2.symm, ?_⟩
    rw [← h2] at h1
    exact exploredBelow_finish h1
  | succ fuel ih =>
    intro s hs hI
    simp only [exploreWith.go, hcol]
    split
    · obtain ⟨h1, h2⟩ := markUnfinished_fresh R.sh henv s .overPathLimit hI
      refine ⟨Nat.le_of_eq h2.symm, ?_⟩
      rw [← h2] at h1
      exact exploredBelow_finish h1
    · split
      · split
        · exact ⟨Nat.le_refl _, exploredBelow_finish hI⟩
        · obtain ⟨hn, he, hl⟩ := releaseWaiting_live (·.key) (fun _ _ => rfl) s hs
          obtain ⟨ho, hx⟩ := releaseWaiting_frame s
          have hI' : InvAt (scfg := scfg) P (releaseWaiting s).next (releaseWaiting s) := by
            rw [hx]
            exact ⟨fun k hk => hI.1 k (hl.mem_iff.1 hk), he ▸ hI.2.1,
              fun co hco => hI.2.2.1 co (ho ▸ hco), hn ▸ hI.2.2.2⟩
          obtain ⟨h1, h2⟩ := ih _ (releaseWaiting_ok s hs).2 hI'
          exact ⟨hx ▸ h1, h2⟩
      · rename_i e rest hwork
        let s0 : DState C σ := { s with work := rest }
        have hkeys : s.liveKeys = e.key :: s0.liveKeys := by
          simp [DState.liveKeys, DState.live, hwork, s0]
        have hs0 : s0.WF := ⟨hs.1, fun x hx => hs.2 x (by
          simp only [DState.live, hwork, List.mem_append, List.mem_cons, s0] at hx ⊢
          rcases hx with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h)⟩
        have he : ∀ j ∈ e.joins, j.fork < s0.waiting.size :=
          hs.2 e (by simp [DState.live, hwork])
        have hI0 : InvAt (scfg := scfg) P s0.next s0 :=
          ⟨fun k hk => hI.1 k (hkeys ▸ List.mem_cons_of_mem _ hk), hI.2.1, hI.2.2.1, hI.2.2.2⟩
        have hE := hI.1 e.key (hkeys ▸ List.mem_cons_self ..)
        have hcl : StepClosed R.sh (fun _ _ => False) (fun _ _ => False) :=
          fun _ _ h => h.elim
        obtain ⟨_, hw1, _⟩ := stepPath_ok hpol hcol hcl s0 e hs0 he
        obtain ⟨g1, g2⟩ := stepPath_fresh hpol hcol hPm hstep henv s0 e hs0 he hI0 hE
        obtain ⟨h1, h2⟩ := ih _ hw1 g2
        exact ⟨Nat.le_trans g1 h1, h2⟩

/-- **Freshness of the explorer, under `per-path`.** The final counter is at least the start's,
    and every ended path's store and path condition, every recorded obligation and every
    obligation in the tree mention only symbols below it (`ExploredBelow`; not
    `Result.unreached`). Given, for a run that never merges:
    * the start has no open joins (`hj`);
    * `P` is monotone in the counter (`hPm`), steps keep it (`hstep`, `StepFresh`), and it gives
      a store below the counter (`henv`);
    * the start's configuration has `P`, and its path condition and definitions are below its
      counter, with a memo that records only definitions (`hstart`, `hst`, `StateBelow`).

    This bounds the symbols; it does not say that different paths' symbols differ. -/
theorem exploreWith_fresh {sh : ProcBodyShape scfg C} {maxSteps : Nat} {start : Entry C σ}
    {cl : ExplorerClient σ} {proc : String}
    (hj : start.joins = []) {P : C → Nat → Prop} (hPm : ∀ k n m, n ≤ m → P k n → P k m)
    (hstep : StepFresh sh P)
    (henv : ∀ k n, P k n → StoreBelow scfg.pre n (IEnv.ofSym (sh.env k)).store.get)
    (hstart : P start.cfg start.st.next) (hst : StateBelow scfg.pre start.st.next start.st) :
    start.st.next ≤ (exploreWith sh maxSteps start cl .never proc).next ∧
      ExploredBelow scfg.pre (exploreWith sh maxSteps start cl .never proc).next
        (exploreWith sh maxSteps start cl .never proc) := by
  have h := go_fresh (R := { sh, cl, pol := .never, proc }) rfl rfl hPm hstep henv maxSteps
    { work := [start], nodes := #[{ parent := none, cond := none }], next := start.st.next }
    ⟨rfl, fun x hx j hjx => by
      simp only [DState.live, List.flatten_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx; simp [hj] at hjx⟩
    ⟨fun k hk => by
      simp only [DState.liveKeys, DState.live, List.flatten_nil, List.append_nil,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk; exact ⟨hstart, hst⟩,
     fun en hen => by simp at hen,
     fun co hco => by simp at hco,
     fun k nd hk o ho => by
      cases k with
      | zero =>
        simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk; simp at ho
      | succ k => simp at hk⟩
  unfold exploreWith
  exact h

/-! ### Structured and CFG bodies -/

/-- The leaf environment of a configuration `CfgBelow` the counter is `EnvBelow` it. -/
private theorem CfgBelow.getEnv {c : ExploreCfg} {n : Nat} :
    ∀ {k : StmtConfig c}, CfgBelow c n k → EnvBelow c n (@IConfig.getEnv _ _ (symLang c) k) := by
  intro k
  induction k with
  | stmt => exact fun h => h.2
  | stmts => exact fun h => h.2
  | terminal => exact fun h => h
  | exiting => exact fun h => h
  | block _ _ _ ih => exact fun h => ih h.2
  | seq _ _ ih => exact fun h => ih h.1
  | seqs _ _ ih => exact fun h => ih h

/-- The environment of a configuration `BlockCfgBelow` the counter is `EnvBelow` it. -/
private theorem BlockCfgBelow.env {c : ExploreCfg} {n : Nat} {k : BlockConfig c}
    (h : BlockCfgBelow c n k) : EnvBelow c n (@ICFGConfig.env _ _ _ (symLang c) k) := by
  cases k with
  | atBlock => exact h.2
  | inBlock => exact h.2.2.2
  | terminal => exact h

/-- **Freshness of the explorer on a structured body, under `per-path`.** The conclusion of
    `exploreWith_fresh`. Given a start with no open joins (`hj`), a start configuration below
    the start's counter (`hstart`, `CfgBelow`: also, its statements name no symbol and its
    factory is well formed) and a path condition and definitions below it, with a memo that
    records only definitions (`hst`, `StateBelow`). -/
theorem structured_exploreWith_fresh {maxSteps : Nat} {start : Entry (StmtConfig scfg) σ}
    {cl : ExplorerClient σ} {proc : String}
    (hj : start.joins = []) (hstart : CfgBelow scfg start.st.next start.cfg)
    (hst : StateBelow scfg.pre start.st.next start.st) :
    start.st.next ≤ (exploreWith (structuredShape scfg) maxSteps start cl .never proc).next ∧
      ExploredBelow scfg.pre
        (exploreWith (structuredShape scfg) maxSteps start cl .never proc).next
        (exploreWith (structuredShape scfg) maxSteps start cl .never proc) :=
  exploreWith_fresh (P := fun k n => CfgBelow scfg n k) hj
    (fun _ _ _ h hk => CfgBelow.mono h hk)
    (fun fuel seed k st hk hpc o ho =>
      let h := structured_step_seed_fresh fuel seed k st hk hpc.1 hpc.2.1 hpc.2.2 o ho
      ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun _ _ hk => (CfgBelow.getEnv hk).1) hstart hst

/-- **Freshness of the explorer on a CFG body, under `per-path`.** As
    `structured_exploreWith_fresh`, for a start configuration `BlockCfgBelow`. -/
theorem cfg_exploreWith_fresh {g : Core.DetCFG} {maxSteps : Nat}
    {start : Entry (BlockConfig scfg) σ} {cl : ExplorerClient σ} {proc : String}
    (hj : start.joins = [])
    (hstart : BlockCfgBelow scfg start.st.next start.cfg)
    (hst : StateBelow scfg.pre start.st.next start.st) :
    start.st.next ≤ (exploreWith (cfgShape scfg g) maxSteps start cl .never proc).next ∧
      ExploredBelow scfg.pre (exploreWith (cfgShape scfg g) maxSteps start cl .never proc).next
        (exploreWith (cfgShape scfg g) maxSteps start cl .never proc) :=
  exploreWith_fresh (P := fun k n => BlockCfgBelow scfg n k) hj
    (fun _ _ _ h hk => BlockCfgBelow.mono h hk)
    (fun fuel seed k st hk hpc o ho =>
      let h := cfg_step_seed_fresh g fuel seed k st hk hpc.1 hpc.2.1 hpc.2.2 o ho
      ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun _ _ hk => (BlockCfgBelow.env hk).1) hstart hst

end Explorer

end -- public section

/-! ## Procedures -/

public section

/-- The prefix `exploreProcWith` picks for the symbols of `p`'s run. -/
def procSymPrefix (p : Procedure) (extraNames : List String) (tag : String)
    (free : Bool := false) : String :=
  choosePrefix (if free then extraNames else extraNames ++ procNames p) ++ tag

/-- What a caller that sets `procNamesFree` (`free`) vouches for: no name of `p` starts with
    `defaultSymPrefix`, which every prefix `choosePrefix` returns extends. -/
def ProcNamesFree (free : Bool) (p : Procedure) : Prop :=
  free = true → ∀ n ∈ procNames p, n.startsWith defaultSymPrefix = false

/-- The contract and the body of `p` mention no name with the prefix `pre`: the expression of
    every pre- and postcondition, and every statement of a structured body (`BlockNoSym`) or
    every block of a CFG body (`CFGNoSym`). -/
def ProcNoSym (pre : String) (p : Procedure) : Prop :=
  (∀ x ∈ p.spec.preconditions.toList, exprNoSym pre x.2.expr = true) ∧
  (∀ x ∈ p.spec.postconditions.toList, exprNoSym pre x.2.expr = true) ∧
  match p.body with
  | .structured body _ => BlockNoSym pre body
  | .cfg g _ => CFGNoSym pre g
  | .abstract => True

/-- A name that does not start with `p` does not start with any extension of `p`. -/
private theorem startsWith_append_false {n p t : String} (h : n.startsWith p = false) :
    n.startsWith (p ++ t) = false := by
  cases h' : n.startsWith (p ++ t) with
  | false => rfl
  | true =>
    rw [String.startsWith_string_iff, String.toList_append] at h'
    have hp : n.startsWith p = true := by
      rw [String.startsWith_string_iff]
      exact (List.prefix_append _ _).trans h'
    rw [h] at hp; cases hp

/-- A name of the procedure is not a symbol of its run. -/
private theorem procNames_not_sym {p : Procedure} {extraNames : List String} {tag : String}
    {free : Bool} (hfree : ProcNamesFree free p) {x : CoreIdent} (hx : x.name ∈ procNames p) :
    isSymName (procSymPrefix p extraNames tag free) x = false := by
  cases free with
  | false => exact startsWith_append_false (choosePrefix_fresh _ _ _ (List.mem_append_right _ hx))
  | true =>
    refine startsWith_append_false ?_
    show x.name.startsWith (choosePrefix extraNames) = false
    cases h : x.name.startsWith (choosePrefix extraNames) with
    | false => rfl
    | true =>
      have hd := choosePrefix_startsWith extraNames
      rw [String.startsWith_string_iff] at h hd
      have : x.name.startsWith defaultSymPrefix = true := by
        rw [String.startsWith_string_iff]; exact hd.trans h
      rw [hfree rfl _ hx] at this; cases this

/-- No variable of `xs` is a name with the prefix `pre`. -/
private abbrev NoSymIn (pre : String) (xs : List CoreIdent) : Prop :=
  ∀ x ∈ xs, isSymName pre x = false

/-- An expression none of whose variables is a symbol name mentions none. -/
private theorem exprNoSym_of {pre : String} {e : Expression.Expr}
    (h : NoSymIn pre (LExpr.LExpr.getVars e)) : exprNoSym pre e = true := by
  unfold exprNoSym
  rw [List.all_eq_true]
  intro q hq
  have hq' : q.1 ∈ LExpr.LExpr.getVars e := by
    rw [getVars_eq_freeVars_idents]; exact List.mem_map_of_mem hq
  simp [h q.1 hq']

/-- A guard none of whose variables is a symbol name mentions none. -/
private theorem guardNoSym_of {pre : String} {g : ExprOrNondet Expression}
    (h : NoSymIn pre g.getVars) : guardNoSym pre g = true := by
  cases g with
  | det e => exact exprNoSym_of h
  | nondet => rfl

/-- A command none of whose read or declared variables is a symbol name mentions none. -/
private theorem cmdNoSym_of {pre : String} {c : Command}
    (h : NoSymIn pre (HasVarsImp.readVars (P := Expression) c ++
      HasVarsImp.definedVars (P := Expression) c false)) :
    cmdNoSym pre c = true := by
  have hr : NoSymIn pre (HasVarsImp.readVars (P := Expression) c) :=
    fun x hx => h x (List.mem_append_left _ hx)
  cases c with
  | call => rfl
  | cmd b =>
    cases b with
    | init x ty e md =>
      have hx : isSymName pre x = false :=
        h x (List.mem_append_right _ (by simp [HasVarsImp.definedVars, CmdExt.definedVars,
          Cmd.definedVars]))
      simp only [cmdNoSym, hx, Bool.not_false, Bool.true_and]
      exact guardNoSym_of hr
    | set x e md => exact guardNoSym_of hr
    | assert l e md | assume l e md | cover l e md => exact exprNoSym_of hr

mutual
/-- A statement none of whose read or declared variables, nested ones included, is a symbol
    name mentions none, nor does any statement in it (`stmtNoSym`). -/
private theorem stmt_noSym {pre : String} :
    ∀ (s : Statement), NoSymIn pre (Stmt.getVars s ++ Stmt.definedVars s false) →
      Stmt.allSubstmts (stmtNoSym pre) s = true
  | .cmd c, h => by
    rw [Stmt.allSubstmts_cmd]
    simp only [stmtNoSym]
    exact cmdNoSym_of h
  | .block l ss md, h => by
    rw [Stmt.allSubstmts_block]
    simp only [stmtNoSym, Bool.true_and]
    exact block_noSym ss fun x hx => h x (by
      simp only [Stmt.getVars, Stmt.definedVars, Bool.false_eq_true, ↓reduceIte,
        List.mem_append] at hx ⊢
      exact hx)
  | .ite g t e md, h => by
    rw [Stmt.allSubstmts_ite]
    simp only [stmtNoSym, Bool.and_eq_true]
    simp only [Stmt.getVars, Stmt.definedVars, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨guardNoSym_of fun x hx => h x (by simp [hx]), ?_, ?_⟩
    · exact block_noSym t fun x hx => h x (by
        simp only [List.mem_append] at hx ⊢; rcases hx with hx | hx <;> simp [hx])
    · exact block_noSym e fun x hx => h x (by
        simp only [List.mem_append] at hx ⊢; rcases hx with hx | hx <;> simp [hx])
  | .loop g m inv b md, h => by
    rw [Stmt.allSubstmts_loop]
    simp only [stmtNoSym, Bool.and_eq_true]
    simp only [Stmt.getVars, Stmt.definedVars, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨guardNoSym_of fun x hx => h x (by simp [hx]), ?_⟩
    exact block_noSym b fun x hx => h x (by
        simp only [List.mem_append] at hx ⊢; rcases hx with hx | hx <;> simp [hx])
  | .exit l md, _ => by rw [Stmt.allSubstmts_exit]; rfl

/-- A block none of whose read or declared variables is a symbol name mentions none
    (`BlockNoSym`). -/
private theorem block_noSym {pre : String} :
    ∀ (ss : List Statement), NoSymIn pre (Block.getVars ss ++ Block.definedVars ss false) →
      BlockNoSym pre ss
  | [], _ => Block.allSubstmts_nil _
  | s :: ss, h => by
    simp only [BlockNoSym, Block.allSubstmts_cons, Bool.and_eq_true]
    simp only [Block.getVars, Block.definedVars] at h
    exact ⟨stmt_noSym s fun x hx => h x (by
        simp only [List.mem_append] at hx ⊢; rcases hx with hx | hx <;> simp [hx]),
      block_noSym ss fun x hx => h x (by
          simp only [List.mem_append] at hx ⊢; rcases hx with hx | hx <;> simp [hx])⟩
end

/-- A name that is a variable of `p` (`Procedure.getVars`) or an input formal is in
    `procNames p`. -/
private theorem mem_procNames {p : Procedure} {x : CoreIdent}
    (h : x ∈ Procedure.getVars p ∨ x ∈ p.header.inputs.keys) : x.name ∈ procNames p := by
  unfold procNames
  rcases h with h | h
  · simp only [List.mem_append, List.mem_map]
    exact .inr ⟨x, .inr h, rfl⟩
  · simp only [List.mem_append, List.mem_map]
    exact .inl (.inl ⟨x, .inl h, rfl⟩)

/-- A variable of the reads collected for `p` (`ws`, filtered as `Procedure.getVars` filters
    out the input formals) is a variable of `p` or an input formal. -/
private theorem mem_getVars_or_input {p : Procedure} {x : CoreIdent} {ws : List CoreIdent}
    (hws : ∀ y ∈ ws, y ∈ (p.spec.postconditions.values.map Imperative.Check.expr).flatMap
      HasFvars.getFvars ++ (p.spec.preconditions.values.map Imperative.Check.expr).flatMap
      HasFvars.getFvars ++ Imperative.Body.readVars p.body)
    (hx : x ∈ ws) : x ∈ Procedure.getVars p ∨ x ∈ p.header.inputs.keys := by
  by_cases hin : x ∈ p.header.inputs.keys
  · exact .inr hin
  · refine .inl ?_
    unfold Imperative.Procedure.getVars
    refine List.mem_filter.2 ⟨hws x hx, ?_⟩
    simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    intro f hf hxf
    exact hin (by
      have : x = f := hxf
      subst this
      exact hf)

/-- The variables of a block are those of its statements. -/
private theorem block_getVars_eq (ss : List Statement) :
    Block.getVars ss = ss.flatMap Stmt.getVars := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [Block.getVars, ih]

/-- The contract and the body of `p` mention no name with the prefix its run picks
    (`procSymPrefix`): `choosePrefix` avoids every name of `procNames p`, which holds the
    formals, their `old` names, and every variable the contract reads and the body reads or
    declares. -/
theorem procNoSym (p : Procedure) (extraNames : List String) (tag : String)
    (free : Bool := false) (hfree : ProcNamesFree free p := by simp [ProcNamesFree]) :
    ProcNoSym (procSymPrefix p extraNames tag free) p := by
  let pre := procSymPrefix p extraNames tag free
  -- A variable the contract or the body reads, or the body declares, is no symbol name.
  have hread : ∀ x, x ∈ (p.spec.postconditions.values.map Imperative.Check.expr).flatMap
      HasFvars.getFvars ++ (p.spec.preconditions.values.map Imperative.Check.expr).flatMap
      HasFvars.getFvars ++ Imperative.Body.readVars p.body → isSymName pre x = false :=
    fun x hx => procNames_not_sym hfree (mem_procNames (mem_getVars_or_input (fun _ h => h) hx))
  have hdef : ∀ x ∈ HasVarsImp.definedVars (P := Expression) p.body false,
      isSymName pre x = false := fun x hx => procNames_not_sym hfree (by
    unfold procNames
    simp only [List.mem_append, List.mem_map]
    exact .inr ⟨x, .inl (.inl hx), rfl⟩)
  have hclause : ∀ (m : ListMap String (Imperative.Check Expression)) (c : String × _),
      c ∈ m.toList → ∀ x ∈ LExpr.LExpr.getVars c.2.expr,
        x ∈ (m.values.map Imperative.Check.expr).flatMap HasFvars.getFvars := by
    intro m c hc x hx
    rw [ListMap.values_eq_map_snd]
    exact List.mem_flatMap.2 ⟨c.2.expr, List.mem_map.2 ⟨c.2, List.mem_map.2 ⟨c, hc, rfl⟩, rfl⟩,
      hx⟩
  refine ⟨fun c hc => exprNoSym_of fun x hx => hread x ?_,
    fun c hc => exprNoSym_of fun x hx => hread x ?_, ?_⟩
  · exact List.mem_append_left _ (List.mem_append_right _ (hclause _ c hc x hx))
  · exact List.mem_append_left _ (List.mem_append_left _ (hclause _ c hc x hx))
  · cases hb : p.body with
    | structured body o =>
      refine block_noSym body fun x hx => ?_
      rcases List.mem_append.1 hx with hx | hx
      · exact hread x (List.mem_append_right _ (by
          rw [hb]; simp only [Imperative.Body.readVars]
          show x ∈ List.flatMap Stmt.getVars body
          rw [← block_getVars_eq]; exact hx))
      · exact hdef x (by rw [hb]; exact hx)
    | cfg g o =>
      intro lb hlb
      refine ⟨List.all_eq_true.2 fun c hc => cmdNoSym_of fun x hx => ?_, ?_⟩
      · rcases List.mem_append.1 hx with hx | hx
        · exact hread x (List.mem_append_right _ (by
            rw [hb]; simp only [Imperative.Body.readVars, HasVarsImp.readVars]
            exact List.mem_flatMap.2 ⟨lb, hlb, List.mem_append_left _ (List.mem_append_left _
              (List.mem_flatMap.2 ⟨c, hc, hx⟩))⟩))
        · exact hdef x (by
            rw [hb]
            exact List.mem_flatMap.2 ⟨lb, hlb, List.mem_flatMap.2 ⟨c, hc, hx⟩⟩)
      · cases ht : lb.2.transfer with
        | condGoto gd t e md =>
          exact exprNoSym_of fun x hx => hread x (List.mem_append_right _ (by
            rw [hb]; simp only [Imperative.Body.readVars, HasVarsImp.readVars]
            exact List.mem_flatMap.2 ⟨lb, hlb,
              List.mem_append_left _ (List.mem_append_right _ (by rw [ht]; exact hx))⟩))
        | finish md => rfl
        | nondetGoto lt lf md => rfl
    | abstract => trivial

/-- Binding each formal in turn to the next symbol of its type keeps `StoreBelow` at the
    counter past the symbols, when no formal is a symbol. -/
private theorem formals_storeBelow [InterpLang Expression] (pre : String) :
    ∀ (formals : List (CoreIdent × LMonoTy)) (σ0 : IStore Expression) (n0 : Nat),
    (∀ x ∈ formals, isSymName pre x.1 = false) → StoreBelow pre n0 σ0.get →
    StoreBelow pre (formals.foldl (fun x y => (x.1.update y.1 (mkSym pre x.2 y.2 y.1.name),
        x.2 + 1)) (σ0, n0)).2
      (formals.foldl (fun x y => (x.1.update y.1 (mkSym pre x.2 y.2 y.1.name), x.2 + 1))
        (σ0, n0)).1.get
  | [], _, _, _, h => h
  | y :: ys, σ0, n0, hf, h => by
    simp only [List.foldl_cons]
    refine formals_storeBelow pre ys _ _ (fun x hx => hf x (List.mem_cons_of_mem _ hx)) ?_
    rw [IStore.get_update]
    exact storeBelow_update (h.mono (Nat.le_succ _)) (hf y (List.mem_cons_self ..))
      (symsBelow_mkSym _ _ _ (Nat.lt_succ_self _))

/-- A property that holds at the start of a fold and that each step over an element keeps holds
    at its end. -/
private theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) :
    ∀ (l : List α) (b : β), P b → (∀ b x, x ∈ l → P b → P (f b x)) → P (l.foldl f b)
  | [], _, h, _ => h
  | x :: l, b, h, hf => by
    simp only [List.foldl_cons]
    exact foldl_inv P f l _ (hf b x (List.mem_cons_self ..) h)
      fun b y hy => hf b y (List.mem_cons_of_mem _ hy)

/-- A result with the tree of `r` keeps `ExploredBelow` of `r`. -/
private theorem exploredBelow_result {σ : Type} {pre : String} {n : Nat} {r : Explored σ}
    {res : Result} (hn : res.nodes = r.result.nodes) (h : ExploredBelow pre n r) :
    ExploredBelow pre n { r with result := res } :=
  ⟨h.1, h.2.1, hn ▸ h.2.2⟩

/-- Statements of commands that mention no symbol name, around a body that mentions none, mention
    none. -/
private theorem wrapped_noSym {pre : String} {pres posts : List (Imperative.Cmd Expression)}
    {body : List Statement} (hpres : ∀ c ∈ pres, cmdNoSym pre (.cmd c) = true)
    (hposts : ∀ c ∈ posts, cmdNoSym pre (.cmd c) = true) (hbody : BlockNoSym pre body) :
    BlockNoSym pre (pres.map (fun c => Stmt.cmd (CmdExt.cmd c)) ++ body ++
      posts.map (fun c => Stmt.cmd (CmdExt.cmd c))) := by
  have hcmds : ∀ (l : List (Imperative.Cmd Expression)),
      (∀ c ∈ l, cmdNoSym pre (.cmd c) = true) →
      BlockNoSym pre (l.map (fun c => Stmt.cmd (CmdExt.cmd c))) := by
    intro l hl
    induction l with
    | nil => exact Block.allSubstmts_nil _
    | cons c l ih =>
      simp only [List.map_cons, BlockNoSym, Block.allSubstmts_cons, Stmt.allSubstmts_cmd,
        Bool.and_eq_true]
      exact ⟨hl c (List.mem_cons_self ..), ih fun d hd => hl d (List.mem_cons_of_mem _ hd)⟩
  simp only [BlockNoSym, Block.allSubstmts_append, Bool.and_eq_true]
  exact ⟨⟨hcmds pres hpres, hbody⟩, hcmds posts hposts⟩

/-- The precondition assumes of a contract that mentions no symbol name mention none. -/
private theorem pres_noSym {pre : String} {p : Procedure}
    (hpre : ∀ x ∈ p.spec.preconditions.toList, exprNoSym pre x.2.expr = true) :
    ∀ c ∈ procPres p, cmdNoSym pre (.cmd c) = true := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
  exact hpre x hx

/-- The postcondition asserts of a contract that mentions no symbol name mention none; a free
    postcondition's `assume true` mentions none. -/
private theorem posts_noSym {pre : String} {p : Procedure}
    (hpost : ∀ x ∈ p.spec.postconditions.toList, exprNoSym pre x.2.expr = true) :
    ∀ c ∈ procPosts p, cmdNoSym pre (.cmd c) = true := by
  intro c hc
  obtain ⟨⟨l, ch⟩, hx, rfl⟩ := List.mem_map.1 hc
  cases h : ch.attr with
  | Free => simp only [h]; rfl
  | Default => simp only [h]; exact hpost _ hx

/-- No formal of `p`, nor its `old` name, is a symbol of its run. -/
private theorem formals_not_sym {p : Procedure} {extraNames : List String} {tag : String}
    {free : Bool} (hfree : ProcNamesFree free p) :
    (∀ x ∈ p.header.inputs.toList ++ p.header.outputs.toList.filter
        (fun x => !p.header.inputs.keys.contains x.1),
      isSymName (procSymPrefix p extraNames tag free) x.1 = false) ∧
    ∀ x ∈ p.header.inputs.keys,
      isSymName (procSymPrefix p extraNames tag free) (CoreIdent.mkOld x.name) = false := by
  have hkeys : ∀ (m : ListMap CoreIdent LMonoTy) (x : CoreIdent × LMonoTy), x ∈ m.toList →
      x.1 ∈ m.keys := fun m x hx => by
    rw [ListMap.keys_eq_map_fst]; exact List.mem_map_of_mem hx
  constructor
  · intro x hx
    apply procNames_not_sym hfree
    unfold procNames
    simp only [List.mem_append, List.mem_map]
    refine Or.inl (Or.inl ⟨x.1, ?_, rfl⟩)
    rcases List.mem_append.1 hx with hx | hx
    · exact Or.inl (hkeys _ _ hx)
    · exact Or.inr (hkeys _ _ (List.mem_filter.1 hx).1)
  · intro x hx
    apply procNames_not_sym hfree
    unfold procNames
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨x.name, ⟨x, Or.inl hx, rfl⟩, rfl⟩)


/-- The CFG a run of a CFG body executes mentions no symbol name when the body, the commands it
    runs first and the commands it runs last mention none. -/
private theorem wrapCFG_noSym {pre : String} {g : Core.DetCFG} {pres posts : List Command}
    (hg : CFGNoSym pre g) (hpres : ∀ c ∈ pres, cmdNoSym pre c = true)
    (hposts : ∀ c ∈ posts, cmdNoSym pre c = true) : CFGNoSym pre (wrapCFG g pres posts) := by
  have hgoto : ∀ (l : String) (md : MetaData Expression),
      transferNoSym pre (TransferCmd.jump (P := Expression) l md) = true := fun _ _ => rfl
  intro lb hlb
  unfold wrapCFG at hlb
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false] at hlb
  rcases hlb with rfl | (⟨⟨l, b⟩, hb, rfl⟩ | rfl)
  · exact ⟨List.all_eq_true.2 hpres, hgoto _ _⟩
  · obtain ⟨h1, h2⟩ := hg _ hb
    dsimp only
    split
    · exact ⟨h1, hgoto _ _⟩
    all_goals exact ⟨h1, h2⟩
  · exact ⟨List.all_eq_true.2 hposts, rfl⟩

/-- The store a run of `p` starts from (`procStartStore`, under the configuration the run
    picks, `procCfg`) binds no symbol and mentions only symbols below the start's counter, the
    number of formals. -/
theorem procStartStore_below (cfg : ExploreCfg) (p : Procedure) (extraNames : List String)
    (tag : String) (free : Bool := false)
    (hfree : ProcNamesFree free p := by simp [ProcNamesFree]) :
    StoreBelow (procSymPrefix p extraNames tag free)
      (procStartStore (procCfg cfg p extraNames tag free) p).2
      (@IStore.get _ (symLang (procCfg cfg p extraNames tag free)) _
        (procStartStore (procCfg cfg p extraNames tag free) p).1) := by
  letI := symLang (procCfg cfg p extraNames tag free)
  unfold procStartStore
  have h0 : StoreBelow (procSymPrefix p extraNames tag free) 0
      (IStore.ofStore (fun _ => none) : IStore Expression).get := fun _ _ h => by simp at h
  have h1 := formals_storeBelow (procSymPrefix p extraNames tag free) (procFormals p) _ 0
    (formals_not_sym hfree).1 h0
  refine foldl_inv (fun σ' : IStore Expression => StoreBelow (procSymPrefix p extraNames tag free)
    _ σ'.get) _ _ _ h1 fun σ' x hx h => ?_
  dsimp only
  split
  · split
    · rename_i v hv
      rw [IStore.get_update]
      exact storeBelow_update h ((formals_not_sym hfree).2 x hx) (h _ v hv).2
    · exact h
  · exact h

/-- **The start of a run of a structured procedure is below its counter.** For a procedure `p`
    with a structured body `body`, the configuration a run starts from (the precondition
    assumes, `body`, then the postcondition asserts, in the start store `procStartStore`, under
    the configuration the run picks, `procCfg`) is below the start's counter (`CfgBelow`).
    Given a well-formed factory (`hF`); the contract and body mention no name with the run's
    prefix (`procNoSym`). The start's path state has an empty path condition and no
    obligations. -/
theorem procStart_structured_below (cfg : ExploreCfg) (F : Lambda.Factory CoreLParams)
    (p : Procedure) (extraNames : List String) (tag : String) {body : List Statement}
    {isOpaque : Bool} (hb : p.body = .structured body isOpaque) (hF : FactoryWF F)
    (free : Bool := false) (hfree : ProcNamesFree free p := by simp [ProcNamesFree]) :
    letI := symLang (procCfg cfg p extraNames tag free)
    CfgBelow (procCfg cfg p extraNames tag free)
      (procStartStore (procCfg cfg p extraNames tag free) p).2
      (.stmts ((procPres p).map (fun c => Stmt.cmd (CmdExt.cmd c)) ++ body ++
          (procPosts p).map (fun c => Stmt.cmd (CmdExt.cmd c)))
        { store := (procStartStore (procCfg cfg p extraNames tag free) p).1, factory := F }) := by
  obtain ⟨hpre, hpost, hbody⟩ := procNoSym p extraNames tag free hfree
  rw [hb] at hbody
  exact ⟨wrapped_noSym (pres_noSym hpre) (posts_noSym hpost) hbody,
    procStartStore_below cfg p extraNames tag free hfree, hF⟩

/-- **The start of a run of a CFG procedure is below its counter.** For a procedure `p` with a
    CFG body `g`, the configuration a run starts from (the entry of `g` wrapped with the
    precondition assumes and the postcondition asserts, `wrapCFG`, in the start store
    `procStartStore`, under the configuration the run picks, `procCfg`) is below the start's
    counter (`BlockCfgBelow`). Given a well-formed factory (`hF`); the contract and body mention
    no name with the run's prefix (`procNoSym`). -/
theorem procStart_cfg_below (cfg : ExploreCfg) (F : Lambda.Factory CoreLParams)
    (p : Procedure) (extraNames : List String) (tag : String) {g : Core.DetCFG}
    {isOpaque : Bool} (hb : p.body = .cfg g isOpaque) (hF : FactoryWF F)
    (free : Bool := false) (hfree : ProcNamesFree free p := by simp [ProcNamesFree]) :
    letI := symLang (procCfg cfg p extraNames tag free)
    BlockCfgBelow (procCfg cfg p extraNames tag free)
      (procStartStore (procCfg cfg p extraNames tag free) p).2
      (.atBlock (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd))
        (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd)).entry
        { store := (procStartStore (procCfg cfg p extraNames tag free) p).1, factory := F }) := by
  obtain ⟨hpre, hpost, hbody⟩ := procNoSym p extraNames tag free hfree
  rw [hb] at hbody
  refine ⟨wrapCFG_noSym hbody (fun c hc => ?_) (fun c hc => ?_),
    procStartStore_below cfg p extraNames tag free hfree, hF⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    exact pres_noSym hpre d hd
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    exact posts_noSym hpost d hd

/-- **Freshness of `exploreProcWith`, under `per-path`.** Every ended path's store and path
    condition, every recorded obligation and every obligation in the tree mention only symbols
    below the run's final counter (`ExploredBelow`), for a run that never merges, given a
    well-formed factory (`hF`, `FactoryWF`). The procedure's contract and body mention no name
    with the prefix its run picks (`procNoSym`). -/
theorem exploreProcWith_fresh {σ : Type} (cfg : ExploreCfg) (maxSteps runFuel : Nat)
    (F : Lambda.Factory CoreLParams) (p : Procedure) (cl : ExplorerClient σ)
    (start? : Option σ) (extraNames : List String) (tag : String)
    (hF : FactoryWF F) (free : Bool := false)
    (hfree : ProcNamesFree free p := by simp [ProcNamesFree]) :
    ExploredBelow (procSymPrefix p extraNames tag free)
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag (pol := .never)
        (procNamesFree := free)).next
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag (pol := .never)
        (procNamesFree := free)) := by
  unfold exploreProcWith
  dsimp only
  split
  · rename_i body _ hb
    exact exploredBelow_result (Result.addUnreached_nodes _ _)
      (structured_exploreWith_fresh rfl
        (procStart_structured_below cfg F p extraNames tag hb hF free hfree)
        ⟨(fun _ h => by cases h), (fun _ h => by cases h), MemoSound.empty _⟩).2
  · rename_i g _ hb
    exact exploredBelow_result (Result.addUnreached_nodes _ _)
      (cfg_exploreWith_fresh rfl (procStart_cfg_below cfg F p extraNames tag hb hF free hfree)
        ⟨(fun _ h => by cases h), (fun _ h => by cases h), MemoSound.empty _⟩).2
  · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ h => by simp at h⟩

end

end Core.SymExec
