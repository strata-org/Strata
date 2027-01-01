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
  (`Created`; a number a definition takes, `nameValue`, is recorded as no choice);
  `structuredShape_stepFresh`, `cfgShape_stepFresh` state this as `StepFresh`.
* `structured_step_seed_defs`, `cfg_step_seed_defs`: the definitions an outcome adds are new
  ones in front, each at an index from the seed up to below the outcome's counter, named by a
  symbol of its index, with a value below its index (`DefsCreated`), and at an index no symbol
  the outcome recorded has (`CreatedApart`).
* `structured_stepKeeps_below`, `cfg_stepKeeps_below`: the same, the memo invariant included,
  as a property every step at a fresh seed keeps (`StepKeeps`), with the path's own counter as
  the bound, to add to a property for `exploreWith_covers_obls` (`StepClosedObls.and`).
* `ExploredBelow`: every ended path's store and path condition, and the path condition and
  condition of every recorded obligation and of every obligation in the tree, mention only
  symbols below a counter; definitions are not bounded. The explorer seeds each
  step with its own counter `DState.next`, and raises it past every outcome's counter
  (`recordStep`); the paths still to run have their data below it (`InvAt`). That a run's result
  is `ExploredBelow` its final counter (`exploreWith_fresh`, `exploreProcWith_fresh`) is proved
  in `PathExplorerMerging`, for every merge policy.
* `procNoSym`, `procStart_structured_below`, `procStart_cfg_below`: a procedure's contract and
  body mention no name with the prefix its run picks (the prefix avoids every name the procedure
  reads or declares), and its run's start binds each formal to the symbol whose index is its
  position, below the start counter, the number of formals.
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

/-- A symbol below `k` is not a symbol numbered `k` or more. -/
theorem SymBelow.ne_symIdent {pre : String} {k i : Nat} {x : CoreIdent} (hx : SymBelow pre k x)
    (hi : k ≤ i) (name : String) : x ≠ symIdent pre i name := by
  obtain ⟨j, hj, name', rfl⟩ := hx
  intro h
  have := symIdent_index_inj pre j i name' name h
  omega

/-- A term below the counter mentions no symbol numbered at the counter or more
    (`NoSymFrom`): a symbol's name determines its number (`symIdent_index_inj`). -/
theorem SymsBelow.noSymFrom {pre : String} {n : Nat} {e : Expression.Expr}
    (h : SymsBelow pre n e) : NoSymFrom pre n e := by
  unfold NoSymFrom SymFrom
  intro p hp ⟨k', hk', name', he⟩
  exact (h p hp).ne_symIdent hk' name' he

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
  simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at hp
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

/-- `DefsCreated pre a l b`: `l` (newest first) are definitions with strictly decreasing indices
    from below `b` down to at least `a`, each named by a symbol of its index, with a value that
    mentions only symbols below its index. -/
def DefsCreated (pre : String) (a : Nat) : List Def → Nat → Prop
  | [], b => a ≤ b
  | d :: l, b => d.idx < b ∧ (∃ ty name, d.sym = mkSym pre d.idx ty name) ∧
      SymsBelow pre d.idx d.value ∧ DefsCreated pre a l d.idx

/-- A list of created definitions ends at a counter no smaller than where it starts. -/
theorem DefsCreated.le {pre : String} {a : Nat} :
    ∀ {l : List Def} {b : Nat}, DefsCreated pre a l b → a ≤ b
  | [], _, h => h
  | _ :: _, _, h => by have := DefsCreated.le h.2.2.2; have := h.1; omega

/-- Created definitions up to `b` are created definitions up to any larger counter. -/
theorem DefsCreated.mono {pre : String} {a : Nat} :
    ∀ {l : List Def} {b b' : Nat}, DefsCreated pre a l b → b ≤ b' → DefsCreated pre a l b'
  | [], _, _, h, hb => Nat.le_trans h hb
  | _ :: _, _, _, h, hb => ⟨Nat.lt_of_lt_of_le h.1 hb, h.2⟩

/-- Created definitions compose: those from `a` up to `m`, then those from `m` up to `b`. -/
theorem DefsCreated.append {pre : String} {a m : Nat} {l₁ : List Def}
    (h₁ : DefsCreated pre a l₁ m) :
    ∀ {l₂ : List Def} {b : Nat}, DefsCreated pre m l₂ b → DefsCreated pre a (l₂ ++ l₁) b
  | [], _, h => h₁.mono h
  | _ :: _, _, h => ⟨h.1, h.2.1, h.2.2.1, DefsCreated.append h₁ h.2.2.2⟩

/-- Every created definition from `a` up to `b` has an index from `a` up to below `b`, is named
    by a symbol of its index, and has a value below its index. -/
theorem DefsCreated.mem {pre : String} {a : Nat} :
    ∀ {l : List Def} {b : Nat} {d : Def}, DefsCreated pre a l b → d ∈ l →
      a ≤ d.idx ∧ d.idx < b ∧ (∃ ty name, d.sym = mkSym pre d.idx ty name) ∧
        SymsBelow pre d.idx d.value
  | [], _, _, _, hd => by simp at hd
  | e :: l, _, d, h, hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨h.2.2.2.le, h.1, h.2.1, h.2.2.1⟩
    · obtain ⟨h1, h2, h3, h4⟩ := DefsCreated.mem h.2.2.2 hd
      exact ⟨h1, by have := h.1; omega, h3, h4⟩

/-- Created definitions have pairwise distinct indices. -/
theorem DefsCreated.idx_nodup {pre : String} {a : Nat} :
    ∀ {l : List Def} {b : Nat}, DefsCreated pre a l b → (l.map (·.idx)).Nodup
  | [], _, _ => List.nodup_nil
  | d :: l, _, h => by
    refine List.nodup_cons.2 ⟨fun hm => ?_, DefsCreated.idx_nodup h.2.2.2⟩
    obtain ⟨e, he, hei⟩ := List.mem_map.1 hm
    have hlt : e.idx < d.idx := (DefsCreated.mem h.2.2.2 he).2.1
    have heq : e.idx = d.idx := hei
    omega

/-- The symbols `new` records (choices) and the definitions `nd` have different indices. -/
def CreatedApart (pre : String) (new : List Choice) (nd : List Def) : Prop :=
  ∀ d ∈ nd, ∀ k ty name, Choice.sym (mkSym pre k ty name) ∈ new → k ≠ d.idx

/-! ## A program logic for `ForkM` -/

/-- From every path state whose counter satisfies `Pre` and that is `PathBelow` its counter (its
    path condition, its obligations' path conditions and conditions, and its definitions mention
    only symbols below it, and its memo is sound), every outcome of `x` keeps that, its
    value satisfies `Q` at the outcome's counter, and the outcome's record of choices adds to
    the start's symbols numbered from the start's counter up to below the outcome's
    (`Created`), and its definitions are new ones in front of the start's, numbered in the same
    range (`DefsCreated`), at indices no recorded symbol has (`CreatedApart`). -/
private def Fr {α : Type} (c : ExploreCfg) (Pre : Nat → Prop) (x : ForkM α)
    (Q : α → Nat → Prop) : Prop :=
  ∀ st, Pre st.next → PathBelow c.pre st.next st → ∀ o ∈ x c st,
    PathBelow c.pre o.2.next o.2 ∧ (∀ a, o.1 = .ok a → Q a o.2.next) ∧
    ∃ new nd, o.2.choices = new ++ st.choices ∧ Created c.pre st.next new o.2.next ∧
      o.2.defs = nd ++ st.defs ∧ DefsCreated c.pre st.next nd o.2.next ∧
      CreatedApart c.pre new nd

variable {c : ExploreCfg}

/-- A property of the counter is monotone. -/
private def MonoN (R : Nat → Prop) : Prop := ∀ n m, n ≤ m → R n → R m

/-- A path state with no new symbols and no new definitions meets `Fr`'s condition on what an
    outcome creates. -/
private theorem fr_none (st : PathState) :
    ∃ new nd, st.choices = new ++ st.choices ∧ Created c.pre st.next new st.next ∧
      st.defs = nd ++ st.defs ∧ DefsCreated c.pre st.next nd st.next ∧
      CreatedApart c.pre new nd :=
  ⟨[], [], rfl, Nat.le_refl _, rfl, Nat.le_refl _, fun _ h => by cases h⟩

/-- `pure a` satisfies `Q` when `Pre` implies `Q a`. -/
private theorem fr_pure {α : Type} {Pre : Nat → Prop} {Q : α → Nat → Prop} (a : α)
    (h : ∀ n, Pre n → Q a n) : Fr c Pre (pure a : ForkM α) Q := by
  intro st hp hs o ho
  simp only [pure, List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho
  exact ⟨hs, fun b hb => by cases hb; exact h _ hp, fr_none _⟩

/-- `throw r` satisfies every postcondition. -/
private theorem fr_throw {α : Type} {Pre : Nat → Prop} {Q : α → Nat → Prop} (r : StopReason) :
    Fr c Pre (throw r : ForkM α) Q := by
  intro st _ hs o ho
  simp only [throw, List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho
  exact ⟨hs, fun _ hb => by simp at hb, fr_none _⟩

/-- Sequencing: `x` establishes `Q₁`, from which each continuation establishes `Q₂`. -/
private theorem fr_bind {α β : Type} {Pre : Nat → Prop} {Q₁ : α → Nat → Prop}
    {Q₂ : β → Nat → Prop} {x : ForkM α} {f : α → ForkM β} (hx : Fr c Pre x Q₁)
    (hf : ∀ a, Fr c (Q₁ a) (f a) Q₂) : Fr c Pre (x >>= f) Q₂ := by
  intro st hp hs o ho
  have ho' : o ∈ (x c st).flatMap fun (o, st') => match o with
      | .ok a => f a c st'
      | .stop r => [(.stop r, st')] := ho
  obtain ⟨⟨o1, st1⟩, h1, ho⟩ := List.mem_flatMap.1 ho'
  obtain ⟨hs1, hq1, new1, nd1, hc1, hcr1, hd1, hdc1, hap1⟩ := hx st hp hs _ h1
  cases o1 with
  | ok a =>
    obtain ⟨hs2, hq2, new2, nd2, hc2, hcr2, hd2, hdc2, hap2⟩ := hf a st1 (hq1 a rfl) hs1 o ho
    refine ⟨hs2, hq2, new2 ++ new1, nd2 ++ nd1, by rw [hc2, hc1, List.append_assoc],
      hcr1.append hcr2, by rw [hd2, hd1, List.append_assoc], hdc1.append hdc2, ?_⟩
    intro d hd k ty name hk
    rcases List.mem_append.1 hd with hd | hd <;> rcases List.mem_append.1 hk with hk | hk
    · exact hap2 d hd k ty name hk
    · obtain ⟨k', _, _, _, hk', he⟩ := Created.mem hcr1 hk
      have e1 := (mkSym_index_ty_inj he).1
      have e2 := (DefsCreated.mem hdc2 hd).1
      dsimp only at hk'
      omega
    · obtain ⟨k', _, _, hk1, _, he⟩ := Created.mem hcr2 hk
      have e1 := (mkSym_index_ty_inj he).1
      have e2 := (DefsCreated.mem hdc1 hd).2.1
      dsimp only at hk1 e2
      omega
    · exact hap1 d hd k ty name hk
  | stop r =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    exact ⟨hs1, fun _ hb => by simp at hb, new1, nd1, hc1, hcr1, hd1, hdc1, hap1⟩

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
  obtain ⟨h1, h2, new, nd, h3, h4, h5⟩ := hx st hp.1 hs o ho
  exact ⟨h1, fun a ha => ⟨h2 a ha, hR _ _ h4.le hp.2⟩, new, nd, h3, h4, h5⟩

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
  simp only [negate, Core.false, Core.true, LExpr.boolConst, LExpr.freeVars_ite,
    LExpr.freeVars_const, List.append_nil] at hp
  exact h p hp

/-- An `if` mentions only symbols below `n` when its parts do. -/
private theorem symsBelow_ite {pre : String} {n : Nat} {m : ExpressionMetadata}
    {c t e : Expression.Expr} (hc : SymsBelow pre n c) (ht : SymsBelow pre n t)
    (he : SymsBelow pre n e) : SymsBelow pre n (LExpr.ite m c t e) := by
  intro p hp
  simp only [LExpr.freeVars, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · exact hc p hp
  · exact ht p hp
  · exact he p hp

/-- `true` mentions no symbol. -/
private theorem symsBelow_true {pre : String} {n : Nat} : SymsBelow pre n Core.true := by
  intro p hp
  simp [Core.true, LExpr.boolConst] at hp

/-- `choose` gives the symbol at the counter and moves the counter past it. -/
private theorem fr_choose {Pre : Nat → Prop} (hPre : MonoN Pre) (name : String)
    (F : Lambda.Factory CoreLParams) (σ : RStore Expression) (ty : Expression.Ty) :
    Fr c Pre (@InterpEffects.choose Expression (symLang c) ForkM (forkEffects c name) F σ ty)
      (fun a n => SymsBelow c.pre n a ∧ Pre n) := by
  intro st hp hs o ho
  have he := choose_eq c name F σ ty c st
  rw [he] at ho
  split at ho
  · rename_i mty _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    refine ⟨⟨fun p hp => (hs.pc p hp).mono (Nat.le_succ _),
      fun o ho => (hs.segment o ho).mono (Nat.le_succ _), hs.defs.mono (Nat.le_succ _), hs.memo⟩,
      fun a ha => ?_, [.sym (mkSym c.pre st.next mty name)], [], rfl,
      ⟨st.next, mty, name, Nat.lt_succ_self _, rfl, Nat.le_refl _⟩, rfl, Nat.le_succ _,
      fun _ h => by cases h⟩
    cases ha
    exact ⟨symsBelow_mkSym _ _ _ (by simp), hPre _ _ (by simp) hp⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    exact ⟨hs, fun _ hb => by simp at hb, fr_none _⟩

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
    exact ⟨hs, fun a ha => by cases ha; exact ⟨symEval_symsBelow h3 h1 h2 hv, hp⟩, fr_none _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    exact ⟨hs, fun _ hb => by simp at hb, fr_none _⟩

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
    · exact ihf (fun q hq => he q (by simp [hq])) p hp
    · exact iha (fun q hq => he q (by simp [hq])) p hp
  | ite _ _ _ ihc iht ihf =>
    intro he p hp
    simp only [LExpr.freeVars, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact ihc (fun q hq => he q (by simp [hq])) p hp
    · exact iht (fun q hq => he q (by simp [hq])) p hp
    · exact ihf (fun q hq => he q (by simp [hq])) p hp
  | eq _ _ ihx ihy =>
    intro he p hp
    simp only [LExpr.freeVars, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ihx (fun q hq => he q (by simp [hq])) p hp
    · exact ihy (fun q hq => he q (by simp [hq])) p hp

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
    exact ⟨hs, fun _ _ => hp.2, fr_none _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    refine ⟨⟨fun p hp' => ?_, hs.segment, hs.defs, hs.memo⟩, fun _ _ => hp.2, fr_none _⟩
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
  refine ⟨⟨hs.pc, fun ob hob => ?_, hs.defs, hs.memo⟩, fun _ _ => hp.2, fr_none _⟩
  rcases List.mem_cons.1 hob with rfl | hob
  · exact ⟨hs.pc, hp.1⟩
  · exact hs.segment ob hob

/-- An event's argument. -/
private def evArg {c : ExploreCfg} :
    @IEvent Expression (symLang c) → REventArg Expression (Lambda.Factory CoreLParams)
  | .assume a | .assert a | .check a | .cover a => a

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
  | check arg =>
    exact fr_bind (fr_evalCond arg harg) fun v => fr_record _ arg v
  | cover arg =>
    exact fr_bind (fr_evalCond arg harg) fun v => fr_record _ arg v

/-- `branch` on a guard below the counter keeps the path condition below it. -/
private theorem fr_branch {Pre : Nat → Prop} (F : Lambda.Factory CoreLParams)
    (σ : RStore Expression) (g : Expression.Expr) (hg : ∀ n, Pre n → SymsBelow c.pre n g) :
    Fr c Pre (@InterpEffects.branch Expression (symLang c) ForkM (forkEffects c) _ F σ g)
      (fun _ => Pre) := by
  intro st hp hs o ho
  have he : @InterpEffects.branch Expression (symLang c) ForkM (forkEffects c) _ F σ g c st = _ :=
      forkBranch_eq c F σ g c st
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
    subst ho; exact ⟨hs, fun _ _ => hp, fr_none _⟩
  · split at ho
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; exact ⟨hs, fun _ _ => hp, fr_none _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact ⟨hcons _ _ hg', fun _ _ => hp, fr_none _⟩
      · exact ⟨hcons _ _ (symsBelow_negate hg'), fun _ _ => hp, fr_none _⟩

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
  | .cmd (.event _ _ e _) => exprNoSym pre e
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
  · exact ⟨hs, fun a ha => by cases ha; exact ⟨hp.2, hp.1⟩, fr_none _⟩
  · obtain ⟨_, i, hi, -⟩ := hs.memo.find? hf
    exact ⟨hs, fun a ha => by cases ha; exact ⟨(hs.defs _ hi).1, hp.1⟩, fr_none _⟩
  · have hsym : SymsBelow c.pre (st.next + 1) (mkSym c.pre st.next ty x.name) :=
      symsBelow_mkSym _ _ _ (Nat.lt_succ_self _)
    refine ⟨⟨fun p hp' => (hs.pc p hp').mono (Nat.le_succ _),
      fun o ho' => (hs.segment o ho').mono (Nat.le_succ _), fun d hd => ?_,
      (hs.memo.mono fun d hd => List.mem_cons_of_mem _ hd).insert ⟨_, List.mem_cons_self⟩⟩,
      fun a ha => ?_, [],
      [{ sym := mkSym c.pre st.next ty x.name, value := v, idx := st.next }], rfl,
      Nat.le_succ _, rfl, ⟨Nat.lt_succ_self _, ⟨ty, x.name, rfl⟩, hp.2, Nat.le_refl _⟩,
      fun _ _ _ _ _ h => by cases h⟩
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
    | assert l e md | check l e md | assume l e md | cover l e md =>
      simp only [cmdNoSym] at hb
      dsimp only
      refine fr_bind (Q₁ := fun _ n => EnvBelow c n env)
        (fr_forM _ _ fun ev hev => fr_emit _ ev fun n hn => ?_) fun _ =>
          fr_pure _ fun n hn => ⟨hn.1, hn⟩
      simp only [Cmd.rEmittedEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
      first
        | (rcases hev with rfl | rfl <;> exact ⟨hn.1, hb, hn.2⟩)
        | (subst hev; exact ⟨hn.1, hb, hn.2⟩)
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
  fun o ho => let ⟨h1, h2, new, _, h3, h4, _⟩ := fr_stepInterp fuel k st hk hst o ho
    ⟨h1, h2, new, h3, h4⟩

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
  fun o ho => let ⟨h1, h2, new, _, h3, h4, _⟩ := fr_stepInterpCFG fuel k st hk hst o ho
    ⟨h1, h2, new, h3, h4⟩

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

/-- The definitions a structured step adds, as the explorer runs it with the counter seeded at
    `seed`: from a configuration `CfgBelow seed` and a path condition and definitions below
    `seed`, every outcome's definitions are new ones in front of the start's, with strictly
    decreasing indices from below the outcome's counter down to at least `seed`, each named by a
    symbol of its index and with a value below its index (`DefsCreated`), at indices no symbol
    the outcome recorded has (`CreatedApart`; the recorded symbols are `Created` in the same
    range). -/
theorem structured_step_seed_defs (fuel seed : Nat) (k : StmtConfig c) (st : PathState)
    (hk : CfgBelow c seed k) (hpc : ∀ p ∈ st.pc, SymsBelow c.pre seed p.2.1)
    (hdefs : DefsBelow c.pre seed st.defs) (hmemo : MemoSound st.memo st.defs) :
    ∀ o ∈ (structuredShape c).step fuel k c (stepInput (structuredShape c) k st seed),
      ∃ new nd, o.2.choices = new ++ st.choices ∧ Created c.pre seed new o.2.next ∧
        o.2.defs = nd ++ st.defs ∧ DefsCreated c.pre seed nd o.2.next ∧
        CreatedApart c.pre new nd :=
  fun o ho => (fr_stepInterp fuel k (stepInput (structuredShape c) k st seed) hk
    ⟨hpc, (fun _ h => by cases h), hdefs, hmemo⟩ o ho).2.2

/-- The definitions a CFG step adds, as the explorer runs it: as `structured_step_seed_defs`,
    for `BlockCfgBelow`. -/
theorem cfg_step_seed_defs (g : Core.DetCFG) (fuel seed : Nat) (k : BlockConfig c)
    (st : PathState) (hk : BlockCfgBelow c seed k)
    (hpc : ∀ p ∈ st.pc, SymsBelow c.pre seed p.2.1) (hdefs : DefsBelow c.pre seed st.defs)
    (hmemo : MemoSound st.memo st.defs) :
    ∀ o ∈ (cfgShape c g).step fuel k c (stepInput (cfgShape c g) k st seed),
      ∃ new nd, o.2.choices = new ++ st.choices ∧ Created c.pre seed new o.2.next ∧
        o.2.defs = nd ++ st.defs ∧ DefsCreated c.pre seed nd o.2.next ∧
        CreatedApart c.pre new nd :=
  fun o ho => (fr_stepInterpCFG fuel k (stepInput (cfgShape c g) k st seed) hk
    ⟨hpc, (fun _ h => by cases h), hdefs, hmemo⟩ o ho).2.2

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

/-- A path state with no path condition and no definitions, whose memo is sound for them, is
    `StateBelow` at every counter. -/
theorem StateBelow.start {pre : String} {n : Nat} {st : PathState} (hpc : st.pc = [])
    (hdefs : st.defs = []) (hms : MemoSound st.memo st.defs) : StateBelow pre n st :=
  ⟨(fun p hp => by rw [hpc] at hp; cases hp), (fun d hd => by rw [hdefs] at hd; cases hd), hms⟩

/-- `StateBelow` holds at every larger counter. -/
theorem StateBelow.mono {pre : String} {n m : Nat} {st : PathState} (h : StateBelow pre n st)
    (hnm : n ≤ m) : StateBelow pre m st :=
  ⟨h.1.mono hnm, h.2.1.mono hnm, h.2.2⟩

/-- An outcome's path state, its obligations dropped, brings what it has to the next step. -/
theorem PathBelow.stateBelow {pre : String} {n : Nat} {st : PathState} (h : PathBelow pre n st) :
    StateBelow pre n st :=
  ⟨h.pc, h.defs, h.memo⟩

/-- The path condition and condition of every obligation of every node of the tree mention only
    symbols below `n`. -/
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
    configuration with `P` at `seed` and a path state below `seed`, every outcome's counter is
    at least `seed`, its path state is `PathBelow` its counter, and a continuing outcome's
    configuration has `P` at it. -/
def StepFresh (sh : ProcBodyShape scfg C) (P : C → Nat → Prop) : Prop :=
  ∀ fuel seed k (st : PathState), P k seed → StateBelow scfg.pre seed st →
    ∀ o ∈ sh.step fuel k scfg (stepInput sh k st seed),
      seed ≤ o.2.next ∧ PathBelow scfg.pre o.2.next o.2 ∧ ∀ k', o.1 = .ok k' → P k' o.2.next

/-- A structured body's steps keep its configurations below the counter (`CfgBelow`). -/
theorem structuredShape_stepFresh (scfg : ExploreCfg) :
    StepFresh (structuredShape scfg) (fun k n => CfgBelow scfg n k) :=
  fun fuel seed k st hk hpc o ho =>
    let h := structured_step_seed_fresh fuel seed k st hk hpc.1 hpc.2.1 hpc.2.2 o ho
    ⟨h.1, h.2.1, h.2.2.1⟩

/-- A CFG body's steps keep its configurations below the counter (`BlockCfgBelow`). -/
theorem cfgShape_stepFresh (scfg : ExploreCfg) (g : Core.DetCFG) :
    StepFresh (cfgShape scfg g) (fun k n => BlockCfgBelow scfg n k) :=
  fun fuel seed k st hk hpc o ho =>
    let h := cfg_step_seed_fresh g fuel seed k st hk hpc.1 hpc.2.1 hpc.2.2 o ho
    ⟨h.1, h.2.1, h.2.2.1⟩

/-- The explorer's state at the counter `n`: every path still to run has `P` and a path state
    below `n`, every ended path has a store and a path condition below `n`, and the path
    condition and condition of every recorded obligation and of every obligation in the tree
    mention only symbols below `n`. -/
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

/-- Every target `placeInTree` gives is an outcome. -/
private theorem placeInTree_outs (nodes : Array Node) (e : Entry C σ) (outs : Outcomes C) :
    ∀ t ∈ (placeInTree nodes e outs).2, (t.1, t.2.1) ∈ outs := by
  have hfold : ∀ (l : List ((Out C × PathState) × Nat)) (ns : Array Node)
      (ts : List (Out C × PathState × Nat × Bool)), (∀ x ∈ l, x.1 ∈ outs) →
      (∀ t ∈ ts, (t.1, t.2.1) ∈ outs) →
      let r := l.foldl (fun (acc : Array Node × List (Out C × PathState × Nat × Bool))
        (x : (Out C × PathState) × Nat) =>
          let i := acc.1.size
          let ns := acc.1.push { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1),
                                 startPc := x.1.2.pc, startDefs := x.1.2.defs }
          (addObls ns i x.1.2.segment, acc.2 ++ [(x.1.1, x.1.2, i, x.2 == 0)])) (ns, ts)
      ∀ t ∈ r.2, (t.1, t.2.1) ∈ outs := by
    intro l
    induction l with
    | nil => intro ns ts _ h2; exact h2
    | cons x l ih =>
      intro ns ts hl h2
      simp only [List.foldl_cons]
      refine ih _ _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) fun t ht => ?_
      rcases List.mem_append.1 ht with ht | ht
      · exact h2 t ht
      · simp only [List.mem_singleton] at ht
        subst ht
        exact hl x (List.mem_cons_self ..)
  unfold placeInTree
  split
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact List.mem_singleton_self _
  · exact hfold outs.zipIdx _ [] (fun x hx => List.fst_mem_of_mem_zipIdx hx) (by simp)

/-- Putting a step's outcomes in the tree keeps `NodesBelow` when the outcomes' obligations
    are below the counter; every target is an outcome. -/
private theorem placeInTree_fresh {pre : String} {n : Nat} (nodes : Array Node) (e : Entry C σ)
    (outs : Outcomes C) (hn : NodesBelow pre n nodes)
    (ho : ∀ x ∈ outs, ∀ o ∈ x.2.segment, OblBelow pre n o) :
    NodesBelow pre n (placeInTree nodes e outs).1 ∧
      ∀ t ∈ (placeInTree nodes e outs).2, (t.1, t.2.1) ∈ outs := by
  have hfold : ∀ (l : List ((Out C × PathState) × Nat)) (ns : Array Node)
      (ts : List (Out C × PathState × Nat × Bool)), (∀ x ∈ l, x.1 ∈ outs) →
      NodesBelow pre n ns →
      let r := l.foldl (fun (acc : Array Node × List (Out C × PathState × Nat × Bool))
        (x : (Out C × PathState) × Nat) =>
          let i := acc.1.size
          let ns := acc.1.push { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1),
                                 startPc := x.1.2.pc, startDefs := x.1.2.defs }
          (addObls ns i x.1.2.segment, acc.2 ++ [(x.1.1, x.1.2, i, x.2 == 0)])) (ns, ts)
      NodesBelow pre n r.1 := by
    intro l
    induction l with
    | nil => intro ns ts _ h1; exact h1
    | cons x l ih =>
      intro ns ts hl h1
      simp only [List.foldl_cons]
      exact ih _ _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        (nodesBelow_addObls _ (nodesBelow_push h1 rfl) (ho _ (hl x (List.mem_cons_self ..))))
  refine ⟨?_, placeInTree_outs nodes e outs⟩
  unfold placeInTree
  split
  · exact nodesBelow_addObls _ hn (ho _ (List.mem_singleton_self _))
  · exact hfold outs.zipIdx _ [] (fun x hx => List.fst_mem_of_mem_zipIdx hx)
      (nodesBelow_setStatus _ _ hn)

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
    condition, and the path condition and condition of every recorded obligation and of every
    obligation in the tree, mention only symbols below `n`. Definitions are not bounded. -/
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

/-- The innermost configuration of one `CfgBelow` the counter is `CfgBelow` it. -/
private theorem CfgBelow.deepest {scfg : ExploreCfg} {n : Nat} :
    ∀ {k : StmtConfig scfg}, CfgBelow scfg n k → CfgBelow scfg n (deepest k) := by
  intro k
  induction k with
  | block _ _ _ ih => exact fun h => ih h.2
  | seq _ _ ih => exact fun h => ih h.1
  | seqs _ _ ih => exact fun h => ih h
  | _ => exact fun h => h

/-- Replacing the innermost configuration by a terminal one with an environment below the
    counter keeps `CfgBelow`. -/
private theorem CfgBelow.replaceDeepest {scfg : ExploreCfg} {n : Nat}
    {e : @IEnv Expression (symLang scfg)}
    (he : EnvBelow scfg n e) :
    ∀ {k : StmtConfig scfg}, CfgBelow scfg n k →
      CfgBelow scfg n (replaceDeepest k (@IConfig.terminal _ (symLang scfg) _ e)) := by
  intro k
  induction k with
  | block _ _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | seq _ _ ih => exact fun h => ⟨ih h.1, h.2⟩
  | seqs _ _ ih => exact fun h => ih h
  | _ => exact fun _ => he

/-- The environment of a configuration `BlockCfgBelow` the counter is `EnvBelow` it. -/
private theorem BlockCfgBelow.env {c : ExploreCfg} {n : Nat} {k : BlockConfig c}
    (h : BlockCfgBelow c n k) : EnvBelow c n (@ICFGConfig.env _ _ _ (symLang c) k) := by
  cases k with
  | atBlock => exact h.2
  | inBlock => exact h.2.2.2
  | terminal => exact h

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
    | assert l e md | check l e md | assume l e md | cover l e md => exact exprNoSym_of hr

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
          rw [← Block.getVars_eq_flatMap]; exact hx))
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
  | Free =>
    simp [h, cmdNoSym, exprNoSym, HasPassiveCmds.assume, HasBool.tt, Core.true, LExpr.boolConst]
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
      transferNoSym pre (TransferCmd.jump (P := Expression) l md) = true := fun _ _ => by
    simp [transferNoSym, TransferCmd.jump, exprNoSym, HasBool.tt, Core.true, LExpr.boolConst]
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

/-- The counter a run of `p` starts with (`procStartStore`) is the number of formals. -/
theorem procStartStore_counter (cfg : ExploreCfg) (p : Procedure) :
    (procStartStore cfg p).2 = (procFormals p).length := by
  letI := symLang cfg
  have h : ∀ (l : List (CoreIdent × LMonoTy)) (σ0 : IStore Expression) (n0 : Nat),
      (l.foldl (fun x y => (x.1.update y.1 (mkSym cfg.pre x.2 y.2 y.1.name), x.2 + 1))
        (σ0, n0)).2 = n0 + l.length := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons y ys ih =>
      intro σ0 n0
      simp only [List.foldl_cons, List.length_cons]
      rw [ih]
      omega
  have := h (procFormals p) (IStore.ofStore (fun _ => none)) 0
  unfold procStartStore
  generalize (procFormals p).foldl _ _ = r at this
  obtain ⟨σ1, n1⟩ := r
  simpa using this

/-- What the store a run of `p` starts from (`procStartStore`) binds. Each binding is either a
    formal, at index `k` of `procFormals p`, bound to the symbol `mkSym cfg.pre k` at its type
    and name, or an earlier binding of an in-out formal `g` copied to `g`'s `old` name. So a
    property `I` of bindings holds of every binding when it holds of the formals' symbols and
    passes from each in-out formal to its `old` name. -/
theorem procStartStore_inv (cfg : ExploreCfg) (p : Procedure)
    (I : CoreIdent → Expression.Expr → Prop)
    (hf : ∀ k xt, (procFormals p)[k]? = some xt → I xt.1 (mkSym cfg.pre k xt.2 xt.1.name))
    (hold : ∀ g ∈ p.header.inputs.keys, p.header.outputs.keys.contains g = true →
      ∀ v, I g v → I (CoreIdent.mkOld g.name) v)
    {x : CoreIdent} {v : Expression.Expr}
    (h : @IStore.get _ (symLang cfg) _ (procStartStore cfg p).1 x = some v) : I x v := by
  letI := symLang cfg
  unfold procStartStore at h
  have h0 : ∀ (l : List (CoreIdent × LMonoTy)) (σ0 : IStore Expression) (n0 : Nat),
      (∀ k xt, l[k]? = some xt → I xt.1 (mkSym cfg.pre (n0 + k) xt.2 xt.1.name)) →
      (∀ y w, σ0.get y = some w → I y w) →
      ∀ y w, (l.foldl (fun x y => (x.1.update y.1 (mkSym cfg.pre x.2 y.2 y.1.name), x.2 + 1))
        (σ0, n0)).1.get y = some w → I y w := by
    intro l
    induction l with
    | nil => intro _ _ _ h; exact h
    | cons xt xs ih =>
      intro σ0 n0 hl hσ
      simp only [List.foldl_cons]
      refine ih _ _ (fun k yt hk => ?_) fun y w hy => ?_
      · have := hl (k + 1) yt (by simpa using hk)
        rwa [show n0 + (k + 1) = n0 + 1 + k by omega] at this
      · rw [IStore.get_update] at hy
        unfold RStore.update at hy
        split at hy
        · subst y
          cases hy
          simpa using hl 0 xt rfl
        · exact hσ y w hy
  have h1 := h0 (procFormals p) (IStore.ofStore (fun _ => none)) 0
    (fun k xt hk => by simpa using hf k xt hk) (fun _ _ h => by simp at h)
  generalize (procFormals p).foldl _ _ = r at h1 h
  obtain ⟨σ1, n1⟩ := r
  dsimp only at h1 h
  refine foldl_inv (fun σ : IStore Expression => ∀ y w, σ.get y = some w → I y w) _ _ _ h1
    (fun σ g hg hσ => ?_) x v h
  dsimp only
  split
  · rename_i hgo
    split
    · rename_i w hw
      intro y w' hy
      rw [IStore.get_update] at hy
      unfold RStore.update at hy
      split at hy
      · subst y
        cases hy
        exact hold g hg hgo w (hσ g w hw)
      · exact hσ y w' hy
    · exact hσ
  · exact hσ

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

end

end Core.SymExec
