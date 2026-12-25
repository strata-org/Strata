/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorerMergedCoverage
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerMerging
import all Strata.Languages.Core.PathExplorerMergedCoverage
import all Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorerFresh

/-! # Tables of a run's definitions

The definitions a run creates are at fresh indices, each named by a symbol of its index and with
a value that mentions only symbols below it (`DefsCreated`). A table of them by index (`DefTable`,
well formed: `TableWF`) gives, for a model and a valuation `ρ` of the symbols, the valuation
`tableVal` that gives each definition's symbol its value's denotation, index by index, and every
other name `ρ`'s value. Under it every definition of the table below the index is true
(`tableVal_defsTrue`), whatever path holds it.

What a table keeps of a path state at a counter (`TableInv`): the symbols the path drew as
choices (`ChoiceAt`, `ChoiceSymAt`) are below the counter and at no index of the path's
definitions, and every entry of the table is at an index from the start's counter on, a
definition of the path or at an index it did not draw. It carries over to a larger counter and an
agreeing table (`TableInv.mono`); a step keeps it, and so does a merge, with the table extended
by the new definitions (`tableInv_step`, `tableInv_merge`). `PathExplorerSymTable` builds its
table of the run's symbols on these facts. -/

namespace Core.SymExec
open Imperative Lambda

@[expose] public section

/-- Definitions by index. -/
abbrev DefTable : Type := Nat → Option Def

/-- Every definition of the table is at its own index, named by a symbol of that index, with a
    value that mentions only symbols below it. -/
def TableWF (pre : String) (T : DefTable) : Prop :=
  ∀ k d, T k = some d →
    d.idx = k ∧ (∃ ty name, d.sym = mkSym pre k ty name) ∧ SymsBelow pre k d.value

/-- The valuation the table `T` gives below index `k`, for the model `M` and the valuation `ρ`:
    `ρ`, then, for each index `i < k` in turn whose definition's value denotes, the definition's
    symbol bound to that denotation under the valuation below `i`. -/
noncomputable def tableVal (M : ModeledFactory CoreLParams) (ρ : ValStore CoreLParams)
    (T : DefTable) : Nat → ValStore CoreLParams
  | 0 => ρ
  | k + 1 =>
    let σ := tableVal M ρ T k
    match T k with
    | some d =>
      match d.sym, d.value.denoteEval M σ with
      | .read _ x _, some w => fun y => if y = x then some w else σ y
      | _, _ => σ
    | none => σ

variable {M : ModeledFactory CoreLParams} {ρ : ValStore CoreLParams}

/-- From index `k` to `m`, the valuation changes only on symbols numbered from `k` to below
    `m`. -/
private theorem tableVal_stable {pre : String} {T : DefTable} (hT : TableWF pre T) {k : Nat}
    {x : CoreIdent} :
    ∀ {m : Nat}, k ≤ m → (∀ i name, k ≤ i → i < m → x ≠ symIdent pre i name) →
      tableVal M ρ T m x = tableVal M ρ T k x
  | 0, hkm, _ => by rw [Nat.le_zero.1 hkm]
  | m + 1, hkm, hx => by
    rcases Nat.lt_or_ge m k with hlt | hge
    · have : k = m + 1 := by omega
      subst this; rfl
    have ih := tableVal_stable hT hge (fun i name h1 h2 => hx i name h1 (by omega))
    rw [← ih, tableVal.eq_2]
    cases hd : T m with
    | none => rfl
    | some d =>
      obtain ⟨-, ⟨ty, name, hsym⟩, -⟩ := hT m d hd
      simp only [hsym, mkSym_eq]
      cases hw : d.value.denoteEval M (tableVal M ρ T m) with
      | none => rfl
      | some w =>
        have hne : x ≠ symIdent pre m name := hx m name hge (Nat.lt_succ_self m)
        simp [hne]

/-- An expression below `k` denotes the same under the valuations below `k` and below any
    `m ≥ k`. -/
private theorem tableVal_below {pre : String} {T : DefTable} (hT : TableWF pre T) {k m : Nat}
    (hkm : k ≤ m) {e : Expression.Expr} (he : SymsBelow pre k e) :
    e.denoteEval M (tableVal M ρ T m) = e.denoteEval M (tableVal M ρ T k) :=
  LExpr.denoteEval_congr e fun x ty hx =>
    tableVal_stable hT hkm fun _ name hi _ => SymBelow.ne_symIdent (he (x, ty) hx) hi name

/-- Every definition of the table at an index below `n` whose value denotes under the valuation
    below its index is true under the valuation below `n`. -/
theorem tableVal_defsTrue {pre : String} {T : DefTable} (hT : TableWF pre T) {n k : Nat}
    {d : Def} (hd : T k = some d) (hk : k < n) {w : SemValue}
    (hw : d.value.denoteEval M (tableVal M ρ T k) = some w) :
    DefsTrue M (tableVal M ρ T n) [d] := by
  obtain ⟨-, ⟨ty, name, hsym⟩, hv⟩ := hT k d hd
  intro d' hd'
  rw [List.mem_singleton] at hd'
  subst hd'
  refine ⟨w, (tableVal_below hT (Nat.le_of_lt hk) hv).trans hw, ?_⟩
  have hk1 : tableVal M ρ T (k + 1) (symIdent pre k name) = some w := by
    simp only [tableVal, hd, hsym, mkSym_eq, hw, ↓reduceIte]
  have hn : tableVal M ρ T n (symIdent pre k name) = some w := by
    rw [tableVal_stable hT hk fun i name' hi _ h => by
      have := symIdent_index_inj pre k i name name' h; omega]
    exact hk1
  rw [hsym, mkSym_eq]
  exact LExpr.denoteEval_fvar hn (LExpr.denoteEval_tc hw)

/-! ## Growing a table -/

/-- The table `T` below `n`, with the definitions `nd` from `n` on. -/
private def extendTable (T : DefTable) (n : Nat) (nd : List Def) : DefTable :=
  fun i => if i < n then T i else nd.find? (fun d => d.idx == i)

/-- The extended table agrees with `T` below `n`. -/
private theorem extendTable_below {T : DefTable} {n : Nat} {nd : List Def} {i : Nat} (hi : i < n) :
    extendTable T n nd i = T i := by
  simp [extendTable, hi]

/-- Created definitions have pairwise different indices: the first with a given index is the
    one. -/
private theorem find?_idx_of_created {pre : String} {a : Nat} :
    ∀ {l : List Def} {b : Nat}, DefsCreated pre a l b → ∀ d ∈ l,
      l.find? (fun e => e.idx == d.idx) = some d
  | [], _, _, _, hd => by cases hd
  | e :: l, _, h, d, hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · simp
    · have hlt : d.idx < e.idx := (DefsCreated.mem h.2.2.2 hd).2.1
      have hne : (e.idx == d.idx) = false := by simp; omega
      simp only [List.find?_cons, hne]
      exact find?_idx_of_created h.2.2.2 d hd

/-- Every created definition is the extended table's at its index. -/
private theorem extendTable_mem {pre : String} {T : DefTable} {n N : Nat} {nd : List Def}
    (hc : DefsCreated pre n nd N) {d : Def} (hd : d ∈ nd) :
    extendTable T n nd d.idx = some d := by
  have hn : ¬ d.idx < n := Nat.not_lt.2 (DefsCreated.mem hc hd).1
  simp only [extendTable, hn, ↓reduceIte]
  exact find?_idx_of_created hc d hd

/-- An entry of the extended table is `T`'s below `n`, or a created definition at its own
    index. -/
private theorem extendTable_some {T : DefTable} {n : Nat} {nd : List Def} {i : Nat} {d : Def}
    (h : extendTable T n nd i = some d) :
    (i < n ∧ T i = some d) ∨ (n ≤ i ∧ d ∈ nd ∧ d.idx = i) := by
  unfold extendTable at h
  split at h
  · exact .inl ⟨‹_›, h⟩
  · have hm := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    simp only [beq_iff_eq] at hp
    exact .inr ⟨by omega, hm, hp⟩

/-- Extending a well-formed table by created definitions keeps it well formed. -/
private theorem extendTable_wf {pre : String} {T : DefTable} (hT : TableWF pre T) {n N : Nat}
    {nd : List Def} (hc : DefsCreated pre n nd N) : TableWF pre (extendTable T n nd) := by
  intro k d hk
  rcases extendTable_some hk with ⟨_, hk⟩ | ⟨_, hd, rfl⟩
  · exact hT k d hk
  · obtain ⟨_, _, h3, h4⟩ := DefsCreated.mem hc hd
    exact ⟨rfl, h3, h4⟩

/-! ## Merges -/

section Run

variable {scfg : ExploreCfg} {C σ : Type}

/-- The merged path's record of choices merges the branches'. -/
private theorem mergeBranches_choices {sh : ProcBodyShape scfg C} {j : Join} {n : Nat}
    {a b m : Entry C σ} {d u n' : Nat} (h : mergeBranches sh j n a b = some (m, d, u, n')) :
    m.st.choices = mergeChoices j a.st.choices b.st.choices := by
  obtain ⟨_, _, em, st, ds, -, -, hm, -, -, hst, -, -⟩ := mergeBranches_eq h
  obtain ⟨-, -, -, hstd, -⟩ := mergeEnvs_some hm
  obtain ⟨new, hr, -⟩ := nameJoinValues_spec n a.st.types b.st.types ds em st
  rw [hst, hr, hstd]

end Run

/-! ## The symbols a path drew -/

/-- The choice `c` records the symbol `x` of index `k`, itself or inside a merge of choices. -/
inductive ChoiceSyms (pre : String) (k : Nat) : Expression.Expr → Choice → Prop
  | sym {ty : LMonoTy} {name : String} :
      ChoiceSyms pre k (mkSym pre k ty name) (.sym (mkSym pre k ty name))
  | thenC {g : Expression.Expr} {ta tb : List Choice} {c : Choice} {x : Expression.Expr} :
      c ∈ ta → ChoiceSyms pre k x c → ChoiceSyms pre k x (.merge g ta tb)
  | elseC {g : Expression.Expr} {ta tb : List Choice} {c : Choice} {x : Expression.Expr} :
      c ∈ tb → ChoiceSyms pre k x c → ChoiceSyms pre k x (.merge g ta tb)

/-- A record of choices records the symbol `x` of index `k` (`ChoiceSyms`). -/
def ChoiceSymAt (pre : String) (k : Nat) (x : Expression.Expr) (l : List Choice) : Prop :=
  ∃ c ∈ l, ChoiceSyms pre k x c

/-- A record of choices records a symbol of index `k` (`ChoiceSyms`). -/
def ChoiceAt (pre : String) (k : Nat) (l : List Choice) : Prop :=
  ∃ c ∈ l, ∃ x, ChoiceSyms pre k x c

/-- A record that records a symbol of index `k` records the index (`ChoiceAt`). -/
theorem ChoiceSymAt.at {pre : String} {k : Nat} {x : Expression.Expr} {l : List Choice}
    (h : ChoiceSymAt pre k x l) : ChoiceAt pre k l :=
  let ⟨c, hc, hn⟩ := h
  ⟨c, hc, x, hn⟩

/-- Every choice of a record of created symbols is a symbol. -/
private theorem created_sym {pre : String} {a : Nat} :
    ∀ {l : List Choice} {b : Nat}, Created pre a l b → ∀ c ∈ l, ∃ x, c = .sym x
  | [], _, _, _, hc => by cases hc
  | .sym x :: _, _, h, c, hc => by
    obtain ⟨_, _, _, _, _, h⟩ := h
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨x, rfl⟩
    · exact created_sym h c hc
  | .merge _ _ _ :: _, _, h, _, _ => h.elim

/-- A record of symbols created from index `a` up to `b` records the symbol `x` at index `k`
    only as its own choice `Choice.sym x`, with `x` a symbol of index `k` and `a ≤ k < b`. -/
private theorem choiceSymAt_created {pre : String} {a b k : Nat} {l : List Choice}
    {x : Expression.Expr} (h : Created pre a l b) (hk : ChoiceSymAt pre k x l) :
    Choice.sym x ∈ l ∧ (∃ ty name, x = mkSym pre k ty name) ∧ a ≤ k ∧ k < b := by
  obtain ⟨c, hc, hn⟩ := hk
  obtain ⟨y, rfl⟩ := created_sym h c hc
  cases hn with
  | @sym ty name =>
    obtain ⟨k', ty', name', h1, h2, h3⟩ := Created.mem h hc
    have := (mkSym_index_ty_inj h3).1
    subst this
    exact ⟨hc, ⟨ty, name, rfl⟩, h1, h2⟩

/-- A symbol that a record put in front of another records is recorded by one of the two. -/
private theorem choiceSymAt_append {pre : String} {k : Nat} {x : Expression.Expr}
    {l₁ l₂ : List Choice} (h : ChoiceSymAt pre k x (l₁ ++ l₂)) :
    ChoiceSymAt pre k x l₁ ∨ ChoiceSymAt pre k x l₂ := by
  obtain ⟨c, hc, hn⟩ := h
  rcases List.mem_append.1 hc with hc | hc
  · exact .inl ⟨c, hc, hn⟩
  · exact .inr ⟨c, hc, hn⟩

/-- A symbol that the merged record of choices records is recorded by one of the branches'
    records. -/
private theorem choiceSymAt_mergeChoices {pre : String} {k : Nat} {x : Expression.Expr}
    {j : Join} {ma mb : List Choice} (h : ChoiceSymAt pre k x (mergeChoices j ma mb)) :
    ChoiceSymAt pre k x ma ∨ ChoiceSymAt pre k x mb := by
  have hta : ∀ c ∈ (ma.take (ma.length - j.baseChoices)).reverse, c ∈ ma :=
    fun c hc => List.mem_of_mem_take (List.mem_reverse.1 hc)
  have htb : ∀ c ∈ (mb.take (mb.length - j.baseChoices)).reverse, c ∈ mb :=
    fun c hc => List.mem_of_mem_take (List.mem_reverse.1 hc)
  have hbase : ∀ c ∈ ma.drop (ma.length - j.baseChoices), c ∈ ma :=
    fun c hc => List.mem_of_mem_drop hc
  obtain ⟨c, hc, hn⟩ := h
  unfold mergeChoices at hc
  dsimp only at hc
  split at hc
  · exact .inl ⟨c, hbase c hc, hn⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · cases hn with
      | thenC hc' hn' => exact .inl ⟨_, hta _ hc', hn'⟩
      | elseC hc' hn' => exact .inr ⟨_, htb _ hc', hn'⟩
    · exact .inl ⟨c, hbase c hc, hn⟩

/-! ## Path states in a table -/

section Props

/-- What the table keeps of a path state at the counter `n`: the start's counter `n0` is at most
    `n`, every choice the path state records is of an index below `n`, no definition of the path
    state has the index of a recorded choice, and every entry of the table below `n` is at an index
    from `n0` on and is a definition of the path state or at an index no choice records. -/
def TableInv (pre : String) (n0 n : Nat) (T : DefTable) (st : PathState) : Prop :=
  n0 ≤ n ∧ (∀ k, ChoiceAt pre k st.choices → k < n) ∧
    (∀ d ∈ st.defs, ¬ ChoiceAt pre d.idx st.choices) ∧
    ∀ i < n, ∀ e, T i = some e → n0 ≤ i ∧ (e ∈ st.defs ∨ ¬ ChoiceAt pre i st.choices)

/-- `TableInv` carries over to a larger counter and a table that agrees below the smaller one. -/
theorem TableInv.mono {pre : String} {n0 n n' : Nat} {T T' : DefTable} {st : PathState}
    (hnn : n ≤ n') (hE : ∀ i < n, T' i = T i) (h : TableInv pre n0 n T st) :
    TableInv pre n0 n' T' st := by
  refine ⟨Nat.le_trans h.1 hnn, fun k hk => Nat.lt_of_lt_of_le (h.2.1 k hk) hnn, h.2.2.1,
    fun i _ e he => ?_⟩
  rcases Nat.lt_or_ge i n with hi | hi
  · rw [hE i hi] at he
    exact h.2.2.2 i hi e he
  · exact ⟨Nat.le_trans h.1 hi, .inr fun hk => by have := h.2.1 i hk; omega⟩

/-- What a merge keeps of the table facts, for a table `T` that holds both branches'
    definitions below `n` with `TableInv`: the merged path state, whose definitions are new ones
    `nd` created from `n` up to below `n'` in front of `mergeDefs` and whose choices are
    `mergeChoices`, has its definitions in the table extended by `nd` below `n'`, and `TableInv`
    there. -/
private theorem tableInv_merge {pre : String} {n0 n n' : Nat} {T : DefTable} (hT : TableWF pre T)
    {j : Join} {sa sb sm : PathState} {nd : List Def}
    (hda : ∀ d ∈ sa.defs, d.idx < n ∧ T d.idx = some d) (hia : TableInv pre n0 n T sa)
    (hdb : ∀ d ∈ sb.defs, d.idx < n ∧ T d.idx = some d) (hib : TableInv pre n0 n T sb)
    (hnd : sm.defs = nd ++ mergeDefs j sa.defs sb.defs) (hc : DefsCreated pre n nd n')
    (hch : sm.choices = mergeChoices j sa.choices sb.choices) :
    (∀ e ∈ sm.defs, e.idx < n' ∧ extendTable T n nd e.idx = some e) ∧
      TableInv pre n0 n' (extendTable T n nd) sm := by
  have hnn : n ≤ n' := hc.le
  have hold : ∀ e ∈ mergeDefs j sa.defs sb.defs, e.idx < n ∧ T e.idx = some e := by
    intro e he
    rcases mem_mergeDefs he with he | he
    · exact hda e he
    · exact hdb e he
  have hmc : ∀ k, ChoiceAt pre k sm.choices → ChoiceAt pre k sa.choices ∨
      ChoiceAt pre k sb.choices := by
    intro k hk
    rw [hch] at hk
    obtain ⟨c, hc, x, hn⟩ := hk
    exact (choiceSymAt_mergeChoices (x := x) ⟨c, hc, hn⟩).imp ChoiceSymAt.at ChoiceSymAt.at
  have hap : ∀ e ∈ sm.defs, ¬ ChoiceAt pre e.idx sm.choices := by
    intro e he hk
    rw [hnd] at he
    rcases List.mem_append.1 he with he | he
    · have hle := (DefsCreated.mem hc he).1
      rcases hmc _ hk with hk | hk
      · have := hia.2.1 _ hk; omega
      · have := hib.2.1 _ hk; omega
    -- A branch's definition is an entry of the table, at an index no choice of the other
    -- branch records.
    have hoth : ∀ {x y : PathState}, (∀ d ∈ x.defs, d.idx < n ∧ T d.idx = some d) →
        (∀ d ∈ x.defs, ¬ ChoiceAt pre d.idx x.choices) →
        TableInv pre n0 n T y → e ∈ x.defs → ¬ ChoiceAt pre e.idx y.choices := by
      intro x y hx hxa hy hex hky
      obtain ⟨hl, hT'⟩ := hx e hex
      rcases (hy.2.2.2 _ hl e hT').2 with hey | hey
      · exact hy.2.2.1 e hey hky
      · exact hey hky
    rcases mem_mergeDefs he with he | he <;> rcases hmc _ hk with hk | hk
    · exact hia.2.2.1 e he hk
    · exact hoth hda hia.2.2.1 hib he hk
    · exact hoth hdb hib.2.2.1 hia he hk
    · exact hib.2.2.1 e he hk
  refine ⟨fun e he => ?_, Nat.le_trans hia.1 hnn, fun k hk => ?_, hap, fun i _ e he => ?_⟩
  · rw [hnd] at he
    rcases List.mem_append.1 he with he | he
    · exact ⟨(DefsCreated.mem hc he).2.1, extendTable_mem hc he⟩
    · obtain ⟨hl, hT'⟩ := hold e he
      exact ⟨Nat.lt_of_lt_of_le hl hnn, (extendTable_below hl).trans hT'⟩
  · rcases hmc _ hk with hk | hk
    · exact Nat.lt_of_lt_of_le (hia.2.1 k hk) hnn
    · exact Nat.lt_of_lt_of_le (hib.2.1 k hk) hnn
  rcases extendTable_some he with ⟨hi, hT'⟩ | ⟨hi, he, -⟩
  · obtain ⟨h0, ha⟩ := hia.2.2.2 i hi e hT'
    refine ⟨h0, ?_⟩
    rcases ha with ha | ha
    · exact .inl (hnd ▸ List.mem_append_right _ (mem_mergeDefs_left ha))
    · refine .inr fun hk => ?_
      rcases hmc _ hk with hk | hk
      · exact ha hk
      · obtain ⟨hidx, -, -⟩ := hT i e hT'
        rcases (hib.2.2.2 i hi e hT').2 with hb | hb
        · exact hib.2.2.1 e hb (by rw [hidx]; exact hk)
        · exact hb hk
  · exact ⟨Nat.le_trans hia.1 hi, .inl (hnd ▸ List.mem_append_left _ he)⟩

/-- What a step keeps of the table facts, for a table `T` that holds the start's definitions
    below `n` with `TableInv`: an outcome whose definitions are `nd0`, created from `n` up to
    below `N0 ≤` its counter, in front of the start's, and whose choices and definitions are new
    ones created in front from `n` (`Created`, `DefsCreated`, `CreatedApart`), has its
    definitions in the table extended by `nd0` below its counter, and `TableInv` there. -/
private theorem tableInv_step {pre : String} {n0 n N0 : Nat} {T : DefTable} {st st' : PathState}
    {nd0 nd : List Def} {new : List Choice}
    (hd : ∀ d ∈ st.defs, d.idx < n ∧ T d.idx = some d) (hi : TableInv pre n0 n T st)
    (hc0 : DefsCreated pre n nd0 N0) (hxd0 : st'.defs = nd0 ++ st.defs) (hN : N0 ≤ st'.next)
    (hch : st'.choices = new ++ st.choices) (hcr : Created pre n new st'.next)
    (hxd : st'.defs = nd ++ st.defs) (hcx : DefsCreated pre n nd st'.next)
    (hapx : CreatedApart pre new nd) :
    (∀ e ∈ st'.defs, e.idx < st'.next ∧ extendTable T n nd0 e.idx = some e) ∧
      TableInv pre n0 st'.next (extendTable T n nd0) st' := by
  have hnx : n ≤ st'.next := Nat.le_trans hc0.le hN
  have hold : ∀ k, ChoiceAt pre k st'.choices →
      (n ≤ k ∧ k < st'.next ∧ ∃ ty name, Choice.sym (mkSym pre k ty name) ∈ new) ∨
        ChoiceAt pre k st.choices := by
    intro k hk
    rw [hch] at hk
    obtain ⟨c, hc, x, hn⟩ := hk
    rcases choiceSymAt_append (x := x) ⟨c, hc, hn⟩ with hk | hk
    · obtain ⟨hm, ⟨ty, name, rfl⟩, hnk, hkx⟩ := choiceSymAt_created hcr hk
      exact .inl ⟨hnk, hkx, ty, name, hm⟩
    · exact .inr hk.at
  refine ⟨fun e he => ?_, Nat.le_trans hi.1 hnx, fun k hk => ?_, fun e he hk => ?_,
    fun i _ e he => ?_⟩
  · rw [hxd0] at he
    rcases List.mem_append.1 he with he | he
    · exact ⟨Nat.lt_of_lt_of_le (DefsCreated.mem hc0 he).2.1 hN, extendTable_mem hc0 he⟩
    · obtain ⟨hl, hT⟩ := hd e he
      exact ⟨Nat.lt_of_lt_of_le hl hnx, (extendTable_below hl).trans hT⟩
  · rcases hold k hk with ⟨-, hk, -⟩ | hk
    · exact hk
    · exact Nat.lt_of_lt_of_le (hi.2.1 k hk) hnx
  · rw [hxd] at he
    rcases List.mem_append.1 he with he | he
    · rcases hold _ hk with ⟨-, -, ty, name, hm⟩ | hk
      · exact hapx e he e.idx ty name hm rfl
      · have hlt := hi.2.1 _ hk
        have hge := (DefsCreated.mem hcx he).1
        omega
    · rcases hold _ hk with ⟨hle, -⟩ | hk
      · have hlt := (hd e he).1
        omega
      · exact hi.2.2.1 e he hk
  · rcases extendTable_some he with ⟨hi', hT⟩ | ⟨hi', he, -⟩
    · obtain ⟨h0, hs⟩ := hi.2.2.2 i hi' e hT
      refine ⟨h0, ?_⟩
      rcases hs with hs | hs
      · exact .inl (hxd ▸ List.mem_append_right _ hs)
      · refine .inr fun hk => ?_
        rcases hold i hk with ⟨hle, -⟩ | hk
        · omega
        · exact hs hk
    · exact ⟨Nat.le_trans hi.1 hi', .inl (hxd0 ▸ List.mem_append_left _ he)⟩

end Props

end

end Core.SymExec
