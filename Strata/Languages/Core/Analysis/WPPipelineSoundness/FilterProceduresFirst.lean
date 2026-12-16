/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.FilterProcedures
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.CallsIn
public import Strata.Util.Relations
import Strata.Util.RelationsProps
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.CallGraph
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.Statement
import all Strata.Languages.Core.Procedure
import all Strata.Languages.Core.Identifiers
import all Strata.Util.ListUtils
import Strata.Languages.Core.Analysis.WPPipelineSoundness.QSortBinSearch

/-! # Soundness of the first `--procedures` filter

The first filter runs before call elimination, so the bodies it keeps may call procedures. A
run of a kept body in the input is a run in the output when every call it reaches names a
procedure the output keeps, or no procedure of the input (`FilterCalleesClosed`). When the state
caches no call graph, the filter computes the program's
(`Program.toProcedureCG`, matching procedures by `CoreIdent.toPretty` of their names, which is
their name), and the callee closure of its targets holds every callee of each member
(`getCalleesClosure_closed`): every procedure the filter keeps because it is needed calls only
needed procedures. A procedure it keeps because a needed procedure lists it as its generated
well-formedness procedure must call nothing (`MarkedProcsCallFree`). The other direction needs
no premise: among procedures with distinct names, a procedure the output finds is the input's,
so every run of the output is a run of the input.

The graph the filter reads is the cached one when the state has one; the typed invariant asks
its callee closures to be the program's (`CallGraphCached`), so the closure argument holds for it
too (`filterCG_closure`).

## Key definitions

- `FilterCalleesClosed`: every call of a procedure the output keeps names a procedure the output
  keeps, or no procedure of the input.
- `MarkedProcsCallFree`: a procedure marked as a generated well-formedness procedure calls
  nothing.

## Key theorems

- `getCalleesClosure_closed`, `buildCallGraph_getCallees`, `filterCalleesClosed_of_cached`.
- `filterProceduresFirst_routes`, `filterProceduresFirst_forward`: the first and last parts of
  `FilterProceduresFirstSound`; `filterKeepsListed_holds` is the second.
-/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Imperative

/-- Whether a call of `c` stays inside the output `p'` of a filter of `p`: `p` has no procedure
    `c`, or `p'` has one. -/
@[expose] def closedName (p p' : Program) (c : String) : Bool :=
  (p.findProcByString? c).isNone || (p'.findProcByString? c).isSome

/-- **The output of a filter is closed under calls**: every call of every procedure of `p'`
    names a procedure of `p'` or no procedure of `p`. -/
@[expose] def FilterCalleesClosed (p p' : Program) : Prop :=
  ∀ q md, Decl.proc q md ∈ p'.decls → Body.callsIn (closedName p p') q.body = Bool.true

/-- The calls of a statement list wrapped in a block are its calls. -/
private theorem Statements.callsIn_block {g : String → Bool} {ss : Statements} {l : String}
    {md : Imperative.MetaData Expression} :
    Statements.callsIn g [.block l ss md] = Statements.callsIn g ss := by
  simp [Statements.callsIn, Block.allSubstmts, Stmt.allSubstmts, Statement.callIn]

/-- **A procedure's contract carries back through a filter whose output is closed under calls**,
    among procedures with distinct names, when the filter keeps every procedure named `n`. -/
private theorem contractTripleOver_filter_closed {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K)
    {base : Lambda.Factory CoreLParams} {p : Program} {params : Core.Logic.InitEnvWFParams}
    {n : String} (hnd : p.ProcNamesUnique)
    (hn : ∀ d ∈ p.decls, IsProcNamed n d → K d = Bool.true)
    (hcl : FilterCalleesClosed p { p with decls := p.decls.filter K })
    (h : contractTripleOverStd base { p with decls := p.decls.filter K } params n) :
    contractTripleOverStd base p params n := by
  obtain ⟨q, hq', hT⟩ := h
  obtain ⟨md, hmem, -⟩ := findProcByString?_decl hq'
  have hq := (findProcByString?_filter hK hn).symm.trans hq'
  have hagree : ∀ c qc, closedName p { p with decls := p.decls.filter K } c = Bool.true →
      p.findProcByString? c = some qc →
      ({ p with decls := p.decls.filter K } : Program).findProcByString? c = some qc := by
    intro c qc hc hqc
    simp only [closedName, hqc, Option.isNone_some, Bool.false_or] at hc
    obtain ⟨qc', hqc'⟩ := Option.isSome_iff_exists.1 hc
    cases (filter_lookup_sub hK hnd c qc' hqc').symm.trans hqc
    exact hqc'
  have hclosed : ∀ c qc, closedName p { p with decls := p.decls.filter K } c = Bool.true →
      p.findProcByString? c = some qc →
      Body.callsIn (closedName p { p with decls := p.decls.filter K }) qc.body = Bool.true :=
    fun c qc hc hqc => by
      obtain ⟨mdc, hmc, -⟩ := findProcByString?_decl (hagree c qc hc hqc)
      exact hcl qc mdc hmc
  refine ⟨q, hq, fun tys qi hi => ?_⟩
  obtain ⟨hty, hb⟩ := hT tys qi hi
  refine ⟨hty, ?_⟩
  have hqi := (Procedure.callsIn_instantiateTypes hi).trans (hcl q md hmem)
  rw [declsBeforeProcedure_filter hn, foldl_addToRuntimeFactory_filter hK] at hb
  revert hb hqi
  cases qi.body with
  | structured bss opq =>
    intro hb hqi ρ₀ hpre hinit
    have hss : Statements.callsIn _ [.block "" bss #[]] = Bool.true :=
      Statements.callsIn_block.trans hqi
    obtain ⟨h1, h2⟩ := hb ρ₀ ⟨hpre.1, (axiomsBefore_filter hK hn ρ₀).2 hpre.2.1, hpre.2.2⟩ hinit
    have hlift := fun {t c'} => coreBlock_traceStar_of_callsIn (ρ := ρ₀) (t := t) (c' := c')
      hagree hclosed hss
    exact ⟨fun cfg tr hr => h1 cfg tr (hlift hr), fun ρ' tr ht hr =>
      h2 ρ' tr (ht.imp hlift (Exists.imp fun _ => hlift)) hr⟩
  | cfg g opq =>
    intro hb hqi ρE ρ₀ hpre hinit
    obtain ⟨h1, h2⟩ := hb ρE ρ₀ ⟨⟨hpre.1.1, (axiomsBefore_filter hK hn ρ₀).2 hpre.1.2.1,
      hpre.1.2.2⟩, hpre.2⟩ hinit
    have hlift := fun {t c'} => coreCFG_traceStar_of_callsIn (ρ := ρ₀) (t := t) (c' := c')
      hagree hclosed hqi
    exact ⟨fun cfg tr hr => h1 cfg tr (hlift hr), fun ρ' tr ht hr =>
      h2 ρ' tr (ht.imp hlift (Exists.imp fun _ => hlift)) hr⟩
  | abstract => exact fun _ _ => trivial

/-- **A procedure filter carries specifications back along its route when its output is closed
    under calls**, among procedures with distinct names. -/
theorem filter_routes_closed {ps : List String} {k : Bool}
    {pre : Transform.CoreTransformState → Program → Prop}
    (hpre : ∀ s p, pre s p → p.ProcNamesUnique)
    (hcl : ∀ s p s' p', pre s p → (filterProceduresPipelinePhase ps k).Runs s p s' p' →
      FilterCalleesClosed p p') :
    PhaseRoutesSpecsFrom pre filterRoute filterKeep (filterProceduresPipelinePhase ps k) := by
  intro s p s' p' hp hrun n targets hr keep' ht
  have hc := hcl s p s' p' hp hrun
  have hnd := hpre s p hp
  obtain ⟨hF, -, rfl⟩ := filter_runs hrun
  cases n with
  | proc n =>
    simp only [filterRoute] at hr
    split at hr
    · cases hr
      rename_i hs
      obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.1 hs
      intro q hq params
      have hT := ht (.proc n) List.mem_cons_self q' hq' params
      rw [hF] at hT
      exact contractTripleOver_filter_closed (filterKeepDecl_drops _ _ _ _) hnd
        (filter_keeps_named hnd hq') hc hT
    · cases hr
  | decls =>
    cases hr
    exact entrySpecHolds_decls_filter (keepName := filterKeepLemma (filterCG s p) p ps k)
      (filterKeepDecl_drops _ _ _ _) (fun _ _ => rfl)
      (fun a ha => ⟨ha.2 _ List.mem_cons_self, ha.1⟩) (hF ▸ ht .decls List.mem_cons_self)

/-! ## The procedure call graph -/

/-- A fold that inserts one entry per element finds, at a key, the value of an element with that
    key or the accumulator's. -/
private theorem foldl_insert_getElem? {β γ : Type}
    {F : Std.HashMap String β → γ → Std.HashMap String β} {key : γ → String} {val : γ → β}
    (hF : ∀ acc a, F acc a = acc.insert (key a) (val a)) :
    ∀ (l : List γ) (acc : Std.HashMap String β) (x : String) (m : β),
      (l.foldl F acc)[x]? = some m → (∃ a ∈ l, key a = x ∧ val a = m) ∨ acc[x]? = some m
  | [], _, _, _, h => .inr h
  | a :: l, acc, x, m, h => by
    rcases foldl_insert_getElem? hF l (F acc a) x m h with ⟨b, hb, h1⟩ | h'
    · exact .inl ⟨b, List.mem_cons_of_mem _ hb, h1⟩
    · rw [hF, Std.HashMap.getElem?_insert] at h'
      split at h'
      · rename_i hk
        exact .inl ⟨a, List.mem_cons_self, beq_iff_eq.1 hk, Option.some.inj h'⟩
      · exact .inr h'

/-- A fold that inserts one entry per element has the keys of the elements and the
    accumulator's. -/
private theorem foldl_insert_contains {β γ : Type}
    {F : Std.HashMap String β → γ → Std.HashMap String β} {key : γ → String} {val : γ → β}
    (hF : ∀ acc a, F acc a = acc.insert (key a) (val a)) :
    ∀ (l : List γ) (acc : Std.HashMap String β) (x : String),
      ((∃ a ∈ l, key a = x) ∨ acc.contains x = Bool.true) → (l.foldl F acc).contains x = Bool.true
  | [], _, _, h => h.resolve_left (by simp)
  | a :: l, acc, x, h => by
    refine foldl_insert_contains hF l (F acc a) x ?_
    rw [hF, Std.HashMap.contains_insert]
    rcases h with ⟨b, hb, rfl⟩ | h
    · rcases List.mem_cons.1 hb with rfl | hb
      · simp
      · exact .inl ⟨b, hb, rfl⟩
    · simp [h]

/-- A fold that inserts one entry per element keeps the accumulator at a key no element has. -/
private theorem foldl_insert_getElem?_of_not {β γ : Type}
    {F : Std.HashMap String β → γ → Std.HashMap String β} {key : γ → String} {val : γ → β}
    (hF : ∀ acc a, F acc a = acc.insert (key a) (val a)) :
    ∀ (l : List γ) (acc : Std.HashMap String β) (x : String), x ∉ l.map key →
      (l.foldl F acc)[x]? = acc[x]?
  | [], _, _, _ => rfl
  | a :: l, acc, x, h => by
    rw [List.foldl_cons, foldl_insert_getElem?_of_not hF l _ x (fun h' => h (by simp [h'])), hF,
      Std.HashMap.getElem?_insert]
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [Ne.symm h.1]

/-- A fold that inserts one entry per element, over elements with distinct keys, finds at the key
    of an element its value. -/
private theorem foldl_insert_getElem?_of_mem {β γ : Type}
    {F : Std.HashMap String β → γ → Std.HashMap String β} {key : γ → String} {val : γ → β}
    (hF : ∀ acc a, F acc a = acc.insert (key a) (val a)) :
    ∀ (l : List γ) (acc : Std.HashMap String β) (a : γ), (l.map key).Nodup → a ∈ l →
      (l.foldl F acc)[key a]? = some (val a)
  | b :: l, acc, a, hnd, ha => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [List.foldl_cons, foldl_insert_getElem?_of_not hF l _ _ hnd.1, hF]
      simp
    · exact foldl_insert_getElem?_of_mem hF l _ a hnd.2 ha

/-- The keys of the map of the occurrences of `l` are the members of `l`. -/
private theorem mem_keys_occurrences {l : List String} {w : String} :
    w ∈ (Std.HashMap.ofList l.occurrences).keys ↔ w ∈ l := by
  simp [Std.HashMap.mem_keys, Std.HashMap.mem_ofList, List.occurrences, mem_uniq_iff]

/-- Every callee in a built call graph is a node of it. -/
private theorem buildCallGraph_callee_node (items : List (String × List String)) (v w : String)
    (h : w ∈ (buildCallGraph items).getCallees v) :
    (buildCallGraph items).callees.contains w = Bool.true := by
  obtain ⟨m, hm, hw⟩ : ∃ m, (buildCallGraph items).callees[v]? = some m ∧ w ∈ m.keys := by
    unfold CallGraph.getCallees at h
    split at h
    · exact ⟨_, Std.HashMap.getElem?_eq_some_getElem _, h⟩
    · simp at h
  unfold buildCallGraph at hm ⊢
  dsimp only at hm ⊢
  rcases foldl_insert_getElem? (fun _ _ => rfl) _ _ _ _ hm with ⟨⟨n, cs⟩, ha, -, hv⟩ | hE
  · refine foldl_insert_contains (fun _ _ => rfl) _ _ _ (.inr ?_)
    refine foldl_insert_contains (key := id) (fun _ _ => rfl) _ _ _ (.inl ⟨w, ?_, rfl⟩)
    rw [← hv, mem_keys_occurrences] at hw
    exact List.mem_flatMap.2 ⟨(n, cs), ha, List.mem_cons_of_mem _ hw⟩
  · rcases foldl_insert_getElem? (key := id) (fun _ _ => rfl) _ _ _ _ hE with
      ⟨_, -, -, hv⟩ | he
    · rw [← hv] at hw
      simp at hw
    · simp at he

/-- In a call graph built from items with distinct names, the callees of an item's name are its
    calls. -/
theorem buildCallGraph_getCallees {items : List (String × List String)}
    (hnd : (items.map Prod.fst).Nodup) {n : String} {cs : List String} (hi : (n, cs) ∈ items)
    {w : String} (hw : w ∈ cs) : w ∈ (buildCallGraph items).getCallees n := by
  have hm : (buildCallGraph items).callees[n]? = some (Std.HashMap.ofList cs.occurrences) := by
    unfold buildCallGraph
    dsimp only
    exact foldl_insert_getElem?_of_mem (key := Prod.fst)
      (val := fun a => Std.HashMap.ofList a.2.occurrences) (fun _ _ => rfl) _ _ _ hnd hi
  unfold CallGraph.getCallees
  split
  · rename_i hc
    have e : (buildCallGraph items).callees[n]'hc = Std.HashMap.ofList cs.occurrences :=
      Option.some.inj ((Std.HashMap.getElem?_eq_some_getElem hc).symm.trans hm)
    simpa only [e, mem_keys_occurrences] using hw
  · rename_i hc
    simp [Std.HashMap.contains_eq_isSome_getElem?, hm] at hc

/-- **The breadth-first closure is closed under the edges**: started from visited nodes `V`
    without duplicates, the set `seen` of them and their number `count`, and nodes `T` to visit,
    all among the nodes `all`, which hold every neighbor of theirs and number at most `bound`, and
    with every neighbor of a visited node visited or to visit, the closure holds `V` and `T` and
    every neighbor of each of its nodes. -/
private theorem closureGo_closed (N : String → List String) (all : List String) (bound : Nat)
    (hbound : all.length ≤ bound) (hN : ∀ v ∈ all, ∀ w ∈ N v, w ∈ all) :
    ∀ seen count V T, (∀ x, seen.contains x = Bool.true ↔ x ∈ V) → count = V.length →
      V.Nodup → (∀ v ∈ V, v ∈ all) → (∀ t ∈ T, t ∈ all) →
      (∀ v ∈ V, ∀ w ∈ N v, w ∈ V ∨ w ∈ T) →
      (∀ v ∈ V, v ∈ CallGraph.closureGo N bound seen count V T) ∧
        (∀ t ∈ T, t ∈ CallGraph.closureGo N bound seen count V T) ∧
        ∀ v ∈ CallGraph.closureGo N bound seen count V T, ∀ w ∈ N v,
          w ∈ CallGraph.closureGo N bound seen count V T := by
  intro seen count V T
  induction seen, count, V, T using CallGraph.closureGo.induct N bound with
  | case1 seen count V =>
    intro _ _ _ _ _ hcl
    unfold CallGraph.closureGo
    exact ⟨fun _ h => h, nofun, fun v hv w hw => (hcl v hv w hw).resolve_right nofun⟩
  | case2 seen count V head tail hc ih =>
    intro hs hn hnd hV hT hcl
    unfold CallGraph.closureGo
    simp only [hc, ↓reduceIte]
    have hhd : head ∈ V := (hs head).1 hc
    obtain ⟨h1, h2, h3⟩ := ih hs hn hnd hV (fun t ht => hT t (List.mem_cons_of_mem _ ht))
      (fun v hv w hw => by grind)
    exact ⟨h1, fun t ht => (List.mem_cons.1 ht).elim (fun e => e ▸ h1 _ hhd) (h2 t), h3⟩
  | case3 seen count V head tail hc hlen =>
    intro _ hn hnd hV hT _
    unfold CallGraph.closureGo
    simp only [hc, hlen, ↓reduceIte, Bool.false_eq_true]
    have hsub : ∀ x ∈ all, x ∈ V := fun x hx => Classical.byContradiction fun hxV => by
      have hle := List.Nodup.length_le_of_subset hnd fun v hv =>
        (List.mem_erase_of_ne fun (e : v = x) => hxV (e ▸ hv)).2 (hV v hv)
      rw [List.length_erase_of_mem hx] at hle
      have := List.length_pos_of_mem hx
      omega
    exact ⟨fun _ h => h, fun t ht => hsub t (hT t ht),
      fun v hv w hw => hsub w (hN v (hV v hv) w hw)⟩
  | case4 seen count V head tail hc hlen ih =>
    intro hs hn hnd hV hT hcl
    unfold CallGraph.closureGo
    simp only [hc, hlen, ↓reduceIte, Bool.false_eq_true]
    have hhd : head ∉ V := fun h => hc ((hs head).2 h)
    have hha : head ∈ all := hT head List.mem_cons_self
    obtain ⟨h1, h2, h3⟩ := ih
      (fun x => by
        rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hs x, List.mem_cons]
        exact ⟨fun h => h.elim (fun e => .inl e.symm) .inr,
          fun h => h.elim (fun e => .inl e.symm) .inr⟩)
      (by rw [hn, List.length_cons])
      (List.nodup_cons.2 ⟨hhd, hnd⟩)
      (fun v hv => (List.mem_cons.1 hv).elim (· ▸ hha) (hV v))
      (fun t ht => (List.mem_append.1 ht).elim (hN head hha t) fun ht =>
        hT t (List.mem_cons_of_mem _ ht))
      (fun v hv w hw => by grind)
    exact ⟨fun v hv => h1 v (List.mem_cons_of_mem _ hv), fun t ht =>
      (List.mem_cons.1 ht).elim (fun e => e ▸ h1 _ List.mem_cons_self)
        fun ht => h2 t (List.mem_append_right _ ht), h3⟩

/-- **The callee closure of a node is closed under the edges**, in a call graph whose callees are
    nodes: every callee of the node, and every callee of a member of its closure, is the node or
    a member of the closure. -/
theorem getCalleesClosure_closed (cg : CallGraph)
    (hN : ∀ v w, w ∈ cg.getCallees v → cg.callees.contains w = Bool.true) (t : String) :
    (∀ w ∈ cg.getCallees t, w = t ∨ w ∈ cg.getCalleesClosure t) ∧
      ∀ v ∈ cg.getCalleesClosure t, ∀ w ∈ cg.getCallees v, w = t ∨ w ∈ cg.getCalleesClosure t := by
  have hall : ∀ x, x ∈ cg.callees.toList.map Prod.fst ↔ cg.callees.contains x = Bool.true := by
    intro x
    rw [Std.HashMap.map_fst_toList_eq_keys, Std.HashMap.mem_keys, Std.HashMap.mem_iff_contains]
  have hmem : ∀ x, x ∈ CallGraph.closureGo cg.getCallees cg.callees.size {} 0 [] [t] →
      x = t ∨ x ∈ cg.getCalleesClosure t := fun x hx => by
    by_cases e : x = t
    · exact .inl e
    · exact .inr (List.mem_filter.2 ⟨hx, by simpa using e⟩)
  by_cases ht : cg.callees.contains t = Bool.true
  · obtain ⟨-, h2, h3⟩ := closureGo_closed cg.getCallees _ cg.callees.size
      (Nat.le_of_eq (by rw [List.length_map, Std.HashMap.length_toList]))
      (fun v _ w hw => (hall w).2 (hN v w hw)) {} 0 [] [t]
      (fun x => by simp) rfl List.nodup_nil nofun
      (fun _ h => (List.mem_singleton.1 h) ▸ (hall t).2 ht) nofun
    have ht' := h2 t List.mem_cons_self
    exact ⟨fun w hw => hmem w (h3 t ht' w hw), fun v hv w hw =>
      hmem w (h3 v (List.mem_filter.1 hv).1 w hw)⟩
  · have hg : cg.getCallees t = [] := by simp [CallGraph.getCallees, ht]
    have hc : cg.getCalleesClosure t = [] := by
      simp only [CallGraph.getCalleesClosure]
      unfold CallGraph.closureGo
      split
      · rename_i h
        simp at h
      · unfold CallGraph.closureGo
        rw [hg]
        split <;> simp
    simp [hg, hc]
mutual
/-- A statement list whose calls all name procedures `g` admits has only calls `g` admits. -/
private theorem block_callsIn_of_callSites {g : String → Bool} :
    ∀ ss : Statements, (∀ c ∈ Statements.callSites ss, g c.procName = Bool.true) →
      Block.allSubstmts (Statement.callIn g) ss = Bool.true
  | [], _ => by simp [Block.allSubstmts]
  | s :: ss, h => by
    simp only [Statements.callSites, List.mem_append] at h
    simp only [Block.allSubstmts, Bool.and_eq_true]
    exact ⟨stmt_callsIn_of_callSites s fun c hc => h c (.inl hc),
      block_callsIn_of_callSites ss fun c hc => h c (.inr hc)⟩

/-- A statement whose calls all name procedures `g` admits has only calls `g` admits. -/
private theorem stmt_callsIn_of_callSites {g : String → Bool} :
    ∀ s : Statement, (∀ c ∈ Statement.callSites s, g c.procName = Bool.true) →
      Stmt.allSubstmts (Statement.callIn g) s = Bool.true
  | .cmd (.call n tys args md), h => by
    simpa [Stmt.allSubstmts, Statement.callIn, Statement.callSites, Command.callSites] using h
  | .cmd (.cmd c), _ => by simp [Stmt.allSubstmts, Statement.callIn]
  | .block l ss md, h => by
    simp only [Stmt.allSubstmts, Statement.callIn, Bool.true_and]
    exact block_callsIn_of_callSites ss (by simpa [Statement.callSites] using h)
  | .ite c tss ess md, h => by
    simp only [Statement.callSites, List.mem_append] at h
    simp only [Stmt.allSubstmts, Statement.callIn, Bool.true_and, Bool.and_eq_true]
    exact ⟨block_callsIn_of_callSites tss fun c hc => h c (.inl hc),
      block_callsIn_of_callSites ess fun c hc => h c (.inr hc)⟩
  | .loop g' m inv body md, h => by
    simp only [Stmt.allSubstmts, Statement.callIn, Bool.true_and]
    exact block_callsIn_of_callSites body (by simpa [Statement.callSites] using h)
  | .exit l md, _ => by simp [Stmt.allSubstmts, Statement.callIn]
end

/-- A procedure whose call sites all name procedures `g` admits has only calls `g` admits. -/
theorem Body.callsIn_of_callSites {g : String → Bool} {q : Procedure}
    (h : ∀ c ∈ q.callSites, g c.procName = Bool.true) : Body.callsIn g q.body = Bool.true := by
  unfold Procedure.callSites at h
  revert h
  cases q.body with
  | structured ss o => exact block_callsIn_of_callSites ss
  | cfg cfg o =>
    intro h
    simp only [Body.callsIn, DetCFG.callsIn, List.all_eq_true]
    rintro ⟨l, blk⟩ hlb c hc
    cases c with
    | cmd => rfl
    | call n tys args md =>
      exact h _ (List.mem_flatMap.2 ⟨(l, blk), hlb, List.mem_flatMap.2 ⟨_, hc,
        (List.mem_singleton.2 rfl : _ ∈ Command.callSites (.call n tys args md))⟩⟩)
  | abstract => exact fun _ => rfl

/-- The procedure call graph of a program is built from its procedures' names and call sites. -/
private theorem toProcedureCG_eq (p : Program) : p.toProcedureCG = buildCallGraph (p.decls.filterMap
    fun d => match d with
      | .proc q _ => some (q.header.name.name, q.callSites.map (·.procName))
      | _ => none) := rfl

/-- In the procedure call graph of a program with distinct procedure names, the callees of a
    procedure's name are the procedures it calls. -/
private theorem toProcedureCG_getCallees {moreFns : Lambda.Factory CoreLParams}
    {s : Transform.CoreTransformState} {p : Program} (hb : Base moreFns s p) {q : Procedure}
    {md : Imperative.MetaData Expression} (hq : Decl.proc q md ∈ p.decls) {c : CallSite}
    (hc : c ∈ q.callSites) : c.procName ∈ p.toProcedureCG.getCallees q.header.name.name := by
  rw [toProcedureCG_eq]
  refine buildCallGraph_getCallees ((congrArg List.Nodup ?_).mpr hb.procNamesNodup)
    (List.mem_filterMap.2 ⟨_, hq, rfl⟩) (List.mem_map_of_mem hc)
  generalize p.decls = ds
  induction ds with
  | nil => rfl
  | cons d ds ih => rcases d with _ | _ | _ | _ | ⟨q, md⟩ | _ | _ <;> simp [ih]

/-! ## The first filter -/

/-- **The callee closures of the graph a filter run reads are the program's** when the call
    graph the state caches, if any, has the program's callee closures (`CallGraphCached`). -/
private theorem filterCG_closure {s : Transform.CoreTransformState} {p : Program}
    (h : CallGraphCached s p) (ts : List String) (n : String) :
    n ∈ (filterCG s p).getAllCalleesClosure ts ↔ n ∈ p.toProcedureCG.getAllCalleesClosure ts := by
  unfold filterCG
  split
  · rename_i cg hcg
    exact (h cg hcg).1 ts n
  · exact Iff.rfl

/-- **The output of a filter run is closed under calls**, among procedures with distinct names
    whose marked procedures call nothing, when the state caches no call graph or one with the
    program's callee closures: the callee closure of the targets holds every callee of a
    member. -/
theorem filterCalleesClosed_of_cached {moreFns : Lambda.Factory CoreLParams} {ps : List String}
    {k : Bool} {s s' : Transform.CoreTransformState} {p p' : Program}
    (hb : Base moreFns s p) (hcc : CallGraphCached s p)
    (hX : MarkedProcsCallFree p) (hrun : (filterProceduresPipelinePhase ps k).Runs s p s' p') :
    FilterCalleesClosed p p' := by
  obtain ⟨-, -, rfl⟩ := filter_runs hrun
  have hN : ∀ v w, w ∈ p.toProcedureCG.getCallees v →
      p.toProcedureCG.callees.contains w = Bool.true := by
    rw [toProcedureCG_eq]
    exact buildCallGraph_callee_node _
  have hlift : ∀ n, n ∈ ps ++ (filterCG s p).getAllCalleesClosure ps ↔
      n ∈ ps ++ p.toProcedureCG.getAllCalleesClosure ps := fun n => by
    simp only [List.mem_append, filterCG_closure hcc ps n]
  intro q md hq
  obtain ⟨hqm, hK⟩ := List.mem_filter.1 hq
  refine Body.callsIn_of_callSites fun c hc => ?_
  simp only [filterKeepDecl, filterKeepProc, Bool.or_eq_true, Bool.and_eq_true] at hK
  rcases hK with hn | ⟨-, hm⟩
  · have hnS := (hlift _).1 (mem_uniq_iff.1 (mem_of_binSearch_qsort hn))
    have hcall := toProcedureCG_getCallees hb hqm hc
    have hcS : c.procName ∈ ps ++ p.toProcedureCG.getAllCalleesClosure ps := by
      have hcl := getCalleesClosure_closed _ hN
      simp only [CallGraph.getAllCalleesClosure, List.mem_append, List.mem_flatMap] at hnS ⊢
      rcases hnS with hn | ⟨t, ht, hn⟩
      · exact ((hcl _).1 _ hcall).elim (fun e => .inl (e ▸ hn)) fun h => .inr ⟨_, hn, h⟩
      · exact ((hcl t).2 _ hn _ hcall).elim (fun e => .inl (e ▸ ht)) fun h => .inr ⟨t, ht, h⟩
    simp only [closedName, Bool.or_eq_true, Option.isNone_iff_eq_none]
    rcases hf : p.findProcByString? c.procName with _ | qc
    · exact .inl rfl
    · obtain ⟨mdc, hmc, hqn⟩ := findProcByString?_decl hf
      have hqn' : qc.header.name.name = c.procName := hqn
      exact .inr (findProcByString?_filter_isSome hmc hqn
        (filterKeepDecl_of_needed ((hlift _).2 (hqn' ▸ hcS))))
  · rw [hX q md hqm hm] at hc
    cases hc

/-- **The output of a filter run with no cached call graph is closed under calls**, among
    procedures with distinct names whose marked procedures call nothing
    (`filterCalleesClosed_of_cached` with no cached graph). -/
theorem filterCalleesClosed_of {moreFns : Lambda.Factory CoreLParams} {ps : List String}
    {k : Bool} {s s' : Transform.CoreTransformState} {p p' : Program}
    (hb : Base moreFns s p) (hcg : s.cachedAnalyses.callGraph = none)
    (hX : MarkedProcsCallFree p) (hrun : (filterProceduresPipelinePhase ps k).Runs s p s' p') :
    FilterCalleesClosed p p' :=
  filterCalleesClosed_of_cached hb (fun _ h => nomatch hcg.symm.trans h) hX hrun

/-! ## The call graph the first filter caches -/

/-- `b` is reachable from `a` along the callee edges of `cg`, in zero or more steps. -/
@[expose] def CGReach (cg : CallGraph) : String → String → Prop :=
  ReflTrans fun a b => b ∈ cg.getCallees a

/-- Reachability along callee edges is transitive. -/
theorem CGReach.trans {cg : CallGraph} {a b c : String} (h1 : CGReach cg a b)
    (h2 : CGReach cg b c) : CGReach cg a c :=
  ReflTrans_Transitive _ _ _ _ h1 h2

/-- A callee edge is a reachability step. -/
theorem CGReach.edge {cg : CallGraph} {a b : String} (h : b ∈ cg.getCallees a) : CGReach cg a b :=
  .step _ _ _ h (.refl _)

/-- Every node of the breadth-first closure satisfies a property closed under the edges that
    the visited nodes and the nodes to visit satisfy. -/
private theorem closureGo_sound (N : String → List String) (bound : Nat)
    (P : String → Prop) (hP : ∀ v, P v → ∀ w ∈ N v, P w) :
    ∀ seen count V T, (∀ v ∈ V, P v) → (∀ t ∈ T, P t) →
      ∀ x ∈ CallGraph.closureGo N bound seen count V T, P x := by
  intro seen count V T
  induction seen, count, V, T using CallGraph.closureGo.induct N bound with
  | case1 seen count V =>
    intro hV _ x hx
    unfold CallGraph.closureGo at hx
    exact hV x hx
  | case2 seen count V head tail hc ih =>
    intro hV hT x hx
    unfold CallGraph.closureGo at hx
    simp only [hc, ↓reduceIte] at hx
    exact ih hV (fun t ht => hT t (List.mem_cons_of_mem _ ht)) x hx
  | case3 seen count V head tail hc hlen =>
    intro hV _ x hx
    unfold CallGraph.closureGo at hx
    simp only [hc, hlen, ↓reduceIte, Bool.false_eq_true] at hx
    exact hV x hx
  | case4 seen count V head tail hc hlen ih =>
    intro hV hT x hx
    unfold CallGraph.closureGo at hx
    simp only [hc, hlen, ↓reduceIte, Bool.false_eq_true] at hx
    have hh := hT head List.mem_cons_self
    exact ih (fun v hv => (List.mem_cons.1 hv).elim (· ▸ hh) (hV v))
      (fun t ht => (List.mem_append.1 ht).elim (hP _ hh t) fun ht =>
        hT t (List.mem_cons_of_mem _ ht)) x hx

/-- **The callee closure is reachability**, in a call graph whose callees are keys: `n` is in the
    closure of `t` exactly when it is not `t` and `t` reaches it along callee edges. -/
theorem mem_getCalleesClosure_iff (cg : CallGraph)
    (hN : ∀ v w, w ∈ cg.getCallees v → cg.callees.contains w = Bool.true) (t n : String) :
    n ∈ cg.getCalleesClosure t ↔ n ≠ t ∧ CGReach cg t n := by
  constructor
  · intro h
    obtain ⟨hx, hne⟩ := List.mem_filter.1 h
    exact ⟨by simpa using hne, closureGo_sound _ _ (CGReach cg t)
      (fun _ hv _ hw => hv.trans (.edge hw)) _ _ [] [t] nofun
      (fun _ h => (List.mem_singleton.1 h) ▸ .refl _) n hx⟩
  · rintro ⟨hne, hr⟩
    have hcl := getCalleesClosure_closed cg hN t
    have key : ∀ a b, CGReach cg a b → (a = t ∨ a ∈ cg.getCalleesClosure t) →
        b = t ∨ b ∈ cg.getCalleesClosure t := by
      intro a b h
      induction h with
      | refl => exact id
      | step a y z hay _ ih =>
        exact fun ha => ih (ha.elim (fun e => hcl.1 y (e ▸ hay)) fun hm => hcl.2 a hm y hay)
    exact (key t n hr (.inl rfl)).resolve_left hne

/-- In a call graph built from items, a callee of a name is a call of an item with that name. -/
theorem buildCallGraph_getCallees_inv {items : List (String × List String)} {v w : String}
    (h : w ∈ (buildCallGraph items).getCallees v) : ∃ cs, (v, cs) ∈ items ∧ w ∈ cs := by
  obtain ⟨m, hm, hw⟩ : ∃ m, (buildCallGraph items).callees[v]? = some m ∧ w ∈ m.keys := by
    unfold CallGraph.getCallees at h
    split at h
    · exact ⟨_, Std.HashMap.getElem?_eq_some_getElem _, h⟩
    · simp at h
  unfold buildCallGraph at hm
  dsimp only at hm
  rcases foldl_insert_getElem? (fun _ _ => rfl) _ _ _ _ hm with ⟨⟨n, cs⟩, ha, hn, hv⟩ | hE
  · rw [← hv, mem_keys_occurrences] at hw
    exact ⟨cs, (hn : n = v) ▸ ha, hw⟩
  · rcases foldl_insert_getElem? (key := id) (fun _ _ => rfl) _ _ _ _ hE with
      ⟨_, -, -, hv⟩ | he
    · rw [← hv] at hw
      simp at hw
    · simp at he

/-- In the procedure call graph of a program, a callee of a name is called by a procedure of
    that name. -/
theorem toProcedureCG_getCallees_inv {p : Program} {v w : String}
    (h : w ∈ p.toProcedureCG.getCallees v) :
    ∃ q md, Decl.proc q md ∈ p.decls ∧ q.header.name.name = v ∧ ∃ c ∈ q.callSites, c.procName = w := by
  rw [toProcedureCG_eq] at h
  obtain ⟨cs, hi, hw⟩ := buildCallGraph_getCallees_inv h
  obtain ⟨d, hd, hf⟩ := List.mem_filterMap.1 hi
  rcases d with _ | _ | _ | _ | ⟨q, md⟩ | _ | _ <;>
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  exact ⟨q, md, hd, rfl, List.mem_map.1 hw⟩

/-- The edges of the cached graph of a filter run are those of the graph it reads between names
    it needs. -/
theorem mem_filterCacheCG_getCallees {cg : CallGraph} {ps : List String} {v w : String} :
    w ∈ (filterCacheCG cg ps).getCallees v ↔
      filterNeeded cg ps v = Bool.true ∧ filterNeeded cg ps w = Bool.true ∧ w ∈ cg.getCallees v := by
  have hg : ∀ (g : CallGraph) v w, w ∈ g.getCallees v ↔ ∃ m, g.callees[v]? = some m ∧ w ∈ m := by
    intro g v w
    unfold CallGraph.getCallees
    split
    · rename_i hc
      simp [Std.HashMap.getElem?_eq_some_getElem hc]
    · rename_i hc
      simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro m hm
      exact absurd (by rw [Std.HashMap.contains_eq_isSome_getElem?, hm]; rfl) hc
  simp only [hg, filterCacheCG, Std.HashMap.getElem?_map, Std.HashMap.getElem?_filter',
    Option.map_eq_some_iff, Option.filter_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨m, ⟨hm, hv⟩, rfl⟩, hw⟩
    obtain ⟨hwm, hk⟩ := Std.HashMap.mem_filter.1 hw
    exact ⟨hv, by simpa using hk, m, hm, hwm⟩
  · rintro ⟨hv, hw, m, hm, hwm⟩
    exact ⟨_, ⟨m, ⟨hm, hv⟩, rfl⟩, Std.HashMap.mem_filter.2 ⟨hwm, by simpa using hw⟩⟩

/-- The keys of the cached graph of a filter run are the keys of the graph it reads that it
    needs. -/
theorem filterCacheCG_contains {cg : CallGraph} {ps : List String} {w : String} :
    (filterCacheCG cg ps).callees.contains w = Bool.true ↔
      cg.callees.contains w = Bool.true ∧ filterNeeded cg ps w = Bool.true := by
  simp only [filterCacheCG, Std.HashMap.contains_map, ← Std.HashMap.mem_iff_contains,
    Std.HashMap.mem_filter]
  simp

/-- **The call graph a filter run caches has the output's callee closures, and its callees are
    keys**, when the graph it reads has the input's closures and its callees are keys, among
    procedures with distinct names whose marked procedures call nothing. Both graphs restrict
    reachability to the needed names, which reachability does not leave. -/
theorem filter_callGraphCached {moreFns : Lambda.Factory CoreLParams} {ps : List String}
    {k : Bool} {s s' : Transform.CoreTransformState} {p p' : Program}
    (hb : Base moreFns s p) (hb' : Base moreFns s' p') (hcc : CallGraphCached s p)
    (hX : MarkedProcsCallFree p) (hrun : (filterProceduresPipelinePhase ps k).Runs s p s' p') :
    CallGraphCached s' p' := by
  have hcache := filter_caches_eq hrun
  obtain ⟨-, -, rfl⟩ := filter_runs hrun
  intro cg hcg
  obtain rfl := Option.some.inj (hcg.symm.trans hcache)
  generalize hG : filterCG s p = G at *
  have hNP : ∀ (q : Program) v w, w ∈ q.toProcedureCG.getCallees v →
      q.toProcedureCG.callees.contains w = Bool.true := fun q => by
    rw [toProcedureCG_eq]
    exact buildCallGraph_callee_node _
  have hNG : ∀ v w, w ∈ G.getCallees v → G.callees.contains w = Bool.true := by
    subst hG
    unfold filterCG
    split
    · rename_i cg hcg
      exact (hcc cg hcg).2
    · exact hNP p
  have hNC : ∀ v w, w ∈ (filterCacheCG G ps).getCallees v →
      (filterCacheCG G ps).callees.contains w = Bool.true := fun v w h => by
    obtain ⟨-, hw, he⟩ := mem_filterCacheCG_getCallees.1 h
    exact filterCacheCG_contains.2 ⟨hNG v w he, hw⟩
  have hCl : ∀ ts n, n ∈ G.getAllCalleesClosure ts ↔ n ∈ p.toProcedureCG.getAllCalleesClosure ts :=
    hG ▸ filterCG_closure hcc
  -- Reachability in the graph read is reachability in the input's graph.
  have hGP : ∀ a b, CGReach G a b ↔ CGReach p.toProcedureCG a b := fun a b => by
    by_cases e : b = a
    · subst e
      exact ⟨fun _ => .refl _, fun _ => .refl _⟩
    · have hcl := hCl [a] b
      simp only [CallGraph.getAllCalleesClosure, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, mem_getCalleesClosure_iff _ hNG, mem_getCalleesClosure_iff _ (hNP p)] at hcl
      simpa [e] using hcl
  -- The needed names are closed under the edges and the reachability of the graph read.
  have hneed : ∀ x, filterNeeded G ps x = Bool.true ↔ x ∈ ps ++ G.getAllCalleesClosure ps :=
    fun x => ⟨fun h => mem_uniq_iff.1 (mem_of_binSearch_qsort h),
      fun h => binSearch_qsort_of_mem (mem_uniq_iff.2 h)⟩
  have hNe : ∀ a b, filterNeeded G ps a = Bool.true → b ∈ G.getCallees a →
      filterNeeded G ps b = Bool.true := fun a b ha he => by
    have hcl := getCalleesClosure_closed G hNG
    rw [hneed] at ha ⊢
    simp only [CallGraph.getAllCalleesClosure, List.mem_append, List.mem_flatMap] at ha ⊢
    rcases ha with ha | ⟨t, ht, ha⟩
    · exact ((hcl a).1 b he).elim (fun e => .inl (e ▸ ha)) fun h => .inr ⟨a, ha, h⟩
    · exact ((hcl t).2 a ha b he).elim (fun e => .inl (e ▸ ht)) fun h => .inr ⟨t, ht, h⟩
  have hNr : ∀ a b, CGReach G a b → filterNeeded G ps a = Bool.true →
      filterNeeded G ps b = Bool.true := by
    intro a b h
    induction h with
    | refl => exact id
    | step a y z hay _ ih => exact fun ha => ih (hNe a y ha hay)
  -- Edges of the output's graph are edges of the input's graph from needed names, and back.
  have hE2 : ∀ v w, w ∈ (({ p with decls := p.decls.filter (filterKeepDecl G p ps k) } : Program)
      ).toProcedureCG.getCallees v →
      filterNeeded G ps v = Bool.true ∧ w ∈ p.toProcedureCG.getCallees v := fun v w h => by
    obtain ⟨q, md, hq, rfl, c, hc, rfl⟩ := toProcedureCG_getCallees_inv h
    obtain ⟨hqm, hK⟩ := List.mem_filter.1 hq
    refine ⟨?_, toProcedureCG_getCallees hb hqm hc⟩
    simp only [filterKeepDecl, filterKeepProc, Bool.or_eq_true, Bool.and_eq_true] at hK
    rcases hK with hn | ⟨-, hm⟩
    · exact hn
    · rw [hX q md hqm hm] at hc
      cases hc
  have hE3 : ∀ v w, filterNeeded G ps v = Bool.true → w ∈ p.toProcedureCG.getCallees v →
      w ∈ (({ p with decls := p.decls.filter (filterKeepDecl G p ps k) } : Program)
        ).toProcedureCG.getCallees v := fun v w hv h => by
    obtain ⟨q, md, hq, rfl, c, hc, rfl⟩ := toProcedureCG_getCallees_inv h
    exact toProcedureCG_getCallees hb' (List.mem_filter.2 ⟨hq, filterKeepDecl_of_needed
      ((hneed _).1 hv)⟩) hc
  have hL1 : ∀ a b, CGReach p.toProcedureCG a b → filterNeeded G ps a = Bool.true →
      CGReach (({ p with decls := p.decls.filter (filterKeepDecl G p ps k) } : Program)
        ).toProcedureCG a b := by
    intro a b h
    induction h with
    | refl => exact fun _ => .refl _
    | step a y z hay _ ih =>
      exact fun ha => .step _ _ _ (hE3 a y ha hay)
        (ih (hNr a y ((hGP a y).2 (.edge hay)) ha))
  have hL3 : ∀ a b, CGReach G a b → filterNeeded G ps a = Bool.true →
      CGReach (filterCacheCG G ps) a b := by
    intro a b h
    induction h with
    | refl => exact fun _ => .refl _
    | step a y z hay _ ih =>
      exact fun ha => .step _ _ _ (mem_filterCacheCG_getCallees.2 ⟨ha, hNe a y ha hay, hay⟩)
        (ih (hNe a y ha hay))
  have hR : ∀ a b, CGReach (filterCacheCG G ps) a b ↔
      CGReach (({ p with decls := p.decls.filter (filterKeepDecl G p ps k) } : Program)
        ).toProcedureCG a b := by
    intro a b
    constructor
    · intro h
      induction h with
      | refl => exact .refl _
      | step a y z hay _ ih =>
        obtain ⟨ha, -, he⟩ := mem_filterCacheCG_getCallees.1 hay
        exact (hL1 a y ((hGP a y).1 (.edge he)) ha).trans ih
    · intro h
      induction h with
      | refl => exact .refl _
      | step a y z hay _ ih =>
        obtain ⟨ha, he⟩ := hE2 a y hay
        exact (hL3 a y ((hGP a y).2 (.edge he)) ha).trans ih
  refine ⟨fun ts n => ?_, hNC⟩
  simp only [CallGraph.getAllCalleesClosure, List.mem_flatMap, mem_getCalleesClosure_iff _ hNC,
    mem_getCalleesClosure_iff _ (hNP _), hR]

/-- **The first `--procedures` filter carries forward the free preconditions of reached calls and
    the specification of every procedure name** (the last part of
    `FilterProceduresFirstSound`). -/
theorem filterProceduresFirst_forward (ps : List String) :
    ∀ (moreFns : Lambda.Factory CoreLParams) s p s' p',
      Inv moreFns .typed s p → (filterProceduresPipelinePhase ps).Runs s p s' p' →
      (FreeRequiresHold s.factory p → FreeRequiresHold s'.factory p') ∧
      ∀ n, EntrySpecHolds (fun _ => True) s.factory p (.proc n) →
        EntrySpecHolds (fun _ => True) s'.factory p' (.proc n) := by
  intro moreFns s p s' p' h hrun
  obtain ⟨hF, -, rfl⟩ := filter_runs hrun
  rw [hF]
  exact ⟨freeRequiresHold_filter (filterKeepDecl_drops _ _ _ _) h.1.procNames,
    fun n h' => entrySpecHolds_proc_filter_forward (filterKeepDecl_drops _ _ _ _) h.1.procNames h'⟩

/-- **The first `--procedures` filter carries specifications back along its route** (the first
    part of `FilterProceduresFirstSound`), from the typed invariant, which records that the
    marked well-formedness procedures call nothing and that the cached call graph, if any, has
    the program's callee closures. -/
theorem filterProceduresFirst_routes (ps : List String) (moreFns : Lambda.Factory CoreLParams) :
    PhaseRoutesSpecsFrom (Inv moreFns .typed) filterRoute filterKeep
      (filterProceduresPipelinePhase ps) :=
  filter_routes_closed (fun _ _ h => h.1.procNames) fun _ _ _ _ h hrun => by
    obtain ⟨hb, -, -, -, -, -, -, hcc, -, -, -, hmk, -⟩ := h
    exact filterCalleesClosed_of_cached hb hcc hmk hrun

end Core.Specification.Analysis.WPPipeline

end
