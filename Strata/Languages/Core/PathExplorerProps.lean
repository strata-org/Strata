/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer
public import Strata.Languages.Core.SymExecProps
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.SymExecProps
import all Strata.Languages.Core.Interpreter
import all Strata.DL.Imperative.CFGDominators
import all Strata.DL.Lambda.Denote.LExprDenoteEq
import Strata.DL.Lambda.LExprProps
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Imperative.InterpreterConfigProps
import Strata.Util.DecidableEqProps
import Strata.Util.NameProofs
import Strata.Util.ListUtilsProps
import Strata.DL.Imperative.CFGProps

/-! # Properties of the path explorer: merging, and options at their defaults

What merging the two branches of a fork at its join gives, per branch, for the merge of their
environments (`mergeEnvs`), which `mergeBranches` runs for every kind of configuration
(`mergeBranches_eq`):

* `mergeEnvs_store`: at a merge, each variable that both branches bind keeps its value when the
  branches agree on it (ignoring source locations), and becomes `if guard then va else vb` when
  they don't. Both stores must start from the same base store, as every path of one run does.
* `mergeEnvs_store_denote`: under any model, that value denotes what the then-branch's value
  denotes where the guard is true, and the else-branch's where it is false.
* `mergeEnvs_pc`, `mergeEnvs_pc_of_branch`: if the merged path condition holds under a model,
  the guard holds and the then-branch's path condition does, or the guard fails and the
  else-branch's does; and conversely. Every entry a branch added is under the guard
  (`guardEntries`); definitions are kept apart, unguarded (`mergeDefs`).
* `nameJoinValues_spec`: naming the merged values adds their definitions `s := v`, with fresh
  symbols `s` from the run's prefix and counter, to the path's definitions, binds each named
  variable to its symbol, and leaves the path condition as it is.
* `mergeEnvs_memoSound`, `nameJoinValues_memoSound`: a merge and a join's naming keep the memo
  invariant (`MemoSound`): every symbol the memo records is defined on the path.
* `nameJoinValues_meaning`: every valuation under which the path condition and the definitions
  before naming are true extends, giving each new symbol its definition's value, to one under
  which the named definitions are true too and each named value denotes what the unnamed one
  did (`symIdent_index_inj`: symbols of different numbers have different names).
* `nameValue_meaning`: the same for naming an assigned value (`nameValue`), whose reuse of a
  memo symbol rests on the memo invariant (`MemoSound`).
* `Polarity`: a model for the denotational semantics that the per-body coverage theorems accept
  (`polarity_locInsensitive`, `polarity_negSound`, `polarity_not_false`) and that agrees with
  the denotation on terms that denote Booleans (`polarity_iff_denTrue`, `pcHolds_polarity_iff`).
* `DenTrue`: a condition denotes `true`; a condition and its negation never both do
  (`denTrue_negate`), conditions equal up to source locations do alike
  (`denTrue_locInsensitive`), and a literal `false` never does (`denTrue_not_false`).
* `pcHolds_append`: a path condition with entries in front holds iff the old one and the
  entries do.
* `mergeEnvs_shape`: a merge succeeds only on branches whose path conditions end in the guard
  (then-branch) or its negation (else-branch) above one shared prefix of the fork's length.
* `mergeChoices_nil`: a merge of branches that made no choices keeps the record of choices.
* `Entry.with_node_zero`: a start entry at node `0` is the entry `exploreWith` starts from.
* `MergePolicy.never_merges`: the policy that never merges agrees to merge at no join.

What each kind of configuration brings to a merge: a structured path its terminal environment
(`structuredShape_joinEnv_setJoinEnv`); a CFG path its environment without the locals that no block
dominating the join declares, keeping the store's base and every other variable's value
(`cfgShape_dropAtJoin_block`), never one that a block dominating the join declares
(`cfgOutOfScope_not_dominating`).

How a step can end a path: `infeasibleStatus_infeasible` (only as infeasible, at a literal
`false`), and `infeasibleStatus_sound` (then no model satisfies its path condition). And the
explorer's options at their defaults: `overPathLimit_none` (no path limit is reached).
`contractWrapped_eq`: a procedure's body wrapped in its contract is the explorer's
precondition assumes (`procPres`), the body and the postcondition checks (`procPosts`).

The CFG `wrapCFG` makes of a CFG body `g`: its labels are its entry (`wrapEntry`), `g`'s labels
and its exit (`wrapExit`), fresh for `g` (`wrapCFG_keys`, `wrapCFG_nodup`); each block is its
entry block, a block of `g` with each `finish` made a jump to the exit (`WrapT`), or its exit
block (`mem_wrapCFG`, `wrapCFG_lookup`, `wrapCFG_lookup_entry`, `wrapCFG_lookup_exit`).
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-- When `mergeEnvs` succeeds, the comparison of the two stores succeeded, the merged
    environment and path state are built from its result, and the reported merged values are
    that result. -/
private theorem mergeEnvs_some {scfg : ExploreCfg} {j : Join}
    {ea eb em : @IEnv Expression (symLang scfg)} {sa sb st : PathState}
    {ds : List (CoreIdent × Expression.Expr)}
    (h : mergeEnvs j ea eb sa sb = some (em, st, ds)) :
    letI := symLang scfg
    ∃ diffs,
      List.foldlM
        (fun acc k =>
          match ea.store.get k, eb.store.get k with
          | some va, some vb =>
            some (if va.beqIgnoringMetadata vb = true then acc
              else acc ++ [(k, LExpr.ite symExecLoc j.guard va vb)])
          | none, none => some acc
          | _, _ => none)
        [] (ea.store.writes.keys ++
          eb.store.writes.keys.filter (!ea.store.writes.contains ·)) = some diffs ∧
      em = { ea with store := diffs.foldl (fun σ x => σ.update x.fst x.snd) ea.store } ∧
      st = { sa with
              pc := guardEntries (LExpr.ite symExecLoc j.guard Core.true ·)
                      (List.take (sb.pc.length - j.basePcLen) sb.pc).dropLast ++
                    guardEntries (LExpr.ite symExecLoc j.guard · Core.true)
                      (List.take (sa.pc.length - j.basePcLen) sa.pc).dropLast ++
                    List.drop (sa.pc.length - j.basePcLen) sa.pc,
              segment := [], merged := true,
              choices := mergeChoices j sa.choices sb.choices,
              next := max sa.next sb.next,
              defs := mergeDefs j sa.defs sb.defs,
              memo := mergeMemo j sa.memo sb.defs } ∧
      ds = diffs := by
  letI := symLang scfg
  unfold mergeEnvs at h
  split at h
  · cases h
  simp only [] at h
  split at h
  · cases h
  · rename_i diffs hd
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨diffs, hd, h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- `mergeBranches` waits for both branches at the join, takes what each brings to the merge
    (`JoinShape.dropAtJoin`), merges them with `mergeEnvs`, names the merged values
    (`nameJoinValues`, counting from the explorer's counter `next`, with the types each branch
    recorded), and continues at the then-branch's configuration. -/
theorem mergeBranches_eq {scfg : ExploreCfg} {C σ : Type} {sh : ProcBodyShape scfg C} {j : Join}
    {next : Nat} {a b m : Entry C σ} {n u k : Nat}
    (h : mergeBranches sh j next a b = some (m, n, u, k)) :
    ∃ ea eb em st ds, sh.merging.joinEnv a.cfg = some ea ∧ sh.merging.joinEnv b.cfg = some eb ∧
      mergeEnvs j (sh.merging.dropAtJoin j.site ea) (sh.merging.dropAtJoin j.site eb) a.st b.st =
        some (em, st, ds) ∧ n = ds.length ∧
      m.cfg = sh.merging.setJoinEnv a.cfg (nameJoinValues next a.st.types b.st.types ds em st).1 ∧
      m.st = (nameJoinValues next a.st.types b.st.types ds em st).2.1 ∧
      u = (nameJoinValues next a.st.types b.st.types ds em st).2.2.1 ∧
      k = (nameJoinValues next a.st.types b.st.types ds em st).2.2.2 := by
  unfold mergeBranches at h
  split at h
  · rename_i ea eb hea heb
    split at h
    · rename_i em st ds hm
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨ea, eb, em, st, ds, hea, heb, hm, rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  · cases h

/-- The merged path continues with the then-branch's joins, its innermost dropped. -/
private theorem mergeBranches_joins {scfg : ExploreCfg} {C σ : Type} {sh : ProcBodyShape scfg C}
    {j : Join} {n : Nat}
    {a b m : Entry C σ} {d u n' : Nat} (h : mergeBranches sh j n a b = some (m, d, u, n')) :
    m.joins = a.joins.drop 1 := by
  unfold mergeBranches at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
    · cases h
  · cases h

/-- `deepest` of `replaceDeepest` with a terminal configuration is that configuration. -/
private theorem deepest_replaceDeepest_terminal {scfg : ExploreCfg}
    (c : StmtConfig scfg) (e : @IEnv Expression (symLang scfg)) :
    letI := symLang scfg
    deepest (replaceDeepest c (.terminal e)) = .terminal e := by
  letI := symLang scfg
  induction c with
  | seq i r ih => simp only [replaceDeepest, deepest]; exact ih
  | seqs i k ih => simp only [replaceDeepest, deepest]; exact ih
  | block l f i ih => simp only [replaceDeepest, deepest]; exact ih
  | _ => rfl

/-- A merged structured path waits with the merged environment: its innermost configuration is
    terminal with that environment. -/
theorem structuredShape_joinEnv_setJoinEnv {scfg : ExploreCfg} (c : StmtConfig scfg)
    (e : @IEnv Expression (symLang scfg)) :
    (structuredShape scfg).merging.joinEnv ((structuredShape scfg).merging.setJoinEnv c e) =
      some e := by
  letI := symLang scfg
  show (match deepest (replaceDeepest c (.terminal e)) with
    | .terminal e => some e
    | _ => none) = some e
  rw [deepest_replaceDeepest_terminal]

/-- The locals a merge at block `j` leaves out, given the dominators `dom` and each block's
    declared locals `decls`: those declared in a block that does not dominate `j` and in no block
    that does. -/
def cfgOutOfScope (dom : CFG.Dom.DomMap)
    (decls : List (String × List CoreIdent)) (j : String) : List CoreIdent :=
  let kept := decls.flatMap fun p => bif CFG.Dom.dominates dom p.1 j then p.2 else []
  decls.flatMap fun p =>
    bif CFG.Dom.dominates dom p.1 j then [] else p.2.filter (fun x => !kept.contains x)

/-- A `flatMap` whose function gives `[]` on an entry with no locals is unchanged by first
    dropping such entries. -/
private theorem flatMap_filter_nonempty (l : List (String × List CoreIdent))
    (f : String × List CoreIdent → List CoreIdent) (hf : ∀ d, f (d, []) = []) :
    (l.filter (!·.2.isEmpty)).flatMap f = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨d, xs⟩ := p
    cases xs with
    | nil => simp [ih, hf]
    | cons x xs => simp [ih]

/-- Looking only at the blocks that declare locals finds the same out-of-scope locals at `j` as
    looking at every block (`cfgOutOfScope`). -/
private theorem localsOutOfScope_filter (dom : CFG.Dom.DomMap)
    (decls : List (String × List CoreIdent)) (j : String) :
    localsOutOfScope dom (decls.filter (!·.2.isEmpty)) j = cfgOutOfScope dom decls j := by
  have hkept := flatMap_filter_nonempty decls
    (fun (p : String × List CoreIdent) => bif CFG.Dom.dominates dom p.1 j then p.2 else [])
    (fun d => by simp)
  unfold localsOutOfScope cfgOutOfScope
  split
  · rename_i h
    rw [← flatMap_filter_nonempty decls _ (fun d => by simp), List.isEmpty_iff.mp h]
    rfl
  · simp only [Std.HashSet.contains_ofList] at hkept ⊢
    rw [hkept]
    exact flatMap_filter_nonempty decls _ (fun d => by simp)

/-- A merge at `j` never leaves out a local that some block dominating `j` declares. -/
theorem cfgOutOfScope_not_dominating {dom : CFG.Dom.DomMap}
    {decls : List (String × List CoreIdent)} {j : String} {x : CoreIdent}
    (hx : x ∈ cfgOutOfScope dom decls j) :
    ∀ d xs, (d, xs) ∈ decls → CFG.Dom.dominates dom d j = true → x ∉ xs := by
  intro d xs hd hdom hxs
  simp only [cfgOutOfScope, List.mem_flatMap] at hx
  obtain ⟨p, _, hx⟩ := hx
  cases hp : CFG.Dom.dominates dom p.1 j with
  | true => simp [hp] at hx
  | false =>
    simp only [hp, cond_eq_ite, List.contains_eq_mem, List.mem_flatMap, List.mem_ite_nil_right,
      Prod.exists, Bool.false_eq_true, ↓reduceIte, List.mem_filter, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not, not_exists, not_and] at hx
    exact hx.2 d xs hd hdom hxs

/-- In a map built by inserting, for each block label `j`, a thunk of `f j`, every thunk found
    at a key `k` gives `f k`. -/
private theorem foldl_insert_thunk {β : Type} (f : String → List CoreIdent)
    (bs : List (String × β)) (m : Std.HashMap String (Thunk (List CoreIdent)))
    (hm : ∀ k t, m[k]? = some t → t.get = f k) :
    ∀ k t, (bs.foldl (fun m (j, _) => m.insert j (Thunk.mk fun _ => f j)) m)[k]? = some t →
      t.get = f k := by
  induction bs generalizing m with
  | nil => exact hm
  | cons b bs ih =>
    apply ih
    intro k t h
    rw [Std.HashMap.getElem?_insert] at h
    split at h
    · rename_i hk
      cases h
      simp only [beq_iff_eq] at hk
      subst hk
      rfl
    · exact hm k t h

/-- A CFG path brings to a merge at block `j` its environment without the locals that no block
    dominating `j` declares (`cfgOutOfScope`, `IStore.drop`): the store keeps its base, and reads
    as `RStore.dropVars` of those locals, so every other variable keeps its value. -/
theorem cfgShape_dropAtJoin_block {scfg : ExploreCfg} (g : Core.DetCFG) (j : String)
    (e : @IEnv Expression (symLang scfg)) :
    letI := symLang scfg
    ((cfgShape scfg g).merging.dropAtJoin (.block j) e).store.base = e.store.base ∧
      ((cfgShape scfg g).merging.dropAtJoin (.block j) e).store.get =
        RStore.dropVars (cfgOutOfScope g.computeDominators
          (g.blocks.map fun (d, b) => (d, WF.blockInitVars b)) j) e.store.get :=
  letI := symLang scfg
  by
    refine ⟨rfl, ?_⟩
    simp only [cfgShape, IStore.get_drop]
    congr 1
    split
    · rename_i t h
      rw [foldl_insert_thunk _ _ _ (by simp) j t h, localsOutOfScope_filter]
    · exact localsOutOfScope_filter _ _ _

/-- When `acyclic` is true, the join `nestJoin` picks under an innermost open join at block `h`
    is block `h` or a block `y` with `reaches y h`. -/
private theorem nestJoin_nested {reaches : String → String → Bool} {acyclic : Bool} {h x y : String}
    (hac : acyclic = true) (hj : nestJoin reaches acyclic (some (.block h)) x = .block y) :
    y = h ∨ reaches y h = true := by
  simp only [nestJoin, hac, Bool.true_and] at hj
  split at hj
  · exact .inl (JoinSite.block.inj hj).symm
  · rename_i hr
    obtain rfl := (JoinSite.block.inj hj)
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hr
    exact .inr (by simpa using hr)

/-- **A CFG fork's join is, or reaches, the innermost open join's block.** In a CFG with no cycle
    reachable from its entry (`cfgAcyclic`), the join block a fork opens, under a path whose
    innermost open join is at block `h`, is `h` or a block that reaches `h` by the reach-to sets
    `cfgReachTo` (`reachesIn`, the test `passedJoin` uses). -/
private theorem cfgShape_joinSite_nested {scfg : ExploreCfg} {g : Core.DetCFG} {h y : String}
    {c : BlockConfig scfg} (hac : cfgAcyclic g = true)
    (hf : (cfgShape scfg g).merging.joinSite (some (.block h)) c = some (.block y)) :
    y = h ∨ reachesIn (cfgReachTo g) y h = true := by
  simp only [cfgShape] at hf
  split at hf <;> first
    | (obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.mp hf
       exact nestJoin_nested hac hx)
    | exact absurd hf (by simp)

/-- What the merge assigns `x` given the two branch stores `sa` (then) and `sb` (else). -/
private def mergedVal (g : Expression.Expr) (sa sb : RStore Expression) (x : CoreIdent) :
    Option Expression.Expr :=
  match sa x, sb x with
  | some va, some vb =>
    some (if va.beqIgnoringMetadata vb = true then va else LExpr.ite symExecLoc g va vb)
  | _, _ => sa x

/-- Comparing the two stores over the variables `ks` extends a partial merge of `done` to a
    partial merge of `done ++ ks`. -/
private theorem foldlM_diffs {scfg : ExploreCfg} (g : Expression.Expr)
    (sa sb : @IStore Expression (symLang scfg)) :
    letI := symLang scfg
    ∀ (ks : List CoreIdent) (acc diffs : List (CoreIdent × Expression.Expr))
      (done : List CoreIdent),
      (∀ x, (acc.foldl (fun σ x => σ.update x.fst x.snd) sa).get x =
              (if x ∈ done then mergedVal g sa.get sb.get x else sa.get x)) →
      List.foldlM
        (fun acc k =>
          match sa.get k, sb.get k with
          | some va, some vb =>
            some (if va.beqIgnoringMetadata vb = true then acc
              else acc ++ [(k, LExpr.ite symExecLoc g va vb)])
          | none, none => some acc
          | _, _ => none) acc ks = some diffs →
      ∀ x, (diffs.foldl (fun σ x => σ.update x.fst x.snd) sa).get x =
              (if x ∈ done ++ ks then mergedVal g sa.get sb.get x else sa.get x) := by
  letI := symLang scfg
  intro ks
  induction ks with
  | nil =>
    intro acc diffs done hinv hf x
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hf
    subst hf
    simpa using hinv x
  | cons k ks ih =>
    intro acc diffs done hinv hf x
    simp only [List.foldlM_cons] at hf
    have key : ∀ acc', (∀ y, (acc'.foldl (fun σ x => σ.update x.fst x.snd) sa).get y =
        (if y ∈ done ++ [k] then mergedVal g sa.get sb.get y else sa.get y)) →
        List.foldlM
          (fun acc k =>
            match sa.get k, sb.get k with
            | some va, some vb =>
              some (if va.beqIgnoringMetadata vb = true then acc
                else acc ++ [(k, LExpr.ite symExecLoc g va vb)])
            | none, none => some acc
            | _, _ => none) acc' ks = some diffs →
        (diffs.foldl (fun σ x => σ.update x.fst x.snd) sa).get x =
          (if x ∈ done ++ k :: ks then mergedVal g sa.get sb.get x else sa.get x) := by
      intro acc' hinv' hf'
      rw [ih acc' diffs (done ++ [k]) hinv' hf' x, List.append_assoc, List.singleton_append]
    -- The step at `k`.
    revert hf
    cases hka : sa.get k with
    | none =>
      cases hkb : sb.get k with
      | none =>
        intro hf
        apply key acc _ hf
        intro y
        rw [hinv y]
        by_cases hy : y = k
        · subst hy; simp [mergedVal, hka, hkb]
        · simp [hy]
      | some vb => intro hf; simp at hf
    | some va =>
      cases hkb : sb.get k with
      | none => intro hf; simp at hf
      | some vb =>
        intro hf
        simp only [Option.bind_eq_bind, Option.bind_some] at hf
        by_cases hab : va.beqIgnoringMetadata vb = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hab)] at hf
          apply key acc _ hf
          intro y
          rw [hinv y]
          by_cases hy : y = k
          · subst hy
            simp [mergedVal, hka, hkb, hab]
          · simp [hy]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hab)] at hf
          apply key _ _ hf
          intro y
          rw [List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil]
          rw [IStore.get_update]
          simp only [RStore.update]
          by_cases hy : y = k
          · subst hy
            simp [mergedVal, hka, hkb, hab]
          · simp only [hy, ↓reduceIte]; rw [hinv y]
            simp [hy]

/-- Every merged value the comparison of two stores reports is `if g then va else vb`, with
    `va` and `vb` the values the two stores bind. -/
private theorem foldlM_diffs_mem {scfg : ExploreCfg} (g : Expression.Expr)
    (sa sb : @IStore Expression (symLang scfg)) :
    letI := symLang scfg
    ∀ (ks : List CoreIdent) (acc diffs : List (CoreIdent × Expression.Expr)),
      (∀ p ∈ acc, ∃ va vb, sa.get p.1 = some va ∧ sb.get p.1 = some vb ∧
        p.2 = LExpr.ite symExecLoc g va vb) →
      List.foldlM
        (fun acc k =>
          match sa.get k, sb.get k with
          | some va, some vb =>
            some (if va.beqIgnoringMetadata vb = true then acc
              else acc ++ [(k, LExpr.ite symExecLoc g va vb)])
          | none, none => some acc
          | _, _ => none) acc ks = some diffs →
      ∀ p ∈ diffs, ∃ va vb, sa.get p.1 = some va ∧ sb.get p.1 = some vb ∧
        p.2 = LExpr.ite symExecLoc g va vb := by
  letI := symLang scfg
  intro ks
  induction ks with
  | nil =>
    intro acc diffs hacc hf
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hf
    exact hf ▸ hacc
  | cons k ks ih =>
    intro acc diffs hacc hf
    simp only [List.foldlM_cons] at hf
    revert hf
    cases hka : sa.get k with
    | none =>
      cases hkb : sb.get k with
      | none => intro hf; exact ih acc diffs hacc hf
      | some vb => intro hf; simp at hf
    | some va =>
      cases hkb : sb.get k with
      | none => intro hf; simp at hf
      | some vb =>
        intro hf
        simp only [Option.bind_eq_bind, Option.bind_some] at hf
        split at hf
        · exact ih acc diffs hacc hf
        · refine ih _ diffs (fun p hp => ?_) hf
          rcases List.mem_append.1 hp with hp | hp
          · exact hacc p hp
          · simp only [List.mem_singleton] at hp
            subst hp
            exact ⟨va, vb, hka, hkb, rfl⟩

/-- At a merge, each variable that both branches bind keeps its value when the branches agree
    on it (ignoring source locations), and becomes `if guard then va else vb` when they don't.
    Both stores must start from the same base store, as every path of one run does. -/
theorem mergeEnvs_store {scfg : ExploreCfg} {j : Join}
    {ea eb em : @IEnv Expression (symLang scfg)} {sa sb st : PathState}
    {ds : List (CoreIdent × Expression.Expr)}
    (h : mergeEnvs j ea eb sa sb = some (em, st, ds)) :
    letI := symLang scfg
    ea.store.base = eb.store.base →
    ∀ {x : CoreIdent} {va vb : Expression.Expr},
    ea.store.get x = some va → eb.store.get x = some vb →
      em.store.get x = some (if va.beqIgnoringMetadata vb = true then va
        else LExpr.ite symExecLoc j.guard va vb) := by
  letI := symLang scfg
  intro hbase x va vb hxa hxb
  obtain ⟨diffs, hd, rfl, -, -⟩ := mergeEnvs_some h
  have hfold := foldlM_diffs j.guard ea.store eb.store _ [] diffs []
    (by intro y; simp) hd x
  simp only [List.nil_append] at hfold
  show (diffs.foldl (fun σ x => σ.update x.fst x.snd) ea.store).get x = _
  rw [hfold]
  split
  · simp [mergedVal, hxa, hxb]
  · -- `x` was written in neither branch: both read the shared base.
    rename_i hx
    -- `x` is in neither branch's keys: those only `wb` has are the ones `wa` lacks.
    rw [List.mem_append, List.mem_filter] at hx
    have hwa : x ∉ ea.store.writes.keys := fun h => hx (Or.inl h)
    have hna : InterpLang.writesFind? ea.store.writes x = none := by
      show StoreWrites.find? _ _ = none
      unfold StoreWrites.find?
      exact Std.TreeMap.getElem?_eq_none (fun h => hwa (Std.TreeMap.mem_keys.2 h))
    have hnb : InterpLang.writesFind? eb.store.writes x = none := by
      show StoreWrites.find? _ _ = none
      unfold StoreWrites.find?
      refine Std.TreeMap.getElem?_eq_none (fun h => hx (Or.inr ⟨Std.TreeMap.mem_keys.2 h, ?_⟩))
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      exact fun hc => hwa (Std.TreeMap.mem_keys.2 (Std.TreeMap.contains_iff_mem.1 hc))
    have hab : va = vb := by
      simp only [IStore.get, hna, hnb] at hxa hxb
      rw [hbase] at hxa
      rw [hxa] at hxb
      exact Option.some.inj hxb
    subst hab
    simp [LExpr.beqIgnoringMetadata_refl va, hxa]

/-- When both branches bind `x`, to `va` and `vb`, under every model the merged value of `x`
    denotes `va` where the guard holds and `vb` where it doesn't. -/
theorem mergeEnvs_store_denote {scfg : ExploreCfg} {j : Join}
    {ea eb em : @IEnv Expression (symLang scfg)} {sa sb st : PathState}
    {ds : List (CoreIdent × Expression.Expr)}
    (h : mergeEnvs j ea eb sa sb = some (em, st, ds)) :
    letI := symLang scfg
    ea.store.base = eb.store.base →
    ∀ {x : CoreIdent} {va vb : Expression.Expr},
    ea.store.get x = some va → eb.store.get x = some vb →
    ∀ (tc : TyConstrInterp) (op : OpInterp tc) (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal)
      {τ : LMonoTy} (hg : LExpr.HasTypeA [] j.guard .bool)
      (ha : LExpr.HasTypeA [] va τ) (hb : LExpr.HasTypeA [] vb τ),
    ∃ v, em.store.get x = some v ∧
      ∃ hv : LExpr.HasTypeA [] v τ,
        LExpr.denote tc op fv vt .nil v τ hv =
          bif LExpr.denote tc op fv vt .nil j.guard .bool hg
          then LExpr.denote tc op fv vt .nil va τ ha
          else LExpr.denote tc op fv vt .nil vb τ hb := by
  intro hbase x va vb hxa hxb tc op fv vt τ hg ha hb
  have hx := mergeEnvs_store h hbase hxa hxb
  refine ⟨_, hx, ?_⟩
  by_cases hab : va.beqIgnoringMetadata vb = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hab)]
    refine ⟨ha, ?_⟩
    have hmod : LExpr.eqModuloMeta va vb = true :=
      (LExpr.beq_eq va.eraseMetadata vb.eraseMetadata).mpr
        (LExpr.eraseMetadata_eq_of_beqIgnoringMetadata hab)
    rw [← eqModuloMeta_true_implies_denote_eq tc op fv vt .nil ha hb hmod]
    cases LExpr.denote tc op fv vt .nil j.guard .bool hg <;> rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hab)]
    exact ⟨.ite hg ha hb, denote_ite .nil hg ha hb _⟩

/-- The entries `guardEntries` returns are those of `own`, each under `wrap`. -/
private theorem guardEntries_mem (wrap : Expression.Expr → Expression.Expr)
    (own : List PCEntry) (q : PCEntry) :
    q ∈ guardEntries wrap own ↔ ∃ p ∈ own, q = (p.1, wrap p.2.1, p.2.2) := by
  simp only [guardEntries, List.mem_map]
  exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, h.symm⟩, fun ⟨p, hp, h⟩ => ⟨p, hp, h.symm⟩⟩

/-- The merged path condition, for branches whose path conditions have the shape merging relies
    on: each branch's own entries under the guard (`guardEntries`), then the shared prefix. -/
private theorem mergeEnvs_pc_eq {scfg : ExploreCfg} {j : Join}
    {ea eb em : @IEnv Expression (symLang scfg)} {sa sb st : PathState}
    {ds : List (CoreIdent × Expression.Expr)}
    (h : mergeEnvs j ea eb sa sb = some (em, st, ds))
    {ownA ownB base : List PCEntry} {la lb : String} {ma mb : MetaData Expression}
    (hpa : sa.pc = ownA ++ (la, j.guard, ma) :: base)
    (hpb : sb.pc = ownB ++ (lb, negate j.guard, mb) :: base)
    (hlen : base.length = j.basePcLen) :
    st.pc = guardEntries (LExpr.ite symExecLoc j.guard Core.true ·) ownB ++
      guardEntries (LExpr.ite symExecLoc j.guard · Core.true) ownA ++ base := by
  obtain ⟨_, _, _, rfl, -⟩ := mergeEnvs_some h
  have own : ∀ (o : List PCEntry) (l : String) (g : Expression.Expr) (md : MetaData Expression),
      (List.take ((o ++ (l, g, md) :: base).length - j.basePcLen)
        (o ++ (l, g, md) :: base)).dropLast = o ∧
      List.drop ((o ++ (l, g, md) :: base).length - j.basePcLen) (o ++ (l, g, md) :: base) =
        base := by
    intro o l g md
    have e : o ++ (l, g, md) :: base = (o ++ [(l, g, md)]) ++ base := by simp
    have hl : (o ++ [(l, g, md)]).length = (o ++ [(l, g, md)] ++ base).length - j.basePcLen := by
      simp only [List.length_append, List.length_singleton, ← hlen]; omega
    rw [e, List.take_left' hl, List.drop_left' hl, List.dropLast_concat]
    exact ⟨rfl, rfl⟩
  obtain ⟨hoa, hba⟩ := own ownA la j.guard ma
  obtain ⟨hob, -⟩ := own ownB lb (negate j.guard) mb
  simp only [hpa, hpb, hoa, hba, hob]

/-- If the merged path condition holds under a model, the guard holds and the then-branch's path
    condition does, or the guard fails and the else-branch's does. This needs the model's truth
    predicate to respect `negate` (`NegSound`) and `if`; the form of the two path conditions it
    relies on, `mergeEnvs` checks (`mergeEnvs_shape`). -/
private theorem mergeEnvs_pc_of_shape {scfg : ExploreCfg} {j : Join}
    {ea eb em : @IEnv Expression (symLang scfg)} {sa sb st : PathState}
    {ds : List (CoreIdent × Expression.Expr)}
    (h : mergeEnvs j ea eb sa sb = some (em, st, ds))
    {holds : Expression.Expr → Prop} (hneg : NegSound holds)
    (hite : ∀ g t e,
      holds (LExpr.ite symExecLoc g t e) ↔ (holds g ∧ holds t) ∨ (¬ holds g ∧ holds e))
    {ownA ownB base : List PCEntry} {la lb : String} {ma mb : MetaData Expression}
    (hpa : sa.pc = ownA ++ (la, j.guard, ma) :: base)
    (hpb : sb.pc = ownB ++ (lb, negate j.guard, mb) :: base)
    (hlen : base.length = j.basePcLen) :
    PCHolds holds st →
      (holds j.guard ∧ PCHolds holds sa) ∨ (¬ holds j.guard ∧ PCHolds holds sb) := by
  have hst := mergeEnvs_pc_eq h hpa hpb hlen
  intro hm
  have inSt : ∀ p, p ∈ st.pc → holds p.2.1 := hm
  rw [hst] at inSt
  by_cases hg : holds j.guard
  · refine Or.inl ⟨hg, ?_⟩
    intro p hp
    rw [hpa] at hp
    rcases List.mem_append.1 hp with hp | hp
    · have hw := (guardEntries_mem (LExpr.ite symExecLoc j.guard · Core.true) ownA
        (p.1, LExpr.ite symExecLoc j.guard p.2.1 Core.true, p.2.2)).2 ⟨p, hp, rfl⟩
      have := inSt _ (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr hw))))
      rcases (hite _ _ _).1 this with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd hg h
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hg
      · exact inSt p (List.mem_append.2 (Or.inr hp))
  · refine Or.inr ⟨hg, ?_⟩
    intro p hp
    rw [hpb] at hp
    rcases List.mem_append.1 hp with hp | hp
    · have hw := (guardEntries_mem (LExpr.ite symExecLoc j.guard Core.true ·) ownB
        (p.1, LExpr.ite symExecLoc j.guard Core.true p.2.1, p.2.2)).2 ⟨p, hp, rfl⟩
      have := inSt _ (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl hw))))
      rcases (hite _ _ _).1 this with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h hg
      · exact h
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact (hneg _).2 hg
      · exact inSt p (List.mem_append.2 (Or.inr hp))

/-- The merged path condition holds under a model when the guard and the then-branch's path
    condition hold, or the guard fails and the else-branch's holds. -/
private theorem mergeEnvs_pc_of_branch_of_shape {scfg : ExploreCfg} {j : Join}
    {ea eb em : @IEnv Expression (symLang scfg)} {sa sb st : PathState}
    {ds : List (CoreIdent × Expression.Expr)}
    (h : mergeEnvs j ea eb sa sb = some (em, st, ds))
    {holds : Expression.Expr → Prop}
    (hite : ∀ g t e,
      holds (LExpr.ite symExecLoc g t e) ↔ (holds g ∧ holds t) ∨ (¬ holds g ∧ holds e))
    (htrue : holds Core.true)
    {ownA ownB base : List PCEntry} {la lb : String} {ma mb : MetaData Expression}
    (hpa : sa.pc = ownA ++ (la, j.guard, ma) :: base)
    (hpb : sb.pc = ownB ++ (lb, negate j.guard, mb) :: base)
    (hlen : base.length = j.basePcLen) :
    (holds j.guard ∧ PCHolds holds sa) ∨ (¬ holds j.guard ∧ PCHolds holds sb) →
      PCHolds holds st := by
  have hst := mergeEnvs_pc_eq h hpa hpb hlen
  rintro (⟨hg, ha⟩ | ⟨hg, hb⟩) p hp
  · rw [hst] at hp
    rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hq | hq
      · obtain ⟨q, -, rfl⟩ := (guardEntries_mem _ ownB p).1 hq
        exact (hite _ _ _).2 (Or.inl ⟨hg, htrue⟩)
      · obtain ⟨q, hq', rfl⟩ := (guardEntries_mem _ ownA p).1 hq
        exact (hite _ _ _).2
          (Or.inl ⟨hg, ha q (by rw [hpa]; exact List.mem_append.2 (Or.inl hq'))⟩)
    · exact ha p (by rw [hpa]; exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ hp)))
  · rw [hst] at hp
    rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hq | hq
      · obtain ⟨q, hq', rfl⟩ := (guardEntries_mem _ ownB p).1 hq
        exact (hite _ _ _).2
          (Or.inr ⟨hg, hb q (by rw [hpb]; exact List.mem_append.2 (Or.inl hq'))⟩)
      · obtain ⟨q, -, rfl⟩ := (guardEntries_mem _ ownA p).1 hq
        exact (hite _ _ _).2 (Or.inr ⟨hg, htrue⟩)
    · exact hb p (by rw [hpb]; exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ hp)))

/-- `isNegationOf ng g` holds only when `ng` is `negate g`. -/
private theorem isNegationOf_eq {ng g : Expression.Expr} (h : isNegationOf ng g = true) :
    ng = negate g := by
  unfold isNegationOf at h
  split at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hc, hm⟩, ht⟩, he⟩ := h
    rw [ptrFastEq_eq hc, ptrFastEq_eq hm, ptrFastEq_eq ht, ptrFastEq_eq he]
    rfl
  · cases h

/-- A merge succeeds only on branches whose path conditions have the form merging relies on:
    the then-branch's is its own entries, then the guard, then a prefix `base` of length
    `j.basePcLen`; the else-branch's is its own entries, then the guard's negation, then the same
    `base` (`mergeShapeOk`). -/
theorem mergeEnvs_shape {scfg : ExploreCfg} {j : Join}
    {ea eb em : @IEnv Expression (symLang scfg)} {sa sb st : PathState}
    {ds : List (CoreIdent × Expression.Expr)}
    (h : mergeEnvs j ea eb sa sb = some (em, st, ds)) :
    ∃ (ownA ownB base : List PCEntry) (la lb : String) (ma mb : MetaData Expression),
      sa.pc = ownA ++ (la, j.guard, ma) :: base ∧ sb.pc = ownB ++ (lb, negate j.guard, mb) :: base ∧
      base.length = j.basePcLen := by
  unfold mergeEnvs at h
  split at h
  · cases h
  rename_i hc
  have hok : mergeShapeOk j sa sb = true := by
    cases hm : mergeShapeOk j sa sb
    · simp [hm] at hc
    · rfl
  unfold mergeShapeOk at hok
  generalize hda : sa.pc.drop (sa.pc.length - (j.basePcLen + 1)) = da at hok
  generalize hdb : sb.pc.drop (sb.pc.length - (j.basePcLen + 1)) = db at hok
  match da, db, hok with
  | (la, ga, ma) :: ba, (lb, gb, mb) :: bb, hok =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨hlen, hga⟩, hgb⟩, hbb⟩ := hok
    refine ⟨sa.pc.take (sa.pc.length - (j.basePcLen + 1)),
      sb.pc.take (sb.pc.length - (j.basePcLen + 1)), ba, la, lb, ma, mb, ?_, ?_, hlen⟩
    · rw [← ptrFastEq_eq hga, ← hda, List.take_append_drop]
    · rw [← isNegationOf_eq hgb, ptrFastEq_eq hbb, ← hdb, List.take_append_drop]
  | [], _, hok => simp at hok
  | _ :: _, [], hok => simp at hok

/-- If the merged path condition holds under a model, the guard and the then-branch's path
    condition hold, or the guard fails and the else-branch's holds. This needs the model's truth
    predicate to respect `negate` (`NegSound`) and `if`; the form of the two path conditions it
    relies on, `mergeEnvs` checks (`mergeEnvs_shape`). -/
theorem mergeEnvs_pc {scfg : ExploreCfg} {j : Join}
    {ea eb em : @IEnv Expression (symLang scfg)} {sa sb st : PathState}
    {ds : List (CoreIdent × Expression.Expr)}
    (h : mergeEnvs j ea eb sa sb = some (em, st, ds))
    {holds : Expression.Expr → Prop} (hneg : NegSound holds)
    (hite : ∀ g t e,
      holds (LExpr.ite symExecLoc g t e) ↔ (holds g ∧ holds t) ∨ (¬ holds g ∧ holds e)) :
    PCHolds holds st →
      (holds j.guard ∧ PCHolds holds sa) ∨ (¬ holds j.guard ∧ PCHolds holds sb) := by
  obtain ⟨_, _, _, _, _, _, _, hpa, hpb, hlen⟩ := mergeEnvs_shape h
  exact mergeEnvs_pc_of_shape h hneg hite hpa hpb hlen

/-- The merged path condition holds under a model when the guard and the then-branch's path
    condition hold, or the guard fails and the else-branch's holds. This
    needs the model's truth predicate to respect `if` and `true`. -/
theorem mergeEnvs_pc_of_branch {scfg : ExploreCfg} {j : Join}
    {ea eb em : @IEnv Expression (symLang scfg)} {sa sb st : PathState}
    {ds : List (CoreIdent × Expression.Expr)}
    (h : mergeEnvs j ea eb sa sb = some (em, st, ds))
    {holds : Expression.Expr → Prop}
    (hite : ∀ g t e,
      holds (LExpr.ite symExecLoc g t e) ↔ (holds g ∧ holds t) ∨ (¬ holds g ∧ holds e))
    (htrue : holds Core.true) :
    (holds j.guard ∧ PCHolds holds sa) ∨ (¬ holds j.guard ∧ PCHolds holds sb) →
      PCHolds holds st := by
  obtain ⟨_, _, _, _, _, _, _, hpa, hpb, hlen⟩ := mergeEnvs_shape h
  exact mergeEnvs_pc_of_branch_of_shape h hite htrue hpa hpb hlen

/-- One naming step either leaves the store, the definitions, the counter and the named values
    alone (a function-typed or untyped value; only the unnamed count may change), binds the
    variable to the symbol of a value named earlier at the join that equals its value up to
    source locations, or binds it to a fresh symbol numbered `k0` and defines that symbol. -/
private theorem nameJoinStep_cases {scfg : ExploreCfg}
    (ta tb : Std.TreeMap CoreIdent LMonoTy identCmp)
    (σ0 : @IStore Expression (symLang scfg)) (d0 : List Def)
    (k0 u0 : Nat) (n0 : List (Expression.Expr × Expression.Expr)) (x : CoreIdent)
    (v : Expression.Expr) :
    letI := symLang scfg
    let r := nameJoinStep (scfg := scfg) ta tb (σ0, d0, k0, u0, n0) (x, v)
    (r.1 = σ0 ∧ r.2.1 = d0 ∧ r.2.2.1 = k0 ∧ r.2.2.2.2 = n0) ∨
    (∃ v' s, (v', s) ∈ n0 ∧ v'.beqIgnoringMetadata v = true ∧
      r = (σ0.update x s, d0, k0, u0, n0)) ∨
    (∃ ty, r = (σ0.update x (mkSym scfg.pre k0 ty x.name),
      { sym := mkSym scfg.pre k0 ty x.name, value := v, idx := k0 } :: d0, k0 + 1,
      u0, (v, mkSym scfg.pre k0 ty x.name) :: n0)) := by
  letI := symLang scfg
  simp only [nameJoinStep]
  repeat' split
  all_goals first
    | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    | exact Or.inr (Or.inr ⟨_, rfl⟩)
    | exact Or.inr (Or.inl ⟨_, _, List.mem_of_find?_eq_some ‹List.find? _ n0 = some _›,
        by have h := List.find?_some ‹List.find? _ n0 = some _›
           simp only [Bool.and_eq_true] at h
           exact h.1, rfl⟩)

/-- What naming a join's merged values does, from store `σ0`, definitions `d0`, counter `k0`
    and values `n0` named so far (each defined in `d0`): it adds definitions `new` in front of
    `d0`, each `s := v` for the merged value `v` of some variable of `ds` and a symbol `s`
    numbered from `k0` up to below the final count; and each variable keeps its value or is bound
    to a symbol the final definitions define as a value equal to its merged value up to source
    locations. -/
private theorem nameJoinStep_fold {scfg : ExploreCfg}
    (ta tb : Std.TreeMap CoreIdent LMonoTy identCmp)
    (ds : List (CoreIdent × Expression.Expr)) :
    letI := symLang scfg
    ∀ (σ0 : IStore Expression) (d0 : List Def) (k0 u0 : Nat)
      (n0 : List (Expression.Expr × Expression.Expr)),
    (∀ p ∈ n0, ∃ i, ({ sym := p.2, value := p.1, idx := i } : Def) ∈ d0) →
    let r := ds.foldl (nameJoinStep (scfg := scfg) ta tb) (σ0, d0, k0, u0, n0)
    ∃ new : List Def,
      r.2.1 = new ++ d0 ∧ k0 ≤ r.2.2.1 ∧
      (∀ d ∈ new, ∃ x v ty k, (x, v) ∈ ds ∧ k0 ≤ k ∧ k < r.2.2.1 ∧
        d = { sym := mkSym scfg.pre k ty x.name, value := v, idx := k }) ∧
      (∀ y, r.1.get y = σ0.get y ∨
        ∃ s v v' i, r.1.get y = some s ∧ (y, v) ∈ ds ∧ v'.beqIgnoringMetadata v = true ∧
          ({ sym := s, value := v', idx := i } : Def) ∈ r.2.1) := by
  letI := symLang scfg
  induction ds with
  | nil => intro σ0 d0 k0 u0 n0 _; exact ⟨[], rfl, Nat.le_refl _, by simp, fun _ => Or.inl rfl⟩
  | cons p ds ih =>
    intro σ0 d0 k0 u0 n0 hn
    obtain ⟨x, v⟩ := p
    simp only [List.foldl_cons]
    generalize hr0 : nameJoinStep (scfg := scfg) ta tb (σ0, d0, k0, u0, n0) (x, v) = r0
    have hc := nameJoinStep_cases (scfg := scfg) ta tb σ0 d0 k0 u0 n0 x v
    simp only [hr0] at hc
    rcases hc with ⟨h1, h2, h3, h4⟩ | ⟨v', s, hm, hb, hr⟩ | ⟨ty, hr⟩
    · have hr : r0 = (σ0, d0, k0, r0.2.2.2.1, n0) := by
        obtain ⟨a, b, c, d, e⟩ := r0
        simp only at h1 h2 h3 h4 ⊢
        rw [h1, h2, h3, h4]
      rw [hr]
      obtain ⟨new, e1, e2, e3, e4⟩ := ih σ0 d0 k0 _ n0 hn
      refine ⟨new, e1, e2, ?_, ?_⟩
      · intro d hd
        obtain ⟨x', v'', ty, k, hm', hk1, hk2, he⟩ := e3 d hd
        exact ⟨x', v'', ty, k, List.mem_cons_of_mem _ hm', hk1, hk2, he⟩
      · intro y
        rcases e4 y with h | ⟨s', w, w', i', hs, hm', hb', hd⟩
        · exact Or.inl h
        · exact Or.inr ⟨s', w, w', i', hs, List.mem_cons_of_mem _ hm', hb', hd⟩
    · rw [hr]
      obtain ⟨new, e1, e2, e3, e4⟩ := ih (σ0.update x s) d0 k0 u0 n0 hn
      refine ⟨new, e1, e2, ?_, ?_⟩
      · intro d hd
        obtain ⟨x', v'', ty, k, hm', hk1, hk2, he⟩ := e3 d hd
        exact ⟨x', v'', ty, k, List.mem_cons_of_mem _ hm', hk1, hk2, he⟩
      · intro y
        rcases e4 y with h | ⟨s', w, w', i', hs, hm', hb', hd⟩
        · rw [IStore.get_update] at h
          by_cases hy : y = x
          · subst hy
            obtain ⟨i, hi⟩ := hn _ hm
            refine Or.inr ⟨s, v, v', i, ?_, List.mem_cons_self, hb, ?_⟩
            · rw [h]; simp [RStore.update]
            · rw [e1]; exact List.mem_append_right _ hi
          · left; rw [h]; simp [RStore.update, hy]
        · exact Or.inr ⟨s', w, w', i', hs, List.mem_cons_of_mem _ hm', hb', hd⟩
    · rw [hr]
      generalize hsym : mkSym scfg.pre k0 ty x.name = sym
      have hn' : ∀ p ∈ (v, sym) :: n0, ∃ i,
          ({ sym := p.2, value := p.1, idx := i } : Def) ∈
            ({ sym := sym, value := v, idx := k0 } : Def) :: d0 := by
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨k0, List.mem_cons_self⟩
        · obtain ⟨i, hi⟩ := hn p hp; exact ⟨i, List.mem_cons_of_mem _ hi⟩
      obtain ⟨new, e1, e2, e3, e4⟩ := ih (σ0.update x sym)
        ({ sym := sym, value := v, idx := k0 } :: d0) (k0 + 1) u0 ((v, sym) :: n0) hn'
      refine ⟨new ++ [{ sym := sym, value := v, idx := k0 }], by simp [e1], by omega, ?_, ?_⟩
      · intro d hd
        rcases List.mem_append.1 hd with hd | hd
        · obtain ⟨x', v'', ty', k, hm', hk1, hk2, he⟩ := e3 d hd
          exact ⟨x', v'', ty', k, List.mem_cons_of_mem _ hm', by omega, hk2, he⟩
        · rw [List.mem_singleton] at hd
          exact ⟨x, v, ty, k0, List.mem_cons_self, Nat.le_refl _, by omega, by rw [hd, hsym]⟩
      · intro y
        rcases e4 y with h | ⟨s', w, w', i', hs, hm', hb', hd⟩
        · rw [IStore.get_update] at h
          by_cases hy : y = x
          · subst hy
            refine Or.inr ⟨sym, v, v, k0, ?_, List.mem_cons_self,
              LExpr.beqIgnoringMetadata_refl v, ?_⟩
            · rw [h]; simp [RStore.update]
            · rw [e1]; exact List.mem_append_right _ List.mem_cons_self
          · left; rw [h]; simp [RStore.update, hy]
        · exact Or.inr ⟨s', w, w', i', hs, List.mem_cons_of_mem _ hm', hb', hd⟩

/-- Naming a join's merged values (`nameJoinValues`) adds definitions `new` in front of the
    path's definitions, sets the path's counter to the new one, and keeps the rest of the path
    state but its memo, the path condition included; the counter only grows: each definition is
    `s := v` for the merged value `v` of a variable of `ds` and a fresh symbol `s`
    (`ExploreCfg.pre`, numbered from `next` up to below the new counter); each variable keeps
    its value, or is bound to a symbol the new definitions define as a value equal to its merged
    value up to source locations. -/
theorem nameJoinValues_spec {scfg : ExploreCfg} (next : Nat)
    (ta tb : Std.TreeMap CoreIdent LMonoTy identCmp)
    (ds : List (CoreIdent × Expression.Expr)) (env : @IEnv Expression (symLang scfg))
    (st : PathState) :
    letI := symLang scfg
    let r := nameJoinValues next ta tb ds env st
    ∃ new : List Def,
      r.2.1 = { st with defs := new ++ st.defs, next := r.2.2.2, memo := r.2.1.memo } ∧
        next ≤ r.2.2.2 ∧
      r.1 = { env with store := r.1.store } ∧
      (∀ d ∈ new, ∃ x v ty k, (x, v) ∈ ds ∧ next ≤ k ∧ k < r.2.2.2 ∧
        d = { sym := mkSym scfg.pre k ty x.name, value := v, idx := k }) ∧
      (∀ y, r.1.store.get y = env.store.get y ∨
        ∃ s v v' i, r.1.store.get y = some s ∧ (y, v) ∈ ds ∧
          v'.beqIgnoringMetadata v = true ∧
          ({ sym := s, value := v', idx := i } : Def) ∈ r.2.1.defs) := by
  letI := symLang scfg
  obtain ⟨new, h1, h2, h3, h4⟩ :=
    nameJoinStep_fold (scfg := scfg) ta tb ds env.store st.defs next 0 [] (by simp)
  refine ⟨new, ?_, h2, rfl, h3, ?_⟩
  · simp only [nameJoinValues]
    rw [h1]
  · simpa only [nameJoinValues] using h4

/-- The name `mkSym pre k _ name` gives the `k`-th symbol for the variable `name`. -/
@[expose] def symIdent (pre : String) (k : Nat) (name : String) : CoreIdent :=
  ⟨if name.isEmpty then pre ++ toString k else pre ++ name ++ "_" ++ toString k, ()⟩

/-- `mkSym` is the free variable named `symIdent`, annotated with its type. -/
theorem mkSym_eq (pre : String) (k : Nat) (ty : LMonoTy) (name : String) :
    mkSym pre k ty name = .read symExecLoc (symIdent pre k name) (some ty) := rfl

/-- `takeWhile p` takes a list whose elements all pass `p` whole, then what it takes of the
    rest. -/
private theorem takeWhile_append_all {α : Type} {p : α → Bool} {l₁ l₂ : List α}
    (h : ∀ c ∈ l₁, p c = true) : (l₁ ++ l₂).takeWhile p = l₁ ++ l₂.takeWhile p := by
  induction l₁ with
  | nil => rfl
  | cons c l ih =>
    simp only [List.cons_append, List.takeWhile_cons, h c List.mem_cons_self, ↓reduceIte,
      ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]

/-- The name of `symIdent pre k name` is `pre` followed by text whose part after the last `_` is
    the digits of `k`. -/
private theorem symIdent_digits (pre : String) (k : Nat) (name : String) :
    ∃ l, (symIdent pre k name).name.toList = pre.toList ++ l ∧
      l.reverse.takeWhile (· != '_') = (Nat.toDigits 10 k).reverse := by
  have hd : ∀ c ∈ (Nat.toDigits 10 k).reverse, (c != '_') = true := by
    intro c hc
    have hud := Nat.underscore_not_in_toDigits (n := k)
    simp only [List.mem_reverse] at hc
    simp only [bne_iff_ne, ne_eq]
    rintro rfl; exact hud hc
  unfold symIdent
  split
  · refine ⟨Nat.toDigits 10 k, by simp [String.toList_append, Nat.toList_repr], ?_⟩
    simpa using takeWhile_append_all (l₂ := []) hd
  · refine ⟨name.toList ++ '_' :: Nat.toDigits 10 k,
      by simp [String.toList_append, Nat.toList_repr], ?_⟩
    rw [List.reverse_append, List.reverse_cons, List.append_assoc, takeWhile_append_all hd]
    simp

/-- A symbol's name determines its number: `mkSym` names stay apart across numbers, whatever the
    variable names. -/
theorem symIdent_index_inj (pre : String) :
    ∀ j k a b, symIdent pre j a = symIdent pre k b → j = k := by
  intro j k a b h
  obtain ⟨l₁, h₁, t₁⟩ := symIdent_digits pre j a
  obtain ⟨l₂, h₂, t₂⟩ := symIdent_digits pre k b
  have hl : l₁ = l₂ := by
    have hc := congrArg (fun x : CoreIdent => x.name.toList) h
    rw [h₁, h₂] at hc
    exact List.append_cancel_left hc
  subst hl
  have hdig : Nat.toDigits 10 j = Nat.toDigits 10 k := by
    have := t₁.symm.trans t₂
    simpa using this
  apply Nat.repr_injective
  apply String.ext
  simp [Nat.toList_repr, hdig]

/-! ## Naming a join's merged values keeps their meaning -/

/-- `x` is the name of a symbol with prefix `pre` numbered at least `n`
    (`symIdent pre k name`, `k ≥ n`). -/
def SymFrom (pre : String) (n : Nat) (x : CoreIdent) : Prop :=
  ∃ k, n ≤ k ∧ ∃ name, x = symIdent pre k name

/-- `e` mentions no symbol with prefix `pre` numbered at least `n` (`SymFrom`). -/
def NoSymFrom (pre : String) (n : Nat) (e : Expression.Expr) : Prop :=
  ∀ p ∈ LExpr.freeVars e, ¬ SymFrom pre n p.1

/-- `NoSymFrom` holds for every larger bound. -/
theorem NoSymFrom.mono {pre : String} {n m : Nat} {e : Expression.Expr} (h : NoSymFrom pre n e)
    (hnm : n ≤ m) : NoSymFrom pre m e :=
  fun p hp ⟨k, hk, name, he⟩ => h p hp ⟨k, Nat.le_trans hnm hk, name, he⟩

/-- Every entry of the path condition `pc` denotes `true` under the model `M` and the valuation
    `σ` (`LExpr.denoteEval`). -/
def PCTrue (M : ModeledFactory CoreLParams) (σ : ValStore CoreLParams)
    (pc : List PCEntry) : Prop :=
  ∀ p ∈ pc, p.2.1.denoteEval M σ = some (SemValue.ofBool M.model.tcInterp true)

/-- Every definition of `defs` holds under the model `M` and the valuation `σ`: its value
    denotes, and its symbol denotes the same. -/
def DefsTrue (M : ModeledFactory CoreLParams) (σ : ValStore CoreLParams) (defs : List Def) :
    Prop :=
  ∀ d ∈ defs, ∃ w, d.value.denoteEval M σ = some w ∧ d.sym.denoteEval M σ = some w

/-- Expressions equal up to source locations have the same denotation. -/
private theorem denoteEval_of_beqIgnoringMetadata {M : ModeledFactory CoreLParams}
    {σ : ValStore CoreLParams} {a b : Expression.Expr} (h : a.beqIgnoringMetadata b = true) :
    a.denoteEval M σ = b.denoteEval M σ := by
  rw [← LExpr.denoteEval_replaceMetadata M σ (fun _ => default) a,
    ← LExpr.denoteEval_replaceMetadata M σ (fun _ => default) b,
    LExpr.replaceMetadata_const_of_beq default h]

/-- A symbol numbered `j` is not a symbol numbered at least `k > j` (`symIdent_index_inj`). -/
private theorem noSymFrom_mkSym {pre : String} {j k : Nat} (hjk : j < k)
    (ty : LMonoTy) (name : String) : NoSymFrom pre k (mkSym pre j ty name) := by
  intro p hp ⟨k', hk', name', he⟩
  simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at hp
  subst hp
  have := symIdent_index_inj pre _ _ _ _ he
  omega

/-- What naming keeps along the fold, for the valuation `σ'` that extends `σ` by the symbols
    named so far: the counter `k` is at least `next`; `σ'` agrees with `σ` except on the
    symbols numbered from `next` to below `k`; every definition is true under `σ'` and its
    symbol and value mention no symbol numbered `k` or more; each named value's symbol,
    numbered below `k`, denotes under `σ'` what the value denotes under `σ`; and each value
    the store holds mentions no symbol numbered `k` or more and denotes under `σ'` what the
    variable's value in `env0` denotes under `σ`. -/
private def NameInv {scfg : ExploreCfg} (M : ModeledFactory CoreLParams)
    (σ σ' : ValStore CoreLParams) (next : Nat) (env0 : @IEnv Expression (symLang scfg))
    (acc : NameAcc scfg) : Prop :=
  letI := symLang scfg
  next ≤ acc.2.2.1 ∧
  (∀ x, ¬ (∃ j, next ≤ j ∧ j < acc.2.2.1 ∧ ∃ name, x = symIdent scfg.pre j name) →
    σ' x = σ x) ∧
  DefsTrue M σ' acc.2.1 ∧
  (∀ d ∈ acc.2.1, NoSymFrom scfg.pre acc.2.2.1 d.sym ∧ NoSymFrom scfg.pre acc.2.2.1 d.value) ∧
  (∀ q ∈ acc.2.2.2.2, q.2.denoteEval M σ' = q.1.denoteEval M σ ∧
    ∃ j, j < acc.2.2.1 ∧ ∃ ty name, q.2 = mkSym scfg.pre j ty name) ∧
  (∀ y w, acc.1.get y = some w → NoSymFrom scfg.pre acc.2.2.1 w ∧
    ∃ w0, env0.store.get y = some w0 ∧ w.denoteEval M σ' = w0.denoteEval M σ)

/-- Two valuations that agree on an expression's free variables give it the same
    denotation. -/
private theorem denoteEval_agree {M : ModeledFactory CoreLParams} {σ σ' : ValStore CoreLParams}
    {e : Expression.Expr} (h : ∀ p ∈ LExpr.freeVars e, σ p.1 = σ' p.1) :
    e.denoteEval M σ = e.denoteEval M σ' :=
  LExpr.denoteEval_congr e fun x ty hx => h (x, ty) hx

/-- An expression that mentions no symbol numbered `next` or more denotes the same under two
    valuations that agree off the symbols numbered from `next` to below `k`. -/
private theorem denoteEval_off {scfg : ExploreCfg} {M : ModeledFactory CoreLParams}
    {σ σ' : ValStore CoreLParams} {next k : Nat}
    (hag : ∀ x, ¬ (∃ j, next ≤ j ∧ j < k ∧ ∃ name, x = symIdent scfg.pre j name) → σ' x = σ x)
    {e : Expression.Expr} (he : NoSymFrom scfg.pre next e) :
    e.denoteEval M σ' = e.denoteEval M σ :=
  denoteEval_agree fun p hp => hag _ fun ⟨j, hj, _, name, hx⟩ => he p hp ⟨j, hj, name, hx⟩

/-- One naming step keeps `NameInv`, for a variable `x` whose value in `env0` is its merged
    value `v`, which denotes and mentions no symbol numbered `next` or more. -/
private theorem nameJoinStep_inv {scfg : ExploreCfg} {M : ModeledFactory CoreLParams}
    {σ : ValStore CoreLParams} {next : Nat} {env0 : @IEnv Expression (symLang scfg)}
    (ta tb : Std.TreeMap CoreIdent LMonoTy identCmp) (acc : NameAcc scfg) (x : CoreIdent)
    (v : Expression.Expr)
    (hx : (letI := symLang scfg; env0.store.get) x = some v)
    (hvf : NoSymFrom scfg.pre next v) (hvd : ∃ w, v.denoteEval M σ = some w)
    (σ' : ValStore CoreLParams) (h : NameInv M σ σ' next env0 acc) :
    ∃ σ'', NameInv M σ σ'' next env0 (nameJoinStep (scfg := scfg) ta tb acc (x, v)) := by
  letI := symLang scfg
  obtain ⟨σ0, d0, k0, u0, n0⟩ := acc
  obtain ⟨hk, hag, hdt, hdf, hnm, hst⟩ := h
  simp only at hk hag hdt hdf hnm hst
  have hvσ : v.denoteEval M σ' = v.denoteEval M σ := denoteEval_off hag hvf
  rcases nameJoinStep_cases (scfg := scfg) ta tb σ0 d0 k0 u0 n0 x v with
    ⟨h1, h2, h3, h4⟩ | ⟨v', s, hm, hb, hr⟩ | ⟨ty, hr⟩
  · refine ⟨σ', ?_⟩
    generalize nameJoinStep (scfg := scfg) ta tb (σ0, d0, k0, u0, n0) (x, v) = r at h1 h2 h3 h4
    obtain ⟨a, b, c, d, e⟩ := r
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    exact ⟨hk, hag, hdt, hdf, hnm, hst⟩
  · refine ⟨σ', ?_⟩
    rw [hr]
    obtain ⟨hs1, j, hj, ty, name, hsj⟩ := hnm _ hm
    simp only at hs1 hsj
    refine ⟨hk, hag, hdt, hdf, hnm, fun y w hy => ?_⟩
    rw [IStore.get_update] at hy
    by_cases hyx : y = x
    · subst hyx
      simp only [RStore.update, ↓reduceIte, Option.some.injEq] at hy
      subst hy
      refine ⟨by rw [hsj]; exact noSymFrom_mkSym hj ty name, v, hx, ?_⟩
      rw [hs1]
      exact denoteEval_of_beqIgnoringMetadata hb
    · simp only [RStore.update, hyx, ↓reduceIte] at hy
      exact hst y w hy
  · rw [hr]
    obtain ⟨w, hw⟩ := hvd
    let sx := symIdent scfg.pre k0 x.name
    let σ'' : ValStore CoreLParams := fun z => if z = sx then some w else σ' z
    have hsx : (mkSym scfg.pre k0 ty x.name).denoteEval M σ'' = some w := by
      rw [mkSym_eq]
      have hsxw : σ'' sx = some w := by simp [σ'', sx]
      exact LExpr.denoteEval_fvar hsxw (LExpr.denoteEval_tc hw)
    -- `σ''` agrees with `σ'` off the new symbol.
    have hoff : ∀ e : Expression.Expr, NoSymFrom scfg.pre k0 e →
        e.denoteEval M σ'' = e.denoteEval M σ' := by
      intro e he
      refine denoteEval_agree fun p hp => ?_
      have hne : p.1 ≠ sx := fun hpx => he p hp ⟨k0, Nat.le_refl _, x.name, hpx⟩
      simp [σ'', hne]
    have hvw : v.denoteEval M σ'' = some w := by rw [hoff v (hvf.mono hk), hvσ, hw]
    refine ⟨σ'', Nat.le_succ_of_le hk, fun z hz => ?_, fun d hd => ?_, fun d hd => ?_,
      fun q hq => ?_, fun y w' hy => ?_⟩
    · have hzs : z ≠ sx := fun hzs => hz ⟨k0, hk, Nat.lt_succ_self _, x.name, hzs⟩
      simp only [σ'', hzs, ↓reduceIte]
      exact hag z fun ⟨j, hj1, hj2, name, he⟩ => hz ⟨j, hj1, Nat.lt_succ_of_lt hj2, name, he⟩
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨w, hvw, hsx⟩
      · obtain ⟨w', h1, h2⟩ := hdt d hd
        exact ⟨w', (hoff _ (hdf d hd).2).trans h1, (hoff _ (hdf d hd).1).trans h2⟩
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨noSymFrom_mkSym (Nat.lt_succ_self k0) ty x.name,
          hvf.mono (Nat.le_succ_of_le hk)⟩
      · exact ⟨(hdf d hd).1.mono (Nat.le_succ _), (hdf d hd).2.mono (Nat.le_succ _)⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨hsx.trans hw.symm, k0, Nat.lt_succ_self _, ty, x.name, rfl⟩
      · obtain ⟨h1, j, hj, ty', name, hq2⟩ := hnm q hq
        refine ⟨?_, j, Nat.lt_succ_of_lt hj, ty', name, hq2⟩
        rw [hoff _ (hq2 ▸ noSymFrom_mkSym hj ty' name)]
        exact h1
    · rw [IStore.get_update] at hy
      by_cases hyx : y = x
      · subst hyx
        simp only [RStore.update, ↓reduceIte, Option.some.injEq] at hy
        subst hy
        exact ⟨noSymFrom_mkSym (Nat.lt_succ_self k0) ty y.name, v, hx, hsx.trans hw.symm⟩
      · simp only [RStore.update, hyx, ↓reduceIte] at hy
        obtain ⟨h1, w0, h2, h3⟩ := hst y w' hy
        exact ⟨h1.mono (Nat.le_succ _), w0, h2, (hoff _ h1).trans h3⟩

/-- **Naming a join's merged values keeps their meaning.** Every valuation `σ` under which the
    path condition and the definitions before naming are true (`PCTrue`, `DefsTrue`, under the
    model `M`) extends, giving each new symbol its definition's value, to a valuation `σ'` under
    which the path condition and the named definitions are true and each variable's named value
    denotes what its value in `env` denotes under `σ`; `σ'` agrees with `σ` except on the
    symbols numbered from `next` to below the new counter. Given:
    * the path condition, the definitions, the merged values and the values `env` holds mention
      no symbol of the run's prefix numbered `next` or more (`hpc`, `hdefs`, `hds`, `hstore`);
    * `env` holds each variable's merged value (`hdv`), and each merged value denotes under `σ`
      (`hden`). -/
theorem nameJoinValues_meaning {scfg : ExploreCfg} (next : Nat)
    (ta tb : Std.TreeMap CoreIdent LMonoTy identCmp) (ds : List (CoreIdent × Expression.Expr))
    (env : @IEnv Expression (symLang scfg)) (st : PathState) (M : ModeledFactory CoreLParams)
    (σ : ValStore CoreLParams)
    (hpc : ∀ p ∈ st.pc, NoSymFrom scfg.pre next p.2.1)
    (hdefs : ∀ d ∈ st.defs, NoSymFrom scfg.pre next d.sym ∧ NoSymFrom scfg.pre next d.value)
    (hds : ∀ d ∈ ds, NoSymFrom scfg.pre next d.2)
    (hstore : ∀ y w, (letI := symLang scfg; env.store.get) y = some w →
      NoSymFrom scfg.pre next w)
    (hdv : ∀ d ∈ ds, (letI := symLang scfg; env.store.get) d.1 = some d.2)
    (hden : ∀ d ∈ ds, ∃ w, d.2.denoteEval M σ = some w)
    (hσ : PCTrue M σ st.pc) (hσd : DefsTrue M σ st.defs) :
    let r := nameJoinValues next ta tb ds env st
    ∃ σ' : ValStore CoreLParams,
      (∀ x, ¬ (∃ j, next ≤ j ∧ j < r.2.2.2 ∧ ∃ name, x = symIdent scfg.pre j name) →
        σ' x = σ x) ∧
      PCTrue M σ' r.2.1.pc ∧ DefsTrue M σ' r.2.1.defs ∧
      ∀ y w, (letI := symLang scfg; r.1.store.get) y = some w →
        ∃ w0, (letI := symLang scfg; env.store.get) y = some w0 ∧
          w.denoteEval M σ' = w0.denoteEval M σ := by
  letI := symLang scfg
  have hfold : ∀ (l : List (CoreIdent × Expression.Expr)), (∀ d ∈ l, d ∈ ds) →
      ∀ (acc : NameAcc scfg) (σ' : ValStore CoreLParams), NameInv M σ σ' next env acc →
      ∃ σ'', NameInv M σ σ'' next env (l.foldl (nameJoinStep (scfg := scfg) ta tb) acc) := by
    intro l
    induction l with
    | nil => intro _ acc σ' h; exact ⟨σ', h⟩
    | cons d l ih =>
      intro hl acc σ' h
      obtain ⟨y, v⟩ := d
      have hd := hl _ List.mem_cons_self
      obtain ⟨σ'', h'⟩ := nameJoinStep_inv ta tb acc y v (hdv _ hd) (hds _ hd)
        (hden _ hd) σ' h
      exact ih (fun d hd' => hl d (List.mem_cons_of_mem _ hd')) _ σ'' h'
  obtain ⟨σ', hk, hag, hdt, _, _, hst⟩ := hfold ds (fun _ h => h)
    (env.store, st.defs, next, 0, []) σ
    ⟨Nat.le_refl _, fun _ _ => rfl, hσd, hdefs, by simp,
      fun y w hy => ⟨hstore y w hy, w, hy, rfl⟩⟩
  simp only [nameJoinValues]
  refine ⟨σ', hag, fun p hp => ?_, hdt, fun y w hy => (hst y w hy).2⟩
  rw [denoteEval_off hag (hpc p hp)]
  exact hσ p hp

/-- **Naming an assigned value keeps its meaning.** Every valuation `σ` under which the path
    condition and the definitions are true (`PCTrue`, `DefsTrue`, under the model `M`) extends,
    giving a new symbol its definition's value, to a valuation `σ'` under which the path
    condition and the definitions after naming are true and the value `nameValue` returns
    denotes what `v` denotes under `σ`; `σ'` agrees with `σ` except on the symbols numbered from
    the counter to below the new one. A value kept as it is and a symbol the memo returns need
    no new symbol; the memo's symbol is defined as a value equal to `v` up to metadata
    (`MemoSound`). Given:
    * the path condition, the definitions and `v` mention no symbol of the run's prefix
      numbered at the counter or more (`hpc`, `hdefs`, `hv`), and `v` denotes under `σ` (`hden`);
    * the memo records only definitions of the path (`hmemo`). -/
theorem nameValue_meaning (cfg : ExploreCfg) (x : CoreIdent) (v : Expression.Expr)
    (st : PathState) (M : ModeledFactory CoreLParams) (σ : ValStore CoreLParams)
    (hpc : ∀ p ∈ st.pc, NoSymFrom cfg.pre st.next p.2.1)
    (hdefs : ∀ d ∈ st.defs, NoSymFrom cfg.pre st.next d.sym ∧ NoSymFrom cfg.pre st.next d.value)
    (hv : NoSymFrom cfg.pre st.next v) (hden : ∃ w, v.denoteEval M σ = some w)
    (hmemo : MemoSound st.memo st.defs) (hσ : PCTrue M σ st.pc) (hσd : DefsTrue M σ st.defs) :
    ∀ o ∈ nameValue x v cfg st, ∃ σ' : ValStore CoreLParams,
      (∀ y, ¬ (∃ j, st.next ≤ j ∧ j < o.2.next ∧ ∃ name, y = symIdent cfg.pre j name) →
        σ' y = σ y) ∧
      PCTrue M σ' o.2.pc ∧ DefsTrue M σ' o.2.defs ∧
      ∃ t, o.1 = .ok t ∧ t.denoteEval M σ' = v.denoteEval M σ := by
  intro o ho
  rcases nameValue_spec x v cfg st with hn | ⟨_, t, -, hf, hn⟩ | ⟨ty, -, -, hn⟩ <;>
    rw [hn] at ho <;> simp only [List.mem_singleton] at ho <;> subst ho
  · exact ⟨σ, fun _ _ => rfl, hσ, hσd, v, rfl, rfl⟩
  · obtain ⟨v', i, hi, hb⟩ := hmemo.find? hf
    obtain ⟨w, hw1, hw2⟩ := hσd _ hi
    refine ⟨σ, fun _ _ => rfl, hσ, hσd, t, rfl, ?_⟩
    rw [hw2, ← hw1]
    exact denoteEval_of_beqIgnoringMetadata hb
  · obtain ⟨w, hw⟩ := hden
    let sx := symIdent cfg.pre st.next x.name
    let σ' : ValStore CoreLParams := fun z => if z = sx then some w else σ z
    have hsx : (mkSym cfg.pre st.next ty x.name).denoteEval M σ' = some w := by
      rw [mkSym_eq]
      have hsxw : σ' sx = some w := by simp [σ', sx]
      exact LExpr.denoteEval_fvar hsxw (LExpr.denoteEval_tc hw)
    -- `σ'` agrees with `σ` off the new symbol.
    have hoff : ∀ e : Expression.Expr, NoSymFrom cfg.pre st.next e →
        e.denoteEval M σ' = e.denoteEval M σ := by
      intro e he
      refine denoteEval_agree fun p hp => ?_
      have hne : p.1 ≠ sx := fun hpx => he p hp ⟨st.next, Nat.le_refl _, x.name, hpx⟩
      simp [σ', hne]
    refine ⟨σ', fun z hz => ?_, fun p hp => ?_, fun d hd => ?_, _, rfl, hsx.trans hw.symm⟩
    · have hzs : z ≠ sx := fun hzs => hz ⟨st.next, Nat.le_refl _, Nat.lt_succ_self _, x.name, hzs⟩
      simp only [σ', hzs, ↓reduceIte]
    · rw [hoff _ (hpc p hp)]
      exact hσ p hp
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨w, (hoff v hv).trans hw, hsx⟩
      · obtain ⟨w', h1, h2⟩ := hσd d hd
        exact ⟨w', (hoff _ (hdefs d hd).2).trans h1, (hoff _ (hdefs d hd).1).trans h2⟩

/-- A path condition with entries `defs` in front holds under a model iff the path condition
    without them does and so do the entries. -/
theorem pcHolds_append {holds : Expression.Expr → Prop} {st : PathState}
    {defs : List PCEntry} :
    PCHolds holds { st with pc := defs ++ st.pc } ↔
      PCHolds holds st ∧ ∀ d ∈ defs, holds d.2.1 := by
  simp only [PCHolds, List.mem_append]
  exact ⟨fun h => ⟨fun p hp => h p (Or.inr hp), fun d hd => h d (Or.inl hd)⟩,
    fun ⟨h1, h2⟩ p hp => hp.elim (h2 p) (h1 p)⟩

/-- Ending a path as infeasible is sound: if a step ends its path (`infeasibleStatus`), no model
    satisfies the path condition the step reached, for a model whose truth predicate holds of no
    literal `false`. So the path stands for no run, and dropping it loses no run's obligations. -/
theorem infeasibleStatus_sound {before : List PCEntry} {st : PathState}
    {s : NodeStatus} (h : infeasibleStatus before st = some s) {holds : Expression.Expr → Prop}
    (hfalse : ∀ c : Expression.Expr, LExpr.isFalse _ c = true → ¬ holds c) :
    ¬ PCHolds holds st := by
  intro hpc
  unfold infeasibleStatus at h
  split at h
  · rename_i l c md rest hst
    have hcl : holds c := hpc (l, c, md) (by rw [hst]; exact List.mem_cons_self ..)
    by_cases hf : LExpr.isFalse _ c = true
    · exact hfalse c hf hcl
    · simp [hf] at h
  · cases h

/-- A step's outcome that continues ends its path only as infeasible. -/
theorem infeasibleStatus_infeasible {before : List PCEntry} {st : PathState}
    {s : NodeStatus} (h : infeasibleStatus before st = some s) : ∃ l, s = .infeasible l := by
  unfold infeasibleStatus at h
  split at h
  · rename_i l c _ _ _
    refine ⟨l, ?_⟩
    split at h <;> simp_all
  · cases h

/-- Without a path limit, the explorer is never over it. -/
theorem overPathLimit_none {scfg : ExploreCfg} {C σ : Type} (h : scfg.maxPaths = none)
    (s : DState C σ) : overPathLimit (scfg := scfg) s = false := by
  simp [overPathLimit, h]

/-- A merge whose branches added no entry to the record of choices keeps the record from the
    fork. -/
theorem mergeChoices_nil (j : Join) (ma mb : List Choice)
    (ha : ma.length = j.baseChoices) (hb : mb.length = j.baseChoices) :
    mergeChoices j ma mb = ma := by
  simp [mergeChoices, ha, hb]

/-- A merge keeps the memo invariant: the then-branch's memo records definitions of its path,
    all of which the merged path keeps (`mergeDefs`), and the else-branch's own definitions it
    adds are kept too. -/
theorem mergeEnvs_memoSound {scfg : ExploreCfg} {j : Join}
    {ea eb em : @IEnv Expression (symLang scfg)} {sa sb st : PathState}
    {ds : List (CoreIdent × Expression.Expr)}
    (h : mergeEnvs j ea eb sa sb = some (em, st, ds)) (ha : MemoSound sa.memo sa.defs) :
    MemoSound st.memo st.defs := by
  obtain ⟨_, _, _, rfl, -⟩ := mergeEnvs_some h
  simp only [mergeMemo, mergeDefs]
  refine (ha.mono ?_).foldl_insertDef ?_
  · intro d hd
    rw [← List.takeWhile_append_dropWhile (p := fun d : Def => decide (d.idx ≥ j.baseNext))
      (l := sa.defs)] at hd
    simp only [List.mem_append] at hd ⊢
    rcases hd with hd | hd
    · exact .inl (.inr hd)
    · exact .inr hd
  · intro d hd
    simp only [List.mem_append]
    exact .inl (.inl hd)

/-- Naming a join's merged values keeps the memo invariant: the memo records the join's
    definitions, which the path keeps, over the path's memo. -/
theorem nameJoinValues_memoSound {scfg : ExploreCfg} (next : Nat)
    (ta tb : Std.TreeMap CoreIdent LMonoTy identCmp)
    (ds : List (CoreIdent × Expression.Expr)) (env : @IEnv Expression (symLang scfg))
    (st : PathState) (h : MemoSound st.memo st.defs) :
    MemoSound (nameJoinValues next ta tb ds env st).2.1.memo
      (nameJoinValues next ta tb ds env st).2.1.defs := by
  obtain ⟨new, h1, -⟩ := nameJoinValues_spec next ta tb ds env st
  have hdefs := congrArg PathState.defs h1
  simp only at hdefs
  have hmemo : (nameJoinValues next ta tb ds env st).2.1.memo =
      ((nameJoinValues next ta tb ds env st).2.1.defs.takeWhile (·.idx ≥ next)).foldl
        Memo.insertDef st.memo := rfl
  rw [hmemo]
  refine (h.mono ?_).foldl_insertDef ?_
  · intro d hd
    rw [hdefs]
    exact List.mem_append_right _ hd
  · intro d hd
    rw [← List.takeWhile_append_dropWhile (p := fun d : Def => decide (d.idx ≥ next))
      (l := (nameJoinValues next ta tb ds env st).2.1.defs)]
    exact List.mem_append_left _ hd

/-! ## A model for the denotational semantics -/

/-- The argument `c` of a negation `if c then false else true` (`negate`'s form, up to source
    locations), if `e` is one. -/
def negArg? : Expression.Expr → Option Expression.Expr
  | .ite _ c (.const _ (.boolConst false)) (.const _ (.boolConst true)) => some c
  | _ => none

/-- A negation's argument is smaller than the negation. -/
private theorem negArg?_size {e c : Expression.Expr} (h : negArg? e = some c) :
    sizeOf c < sizeOf e := by
  unfold negArg? at h
  split at h
  · cases h; simp; omega
  · cases h

/-- The denotation of `e` under the model `M` and the valuation `σ` is `true`. -/
def DenTrue (M : ModeledFactory CoreLParams) (σ : ValStore CoreLParams) (e : Expression.Expr) :
    Prop :=
  e.denoteEval M σ = some (SemValue.ofBool M.model.tcInterp true)

/-- A condition and its negation (`negate`) do not both denote `true`. -/
theorem denTrue_negate {M : ModeledFactory CoreLParams} {σ : ValStore CoreLParams}
    {g : Expression.Expr} (h : DenTrue M σ (negate g)) : ¬ DenTrue M σ g := by
  intro hg
  obtain ⟨b, vt, ve, hc, ht, he, _, hv⟩ := (LExpr.denoteEval_ite_iff (T := CoreLParams)).mp h
  rw [hg] at hc
  obtain rfl := (SemValue.ofBool_injective (Option.some.inj hc)).symm
  have : vt = SemValue.ofBool M.model.tcInterp false := by
    rw [show Core.false = (LExpr.const valueLoc (.boolConst false) : Expression.Expr) from rfl,
      LExpr.denoteEval_boolConst (T := CoreLParams)] at ht
    exact (Option.some.inj ht).symm
  subst this
  simp only [↓reduceIte] at hv
  exact Bool.false_ne_true (SemValue.ofBool_injective hv.symm)

/-- `DenTrue` gives the same truth to conditions equal up to source locations. -/
theorem denTrue_locInsensitive (M : ModeledFactory CoreLParams) (σ : ValStore CoreLParams) :
    LocInsensitive (DenTrue M σ) := fun _ _ h ha => by
  unfold DenTrue at ha ⊢
  rw [← denoteEval_of_beqIgnoringMetadata h]
  exact ha

/-- A literal `false` never denotes `true`. -/
theorem denTrue_not_false {M : ModeledFactory CoreLParams} {σ : ValStore CoreLParams}
    (e : Expression.Expr) (h : LExpr.isFalse _ e = true) : ¬ DenTrue M σ e := by
  intro he
  unfold LExpr.isFalse at h
  split at h
  · unfold DenTrue at he
    rw [LExpr.denoteEval_boolConst (T := CoreLParams)] at he
    exact Bool.false_ne_true (SemValue.ofBool_injective (Option.some.inj he))
  · cases h

/-- The truth predicate of the denotational semantics read by polarity: a negation
    (`negArg?`) holds iff its argument does not, and any other term iff it denotes `true`
    (`DenTrue`). It agrees with `DenTrue` on terms that denote a Boolean
    (`polarity_iff_denTrue`), and it ignores source locations, respects `negate` and holds of
    no literal `false` (`polarity_locInsensitive`, `polarity_negSound`, `polarity_not_false`),
    which `DenTrue` alone does not: a non-Boolean `g` makes neither `g` nor `negate g` true. -/
def Polarity (M : ModeledFactory CoreLParams) (σ : ValStore CoreLParams) (e : Expression.Expr) :
    Prop :=
  match _h : negArg? e with
  | some c => ¬ Polarity M σ c
  | none => DenTrue M σ e
termination_by sizeOf e
decreasing_by exact negArg?_size _h

/-- `Polarity` of a negation. -/
private theorem polarity_of_negArg {M : ModeledFactory CoreLParams} {σ : ValStore CoreLParams}
    {e c : Expression.Expr} (h : negArg? e = some c) : Polarity M σ e ↔ ¬ Polarity M σ c := by
  rw [Polarity]; split
  · rename_i c' h'; rw [h] at h'; cases h'; exact Iff.rfl
  · rename_i h'; rw [h] at h'; cases h'

/-- `Polarity` of a term that is not a negation. -/
private theorem polarity_of_negArg_none {M : ModeledFactory CoreLParams}
    {σ : ValStore CoreLParams} {e : Expression.Expr} (h : negArg? e = none) :
    Polarity M σ e ↔ DenTrue M σ e := by
  rw [Polarity]; split
  · rename_i c' h'; rw [h] at h'; cases h'
  · exact Iff.rfl

/-- `Polarity` respects `negate`. -/
theorem polarity_negSound (M : ModeledFactory CoreLParams) (σ : ValStore CoreLParams) :
    NegSound (Polarity M σ) := fun g =>
  polarity_of_negArg (by simp [negate, negArg?, Core.false, Core.true, LExpr.boolConst])

/-- `Polarity` holds of no literal `false`. -/
theorem polarity_not_false (M : ModeledFactory CoreLParams) (σ : ValStore CoreLParams) :
    ∀ c : Expression.Expr, LExpr.isFalse _ c = true → ¬ Polarity M σ c := by
  intro c hc
  have hne : negArg? c = none := by
    unfold LExpr.isFalse at hc; split at hc
    · simp [negArg?]
    · cases hc
  rw [polarity_of_negArg_none hne]
  exact denTrue_not_false c hc

/-- `negArg?` finds exactly the negations' arguments. -/
private theorem negArg?_eq_some {e c : Expression.Expr} :
    negArg? e = some c ↔ ∃ m m1 m2,
      e = .ite m c (.const m1 (.boolConst false)) (.const m2 (.boolConst true)) := by
  constructor
  · intro h
    unfold negArg? at h
    split at h
    · cases h; exact ⟨_, _, _, rfl⟩
    · cases h
  · rintro ⟨m, m1, m2, rfl⟩; rfl

/-- A term equal up to source locations to a negation is a negation, of an argument equal up to
    source locations. -/
private theorem negArg?_beq_some {a b c : Expression.Expr} (h : a.beqIgnoringMetadata b = true)
    (ha : negArg? a = some c) : ∃ c', negArg? b = some c' ∧ c.beqIgnoringMetadata c' = true := by
  obtain ⟨m, m1, m2, rfl⟩ := negArg?_eq_some.1 ha
  cases b with
  | ite m' c' t' e' =>
    simp only [LExpr.beqIgnoringMetadata, Bool.and_eq_true] at h
    obtain ⟨⟨hc, ht⟩, he⟩ := h
    cases t' <;> simp only [LExpr.beqIgnoringMetadata, Bool.false_eq_true] at ht
    cases e' <;> simp only [LExpr.beqIgnoringMetadata, Bool.false_eq_true] at he
    rename_i _ k1 _ k2
    simp only [beq_iff_eq] at ht he
    subst ht he
    exact ⟨c', rfl, hc⟩
  | _ => simp [LExpr.beqIgnoringMetadata] at h

/-- A term equal up to source locations to a negation, on the other side, is a negation. -/
private theorem negArg?_beq_some' {a b c : Expression.Expr} (h : a.beqIgnoringMetadata b = true)
    (hb : negArg? b = some c) : ∃ c', negArg? a = some c' := by
  obtain ⟨m, m1, m2, rfl⟩ := negArg?_eq_some.1 hb
  cases a with
  | ite m' c' t' e' =>
    simp only [LExpr.beqIgnoringMetadata, Bool.and_eq_true] at h
    obtain ⟨⟨hc, ht⟩, he⟩ := h
    cases t' <;> simp only [LExpr.beqIgnoringMetadata, Bool.false_eq_true] at ht
    cases e' <;> simp only [LExpr.beqIgnoringMetadata, Bool.false_eq_true] at he
    rename_i _ k1 _ k2
    simp only [beq_iff_eq] at ht he
    subst ht he
    exact ⟨c', rfl⟩
  | _ => simp [LExpr.beqIgnoringMetadata] at h

/-- Terms equal up to source locations are both negations, of arguments equal up to source
    locations, or neither. -/
private theorem negArg?_beq {a b : Expression.Expr} (h : a.beqIgnoringMetadata b = true) :
    (∃ c c', negArg? a = some c ∧ negArg? b = some c' ∧ c.beqIgnoringMetadata c' = true) ∨
      (negArg? a = none ∧ negArg? b = none) := by
  cases ha : negArg? a with
  | some c =>
    obtain ⟨c', hb, hc⟩ := negArg?_beq_some h ha
    exact Or.inl ⟨c, c', rfl, hb, hc⟩
  | none =>
    cases hb : negArg? b with
    | none => exact Or.inr ⟨rfl, rfl⟩
    | some c' =>
      obtain ⟨c, ha'⟩ := negArg?_beq_some' h hb
      rw [ha] at ha'; cases ha'

/-- `Polarity` gives terms equal up to source locations the same truth. -/
private theorem polarity_beq (M : ModeledFactory CoreLParams) (σ : ValStore CoreLParams) :
    ∀ (a b : Expression.Expr), a.beqIgnoringMetadata b = true →
      (Polarity M σ a ↔ Polarity M σ b) := by
  intro a
  induction a using (measure (fun e : Expression.Expr => sizeOf e)).wf.induction with
  | h a ih =>
  intro b h
  rcases negArg?_beq h with ⟨c, c', ha, hb, hc⟩ | ⟨ha, hb⟩
  · rw [polarity_of_negArg ha, polarity_of_negArg hb]
    exact not_congr (ih c (negArg?_size ha) c' hc)
  · rw [polarity_of_negArg_none ha, polarity_of_negArg_none hb]
    unfold DenTrue
    rw [denoteEval_of_beqIgnoringMetadata h]

/-- `Polarity` ignores source locations. -/
theorem polarity_locInsensitive (M : ModeledFactory CoreLParams) (σ : ValStore CoreLParams) :
    LocInsensitive (Polarity M σ) := fun a b h ha => (polarity_beq M σ a b h).1 ha

/-- `e` denotes a Boolean under `M` and `σ`. -/
def DenBool (M : ModeledFactory CoreLParams) (σ : ValStore CoreLParams) (e : Expression.Expr) :
    Prop :=
  ∃ b, e.denoteEval M σ = some (SemValue.ofBool M.model.tcInterp b)

/-- On a term that denotes a Boolean, `Polarity` is `DenTrue`. -/
theorem polarity_iff_denTrue (M : ModeledFactory CoreLParams) (σ : ValStore CoreLParams) :
    ∀ e : Expression.Expr, DenBool M σ e → (Polarity M σ e ↔ DenTrue M σ e) := by
  intro e
  induction e using (measure (fun e : Expression.Expr => sizeOf e)).wf.induction with
  | h e ih =>
  intro hbool
  obtain ⟨b, hb⟩ := hbool
  cases hn : negArg? e with
  | none => exact polarity_of_negArg_none hn
  | some c =>
    rw [polarity_of_negArg hn]
    have hsz := negArg?_size hn
    -- `e` is `if c then false else true`.
    obtain ⟨m, m1, m2, rfl⟩ := negArg?_eq_some.1 hn
    obtain ⟨bc, vt, ve, hc, ht, he, -, hv⟩ := (LExpr.denoteEval_ite_iff (T := CoreLParams)).mp hb
    have ht' := ht; have he' := he
    rw [LExpr.denoteEval_boolConst (T := CoreLParams)] at ht'
    rw [LExpr.denoteEval_boolConst (T := CoreLParams)] at he'
    cases ht'; cases he'
    rw [ih c hsz ⟨bc, hc⟩]
    unfold DenTrue
    rw [hb, hc]
    have hne : SemValue.ofBool M.model.tcInterp false ≠ SemValue.ofBool M.model.tcInterp true :=
      fun h => Bool.false_ne_true (SemValue.ofBool_injective h)
    cases bc <;> simp_all

/-- Where every entry of the path condition denotes a Boolean, `PCHolds` of `Polarity` is
    `PCTrue`: the per-body coverage theorems, stated for `Polarity`, speak of the denotational
    semantics there. -/
theorem pcHolds_polarity_iff (M : ModeledFactory CoreLParams) (σ : ValStore CoreLParams)
    (st : PathState) (h : ∀ p ∈ st.pc, DenBool M σ p.2.1) :
    PCHolds (Polarity M σ) st ↔ PCTrue M σ st.pc := by
  constructor
  · exact fun hp p hpc => (polarity_iff_denTrue M σ p.2.1 (h p hpc)).1 (hp p hpc)
  · exact fun hp p hpc => (polarity_iff_denTrue M σ p.2.1 (h p hpc)).2 (hp p hpc)

/-- A start entry at node `0` is the entry `exploreWith` starts its path with. -/
theorem Entry.with_node_zero {C σ : Type} {start : Entry C σ} (h : start.node = 0) :
    { start with node := 0 } = start := by
  cases start
  cases h
  rfl

/-- The policy that never merges agrees to merge at no join. -/
theorem MergePolicy.never_merges : ¬ ∃ v, MergePolicy.never v = true :=
  fun ⟨_, h⟩ => Bool.false_ne_true h

/-! ## Updates to the tree's nodes -/

/-- The status of node `i` of `nodes` (`running` past the end). -/
private def nodeStatus (nodes : Array Node) (i : Nat) : NodeStatus :=
  (nodes[i]?.map (·.status)).getD .running

/-- Setting node `i`'s status sets only that node's. -/
private theorem nodeStatus_setStatus (nodes : Array Node) (i j : Nat) (st : NodeStatus)
    (hi : i < nodes.size) :
    nodeStatus (setStatus nodes i st) j = if i = j then st else nodeStatus nodes j := by
  unfold nodeStatus setStatus
  rw [Array.getElem?_modify]
  split
  · rename_i h; subst h; simp [Array.getElem?_eq_getElem hi]
  · rfl

/-- Setting a node's status keeps the array's size. -/
private theorem size_setStatus (nodes : Array Node) (i : Nat) (st : NodeStatus) :
    (setStatus nodes i st).size = nodes.size := by
  simp [setStatus]

/-- Changing nodes without touching their statuses keeps every node's status. -/
private theorem nodeStatus_modify (nodes : Array Node) (i j : Nat) (g : Node → Node)
    (hg : ∀ n, (g n).status = n.status) : nodeStatus (nodes.modify i g) j = nodeStatus nodes j := by
  unfold nodeStatus
  rw [Array.getElem?_modify]
  split
  · rename_i h; subst h; cases nodes[i]? <;> simp [hg]
  · rfl

/-- Adding obligations to a node keeps every node's status. -/
private theorem nodeStatus_addObls (nodes : Array Node) (i j : Nat) (os : List Obl) :
    nodeStatus (addObls nodes i os) j = nodeStatus nodes j := by
  unfold addObls; exact nodeStatus_modify _ _ _ _ fun _ => rfl

/-- Adding obligations to a node keeps the array's size. -/
private theorem size_addObls (nodes : Array Node) (i : Nat) (os : List Obl) :
    (addObls nodes i os).size = nodes.size := by
  simp [addObls]

/-- Pushing a node keeps the status of every node before it. -/
private theorem nodeStatus_push (nodes : Array Node) (n : Node) (j : Nat) (hj : j < nodes.size) :
    nodeStatus (nodes.push n) j = nodeStatus nodes j := by
  unfold nodeStatus
  have hne : j ≠ nodes.size := by omega
  simp only [Array.getElem?_push, hne, ↓reduceIte]
/-- The body wrapped in its contract is the precondition assumes, the body and the postcondition
    checks, as the explorer runs them. -/
theorem contractWrapped_eq (p : Procedure) (body : List Statement) :
    p.contractWrapped body = (procPres p).map (fun c => Stmt.cmd (CmdExt.cmd c)) ++ body ++
      (procPosts p).map (fun c => Stmt.cmd (CmdExt.cmd c)) := by
  simp only [Procedure.contractWrapped, procPres, procPosts, Check.assumes, Check.asserts,
    List.map_map]
  congr 2
  funext x
  simp only [Function.comp_apply]
  split <;> rfl

/-! ## The wrapped CFG -/

/-- Every label of `g` and its entry are among the labels the new ones avoid. -/
private theorem mem_wrapUsed {g : Core.DetCFG} {l : String}
    (h : l ∈ g.blocks.map (·.1) ∨ l = g.entry) : l ∈ wrapUsed g := by
  unfold wrapUsed
  rcases h with h | rfl
  · exact Std.HashSet.mem_insert.2 (Or.inr (Std.HashSet.mem_ofList.2 (by
      rw [Std.HashMap.contains_keys]; exact CFG.predMap_contains_of_mem g h)))
  · exact Std.HashSet.mem_insert.2 (Or.inl (beq_self_eq_true _))

/-- The wrapped CFG's entry label is no label of `g` nor its entry. -/
theorem wrapEntry_ne {g : Core.DetCFG} {l : String}
    (h : l ∈ g.blocks.map (·.1) ∨ l = g.entry) : wrapEntry g ≠ l := fun he =>
  Strata.Name.freshName_not_mem (wrapUsed g) _ (he ▸ mem_wrapUsed h)

/-- The wrapped CFG's exit label is no label of `g`, nor its entry, nor the new entry. -/
theorem wrapExit_ne {g : Core.DetCFG} {l : String}
    (h : l ∈ g.blocks.map (·.1) ∨ l = g.entry ∨ l = wrapEntry g) : wrapExit g ≠ l := fun he => by
  have hmem : l ∈ (wrapUsed g).insert (wrapEntry g) := by
    rcases h with h | h | rfl
    · exact Std.HashSet.mem_insert.2 (Or.inr (mem_wrapUsed (.inl h)))
    · exact Std.HashSet.mem_insert.2 (Or.inr (mem_wrapUsed (.inr h)))
    · exact Std.HashSet.mem_insert.2 (Or.inl (beq_self_eq_true _))
  rw [← he] at hmem
  exact Strata.Name.freshName_not_mem _ _ hmem

/-- A block of the wrapped CFG is its entry block, a block of `g` with a `finish` made a jump to
    the exit, or its exit block. -/
theorem mem_wrapCFG {g : Core.DetCFG} {pre post : List Command}
    {lb : String × BasicBlock String Command Expression} (h : lb ∈ (wrapCFG g pre post).blocks) :
    lb = (wrapEntry g, { cmds := pre, transfer := .jump g.entry }) ∨
      (∃ b0, (lb.1, b0) ∈ g.blocks ∧ lb.2.cmds = b0.cmds ∧
        (∀ md, b0.transfer = .finish md → lb.2.transfer = .jump (wrapExit g) md) ∧
        (∀ c lt lf md, b0.transfer = .goto c lt lf md → lb.2.transfer = b0.transfer)) ∨
      lb = (wrapExit g, { cmds := post, transfer := .finish #[] }) := by
  unfold wrapCFG at h
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false] at h
  rcases h with rfl | (⟨⟨l, b⟩, hb, rfl⟩ | rfl)
  · exact .inl rfl
  · refine .inr (.inl ⟨b, hb, ?_, fun md hmd => ?_, fun c lt lf md hmd => ?_⟩)
    · dsimp only; split <;> rfl
    · dsimp only; rw [hmd]
    · dsimp only; split <;> simp_all
  · exact .inr (.inr rfl)

/-- The labels of the wrapped CFG: its entry, `g`'s labels and its exit. -/
theorem wrapCFG_keys (g : Core.DetCFG) (pre post : List Command) :
    (wrapCFG g pre post).blocks.map Prod.fst =
      wrapEntry g :: (g.blocks.map Prod.fst ++ [wrapExit g]) := by
  simp only [wrapCFG, List.cons_append, List.map_cons, List.map_append, List.map_map]
  refine congrArg _ (congrArg (· ++ _) (List.map_congr_left fun ⟨l, b⟩ _ => rfl))

/-- The labels of the wrapped CFG are distinct when `g`'s are. -/
theorem wrapCFG_nodup {g : Core.DetCFG} (pre post : List Command)
    (hnd : (g.blocks.map Prod.fst).Nodup) : ((wrapCFG g pre post).blocks.map Prod.fst).Nodup := by
  rw [wrapCFG_keys, List.nodup_cons, List.nodup_append]
  refine ⟨fun h => ?_, ⟨hnd, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩,
    fun a ha b hb hab => ?_⟩⟩
  · rcases List.mem_append.1 h with h | h
    · exact wrapEntry_ne (.inl h) rfl
    · exact wrapExit_ne (.inr (.inr rfl)) (List.mem_singleton.1 h).symm
  · rw [List.mem_singleton] at hb
    subst hb hab
    exact wrapExit_ne (.inl ha) rfl

/-- The wrapped CFG fetches its entry block at its entry. -/
theorem wrapCFG_lookup_entry {g : Core.DetCFG} (pre post : List Command)
    (hnd : (g.blocks.map Prod.fst).Nodup) :
    (wrapCFG g pre post).blocks.lookup (wrapEntry g) =
      some { cmds := pre, transfer := .jump g.entry } :=
  List.lookup_of_mem_nodup _ (wrapCFG_nodup pre post hnd) _ _ (by
    unfold wrapCFG; exact List.mem_cons_self)

/-- The wrapped CFG fetches its exit block at its exit. -/
theorem wrapCFG_lookup_exit {g : Core.DetCFG} (pre post : List Command)
    (hnd : (g.blocks.map Prod.fst).Nodup) :
    (wrapCFG g pre post).blocks.lookup (wrapExit g) =
      some { cmds := post, transfer := .finish #[] } :=
  List.lookup_of_mem_nodup _ (wrapCFG_nodup pre post hnd) _ _ (by
    unfold wrapCFG
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))

/-- What the wrapped CFG makes of the transfer of a block `b` of `g`: a `finish` becomes a jump to
    the exit, a jump stays. -/
@[expose] def WrapT (g : Core.DetCFG) (b : BasicBlock String Command Expression)
    (tr : TransferCmd String Expression) : Prop :=
  (∀ md, b.transfer = .finish md → tr = .jump (wrapExit g) md) ∧
    ∀ c lt lf md, b.transfer = .goto c lt lf md → tr = b.transfer

/-- The wrapped CFG fetches, at a label of `g`, the block of `g` there with its transfer
    wrapped (`WrapT`). -/
theorem wrapCFG_lookup {g : Core.DetCFG} (pre post : List Command)
    (hnd : (g.blocks.map Prod.fst).Nodup) {l : String} {b : BasicBlock String Command Expression}
    (hl : g.blocks.lookup l = some b) :
    ∃ b', (wrapCFG g pre post).blocks.lookup l = some b' ∧ b'.cmds = b.cmds ∧
      WrapT g b b'.transfer := by
  refine ⟨_, List.lookup_of_mem_nodup _ (wrapCFG_nodup pre post hnd) _ _ (by
    unfold wrapCFG
    exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map_of_mem (List.mem_of_lookup_eq_some hl)))), ?_, fun md hmd => ?_,
    fun c lt lf md hmd => ?_⟩
  · dsimp only; split <;> rfl
  · dsimp only; rw [hmd]
  · dsimp only; split <;> simp_all

end -- public section

end Core.SymExec
