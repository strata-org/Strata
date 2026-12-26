/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.ContextualRewrite
public import Strata.Transform.ContextualRewrite.EngineCorrect
import all Strata.Transform.ContextualRewrite
import all Strata.Transform.ContextualRewrite.Engine

/-! # The control-flow-graph driver as a function

`rewriteCFG` runs in the walk's counting monad, but what it writes does not depend on the
counts. This file reads the graph it writes as a function, `driverOut`
(`rewriteCFG_run_fst_eq`), built from the driver's own steps: the first pass folds `visit`
over the reverse post-order from the entry (`passAfter`, `visit_run_fst`), rewriting each
block under its entry facts (`entryFacts`, computed from the facts on the edges from the
blocks visited before it), and the second pass folds `secondStep` over the blocks, rewriting
those the first does not visit under `Facts.unreachable` (`secondPass`,
`secondStep_run_fst`). The commands of a block are walked by `walkCmds`, the function
`stepCmds` computes (`stepCmds_run_fst`).

When the labels are distinct, the driver rewrites each block in place (`driverOut_eq`,
`rewrittenBlock`): a visited block `l` under `entryOf l`, the entry facts computed from the
state before its visit. The facts recorded on the edges before that visit are those on the
edges out of the blocks visited earlier, to blocks visited after them (`passAfter_incoming`).

It also proves that in a list whose keys are distinct, a key maps to the value it is listed
with (`lookup_of_mem`), and that the driver's check that the labels are distinct is sound
(`nodup_of_size_ofList`). -/

namespace Core.ContextualRewrite

open Lambda Imperative

public section

namespace CFGDriver

/-! ## Values that do not depend on the counts -/

/-- The value `m` returns does not depend on the counts it starts from. -/
@[expose] def CountFree {α : Type} (m : WalkM α) : Prop :=
  ∀ c c', (m.run c).1 = (m.run c').1

/-- `pure a` does not depend on the counts. -/
private theorem CountFree.pure' {α : Type} (a : α) : CountFree (pure a : WalkM α) := fun _ _ => rfl

/-- A bind of computations that do not depend on the counts does not either. -/
private theorem CountFree.bind' {α β : Type} {m : WalkM α} {f : α → WalkM β} (hm : CountFree m)
    (hf : ∀ a, CountFree (f a)) : CountFree (m >>= f) := by
  intro c c'
  rw [StateT.run_bind, StateT.run_bind]
  have h := hm c c'
  revert h
  cases m.run c with
  | mk a d =>
    cases m.run c' with
    | mk a' d' =>
      intro h
      simp only at h
      subst h
      exact hf a d d'

/-- The goal `replaceGoal` writes does not depend on the counts. -/
theorem replaceGoal_countFree (env : Env Theories) (fs : Facts) (e : Expression.Expr) :
    CountFree (replaceGoal env fs e) := by
  intro c c'
  unfold replaceGoal
  repeat' split
  all_goals rfl

/-- The facts `assumeFact` gives do not depend on the counts. -/
theorem assumeFact_countFree (env : Env Theories) (fs : Facts) (e : Expression.Expr) :
    CountFree (assumeFact env fs e) := by
  intro c c'
  unfold assumeFact
  split <;> rfl

/-- The command and facts `stepCmd` gives do not depend on the counts. -/
private theorem stepCmd_countFree (env : Env Theories) (fs : Facts) (x : Command) :
    CountFree (stepCmd env fs x) := by
  unfold stepCmd
  split
  · exact .bind' (replaceGoal_countFree env fs _) fun _ => .pure' _
  · exact .bind' (replaceGoal_countFree env fs _) fun _ => .pure' _
  · exact .pure' _
  · exact .bind' (assumeFact_countFree env fs _) fun _ => .pure' _
  · unfold defineVar
    split
    · exact .bind' (.pure' _) fun _ => .pure' _
    · exact .bind' (assumeFact_countFree env _ _) fun _ => .pure' _
  · exact .pure' _
  · exact .pure' _
  · exact .pure' _

/-- The command and the facts after it that `stepCmd` computes. -/
@[expose] def cmdOut (env : Env Theories) (fs : Facts) (x : Command) : Command × Facts :=
  ((stepCmd env fs x).run {}).1

/-- The commands and the facts after them that `stepCmds` computes. -/
@[expose] def walkCmds (env : Env Theories) (fs : Facts) : List Command → List Command × Facts
  | [] => ([], fs)
  | x :: xs =>
    let r := walkCmds env (cmdOut env fs x).2 xs
    ((cmdOut env fs x).1 :: r.1, r.2)

/-- A fold in the walk's monad whose steps give the values of `g` gives the fold of `g`. -/
private theorem foldlM_run_fst {α β : Type} {xs : List α} {init : β} {f : β → α → WalkM β}
    {g : β → α → β} (hf : ∀ b a c, ((f b a).run c).1 = g b a) (c : Counts) :
    ((xs.foldlM f init).run c).1 = xs.foldl g init := by
  induction xs generalizing init c with
  | nil => rfl
  | cons a as ih =>
    rw [List.foldlM_cons, StateT.run_bind]
    have h := hf init a c
    revert h
    cases (f init a).run c with
    | mk r c' =>
      intro h
      simp only at h
      subst h
      exact ih c'

/-- The value of a run whose value does not depend on the counts. -/
private theorem run_eq_of_countFree {α : Type} {m : WalkM α} (hm : CountFree m) (c : Counts) :
    m.run c = ((m.run {}).1, (m.run c).2) := by
  rw [← hm c {}]
  rfl

/-- The fold that `stepCmds` runs, read as a function, gives the reversed commands of
    `walkCmds` before the accumulator, and its facts. -/
private theorem walkCmds_foldl (env : Env Theories) (xs : List Command) (acc : List Command)
    (fs : Facts) :
    xs.foldl (fun (p : List Command × Facts) x => ((cmdOut env p.2 x).1 :: p.1,
        (cmdOut env p.2 x).2)) (acc, fs) =
      ((walkCmds env fs xs).1.reverse ++ acc, (walkCmds env fs xs).2) := by
  induction xs generalizing acc fs with
  | nil => rfl
  | cons x xs ih => simp [walkCmds, ih]

/-- Reversing the commands of a result reverses those of its value. -/
private theorem run_reverse {m : WalkM (List Command × Facts)} {a : List Command} {b : Facts}
    {c : Counts} (h : (m.run c).1 = (a, b)) :
    ((do let (cs', fs) ← m; return (cs'.reverse, fs) : WalkM (List Command × Facts)).run c).1 =
      (a.reverse, b) := by
  rw [StateT.run_bind]
  revert h
  cases m.run c with
  | mk r c' =>
    intro h
    simp only at h
    subst h
    rfl

/-- The commands and facts `stepCmds` gives are those of `walkCmds`, from any counts. -/
theorem stepCmds_run_fst (env : Env Theories) (fs : Facts) (xs : List Command) (c : Counts) :
    ((stepCmds env fs xs).run c).1 = walkCmds env fs xs := by
  unfold stepCmds
  refine (run_reverse (a := (walkCmds env fs xs).1.reverse ++ []) (b := (walkCmds env fs xs).2)
    ?_).trans (by simp)
  rw [foldlM_run_fst (g := fun (p : List Command × Facts) x =>
    ((cmdOut env p.2 x).1 :: p.1, (cmdOut env p.2 x).2))]
  · exact walkCmds_foldl env xs [] fs
  · intro b a c
    rw [StateT.run_bind, run_eq_of_countFree (stepCmd_countFree env b.2 a) c]
    rfl

/-- The facts on the edges out of a block that `edgeFacts` computes. -/
@[expose] def edgeOut (env : Env Theories) (fs : Facts) (tr : TransferCmd String Expression) :
    List (String × Facts) :=
  ((edgeFacts env fs tr).run {}).1

/-- The edge facts `edgeFacts` gives do not depend on the counts. -/
private theorem edgeFacts_countFree (env : Env Theories) (fs : Facts)
    (tr : TransferCmd String Expression) : CountFree (edgeFacts env fs tr) := by
  unfold edgeFacts
  split
  · split
    · exact .pure' _
    · exact .bind' (assumeFact_countFree env fs _) fun _ =>
        .bind' (assumeFact_countFree env fs _) fun _ => .pure' _
  · exact .pure' _
  · exact .pure' _

/-- The commands and facts `stepCmds` gives do not depend on the counts. -/
private theorem stepCmds_countFree (env : Env Theories) (fs : Facts) (xs : List Command) :
    CountFree (stepCmds env fs xs) := fun c c' => by
  rw [stepCmds_run_fst, stepCmds_run_fst]

/-- When `m` gives `v`, running `m >>= f` gives what `f v` gives from the counts `m` leaves. -/
theorem run_bind_of_fst {α β : Type} {m : WalkM α} {f : α → WalkM β} {c : Counts} {v : α}
    (h : (m.run c).1 = v) : ((m >>= f).run c).1 = ((f v).run (m.run c).2).1 := by
  rw [StateT.run_bind]
  revert h
  cases m.run c with
  | mk a d =>
    intro h
    simp only at h
    subst h
    rfl

/-! ## The driver as a function -/

/-- The reverse post-order from the entry, which the driver visits. -/
@[expose] def cfgRpo (cfg : DetCFG) : List String := (CFGMaps.of cfg).rpo

/-- The blocks the driver visits. -/
@[expose] def cfgReachable (cfg : DetCFG) : Std.HashSet String := (CFGMaps.of cfg).reachable

/-- The position of each visited block in the order. -/
@[expose] def cfgOrder (cfg : DetCFG) : Std.HashMap String Nat := (CFGMaps.of cfg).order

/-- The blocks of the graph by label. -/
@[expose] def cfgBlocks (cfg : DetCFG) :
    Std.HashMap String (BasicBlock String Command Expression) := (CFGMaps.of cfg).blocks

/-- The variables each block writes or declares. -/
@[expose] def cfgWrites (cfg : DetCFG) : Std.HashMap String (List CoreIdent) :=
  (CFGMaps.of cfg).writes

/-- The entry the maps of `cfg` record is its entry. -/
theorem maps_entry (cfg : DetCFG) : (CFGMaps.of cfg).entry = cfg.entry := by
  unfold CFGMaps.of; rfl

/-- The order of the maps of `cfg` is `cfgRpo`. -/
theorem maps_rpo (cfg : DetCFG) : (CFGMaps.of cfg).rpo = cfgRpo cfg := rfl

/-- The visited blocks of the maps of `cfg` are `cfgReachable`. -/
theorem maps_reachable (cfg : DetCFG) : (CFGMaps.of cfg).reachable = cfgReachable cfg := rfl

/-- The positions of the maps of `cfg` are `cfgOrder`. -/
theorem maps_order (cfg : DetCFG) : (CFGMaps.of cfg).order = cfgOrder cfg := rfl

/-- The blocks of the maps of `cfg` are `cfgBlocks`. -/
theorem maps_blocks (cfg : DetCFG) : (CFGMaps.of cfg).blocks = cfgBlocks cfg := rfl

/-- The writes of the maps of `cfg` are `cfgWrites`. -/
theorem maps_writes (cfg : DetCFG) : (CFGMaps.of cfg).writes = cfgWrites cfg := rfl

/-- The predecessors of the maps of `cfg` are its predecessor map. -/
theorem maps_preds (cfg : DetCFG) : (CFGMaps.of cfg).preds = cfg.predMap := by
  unfold CFGMaps.of; rfl

/-- The edge count of the maps of `cfg` is that of its predecessor map. -/
theorem maps_edges (cfg : DetCFG) : (CFGMaps.of cfg).edges = CFG.predEdges cfg.predMap := by
  unfold CFGMaps.of; rfl

/-- The reverse post-order the driver visits, from the entry. -/
theorem cfgRpo_eq (cfg : DetCFG) :
    cfgRpo cfg = CFG.reversePostorderFrom cfg.succMap [cfg.entry] := by
  unfold cfgRpo CFGMaps.of; rfl

/-- The visited blocks are those of the order. -/
theorem cfgReachable_eq (cfg : DetCFG) : cfgReachable cfg = .ofList (cfgRpo cfg) := by
  unfold cfgReachable cfgRpo CFGMaps.of; rfl

/-- The position of each visited block is its index in the order. -/
private theorem cfgOrder_eq (cfg : DetCFG) : cfgOrder cfg = .ofList (cfgRpo cfg).zipIdx := by
  unfold cfgOrder cfgRpo CFGMaps.of; rfl

/-- The blocks by label are those of the list of blocks. -/
theorem cfgBlocks_eq (cfg : DetCFG) : cfgBlocks cfg = .ofList cfg.blocks := by
  unfold cfgBlocks CFGMaps.of; rfl

/-- The variables each block writes or declares, from the list of blocks. -/
theorem cfgWrites_eq (cfg : DetCFG) : cfgWrites cfg =
    .ofList (cfg.blocks.map fun (l, b) => (l, b.cmds.flatMap Command.modifiedOrDefinedVars)) := by
  unfold cfgWrites CFGMaps.of; rfl

/-- The entry facts of a block, with its loops named once. -/
theorem entryFacts_eq (fs : Facts) (m : CFGMaps) (inc : Std.HashMap String (List Facts))
    (l : String) : entryFacts fs m inc l =
      if (laterPreds m l).isEmpty then joinedFacts fs m inc l
      else if isHeader m l then (joinedFacts fs m inc l).forget (loopWrites m l)
      else Facts.empty := by
  unfold entryFacts; rfl

@[expose] def withCmds (blk : BasicBlock String Command Expression) (cmds : List Command) :
    BasicBlock String Command Expression :=
  { blk with cmds }

/-- The state after the driver's visit of the block `l` in the first pass, from `st`. -/
@[expose] def visitOut (env : Env Theories) (fs : Facts) (cfg : DetCFG) (st : PassState)
    (l : String) : PassState :=
  ((visit env fs (CFGMaps.of cfg) st l).run {}).1

/-- The visit of a block does not depend on the counts. -/
private theorem visit_countFree (env : Env Theories) (fs : Facts) (m : CFGMaps)
    (st : PassState) (l : String) : CountFree (visit env fs m st l) := by
  unfold visit
  split
  · exact .bind' (stepCmds_countFree env _ _) fun _ =>
      .bind' (edgeFacts_countFree env _ _) fun _ => .pure' _
  · exact .pure' _

/-- **The visit of a block** rewrites its commands under its entry facts and records the facts
    on the edges out of it, from any counts. -/
theorem visit_run_fst (env : Env Theories) (fs : Facts) (cfg : DetCFG) (st : PassState)
    (l : String) (c : Counts) :
    ((visit env fs (CFGMaps.of cfg) st l).run c).1 = match (cfgBlocks cfg).get? l with
      | some blk =>
        let r := walkCmds env (entryFacts fs (CFGMaps.of cfg) st.1 l) blk.cmds
        (addEdges (CFGMaps.of cfg) ((cfgOrder cfg).getD l 0) st.1 (edgeOut env r.2 blk.transfer),
          st.2.insert l (withCmds blk r.1))
      | none => st := by
  unfold visit
  simp only [cfgBlocks, cfgOrder]
  cases (CFGMaps.of cfg).blocks.get? l with
  | none => rfl
  | some blk =>
    simp only
    rw [run_bind_of_fst (stepCmds_run_fst env _ _ c)]
    rw [run_bind_of_fst (edgeFacts_countFree env _ _ _ {})]
    rfl

/-- The visit of a block, read as a function. -/
theorem visitOut_eq (env : Env Theories) (fs : Facts) (cfg : DetCFG) (st : PassState)
    (l : String) : visitOut env fs cfg st l = match (cfgBlocks cfg).get? l with
      | some blk =>
        let r := walkCmds env (entryFacts fs (CFGMaps.of cfg) st.1 l) blk.cmds
        (addEdges (CFGMaps.of cfg) ((cfgOrder cfg).getD l 0) st.1 (edgeOut env r.2 blk.transfer),
          st.2.insert l (withCmds blk r.1))
      | none => st :=
  visit_run_fst env fs cfg st l {}

/-- The state after visiting the blocks `ls`. -/
@[expose] def passAfter (env : Env Theories) (fs : Facts) (cfg : DetCFG) (ls : List String) :
    PassState :=
  ls.foldl (visitOut env fs cfg) (∅, ∅)

/-- The blocks after one step of the second pass. -/
@[expose] def secondOut (env : Env Theories) (cfg : DetCFG)
    (out : Std.HashMap String (BasicBlock String Command Expression))
    (x : String × BasicBlock String Command Expression) :
    Std.HashMap String (BasicBlock String Command Expression) :=
  ((secondStep env (CFGMaps.of cfg) out x).run {}).1

/-- **A step of the second pass** rewrites a block the first does not visit under
    `Facts.unreachable`, from any counts. -/
theorem secondStep_run_fst (env : Env Theories) (cfg : DetCFG)
    (out : Std.HashMap String (BasicBlock String Command Expression))
    (x : String × BasicBlock String Command Expression) (c : Counts) :
    ((secondStep env (CFGMaps.of cfg) out x).run c).1 =
      if !(cfgReachable cfg).contains x.1 then
        out.insert x.1 (withCmds x.2 (walkCmds env Facts.unreachable x.2.cmds).1)
      else out := by
  have hc : (cfgReachable cfg).contains x.1 = (CFGMaps.of cfg).reachable.contains x.1 := rfl
  rw [hc]
  unfold secondStep
  cases (CFGMaps.of cfg).reachable.contains x.1
  · simp only [Bool.not_false, ↓reduceIte]
    rw [run_bind_of_fst (stepCmds_run_fst env _ _ c)]
    rfl
  · rfl

/-- The second pass: the blocks the first does not visit, rewritten under
    `Facts.unreachable`. -/
@[expose] def secondPass (env : Env Theories) (cfg : DetCFG)
    (out : Std.HashMap String (BasicBlock String Command Expression)) :
    Std.HashMap String (BasicBlock String Command Expression) :=
  cfg.blocks.foldl (secondOut env cfg) out

/-- The graph the driver writes. -/
@[expose] def driverOut (env : Env Theories) (fs : Facts) (cfg : DetCFG) : DetCFG :=
  if hasDupLabels cfg then cfg else
  { entry := cfg.entry, blocks := cfg.blocks.map fun x =>
      (x.1, (secondPass env cfg (passAfter env fs cfg (cfgRpo cfg)).2).getD x.1 x.2) }

/-- **The driver as a function**: the graph `rewriteCFG` writes is `driverOut`, from any counts. -/
theorem rewriteCFG_run_fst_eq (env : Env Theories) (fs : Facts) (cfg : DetCFG) (c : Counts) :
    ((rewriteCFG env fs cfg).run c).1 = driverOut env fs cfg := by
  unfold rewriteCFG driverOut
  cases hd : hasDupLabels cfg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [run_bind_of_fst (foldlM_run_fst (g := visitOut env fs cfg)
      (fun st l c => visit_countFree env fs _ st l c {}) c)]
    rw [run_bind_of_fst (foldlM_run_fst (g := secondOut env cfg)
      (fun out x c =>
        (secondStep_run_fst env cfg out x c).trans (secondStep_run_fst env cfg out x {}).symm) _)]
    rfl
  · rfl

/-! ## Lookups -/

/-- In a list whose keys are distinct, a key maps to the value it is listed with. -/
theorem lookup_of_mem {β : Type} {l : List (String × β)} (hnd : (l.map (·.1)).Nodup)
    {k : String} {v : β} (h : (k, v) ∈ l) : l.lookup k = some v := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    obtain ⟨m, w⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.lookup_cons]
    rcases List.mem_cons.mp h with h1 | h1
    · cases h1; simp
    · have hm : k ≠ m := fun hkm => hnd.1 (hkm ▸ List.mem_map_of_mem (f := (·.1)) h1)
      have : (k == m) = false := by simpa using hm
      rw [this]
      exact ih hnd.2 h1

/-- When inserting `l` into `m` adds `l.length` elements, the elements of `l` are distinct and
    not in `m`. -/
private theorem insertMany_size_nodup : ∀ (l : List String) (m : Std.HashSet String),
    (m.insertMany l).size = m.size + l.length → l.Nodup ∧ ∀ a ∈ l, a ∉ m := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro m h
    rw [Std.HashSet.insertMany_cons] at h
    have h1 := (m.insert a).size_insertMany_list_le (l := l)
    have h2 : (m.insert a).size ≤ m.size + 1 := Std.HashSet.size_insert_le
    have h3 : (m.insert a).size = m.size + 1 := by simp at h; omega
    have ha : a ∉ m := by
      intro hm; rw [Std.HashSet.size_insert] at h3; simp only [hm, ↓reduceIte] at h3; omega
    obtain ⟨hnd, hl⟩ := ih (m.insert a) (by simp at h; omega)
    refine ⟨List.nodup_cons.2 ⟨fun hal => hl a hal (Std.HashSet.mem_insert.2 (.inl (by simp))), hnd⟩, ?_⟩
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ha
    · exact fun hm => hl b hb (Std.HashSet.mem_insert.2 (.inr hm))

/-- A list whose hash set has as many elements as the list has no duplicates. -/
theorem nodup_of_size_ofList {l : List String}
    (h : (Std.HashSet.ofList l).size = l.length) : l.Nodup := by
  rw [Std.HashSet.ofList_eq_insertMany_empty] at h
  exact (insertMany_size_nodup l ∅ (by simpa using h)).1

/-- A map built from a list whose keys are distinct maps each key as the list does. -/
theorem ofList_getElem?_eq_lookup {β : Type} {l : List (String × β)}
    (hnd : (l.map (·.1)).Nodup) (k : String) : (Std.HashMap.ofList l)[k]? = l.lookup k := by
  cases h : l.lookup k with
  | none =>
    apply Std.HashMap.getElem?_ofList_of_contains_eq_false
    rw [List.lookup_eq_none_iff] at h
    have hk : k ∉ l.map (·.1) := fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      have := h p hp
      simp at this
    simpa using hk
  | some v =>
    obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
    refine Std.HashMap.getElem?_ofList_of_mem (k := k) (beq_self_eq_true k) ?_
      (List.mem_append.mpr (.inr (.head _)))
    have hp : List.Pairwise (· ≠ ·) ((l₁ ++ (k, v) :: l₂).map (·.1)) := hnd
    rw [List.pairwise_map] at hp
    exact hp.imp fun h => by simpa using h

/-- Looking up a key in a list numbered from `k` gives `k` plus its first index. -/
private theorem lookup_zipIdx (xs : List String) (k : Nat) (l : String) :
    (xs.zipIdx k).lookup l = if l ∈ xs then some (k + xs.idxOf l) else none := by
  induction xs generalizing k with
  | nil => simp
  | cons a xs ih =>
    rw [List.zipIdx_cons, List.lookup_cons]
    by_cases h : l = a
    · subst h; simp
    · have hla : (l == a) = false := by simpa using h
      have h' : a ≠ l := Ne.symm h
      rw [hla, ih]
      simp only [List.mem_cons, h, false_or, List.idxOf_cons, h', beq_iff_eq]
      split <;> simp; omega

/-- The position of a visited block in the order is its index. -/
theorem cfgOrder_get? {cfg : DetCFG} (hnd : (cfgRpo cfg).Nodup) (l : String) :
    (cfgOrder cfg).get? l = if l ∈ cfgRpo cfg then some ((cfgRpo cfg).idxOf l) else none := by
  rw [Std.HashMap.get?_eq_getElem?, cfgOrder_eq, ofList_getElem?_eq_lookup, lookup_zipIdx]
  · simp
  · simpa [List.zipIdx_map_fst] using hnd

/-! ## The first pass -/

/-- The first-pass state before the visit of `l`. -/
@[expose] def stateBefore (env : Env Theories) (fs : Facts) (cfg : DetCFG) (l : String) :
    PassState :=
  passAfter env fs cfg ((cfgRpo cfg).take ((cfgRpo cfg).idxOf l))

/-- The facts the driver rewrites the commands of the visited block `l` under. -/
@[expose] def entryOf (env : Env Theories) (fs : Facts) (cfg : DetCFG) (l : String) : Facts :=
  entryFacts fs (CFGMaps.of cfg) (stateBefore env fs cfg l).1 l

/-- The facts after the commands of the visited block `l`. -/
@[expose] def exitOf (env : Env Theories) (fs : Facts) (cfg : DetCFG) (l : String)
    (blk : BasicBlock String Command Expression) : Facts :=
  (walkCmds env (entryOf env fs cfg l) blk.cmds).2

variable {env : Env Theories} {fs : Facts} {cfg : DetCFG}

/-- The first pass over the first `k + 1` blocks of the order is its pass over the first `k`
    followed by the visit of the `k`-th. -/
theorem passAfter_take_succ {k : Nat} (hk : k < (cfgRpo cfg).length) :
    passAfter env fs cfg ((cfgRpo cfg).take (k + 1)) =
      visitOut env fs cfg (passAfter env fs cfg ((cfgRpo cfg).take k)) (cfgRpo cfg)[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [passAfter, List.foldl_append, Option.toList_some, List.foldl_cons, List.foldl_nil]

/-- The state before the visit of the `k`-th block of the order is the first pass over the
    blocks before it. -/
private theorem stateBefore_getElem (hnd : (cfgRpo cfg).Nodup) {k : Nat} (hk : k < (cfgRpo cfg).length) :
    stateBefore env fs cfg (cfgRpo cfg)[k] = passAfter env fs cfg ((cfgRpo cfg).take k) := by
  simp [stateBefore, hnd.idxOf_getElem]

/-- After adding the edges `es` out of the block numbered `n`, the facts recorded for `t` are
    those before, and those of the edges to `t` when `t` comes after `n` in the order. -/
theorem addEdges_mem (m : CFGMaps) (n : Nat) (inc : Std.HashMap String (List Facts))
    (es : List (String × Facts)) (t : String) (f : Facts) :
    f ∈ (addEdges m n inc es).getD t [] ↔
      f ∈ inc.getD t [] ∨ ((t, f) ∈ es ∧ (m.order.get? t).any (· > n)) := by
  induction es generalizing inc with
  | nil => simp [addEdges]
  | cons e es ih =>
    obtain ⟨t', f'⟩ := e
    simp only [addEdges, List.foldl_cons] at ih ⊢
    rw [ih, List.mem_cons]
    split <;> rename_i he
    · rw [Std.HashMap.getD_insert]
      by_cases ht : t' = t
      · subst ht
        simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons, Prod.mk.injEq, true_and, he]
        constructor
        · rintro ((rfl | h) | h)
          · exact .inr ⟨.inl rfl, trivial⟩
          · exact .inl h
          · exact .inr ⟨.inr h.1, h.2⟩
        · rintro (h | ⟨rfl | h, h'⟩)
          · exact .inl (.inr h)
          · exact .inl (.inl rfl)
          · exact .inr ⟨h, h'⟩
      · have : (t' == t) = false := by simpa using ht
        simp only [this, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
        constructor
        · rintro (h | h)
          · exact .inl h
          · exact .inr ⟨.inr h.1, h.2⟩
        · rintro (h | ⟨⟨rfl, _⟩ | h, h'⟩)
          · exact .inl h
          · exact absurd rfl ht
          · exact .inr ⟨h, h'⟩
    · simp only [Prod.mk.injEq]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr ⟨.inr h.1, h.2⟩
      · rintro (h | ⟨⟨rfl, rfl⟩ | h, h'⟩)
        · exact .inl h
        · exact absurd h' he
        · exact .inr ⟨h, h'⟩

/-- **The facts on the edges recorded before the visit at position `k`**: those on the edges
    out of each block visited before it to a block visited after that block. -/
theorem passAfter_incoming (hnd : (cfgRpo cfg).Nodup) (k : Nat) (t : String) (f : Facts) :
    f ∈ (passAfter env fs cfg ((cfgRpo cfg).take k)).1.getD t [] ↔
      ∃ b ∈ (cfgRpo cfg).take k, ∃ blk, (cfgBlocks cfg).get? b = some blk ∧
        (t, f) ∈ edgeOut env (exitOf env fs cfg b blk) blk.transfer ∧
        ((cfgOrder cfg).get? t).any (· > (cfgOrder cfg).getD b 0) := by
  induction k with
  | zero => simp [passAfter]
  | succ k ih =>
    by_cases hk : k < (cfgRpo cfg).length
    · rw [passAfter_take_succ hk]
      rw [visitOut_eq]
      split <;> rename_i blk hb
      · simp only
        rw [addEdges_mem, ih, List.take_add_one, List.getElem?_eq_getElem hk]
        simp only [List.mem_append, Option.toList_some, List.mem_singleton]
        constructor
        · rintro (⟨b, hb', h⟩ | h)
          · exact ⟨b, .inl hb', h⟩
          · refine ⟨_, .inr rfl, blk, hb, ?_⟩
            rw [exitOf, entryOf, stateBefore_getElem hnd hk]
            exact h
        · rintro ⟨b, hb' | rfl, h⟩
          · exact .inl ⟨b, hb', h⟩
          · obtain ⟨blk', hb2, h⟩ := h
            rw [hb] at hb2
            cases hb2
            rw [exitOf, entryOf, stateBefore_getElem hnd hk] at h
            exact .inr h
      · rw [ih, List.take_add_one, List.getElem?_eq_getElem hk]
        simp only [List.mem_append, Option.toList_some, List.mem_singleton]
        constructor
        · rintro ⟨b, hb', h⟩
          exact ⟨b, .inl hb', h⟩
        · rintro ⟨b, hb' | rfl, blk', hb2, h⟩
          · exact ⟨b, hb', blk', hb2, h⟩
          · rw [hb] at hb2; cases hb2
    · have : (cfgRpo cfg).take (k + 1) = (cfgRpo cfg).take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [this, ih]

/-- **The blocks the first pass writes**: each visited block, rewritten under its entry
    facts. -/
private theorem passAfter_out (hnd : (cfgRpo cfg).Nodup) (k : Nat) (l : String) :
    (passAfter env fs cfg ((cfgRpo cfg).take k)).2.get? l =
      if l ∈ (cfgRpo cfg).take k then ((cfgBlocks cfg).get? l).map fun blk =>
        withCmds blk (walkCmds env (entryOf env fs cfg l) blk.cmds).1
      else none := by
  induction k with
  | zero => simp [passAfter]
  | succ k ih =>
    by_cases hk : k < (cfgRpo cfg).length
    · rw [passAfter_take_succ hk]
      have hnot : (cfgRpo cfg)[k] ∉ (cfgRpo cfg).take k := by
        intro h
        obtain ⟨i, hi, hik⟩ := List.mem_iff_getElem.mp h
        rw [List.getElem_take] at hik
        have hik_eq : i = k := (hnd.getElem_inj).mp hik
        simp at hi
        omega
      rw [visitOut_eq]
      rw [List.take_add_one, List.getElem?_eq_getElem hk]
      simp only [List.mem_append, Option.toList_some, List.mem_singleton]
      split <;> rename_i blk hb
      · simp only
        rw [Std.HashMap.get?_eq_getElem?]
        simp only [Std.HashMap.getElem?_insert]
        by_cases hl : (cfgRpo cfg)[k] = l
        · subst hl
          rw [Std.HashMap.get?_eq_getElem?] at hb
          simp [hb, hnot, entryOf, stateBefore_getElem hnd hk]
        · have : ((cfgRpo cfg)[k] == l) = false := by simpa using hl
          rw [this]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← Std.HashMap.get?_eq_getElem?, ih]
          simp [Ne.symm hl]
      · rw [ih]
        by_cases hl : (cfgRpo cfg)[k] = l
        · subst hl
          rw [Std.HashMap.get?_eq_getElem?] at hb
          simp [hb, hnot]
        · simp [Ne.symm hl]
    · have : (cfgRpo cfg).take (k + 1) = (cfgRpo cfg).take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [this, ih]

/-! ## The graph the driver writes -/

/-- The block the driver writes for the block `b` labelled `l`: its commands rewritten under
    its entry facts when the first pass visits it, and under `Facts.unreachable` otherwise. -/
@[expose] def rewrittenBlock (env : Env Theories) (fs : Facts) (cfg : DetCFG) (l : String)
    (b : BasicBlock String Command Expression) : BasicBlock String Command Expression :=
  withCmds b (walkCmds env (if l ∈ cfgRpo cfg then entryOf env fs cfg l else Facts.unreachable)
    b.cmds).1

/-- A graph with distinct labels has no duplicate label. -/
private theorem hasDupLabels_eq_false (hlab : (cfg.blocks.map (·.1)).Nodup) :
    hasDupLabels cfg = false := by
  have hp : List.Pairwise (· ≠ ·) (cfg.blocks.map (·.1)) := hlab
  have : (Std.HashSet.ofList (cfg.blocks.map (·.1))).size = (cfg.blocks.map (·.1)).length :=
    Std.HashSet.size_ofList (hp.imp fun h => by simpa using h)
  simp [hasDupLabels, this]

/-- A step of the second pass at the block `m` leaves the block `l ≠ m` alone. -/
private theorem secondStep_ne {out : Std.HashMap String (BasicBlock String Command Expression)}
    {m l : String} (b : BasicBlock String Command Expression) (h : m ≠ l) :
    (secondOut env cfg out (m, b))[l]? = out[l]? := by
  unfold secondOut
  rw [secondStep_run_fst]
  split
  · rw [Std.HashMap.getElem?_insert]
    have : (m == l) = false := by simpa using h
    simp only [this, Bool.false_eq_true, ↓reduceIte]
  · rfl

/-- The second pass over blocks with distinct labels writes each block the first pass does not
    reach, rewritten under `Facts.unreachable`, and leaves the others alone. -/
private theorem secondPass_foldl (xs : List (String × BasicBlock String Command Expression))
    (hxs : (xs.map (·.1)).Nodup) (out : Std.HashMap String (BasicBlock String Command Expression))
    (l : String) :
    (xs.foldl (secondOut env cfg) out)[l]? =
      match xs.lookup l with
      | some b => if !(cfgReachable cfg).contains l then
          some (withCmds b (walkCmds env Facts.unreachable b.cmds).1) else out[l]?
      | none => out[l]? := by
  induction xs generalizing out with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨m, b⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hxs
    rw [List.foldl_cons, ih hxs.2, List.lookup_cons]
    by_cases hml : m = l
    · subst hml
      have : xs.lookup m = none := by
        rw [List.lookup_eq_none_iff]
        intro p hp
        have hmem : p.1 ∈ xs.map (·.1) := List.mem_map_of_mem hp
        simp only [bne_iff_ne, ne_eq]
        rintro rfl
        exact hxs.1 hmem
      simp only [this, beq_self_eq_true]
      unfold secondOut
      rw [secondStep_run_fst]
      split <;> rename_i hc
      · simp only [Std.HashMap.getElem?_insert, beq_self_eq_true, ↓reduceIte]
      · rfl
    · rw [beq_false_of_ne (Ne.symm hml)]
      rw [secondStep_ne b hml]

/-- **The driver rewrites each block in place**, when the labels are distinct. -/
theorem driverOut_eq (hnd : (cfgRpo cfg).Nodup) (hlab : (cfg.blocks.map (·.1)).Nodup) :
    driverOut env fs cfg = { entry := cfg.entry, blocks := cfg.blocks.map fun x =>
      (x.1, rewrittenBlock env fs cfg x.1 x.2) } := by
  simp only [driverOut, hasDupLabels_eq_false hlab, Bool.false_eq_true, ↓reduceIte]
  congr 1
  refine List.map_congr_left fun ⟨l, b⟩ hx => ?_
  have hlook : cfg.blocks.lookup l = some b := lookup_of_mem hlab hx
  simp only [Prod.mk.injEq, true_and]
  rw [Std.HashMap.getD_eq_getD_getElem?, secondPass, secondPass_foldl _ hlab, hlook]
  simp only [rewrittenBlock, cfgReachable_eq, Std.HashSet.contains_ofList]
  by_cases hl : l ∈ cfgRpo cfg
  · simp only [hl, ↓reduceIte]
    have hout := passAfter_out (env := env) (fs := fs) hnd (cfgRpo cfg).length l
    rw [List.take_length, Std.HashMap.get?_eq_getElem?] at hout
    have hb : (cfgBlocks cfg)[l]? = some b := by
      rw [cfgBlocks_eq, ofList_getElem?_eq_lookup hlab, hlook]
    rw [Std.HashMap.get?_eq_getElem?] at hout
    simp [hout, hl, hb]
  · simp [hl]

end CFGDriver

end -- public section

end Core.ContextualRewrite
