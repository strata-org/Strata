/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.PassiveVC.DeclsDominateReads
public import Strata.Transform.StructuredToUnstructuredNondetCoreCorrect
public import Strata.Transform.StructuredToUnstructuredScopes
import all Strata.Transform.StructuredToUnstructuredScopes
import all Strata.DL.Imperative.StmtExtendCallBridge
import all Strata.DL.Imperative.CFG
import Strata.Util.RelationsProps

/-! # Declarations dominate reads in the lowering of a structured body

The passive VC phase lowers a structured body with `Imperative.stmtsToCFG`, then adds the
declarations of the parameters at the entry. This file shows that, in the lowered CFG of a
loop-free body, every read is declared before it on every walk, except reads of the names `D`
the entry will declare, and no walk declares a name twice (`DeclsDominateReadsExt D`).

Key definitions: `Core.PassiveVC.DeclsDominateReadsExt`.

Key theorems: `Core.PassiveVC.stmtsToCFG_cfgFacts`,
`Core.PassiveVC.declsDominateReadsExt_of_scope`, `Core.PassiveVC.declsDominateReadsExt_nil`. -/

public section

namespace Core.PassiveVC

open Imperative

/-- **`DeclsDominateReads` except for the names `D`**: as `DeclsDominateReads`, where a read of a
    name of `D` needs no declaration (the entry of an enclosing CFG declares it). -/
@[expose] def DeclsDominateReadsExt (D : List Expression.Ident) (g : Core.DetCFG) : Prop :=
  ∀ lb ∈ g.blocks, WalkReachable g lb.1 →
    (∀ (i : Nat) (c : Command), lb.2.cmds[i]? = some c → ∀ x ∈ Command.readVars c, x ∈ D ∨
      (∃ (j : Nat) (c' : Command), j < i ∧ lb.2.cmds[j]? = some c' ∧ x ∈ Command.definedVars c') ∨
      ∃ d ∈ g.blocks, d.1 ≠ lb.1 ∧ WalkDominates g d.1 lb.1 ∧ BlockDeclares d.2 x) ∧
    (∀ gd lt lf md, lb.2.transfer = .condGoto gd lt lf md →
      ∀ x ∈ HasFvars.getFvars (P := Expression) gd, x ∈ D ∨ BlockDeclares lb.2 x ∨
      ∃ d ∈ g.blocks, d.1 ≠ lb.1 ∧ WalkDominates g d.1 lb.1 ∧ BlockDeclares d.2 x) ∧
    (∀ (i j : Nat) (c c' : Command) x, i < j → lb.2.cmds[i]? = some c → lb.2.cmds[j]? = some c' →
      x ∈ Command.definedVars c → x ∉ Command.definedVars c') ∧
    ∀ x, BlockDeclares lb.2 x → ∀ v, v ∈ g.succMap.getD lb.1 [] →
      ∀ lb' ∈ g.blocks, ReflTrans (fun u w => w ∈ g.succMap.getD u []) v lb'.1 →
        ¬ BlockDeclares lb'.2 x

/-- With no external names, `DeclsDominateReadsExt` is `DeclsDominateReads`. -/
theorem declsDominateReadsExt_nil (g : Core.DetCFG) :
    DeclsDominateReadsExt [] g ↔ DeclsDominateReads g := by
  simp only [DeclsDominateReadsExt, DeclsDominateReads, List.not_mem_nil, false_or]

/-- A successor in the successor map of a list of blocks is a target of a block of the list
    with that label. -/
private theorem mem_succMapWith {B : Type} (succs : B → List String) :
    ∀ (blocks : List (String × B)) (m : Std.HashMap String (List String)) (u v : String),
      v ∈ (blocks.foldl (fun m (l, blk) => m.insert l (succs blk)) m).getD u [] →
      v ∈ m.getD u [] ∨ ∃ b, (u, b) ∈ blocks ∧ v ∈ succs b
  | [], _, _, _, h => .inl h
  | (l, b) :: rest, m, u, v, h => by
    rcases mem_succMapWith succs rest (m.insert l (succs b)) u v h with h' | ⟨b', hb', hv⟩
    · rw [Std.HashMap.getD_insert] at h'
      by_cases he : l = u
      · subst he
        simp only [BEq.rfl, ite_true] at h'
        exact .inr ⟨b, List.mem_cons_self, h'⟩
      · simp only [beq_iff_eq, he, ite_false] at h'
        exact .inl h'
    · exact .inr ⟨b', List.mem_cons_of_mem _ hb', hv⟩

/-- In a CFG with distinct labels, the successors of a block are its transfer's targets. -/
private theorem succMap_getD_of_mem {g : Core.DetCFG} (hnd : (g.blocks.map Prod.fst).Nodup)
    {lb : String × DetBlock String Command Expression} (hlb : lb ∈ g.blocks) {v : String}
    (hv : v ∈ g.succMap.getD lb.1 []) : v ∈ lb.2.transfer.targets := by
  rcases mem_succMapWith (fun b : DetBlock String Command Expression => b.transfer.targets)
    g.blocks {} lb.1 v (by simpa [CFG.succMap, CFG.succMapWith] using hv) with h | ⟨b, hb, hv'⟩
  · simp at h
  · have hlk := List.lookup_of_mem_nodup g.blocks hnd _ _ hb
    rw [List.lookup_of_mem_nodup g.blocks hnd _ _ hlb] at hlk
    cases hlk
    exact hv'

/-- A successor of a label is a target of a block with that label. -/
private theorem succMap_getD_block {g : Core.DetCFG} {u v : String}
    (hv : v ∈ g.succMap.getD u []) : ∃ b, (u, b) ∈ g.blocks ∧ v ∈ b.transfer.targets := by
  rcases mem_succMapWith (fun b : DetBlock String Command Expression => b.transfer.targets)
    g.blocks {} u v (by simpa [CFG.succMap, CFG.succMapWith] using hv) with h | h
  · simp at h
  · exact h

/-- **Names in scope are declared on every walk**: under a scope assignment `In` whose every
    edge keeps or declares the names in scope at its target, a name in scope at the end of a
    walk is in scope at its start, or declared by a block on the walk with a nonempty walk from
    it to the end; walks restricted to labels satisfying `Q` keep that block at the start or
    satisfying `Q`. -/
private theorem walk_scope {g : Core.DetCFG} {In : String → Expression.Ident → Prop}
    (hedge : ∀ lb ∈ g.blocks, ∀ t ∈ g.succMap.getD lb.1 [], ∀ x, In t x →
      In lb.1 x ∨ BlockDeclares lb.2 x) (Q : String → Prop) :
    ∀ s l, ReflTrans (fun u v => v ∈ g.succMap.getD u [] ∧ Q v) s l → ∀ x, In l x →
      In s x ∨ ∃ lb ∈ g.blocks, (lb.1 = s ∨ Q lb.1) ∧ BlockDeclares lb.2 x ∧
        ∃ v ∈ g.succMap.getD lb.1 [], ReflTrans (fun u w => w ∈ g.succMap.getD u []) v l := by
  intro s l h
  induction h with
  | refl => exact fun x hx => .inl hx
  | step s m l hm hrest ih =>
    intro x hx
    have hrest' := ReflTrans.mono (fun _ _ h => h.1) hrest
    rcases ih x hx with h | ⟨lb, hlb, hq, hd, v, hv, hw⟩
    · obtain ⟨b, hb, -⟩ := succMap_getD_block hm.1
      rcases hedge (s, b) hb m hm.1 x h with h' | h'
      · exact .inl h'
      · exact .inr ⟨(s, b), hb, .inl rfl, h', m, hm.1, hrest'⟩
    · refine .inr ⟨lb, hlb, ?_, hd, v, hv, hw⟩
      rcases hq with h | h
      · exact .inr (h ▸ hm.2)
      · exact .inr h

/-- **A scope certificate gives `DeclsDominateReadsExt`.**  Let `In l` be the names in scope at
    the block `l` of a CFG with distinct labels and no walk from a successor of a block back to
    it, such that: the names in scope at the entry are in `D`; along every edge a name in scope
    at the target is in scope at the source or declared by it; every read of a command is of a
    name in `D`, in scope, or declared by an earlier command of its block; every read of a
    branch guard is of a name in `D`, in scope, or declared by its block; no two blocks, and no
    two commands of a block, declare one name. Then `DeclsDominateReadsExt D` holds: the
    dominating declaration of a read is the only one of its name. -/
theorem declsDominateReadsExt_of_scope (D : List Expression.Ident) (g : Core.DetCFG)
    (In : String → Expression.Ident → Prop)
    (hacyc : ∀ lb ∈ g.blocks, ∀ v ∈ g.succMap.getD lb.1 [],
      ¬ ReflTrans (fun u w => w ∈ g.succMap.getD u []) v lb.1)
    (hentry : ∀ x, In g.entry x → x ∈ D)
    (hedge : ∀ lb ∈ g.blocks, ∀ t ∈ g.succMap.getD lb.1 [], ∀ x, In t x →
      In lb.1 x ∨ BlockDeclares lb.2 x)
    (hreads : ∀ lb ∈ g.blocks, ∀ (i : Nat) (c : Command), lb.2.cmds[i]? = some c →
      ∀ x ∈ Command.readVars c, x ∈ D ∨ In lb.1 x ∨
        ∃ (j : Nat) (c' : Command), j < i ∧ lb.2.cmds[j]? = some c' ∧
          x ∈ Command.definedVars c')
    (hguard : ∀ lb ∈ g.blocks, ∀ gd lt lf md, lb.2.transfer = .condGoto gd lt lf md →
      ∀ x ∈ HasFvars.getFvars (P := Expression) gd, x ∈ D ∨ In lb.1 x ∨ BlockDeclares lb.2 x)
    (huniqB : ∀ lb ∈ g.blocks, ∀ lb' ∈ g.blocks, ∀ x, BlockDeclares lb.2 x →
      BlockDeclares lb'.2 x → lb.1 = lb'.1)
    (huniqC : ∀ lb ∈ g.blocks, ∀ (i j : Nat) (c c' : Command) x, i < j →
      lb.2.cmds[i]? = some c → lb.2.cmds[j]? = some c' →
      x ∈ Command.definedVars c → x ∉ Command.definedVars c') :
    DeclsDominateReadsExt D g := by
  have hdom : ∀ lb ∈ g.blocks, WalkReachable g lb.1 → ∀ x, x ∉ D → In lb.1 x →
      ∃ d ∈ g.blocks, d.1 ≠ lb.1 ∧ WalkDominates g d.1 lb.1 ∧ BlockDeclares d.2 x := by
    intro lb hlb hreach x hxD hx
    rcases walk_scope hedge (fun _ => True) _ _ (ReflTrans.mono (fun _ _ h => ⟨h, trivial⟩)
      hreach) x hx with h | ⟨d, hd, -, hdx, v, hv, hw⟩
    · exact absurd (hentry x h) hxD
    refine ⟨d, hd, fun he => hacyc d hd v hv (he ▸ hw), ?_, hdx⟩
    by_cases hent : g.entry = d.1
    · exact .inl hent
    refine .inr fun hav => ?_
    rcases walk_scope hedge (· ≠ d.1) _ _ hav x hx with h | ⟨d', hd', hq, hdx', -⟩
    · exact hxD (hentry x h)
    · have he := huniqB d' hd' d hd x hdx' hdx
      rcases hq with h | h
      · exact hent (h ▸ he)
      · exact h he
  intro lb hlb hreach
  refine ⟨fun i c hc x hx => ?_, fun gd lt lf md htr x hx => ?_, huniqC lb hlb,
    fun x hx v hv lb' hlb' hw hx' => hacyc lb hlb v hv ((huniqB lb' hlb' lb hlb x hx' hx) ▸ hw)⟩
  · rcases hreads lb hlb i c hc x hx with h | h | h
    · exact .inl h
    · by_cases hxD : x ∈ D
      · exact .inl hxD
      · exact .inr (.inr (hdom lb hlb hreach x hxD h))
    · exact .inr (.inl h)
  · rcases hguard lb hlb gd lt lf md htr x hx with h | h | h
    · exact .inl h
    · by_cases hxD : x ∈ D
      · exact .inl hxD
      · exact .inr (.inr (hdom lb hlb hreach x hxD h))
    · exact .inr (.inl h)

/-! ## The lowered CFG at the Core command type -/

open StructuredToUnstructuredCorrect.S2UTrace in
/-- **Reads within the free variables are in scope**: a loop-free list whose embedding reads
    before declaring only names of `sc` (`Block.freeVars`) has its reads in scope from `sc`
    (`ScopedReads`). -/
private theorem scopedReads_of_freeVars (sc : Expression.Ident → Prop) :
    ∀ (ss : List (Stmt Expression (Cmd Expression))), Block.noLoops ss = Bool.true →
      (∀ x ∈ Block.freeVars (embedStmts ss), sc x) → ScopedReads sc ss
  | [], _, _ => by unfold ScopedReads; trivial
  | .cmd c :: rest, hnl, h => by
    unfold ScopedReads
    have hr : Block.noLoops rest = Bool.true := by
      rw [Block.noLoops_cons, Bool.and_eq_true] at hnl; exact hnl.2
    cases c with
    | init x ty e md =>
      simp only [embedStmts, embedStmt, Block.freeVars, List.mem_append, List.mem_filter,
        bne_iff_ne, ne_eq] at h
      refine ⟨fun y hy => h y (.inl ?_), scopedReads_of_freeVars _ rest hr fun y hy => ?_⟩
      · cases e with
        | det e0 =>
          simpa [exprFV, Strata.Util.OrderedSet.mem_eraseDups, Cmd.getVars,
            ExprOrNondet.getVars] using hy
        | nondet => simp [Cmd.getVars, ExprOrNondet.getVars] at hy
      · by_cases hyx : y = x
        · exact .inr (by simp [Cmd.definedVars, hyx])
        · exact .inl (h y (.inr ⟨hy, hyx⟩))
    | set x e md =>
      cases e with
      | det e0 =>
        have h' : ∀ y ∈ (x :: exprFV e0) ++ Block.freeVars (embedStmts rest), sc y :=
          fun y hy => h y (by simpa [embedStmts, embedStmt, Block.freeVars, Stmt.freeVars] using hy)
        refine ⟨fun y hy => h' y (List.mem_append_left _ (List.mem_cons_of_mem _ ?_)),
          scopedReads_of_freeVars _ rest hr fun y hy => .inl (h' y (List.mem_append_right _ hy))⟩
        simpa [exprFV, Strata.Util.OrderedSet.mem_eraseDups, Cmd.getVars,
          ExprOrNondet.getVars] using hy
      | nondet =>
        have h' : ∀ y ∈ [x] ++ Block.freeVars (embedStmts rest), sc y :=
          fun y hy => h y (by simpa [embedStmts, embedStmt, Block.freeVars, Stmt.freeVars] using hy)
        refine ⟨fun y hy => by simp [Cmd.getVars, ExprOrNondet.getVars] at hy,
          scopedReads_of_freeVars _ rest hr fun y hy => .inl (h' y (List.mem_append_right _ hy))⟩
    | assert l e md | assume l e md | cover l e md =>
      have h' : ∀ y ∈ exprFV (P := Expression) e ++ Block.freeVars (embedStmts rest), sc y :=
        fun y hy => h y (by simpa [embedStmts, embedStmt, Block.freeVars, Stmt.freeVars] using hy)
      exact ⟨fun y hy => h' y (List.mem_append_left _ (by
          simpa [exprFV, Strata.Util.OrderedSet.mem_eraseDups, Cmd.getVars] using hy)),
        scopedReads_of_freeVars _ rest hr fun y hy => .inl (h' y (List.mem_append_right _ hy))⟩
  | .block l b md :: rest, hnl, h => by
    unfold ScopedReads
    rw [Block.noLoops_cons, Bool.and_eq_true, Stmt.noLoops_block] at hnl
    simp only [embedStmts, embedStmt, Block.freeVars, Stmt.freeVars, List.mem_append] at h
    exact ⟨scopedReads_of_freeVars _ b hnl.1 fun y hy => h y (.inl hy),
      scopedReads_of_freeVars _ rest hnl.2 fun y hy => h y (.inr hy)⟩
  | .ite g t f md :: rest, hnl, h => by
    unfold ScopedReads
    rw [Block.noLoops_cons, Bool.and_eq_true, Stmt.noLoops_ite, Bool.and_eq_true] at hnl
    simp only [embedStmts, embedStmt, Block.freeVars, Stmt.freeVars, List.mem_append] at h
    refine ⟨fun y hy => h y (.inl (.inl (.inl ?_))),
      scopedReads_of_freeVars _ t hnl.1.1 fun y hy => h y (.inl (.inl (.inr hy))),
      scopedReads_of_freeVars _ f hnl.1.2 fun y hy => h y (.inl (.inr hy)),
      scopedReads_of_freeVars _ rest hnl.2 fun y hy => h y (.inr hy)⟩
    cases g with
    | det g0 => simpa [exprFV, Strata.Util.OrderedSet.mem_eraseDups, ExprOrNondet.getVars] using hy
    | nondet => simp [ExprOrNondet.getVars] at hy
  | .loop .. :: _, hnl, _ => by
    rw [Block.noLoops_cons, Stmt.noLoops_loop] at hnl; cases hnl
  | .exit _ _ :: _, _, _ => by unfold ScopedReads; trivial
  | .typeDecl _ _ :: rest, hnl, h => by
    unfold ScopedReads
    rw [Block.noLoops_cons, Bool.and_eq_true] at hnl
    simp only [embedStmts, embedStmt, Block.freeVars, Stmt.freeVars, List.nil_append] at h
    exact scopedReads_of_freeVars _ rest hnl.2 h
termination_by ss => sizeOf ss

/-- **A CFG whose every edge goes to a later block is acyclic**: with distinct labels, no walk
    leads from a successor of a block back to it. -/
private theorem acyclic_of_forward (g : Core.DetCFG) (hnd : (g.blocks.map Prod.fst).Nodup)
    (hfwd : ∀ (i : Nat) (lb : String × DetBlock String Command Expression), g.blocks[i]? = some lb →
      ∀ t ∈ lb.2.transfer.targets, ∃ (j : Nat) (lb' : String × DetBlock String Command Expression),
        i < j ∧ g.blocks[j]? = some lb' ∧ lb'.1 = t) :
    ∀ lb ∈ g.blocks, ∀ v ∈ g.succMap.getD lb.1 [],
      ¬ ReflTrans (fun u w => w ∈ g.succMap.getD u []) v lb.1 := by
  let idx : String → Nat := fun l => (g.blocks.map Prod.fst).idxOf l
  have hidx : ∀ (i : Nat) (lb : String × DetBlock String Command Expression),
      g.blocks[i]? = some lb → idx lb.1 = i := fun i lb hi => by
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
    have := List.Nodup.idxOf_getElem hnd i (by simpa using hlt)
    simpa [idx] using this
  have hedge : ∀ u v, v ∈ g.succMap.getD u [] →
      idx u < idx v ∧ v ∈ g.blocks.map Prod.fst := fun u v huv => by
    obtain ⟨b, hb, hv⟩ := succMap_getD_block huv
    obtain ⟨i, hi, hib⟩ := List.getElem_of_mem hb
    obtain ⟨j, lb', hij, hj, rfl⟩ := hfwd i (u, b) (by rw [List.getElem?_eq_getElem hi, hib]) v hv
    refine ⟨?_, List.mem_map.2 ⟨lb', List.mem_of_getElem? hj, rfl⟩⟩
    rw [hidx i (u, b) (by rw [List.getElem?_eq_getElem hi, hib]), hidx j lb' hj]
    exact hij
  have hwalk : ∀ a b, ReflTrans (fun u w => w ∈ g.succMap.getD u []) a b → idx a ≤ idx b := by
    intro a b h
    induction h with
    | refl => exact Nat.le_refl _
    | step a m b ham _ ih => exact Nat.le_of_lt (Nat.lt_of_lt_of_le (hedge a m ham).1 ih)
  intro lb _ v hv hw
  exact absurd (hwalk _ _ hw) (Nat.not_le.2 (hedge _ _ hv).1)

/-- Embedding keeps the successors. -/
private theorem succMap_embedCFG (gb : CFG String (DetBlock String (Cmd Expression) Expression)) :
    CFG.succMap (embedCFG gb) = CFG.succMap gb := by
  simp [CFG.succMap, CFG.succMapWith, embedCFG, List.foldl_map, embedDetBlock]

/-- An element of the image lists of a list with no duplicates in their concatenation is in the
    image of one element only. -/
private theorem eq_of_mem_flatMap_nodup {α β : Type} {f : α → List β} :
    ∀ {L : List α}, (L.flatMap f).Nodup → ∀ {u v : α} {a : β}, u ∈ L → v ∈ L → a ∈ f u →
      a ∈ f v → u = v
  | [], _, _, _, _, hu, _, _, _ => by cases hu
  | w :: L, hnd, u, v, a, hu, hv, hau, hav => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    obtain ⟨-, hnd', hdis⟩ := hnd
    rcases List.mem_cons.1 hu with hu' | hu' <;> rcases List.mem_cons.1 hv with hv' | hv'
    · exact hu'.trans hv'.symm
    · subst hu'; exact (hdis a hau a (List.mem_flatMap.2 ⟨v, hv', hav⟩) rfl).elim
    · subst hv'; exact (hdis a hav a (List.mem_flatMap.2 ⟨u, hu', hau⟩) rfl).elim
    · exact eq_of_mem_flatMap_nodup hnd' hu' hv' hau hav

/-- Two commands at distinct positions of a list declaring its names once declare distinct
    names. -/
private theorem defs_positions :
    ∀ {cs : List (Cmd Expression)}, (Cmds.definedVars cs).Nodup →
      ∀ {i j : Nat} {c c' : Cmd Expression}
      {x : Expression.Ident}, i < j → cs[i]? = some c → cs[j]? = some c' →
      x ∈ Cmd.definedVars c → x ∉ Cmd.definedVars c'
  | [], _, _, _, _, _, _, _, hi, _, _ => by simp at hi
  | c₀ :: cs, hnd, i, j, c, c', x, hij, hi, hj, hx => by
    rw [Cmds.definedVars, List.nodup_append] at hnd
    obtain ⟨-, hnd', hdis⟩ := hnd
    rcases i with _ | i <;> rcases j with _ | j
    · omega
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp only [List.getElem?_cons_succ] at hj
      exact fun hx' => hdis x hx x (StructuredToUnstructuredCorrect.S2UTrace.mem_cmds_definedVars'
        (List.mem_of_getElem? hj) hx') rfl
    · omega
    · simp only [List.getElem?_cons_succ] at hi hj
      exact defs_positions hnd' (by omega) hi hj hx

/-- The image of an element of a list whose concatenated images have no duplicates has none. -/
private theorem nodup_of_mem_flatMap {α β : Type} {f : α → List β} :
    ∀ {L : List α}, (L.flatMap f).Nodup → ∀ {u : α}, u ∈ L → (f u).Nodup
  | [], _, _, hu => by cases hu
  | w :: L, hnd, u, hu => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hnd.1
    · exact nodup_of_mem_flatMap hnd.2.1 hu

open StructuredToUnstructuredCorrect.S2UTrace in
/-- **The lowering of a renamed structured body as the passive VC phase computes it**
    (`Imperative.stmtsToCFG` at `Command`), for a call-free, loop-free list with covered exits,
    distinct user labels of no generated shape, unique declarations avoiding the reserved prefix
    (`initsAvoidReservedPrefixes`), and free variables among `D`:
    * declarations dominate reads except of the names of `D` (`DeclsDominateReadsExt D`);
    * the block labels are distinct;
    * every transfer target is a block label;
    * no walk leads from a successor of a block back to it. -/
theorem stmtsToCFG_cfgFacts (ss : Statements) (hnc : Statements.noCalls ss = Bool.true)
    (hnl : Block.noLoops ss = Bool.true)
    (hcov : Block.exitsCoveredByBlocks (CmdT := Command) [] ss)
    (hlab : Block.userLabelsShapeNodup (C := Command) ss)
    (huniq : Block.uniqueInits (C := Command) ss)
    (hres : Core.StructuredToUnstructured.initsAvoidReservedPrefixes ss = Bool.true)
    (D : List Expression.Ident) (hfv : ∀ x ∈ Block.freeVars ss, x ∈ D) :
    DeclsDominateReadsExt D (Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss) ∧
    ((Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss).blocks.map Prod.fst).Nodup ∧
    (∀ lb ∈ (Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss).blocks,
      ∀ t ∈ lb.2.transfer.targets,
        t ∈ (Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss).blocks.map Prod.fst) ∧
    (∀ lb ∈ (Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss).blocks,
      ∀ v ∈ (Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss).succMap.getD lb.1 [],
        ¬ ReflTrans (fun u w => w ∈
          (Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss).succMap.getD u []) v
          lb.1) := by
  obtain ⟨bs, hproj, hemb⟩ := Core.noCalls_projectStmts hnc
  have hnlB : Block.noLoops bs = Bool.true := by rw [← embedStmts_noLoops, hemb]; exact hnl
  have huniqB : Block.uniqueInits (C := Cmd Expression) bs :=
    (Imperative.embedStmts_uniqueInits bs).mp (by rwa [hemb])
  have hcovB : Block.exitsCoveredByBlocks (CmdT := Cmd Expression) [] bs :=
    (Imperative.embedStmts_exitsCoveredByBlocks [] bs).mp (by rwa [hemb])
  have hlabB : Block.userLabelsShapeNodup (C := Cmd Expression) bs :=
    (Imperative.embedStmts_userLabelsShapeNodup bs).mp (by rwa [hemb])
  have hns : ∀ y ∈ Block.initVars bs, NoS2U y := fun y hy s hs => by
    have hy' : y ∈ Block.initVars (C := Command) ss := by
      rw [← hemb]; simpa [Block.initVars, Imperative.embedStmts_definedVars] using hy
    simp only [Core.StructuredToUnstructured.initsAvoidReservedPrefixes, List.all_eq_true,
      Bool.not_eq_true', List.any_eq_false] at hres
    have h := hres y hy' Imperative.StructuredToUnstructured.s2uPrefix
      (by simp [Imperative.StructuredToUnstructured.prefixesReserved])
    subst hs
    exact Bool.eq_false_iff.2 h
  have hsr : ScopedReads (· ∈ D) bs :=
    scopedReads_of_freeVars _ bs hnlB fun x hx => hfv x (hemb ▸ hx)
  obtain ⟨hnd, ⟨In, hent, hok⟩, hfwd, hdefs⟩ :=
    stmtsToCFG_structure bs hnlB hcovB hlabB huniqB hns (· ∈ D) hsr
  have hg : Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss =
      embedCFG (Imperative.stmtsToCFG bs) := by
    rw [← hemb]; exact Imperative.stmtsToCFG_embed bs hnlB
  rw [hg]
  generalize Imperative.stmtsToCFG bs = gb at hnd hent hok hfwd hdefs ⊢
  have hblocks : (embedCFG gb).blocks = gb.blocks.map fun lb => (lb.1, embedDetBlock lb.2) := rfl
  have hndC : ((embedCFG gb).blocks.map Prod.fst).Nodup := by
    rw [hblocks, List.map_map]; exact hnd
  have hmem : ∀ lb ∈ (embedCFG gb).blocks, ∃ lb0 ∈ gb.blocks,
      lb = (lb0.1, embedDetBlock lb0.2) := fun lb hlb => by
    rw [hblocks] at hlb
    obtain ⟨lb0, h0, rfl⟩ := List.mem_map.1 hlb
    exact ⟨lb0, h0, rfl⟩
  have hfwdC : ∀ (i : Nat) (lb : String × DetBlock String Command Expression),
      (embedCFG gb).blocks[i]? = some lb → ∀ t ∈ lb.2.transfer.targets,
        ∃ (j : Nat) (lb' : String × DetBlock String Command Expression),
          i < j ∧ (embedCFG gb).blocks[j]? = some lb' ∧ lb'.1 = t := fun i lb hi t ht => by
    rw [hblocks, List.getElem?_map] at hi
    obtain ⟨lb0, h0, rfl⟩ := Option.map_eq_some_iff.1 hi
    rcases hfwd i lb0 h0 t ht with ⟨j, lb0', hij, hj, he⟩ | h
    · exact ⟨j, (lb0'.1, embedDetBlock lb0'.2), hij, by
        rw [hblocks, List.getElem?_map, hj]; rfl, he⟩
    · cases h
  have hacyc := acyclic_of_forward _ hndC hfwdC
  have hdeclares : ∀ (b : DetBlock String (Cmd Expression) Expression) x,
      (∃ c ∈ b.cmds, x ∈ Cmd.definedVars c) → BlockDeclares (embedDetBlock b) x :=
    fun b x ⟨c, hc, hx⟩ => ⟨embedCommand c, List.mem_map_of_mem hc, hx⟩
  have hdeclares' : ∀ (b : DetBlock String (Cmd Expression) Expression) x,
      BlockDeclares (embedDetBlock b) x → x ∈ Cmds.definedVars b.cmds :=
    fun b x ⟨c, hc, hx⟩ => by
      obtain ⟨c0, h0, rfl⟩ := List.mem_map.1 hc
      exact mem_cmds_definedVars' h0 hx
  refine ⟨?_, hndC, fun lb hlb t ht => ?_, hacyc⟩
  · refine declsDominateReadsExt_of_scope D (embedCFG gb) In hacyc hent
      (fun lb hlb t ht x hx => ?_) (fun lb hlb i c hc x hx => ?_)
      (fun lb hlb gd lt lf md htr x hx => ?_) (fun lb hlb lb' hlb' x hx hx' => ?_)
      (fun lb hlb i j c c' x hij hi hj hx => ?_)
    · obtain ⟨lb0, h0, rfl⟩ := hmem lb hlb
      have ht' := succMap_getD_of_mem hndC hlb ht
      exact ((hok lb0 h0).edge t ht' x hx).imp_right (hdeclares lb0.2 x)
    · obtain ⟨lb0, h0, rfl⟩ := hmem lb hlb
      simp only [embedDetBlock, List.getElem?_map] at hc
      obtain ⟨c0, hc0, rfl⟩ := Option.map_eq_some_iff.1 hc
      rcases (hok lb0 h0).reads i c0 hc0 x hx with h | ⟨j, c0', hj, hj', hx'⟩
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨j, embedCommand c0', hj, by
          simp only [embedDetBlock, List.getElem?_map, hj', Option.map_some], hx'⟩)
    · obtain ⟨lb0, h0, rfl⟩ := hmem lb hlb
      exact .inr (((hok lb0 h0).guard gd lt lf md htr x hx).imp_right (hdeclares lb0.2 x))
    · obtain ⟨lb0, h0, rfl⟩ := hmem lb hlb
      obtain ⟨lb0', h0', rfl⟩ := hmem lb' hlb'
      have he := eq_of_mem_flatMap_nodup hdefs h0 h0' (hdeclares' _ x hx) (hdeclares' _ x hx')
      rw [he]
    · obtain ⟨lb0, h0, rfl⟩ := hmem lb hlb
      simp only [embedDetBlock, List.getElem?_map] at hi hj
      obtain ⟨c0, hc0, rfl⟩ := Option.map_eq_some_iff.1 hi
      obtain ⟨c0', hc0', rfl⟩ := Option.map_eq_some_iff.1 hj
      exact defs_positions (nodup_of_mem_flatMap hdefs h0) hij hc0 hc0' hx
  · obtain ⟨i, hi, hib⟩ := List.getElem_of_mem hlb
    obtain ⟨j, lb', -, hj, rfl⟩ := hfwdC i lb (by rw [List.getElem?_eq_getElem hi, hib]) t ht
    exact List.mem_map.2 ⟨lb', List.mem_of_getElem? hj, rfl⟩

end Core.PassiveVC
